module

public import CodeCompletion.ReplicatePlan

/-! # Packing arbitrary finite lists of edge names

Names are zero-based. The positive integer used in the spelling is one
larger. The alphabet is bounded by the data, with no external size input.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode

open Reading Grid.Replicate Encoding ThreeWordCodes

abbrev Paths := List (List ℕ)

def text (w : List ℕ) := encode false true (w.map Nat.succ)

theorem text_append (u v : List ℕ) :
    text (u ++ v) = text u ++ text v := by simp [text,encode_append]

theorem text_rev (u : List ℕ) : text u.reverse = (text u).reverse := by
  simp [text,encode_reverse]

theorem text_one (x : ℕ) : text [x] = edge false true (x+1) := by
  simp [text,encode]

def size (ps : Paths) := ps.flatten.sum + 1

def pack (ps : Paths) : Plan where
  size := size ps
  paths := ps.map (List.map fun i => (⟨i % size ps, Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (size ps)))

theorem in_range {ps : Paths} {w : List ℕ} (hw : w ∈ ps) {i : ℕ} (hi : i ∈ w) :
    i < size ps := by
  have hm : i ∈ ps.flatten := List.mem_flatten.mpr ⟨w,hw,hi⟩
  have h {l : List ℕ} (h : i ∈ l) : i ≤ l.sum := by
    induction l with
    | nil => simp at h
    | cons a t ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp h with rfl|hs
      · omega
      · have := ih hs
        omega
  exact Nat.lt_succ_of_le (h hm)

def description (ps : Paths) := (size ps,ps.map (List.map Nat.succ))

theorem description_prim : Primrec description :=
  (Primrec.succ.comp (Primrec.list_sum Primrec.list_flatten)).pair
    (Primrec.list_map .id (Primrec.list_map .snd (Primrec.succ.comp .snd).to₂).to₂)

theorem describe (ps : Paths) : (pack ps).description = description ps := by
  unfold Plan.description pack description numbered
  simp only [List.map_map]
  refine Prod.ext rfl ?_
  apply List.map_congr_left
  intro w hw
  simp only [Function.comp_apply,List.map_map]
  apply List.map_congr_left
  intro a ha
  simp [Nat.mod_eq_of_lt (in_range hw ha)]

theorem words (ps : Paths) (w : List Bool) :
    w ∈ (pack ps).words ↔ w = [true] ∨ w = [false,false] ∨
      w = false :: List.replicate ((pack ps).size+1) true ∨
      ∃ p ∈ ps, text p = w := by
  have desc := congrArg Prod.snd (describe ps)
  change numbered (pack ps).paths = ps.map (List.map Nat.succ) at desc
  unfold Plan.words
  rw [← binary_eq,desc]
  simp [binary,List.map_map,Function.comp_def,text]

def both (l r : Paths) (x : Paths) : Paths := l ++ r.map List.reverse ++ x

theorem both_prim {A : Type} [Primcodable A] {f g h : A → Paths}
    (a : Primrec f) (b : Primrec g) (c : Primrec h) :
    Primrec fun i => both (f i) (g i) (h i) :=
  Primrec.list_append.comp (Primrec.list_append.comp a
    (Primrec.list_map b (Primrec.list_reverse.comp .snd).to₂)) c

end CodeCompletion.GraphCode
