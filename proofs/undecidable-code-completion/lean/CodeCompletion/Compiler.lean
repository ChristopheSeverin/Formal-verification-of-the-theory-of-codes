module

public import CodeCompletion.Encoding

/-! # Effective spelling for graphs of unbounded sizes

The graph alphabet can change with the input. Its finite paths are first
numbered by naturals, and are then spelled by a fixed primitive recursive
function. Thus effectiveness of the path list is sufficient.
-/

@[expose] public section
namespace CodeCompletion.Encoding

open Reading ThreeWordCodes

def numbered {q : ℕ} (paths : Instance (Fin q)) : Instance ℕ :=
  paths.map (List.map fun i => i.val + 1)

def binary (q : ℕ) (ps : Instance ℕ) : Instance Bool :=
  [true] :: [false,false] :: (false :: List.replicate (q+1) true) ::
    ps.map (encode false true)

theorem binary_eq {q : ℕ} (paths : Instance (Fin q)) :
    binary q (numbered paths) = output (paths.map (List.map original)) := by
  have he : (numbered paths).map (encode false true) =
      (paths.map (List.map original)).map (spell letter) := by
    simp only [numbered, List.map_map]
    apply List.map_congr_left
    intro w _
    exact (spell_original w).symm
  unfold binary
  rw [he]
  simp [output, prescriptions, spell, letter, edge]

theorem replicate_prim {A : Type} [Primcodable A] (a : A) :
    Primrec (fun n => List.replicate n a) :=
  (Primrec.list_map Primrec.list_range (Primrec.const a).to₂).of_eq fun _ => by simp

theorem binary_prim : Primrec₂ binary := by
  have ones := replicate_prim true
  have he : Primrec (edge false true) :=
    Primrec.list_append.comp (Primrec.list_append.comp (.const _) ones) (.const _)
  have hc : Primrec (encode false true) := Primrec.list_flatMap .id (he.comp .snd).to₂
  exact Primrec.list_cons.comp (.const _) (Primrec.list_cons.comp (.const _)
    (Primrec.list_cons.comp (Primrec.list_cons.comp (.const _)
      (ones.comp (Primrec.succ.comp .fst))) (Primrec.list_map .snd (hc.comp .snd).to₂)))

/-- Each plan is a finite list of prescriptions on the original graph. -/
structure Plan where
  size : ℕ
  paths : Instance (Fin size)

namespace Plan

def words (P : Plan) := output (P.paths.map (List.map original))

def description (P : Plan) := (P.size, numbered P.paths)

theorem effective {P : ℕ → Plan} (hp : Computable fun m => (P m).description) :
    Computable fun m => (P m).words := by
  have hb : Primrec (fun p : ℕ × Instance ℕ => binary p.1 p.2) := binary_prim
  exact (hb.to_comp.comp hp).of_eq fun m => binary_eq (P m).paths

theorem guards_mem (P : Plan) {M : Set (List Bool)} (sub : ∀ w ∈ P.words, w ∈ M) :
    Guards M false true (P.size+1) :=
  guards sub

theorem path_mem (P : Plan) (w : List (Fin P.size)) (hw : w ∈ P.paths) :
    encode false true (w.map fun i => i.val + 1) ∈ P.words := by
  rw [words, ← binary_eq]
  exact .tail _ (.tail _ (.tail _ (List.mem_map_of_mem (List.mem_map_of_mem hw))))

end Plan
end CodeCompletion.Encoding
