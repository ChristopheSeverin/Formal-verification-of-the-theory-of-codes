module

public import CodeCompletion.ClockEffectiveUniversal

/-! # Effective compilation of the selector equations

This step also works for an empty list of permitted rows. The first
equation sums the selectors. Each of the remaining equations sums one
input bit and the selectors whose row has a zero in that column. The
two kinds of variables have separate namespaces.
-/

@[expose] public noncomputable section
namespace CodeCompletion.Clock.Post.Effective
open Finset

abbrev Equations := List ℕ × List (ℕ × List ℕ)

def omitted (d : MatrixInput) (j : ℕ) : List ℕ :=
  (List.range d.2.length).filterMap fun i =>
    if (d.2.getI i).getI j then none else some i

def equations (d : MatrixInput) : Equations :=
  (List.range d.2.length, (List.range d.1.length).map fun j => (d.1.getI j, omitted d j))

def Checks (E : Equations) (x : ℕ → Bool) : Prop :=
  ∃ s : ℕ → ℕ, (∑ i ∈ E.1.toFinset, s i) = 1 ∧
    ∀ q ∈ E.2, (x q.1).toNat + (∑ i ∈ q.2.toFinset, s i) = 1

def Rectangular (d : MatrixInput) : Prop := ∀ l ∈ d.2, l.length = d.1.length

theorem omitted_prim : Primrec₂ omitted := by
  have rows : Primrec (fun p : MatrixInput × ℕ => p.1.2) := Primrec.snd.comp .fst
  have b : Primrec (fun p : (MatrixInput × ℕ) × ℕ => (p.1.1.2.getI p.2).getI p.1.2) :=
    Primrec.list_getI.comp (Primrec.list_getI.comp (rows.comp .fst) .snd)
      (Primrec.snd.comp .fst)
  exact Primrec.listFilterMap
    (Primrec.list_range.comp (Primrec.list_length.comp rows))
    (Primrec.ite (Primrec.eq.comp b (.const true)) (.const none)
      (Primrec.option_some.comp .snd)).to₂

theorem equations_prim : Primrec equations := by
  have hdr : Primrec (fun d : MatrixInput => d.1) := Primrec.fst
  exact (Primrec.list_range.comp (Primrec.list_length.comp .snd)).pair
    (Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp hdr))
      ((Primrec.list_getI.comp (hdr.comp .fst) .snd).pair omitted_prim).to₂)

theorem mem_omitted (d : MatrixInput) (j r : ℕ) :
    r ∈ omitted d j ↔ r < d.2.length ∧ (d.2.getI r).getI j = false := by
  simp only [omitted, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨i,hi,e⟩
    split at e
    · contradiction
    · cases e
      exact ⟨hi, by simp_all⟩
  · rintro ⟨h,e⟩
    exact ⟨r,h,by simp [e]⟩

theorem distinct_selectors (d : MatrixInput) :
    (equations d).1.Nodup ∧ ∀ q ∈ (equations d).2, q.2.Nodup := by
  refine ⟨List.nodup_range, ?_⟩
  intro q hq
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hq
  have h : omitted d j = (List.range d.2.length).filter fun r => !(d.2.getI r).getI j := by
    unfold omitted
    induction List.range d.2.length with
    | nil => rfl
    | cons i l ih => cases e : (d.2.getI i).getI j <;> simp [e,ih]
  exact h.symm ▸ (List.nodup_range.filter _)

private theorem selected_index {d : MatrixInput} {s : ℕ → ℕ}
    (hs : (∑ i ∈ (equations d).1.toFinset, s i) = 1) :
    ∃ r, r < d.2.length ∧ s r = 1 ∧ ∀ i, i < d.2.length → i ≠ r → s i = 0 := by
  let V := (equations d).1.toFinset
  obtain ⟨r, hr, hne⟩ : ∃ r ∈ V, s r ≠ 0 := by
    by_contra! h
    have e := sum_eq_zero h
    exact Nat.zero_ne_one (e.symm.trans hs)
  have he : s r + ∑ i ∈ V.erase r, s i = 1 := (add_sum_erase V s hr).trans hs
  refine ⟨r, by simpa [V,equations] using hr, by omega, ?_⟩
  intro i hi hne'
  have hmem : i ∈ V.erase r := mem_erase.mpr ⟨hne',by simpa [V,equations] using hi⟩
  have hle : s i ≤ ∑ j ∈ V.erase r, s j :=
    single_le_sum (f := s) (fun _ _ => Nat.zero_le _) hmem
  omega

private theorem selector_test {d : MatrixInput} {s : ℕ → ℕ} {r : ℕ}
    (hr : r < d.2.length) (one : s r = 1)
    (other : ∀ i, i < d.2.length → i ≠ r → s i = 0) (j : ℕ) (b : Bool) :
    b.toNat + (∑ i ∈ (omitted d j).toFinset, s i) = 1 ↔ b = (d.2.getI r).getI j := by
  have sm : (∑ i ∈ (omitted d j).toFinset, s i) =
      if (d.2.getI r).getI j then 0 else 1 := by
    by_cases h : (d.2.getI r).getI j = true
    · rw [ite_eq_left h]
      apply sum_eq_zero
      intro i hi
      obtain ⟨lt,e⟩ := (mem_omitted d j i).mp (List.mem_toFinset.mp hi)
      exact other i lt (by intro eq; subst i; simp [h] at e)
    · have hmem : r ∈ (omitted d j).toFinset := by simp [mem_omitted,hr,h]
      rw [ite_eq_right h, sum_eq_single_of_mem r hmem, one]
      intro i hi hn
      exact other i ((mem_omitted d j i).mp (List.mem_toFinset.mp hi)).1 hn
  rw [sm]
  cases b <;> cases (d.2.getI r).getI j <;> decide

theorem checks_iff {d : MatrixInput} (hd : Rectangular d) (x : ℕ → Bool) :
    Checks (equations d) x ↔ d.1.map x ∈ d.2 := by
  constructor
  · rintro ⟨s, hs, h⟩
    obtain ⟨r,hr,one,other⟩ := selected_index hs
    have hl := hd _ (List.getElem_mem hr)
    refine List.mem_iff_getElem.mpr ⟨r,hr,List.ext_getElem (by simp [hl]) ?_⟩
    intro j hj hj'
    have lt : j < d.1.length := by simpa using hj'
    have ht := h (d.1.getI j, omitted d j) (List.mem_map.mpr ⟨j,List.mem_range.mpr lt,rfl⟩)
    have eq := (selector_test hr one other j (x (d.1.getI j))).mp ht
    rw [List.getI_eq_getElem _ hr, List.getI_eq_getElem _ hj,
      List.getI_eq_getElem _ lt] at eq
    simpa using eq.symm
  · intro hm
    obtain ⟨r,hr,e⟩ := List.mem_iff_getElem.mp hm
    let s (i : ℕ) := if i = r then 1 else 0
    refine ⟨s, by simp [s,equations,hr], ?_⟩
    intro q hq
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    have lt := List.mem_range.mp hj
    apply (selector_test (s := s) hr (by simp [s]) (fun i _ h => by simp [s,h]) j _).mpr
    rw [List.getI_eq_getElem _ hr, e, List.getI_eq_getElem _ (by simpa using lt)]
    rw [List.getI_eq_getElem (d.1.map x) (by simpa using lt), List.getElem_map]

theorem rectangular_of_wellFormed {z : MatrixInput} (h : MatrixWellFormed z) :
    Rectangular z := by
  obtain ⟨d,rfl,_,_,_,_,_,c,_,_,headEq,bodyEq⟩ := h
  intro l hl
  obtain ⟨b,_,rfl⟩ := (bodyEq l).mp hl
  simp [serialize, headEq]

/-- From the universal input number to the complete list of selector
incidences, with the column names retained. -/
def selectorSystem (m : ℕ) := equations (matrix m)

theorem selectorSystem_prim : Primrec selectorSystem := equations_prim.comp matrix_prim

theorem selectorSystem_iff (m : ℕ) (x : ℕ → Bool) :
    Checks (selectorSystem m) x ↔ (matrix m).1.map x ∈ (matrix m).2 :=
  checks_iff (rectangular_of_wellFormed (matrix_wellFormed m)) x

end CodeCompletion.Clock.Post.Effective
