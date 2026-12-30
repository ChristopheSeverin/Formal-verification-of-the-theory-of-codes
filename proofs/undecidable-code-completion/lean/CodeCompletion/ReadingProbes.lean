module

public import CodeCompletion.ReadingTests

/-!
# Phase rows and separating probes

For arbitrary incidence data there is one explicit probe per phase. It
contains that phase and simultaneously separates it from each entry row
to which it does not belong. The same construction at a signal gives the
probe used to determine the signal order.
-/

@[expose] public section
namespace CodeCompletion.Reading

/-- On an outer cycle the signal index is a used variant. -/
inductive Phase (I H : Type*) where
  | origin
  | signal (h : H)
  | delta (h : H)
  | m (i : I)
  | a (i : I)
  | beta (i : I)
  | f (i : I)
  | c (i : I)
  | z (i : I)
  | b (i : I)

/-- The four entry rows, in the order of the phase table. -/
inductive Kind where
  | ordinary
  | triple
  | complement
  | auxiliary

namespace Phase

open Kind
variable {I H J G V : Type*} (inc : I → H → Prop)

/-- Membership in an entry row. -/
def On (k : Kind) (i : I) (w : Phase I H) : Prop :=
  match k with
  | ordinary => w = m i ∨ w = a i ∨ w = beta i ∨ ∃ h, w = signal h ∧ inc i h
  | triple => w = m i ∨ w = b i ∨ w = z i
  | complement => w = c i ∨ w = a i
  | auxiliary => w = beta i ∨ w = f i

/-- These phases are rigid independently of the orders assigned to signals. -/
def Rigid : Phase I H → Prop
  | a _ | c _ | z _ | beta _ | f _ => True
  | _ => False

/-- The remaining rows are precisely the singleton origin and the pairs
of ordinary signals and their masters. -/
structure Probe (D : Set (Phase I H)) : Prop where
  origin_mem : origin ∈ D
  pair : ∀ h, ∃! v, (v = signal h ∨ v = delta h) ∧ v ∈ D
  meet : ∀ k i, ∃! v, On inc k i v ∧ v ∈ D

open Classical in
noncomputable def pick (w : Phase I H) (i : I) : Phase I H :=
  if On inc ordinary i w then w else if w = c i then beta i else a i

/-- If the prescribed phase is cᵢ, choose the control on ordinary row i.
Else select the prescribed phase when incident and aᵢ otherwise. -/
def through (w : Phase I H) : Set (Phase I H) :=
  {v | match v with
    | origin => True
    | signal h => w = signal h
    | delta h => w ≠ signal h
    | m i => w = m i
    | a i => pick inc w i = a i
    | c i => pick inc w i ≠ a i
    | beta i => pick inc w i = beta i
    | f i => pick inc w i ≠ beta i
    | z i => w ≠ m i ∧ w ≠ b i
    | b i => w = b i}

variable (w : Phase I H) (i : I)

theorem through_mem : w ∈ through inc w := by
  cases w <;> simp [through,pick,On]

theorem pick_on : On inc ordinary i (pick inc w i) := by
  unfold pick
  split
  · assumption
  · split <;> simp [On]

theorem ordinary_pick {v : Phase I H} (hv : On inc ordinary i v) :
    v ∈ through inc w ↔ v = pick inc w i := by
  rcases hv with rfl | rfl | rfl | ⟨h,rfl,hi⟩
  · change w = m i ↔ m i = pick inc w i
    by_cases hw : On inc ordinary i w
    · simp [pick,hw,eq_comm]
    · have hne : w ≠ m i := fun e => hw (Or.inl e)
      simp [pick,hw,hne]
      split <;> simp
  · exact eq_comm
  · exact eq_comm
  · change w = signal h ↔ signal h = pick inc w i
    by_cases hw : On inc ordinary i w
    · simp [pick,hw,eq_comm]
    · have hne : w ≠ signal h := fun e => hw (.inr (.inr (.inr ⟨h,e,hi⟩)))
      simp [pick,hw,hne]
      split <;> simp

private theorem meets_pair {D : Set (Phase I H)} {v r : Phase I H}
    (hd : v ∈ D ↔ r ∉ D) : ∃! s, (s = v ∨ s = r) ∧ s ∈ D := by
  by_cases hr : r ∈ D
  · refine ⟨r,⟨Or.inr rfl,hr⟩,?_⟩
    rintro s ⟨hs,h⟩
    exact hs.resolve_left (by rintro rfl; exact hd.mp h hr)
  · refine ⟨v,⟨Or.inl rfl,hd.mpr hr⟩,?_⟩
    rintro s ⟨hs,h⟩
    exact hs.resolve_right (by rintro rfl; exact hr h)

theorem through_probe : Probe inc (through inc w) := by
  refine ⟨trivial,fun h => meets_pair (by simp [through]),?_⟩
  intro k i
  cases k with
  | ordinary =>
    have h := pick_on inc w i
    exact ⟨_,⟨h,(ordinary_pick inc w i h).mpr rfl⟩,
      fun v hv => (ordinary_pick inc w i hv.1).mp hv.2⟩
  | triple =>
    by_cases hm : w = m i
    · subst w
      refine ⟨m i,⟨Or.inl rfl,rfl⟩,?_⟩
      rintro s ⟨hs,h⟩
      rcases hs with e | rfl | rfl
      · exact e
      · simp [through] at h
      · simp [through] at h
    by_cases hb : w = b i
    · subst w
      refine ⟨b i,⟨Or.inr (Or.inl rfl),rfl⟩,?_⟩
      rintro s ⟨hs,h⟩
      rcases hs with rfl | e | rfl
      · simp [through] at h
      · exact e
      · simp [through] at h
    refine ⟨z i,⟨Or.inr (Or.inr rfl),hm,hb⟩,?_⟩
    rintro s ⟨hs,h⟩
    rcases hs with rfl | rfl | e
    · exact (hm h).elim
    · exact (hb h).elim
    · exact e
  | complement => exact meets_pair Iff.rfl
  | auxiliary => exact meets_pair (by simp [through])


/-- The probe through w works for all the entry rows missing w at once. -/
theorem through_separates (k : Kind) (hw : ¬ On inc k i w) :
    ∃ r, On inc k i r ∧ Rigid r ∧ r ∈ through inc w := by
  cases k with
  | ordinary =>
    by_cases hc : w = c i
    · exact ⟨beta i, by simp [On], trivial, by simp [through,pick,hc,On]⟩
    · exact ⟨a i, by simp [On], trivial, by simp [through,pick,hw,hc]⟩
  | triple =>
    exact ⟨z i,by simp [On],trivial,fun h => hw (.inl h),fun h => hw (.inr (.inl h))⟩
  | complement =>
    obtain ⟨v,⟨hv,hm⟩,_⟩ := (through_probe inc w).meet complement i
    exact ⟨v,hv,by rcases hv with rfl | rfl <;> trivial,hm⟩
  | auxiliary =>
    obtain ⟨v,⟨hv,hm⟩,_⟩ := (through_probe inc w).meet auxiliary i
    exact ⟨v,hv,by rcases hv with rfl | rfl <;> trivial,hm⟩

/-- Different phases in one probe cannot both lie in the same row.
Conversely the rigid comparisons alone detect precisely that row. -/
theorem row_iff (k : Kind) :
    On inc k i w ↔ ∀ D, Probe inc D → w ∈ D →
      ∀ r, On inc k i r → Rigid r → r ∈ D → w = r := by
  constructor
  · intro hw D hD hd r hr _ h
    exact (hD.meet k i).unique ⟨hw,hd⟩ ⟨hr,h⟩
  · intro h
    by_contra hw
    obtain ⟨r,hr,hg,hd⟩ := through_separates inc w i k hw
    exact hw ((h _ (through_probe inc w) (through_mem inc w) r hr hg hd).symm ▸ hr)

/-- Separation of ordinary signals by incidence, in the directed form
needed for substitutions. -/
def Separated : Prop := ∀ f h, f ≠ h → ∃ j, inc j f ∧ ¬ inc j h

theorem signal_in (h : H) : On inc ordinary i (signal h) ↔ inc i h := by
  simp [On]

/-- Every wrong phase in the ordinary row has a substitute row omitting
the desired signal. Among the three control rows no separation hypothesis
on ordinary signals is needed. -/
theorem substitute (sep : Separated inc) (h : H)
    (hw : On inc ordinary i w) (hne : w ≠ signal h) :
    ∃ k j, On inc k j w ∧ ¬ On inc k j (signal h) := by
  rcases hw with rfl | rfl | rfl | ⟨g,rfl,_⟩
  · exact ⟨triple,i,by simp [On]⟩
  · exact ⟨complement,i,by simp [On]⟩
  · exact ⟨auxiliary,i,by simp [On]⟩
  · obtain ⟨j,hg,hh⟩ := sep g h (fun e => hne (by rw [e]))
    exact ⟨ordinary,j,(signal_in inc j g).mpr hg,mt (signal_in inc j h).mp hh⟩

/-- All the specified rigid choices in the signal probe. -/
theorem signal_probe (h : H) :
    z i ∈ through inc (signal h) ∧ f i ∈ through inc (signal h) ∧
    (a i ∈ through inc (signal h) ↔ ¬inc i h) ∧
    (c i ∈ through inc (signal h) ↔ inc i h) := by
  by_cases hi : inc i h <;> simp [through,pick,On,hi]

/-- This is exactly the exclusion needed for a deep site in the order test.
A retained suffix would give the same reading as the rigid probe reading. -/
theorem force_signal (sep : Separated inc) (h : H) (hi : inc i h) (hw : On inc ordinary i w)
    (same : ∀ k j r, On inc k j w → On inc k j r → Rigid r →
      r ∈ through inc (signal h) → w = r) : w = signal h := by
  by_contra hne
  obtain ⟨k,j,hj,hout⟩ := substitute inc w i sep h hw hne
  obtain ⟨r,hr,hg,hd⟩ := through_separates inc (signal h) j k hout
  have hw' : w ∈ through inc (signal h) := (same k j r hj hr hg hd).symm ▸ hd
  exact hne (((through_probe inc (signal h)).meet ordinary i).unique
    ⟨hw,hw'⟩ ⟨(signal_in inc i h).mpr hi,through_mem inc _⟩)

/-- Forgetting variants does not change the control rows. -/
def project (π : V → H) : Phase I V → Phase I H
  | origin => origin
  | signal v => signal (π v)
  | delta v => delta (π v)
  | m i => m i
  | a i => a i
  | beta i => beta i
  | f i => f i
  | c i => c i
  | z i => z i
  | b i => b i

variable (outer : I → V → Prop) (π : V → H)

/-- The incidences of variants of a fixed signal partition its incidence
set. The proof uses uniqueness on that set, and no global injectivity. -/
structure Variants : Prop where
  respects : ∀ i v, outer i v → inc i (π v)
  copy : ∀ i h, inc i h → ∃! v, outer i v ∧ π v = h

theorem project_on (hv : Variants inc outer π) (k : Kind) {p : Phase I V}
    (hp : On outer k i p) : On inc k i (project π p) := by
  cases k with
  | ordinary =>
    rcases hp with rfl | rfl | rfl | ⟨v,rfl,hv'⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact (signal_in inc i _).mpr (hv.respects i v hv')
  | triple => rcases hp with rfl | rfl | rfl <;> simp [On,project]
  | complement => rcases hp with rfl | rfl <;> simp [On,project]
  | auxiliary => rcases hp with rfl | rfl <;> simp [On,project]

/-- At a retained inner signal every earlier outer phase compatible with
all substitutions is its designated copy. Independent variants of other
signals are separated by their individual incidence sets. -/
theorem force_outer (hv : Variants inc outer π)
    (sep : ∀ v h, π v ≠ h → ∃ j, outer j v ∧ ¬inc j h)
    {h : H} (hi : inc i h) {p : Phase I V} (hp : On outer ordinary i p)
    (retain : ∀ k j, On outer k j p → On inc k j (signal h)) :
    ∃! v, outer i v ∧ π v = h ∧ p = signal v := by
  rcases hp with rfl | rfl | rfl | ⟨v,rfl,hv'⟩
  · have := retain triple i (by simp [On])
    simp [On] at this
  · have := retain complement i (by simp [On])
    simp [On] at this
  · have := retain auxiliary i (by simp [On])
    simp [On] at this
  have he : π v = h := by
    by_contra hn
    obtain ⟨j,hj,hout⟩ := sep v h hn
    exact hout ((signal_in inc j h).mp (retain ordinary j ((signal_in outer j v).mpr hj)))
  exact ⟨v,⟨hv',he,rfl⟩,fun v' h' => (hv.copy i h hi).unique
    ⟨h'.1,h'.2.1⟩ ⟨hv',he⟩⟩

/-- The nine prescribed central contacts. Only one of them uses a delay. -/
inductive Contact (i : I) (j : J) : Phase I H → ℕ → Phase J G → Prop where
  | ca : Contact i j (c i) 0 (a j)
  | fb : Contact i j (f i) 0 (beta j)
  | za : Contact i j (z i) 0 (a j)
  | bc : Contact i j (beta i) 0 (c j)
  | af : Contact i j (a i) 0 (f j)
  | bz : Contact i j (beta i) 1 (z j)
  | cz : Contact i j (c i) 0 (z j)
  | zf : Contact i j (z i) 0 (f j)
  | zz : Contact i j (z i) 0 (z j)

variable (other : J → G → Prop) (j : J)

theorem Contact.rigid {d : ℕ} {u : Phase I H} {v : Phase J G} (hc : Contact i j u d v) :
    Rigid u ∧ Rigid v := by
  cases hc <;> exact ⟨trivial,trivial⟩

/-- Each pair of entry rows except ordinary against ordinary has a
prescribed rigid reading, allowing for the delay in the left contact. -/
theorem contact_exists (k l : Kind) (h : k ≠ ordinary ∨ l ≠ ordinary) :
    ∃ u d v, On inc k i u ∧ On other l j v ∧ Contact i j u d v := by
  cases k <;> cases l
  · simp at h
  · exact ⟨_,_,_,by simp [On],by simp [On],.bz⟩
  · exact ⟨_,_,_,by simp [On],by simp [On],.bc⟩
  · exact ⟨_,_,_,by simp [On],by simp [On],.af⟩
  · exact ⟨_,_,_,by simp [On],by simp [On],.za⟩
  · exact ⟨_,_,_,by simp [On],by simp [On],.zz⟩
  · exact ⟨_,_,_,by simp [On],by simp [On],.za⟩
  · exact ⟨_,_,_,by simp [On],by simp [On],.zf⟩
  · exact ⟨_,_,_,by simp [On],by simp [On],.ca⟩
  · exact ⟨_,_,_,by simp [On],by simp [On],.cz⟩
  · exact ⟨_,_,_,by simp [On],by simp [On],.ca⟩
  · exact ⟨_,_,_,by simp [On],by simp [On],.af⟩
  · exact ⟨_,_,_,by simp [On],by simp [On],.fb⟩
  · exact ⟨_,_,_,by simp [On],by simp [On],.bz⟩
  · exact ⟨_,_,_,by simp [On],by simp [On],.bc⟩
  · exact ⟨_,_,_,by simp [On],by simp [On],.fb⟩


/-- Left control substitutions force an ordinary signal when the opposite
row remains ordinary. -/
theorem central_left (hw : On inc ordinary i w)
    (same : ∀ k u d v, On inc k i w → On inc k i u → On other ordinary j v →
      Contact i j u d v → w = u) : ∃ h, w = signal h ∧ inc i h := by
  rcases hw with rfl | rfl | rfl | hh
  · have := same triple _ _ _ (by simp [On]) (by simp [On]) (by simp [On]) .za
    cases this
  · have := same complement _ _ _ (by simp [On]) (by simp [On]) (by simp [On]) .ca
    cases this
  · have := same auxiliary _ _ _ (by simp [On]) (by simp [On]) (by simp [On]) .fb
    cases this
  · exact hh

/-- Right control substitutions include the one-turn delay of βᵢ. -/
theorem central_right {v : Phase J G} (hv : On other ordinary j v)
    (same : ∀ l u d r, On other l j v → On inc ordinary i u → On other l j r →
      Contact i j u d r → v = r) : ∃ g, v = signal g ∧ other j g := by
  rcases hv with rfl | rfl | rfl | hg
  · have := same triple _ _ _ (by simp [On]) (by simp [On]) (by simp [On]) .bz
    cases this
  · have := same complement _ _ _ (by simp [On]) (by simp [On]) (by simp [On]) .bc
    cases this
  · have := same auxiliary _ _ _ (by simp [On]) (by simp [On]) (by simp [On]) .af
    cases this
  · exact hg

/-- A probe preserved at every entry permitted by a fixed phase forces that
phase to agree with every rigid comparison. -/
theorem same_of_row (k : Kind) {D : Set (Phase I H)} (hD : Probe inc D)
    (h : w ∈ D) (hw : On inc k i w) {r : Phase I H} (hr : On inc k i r)
    (hd : r ∈ D) : w = r :=
  (hD.meet k i).unique ⟨hw,h⟩ ⟨hr,hd⟩

end Phase
end CodeCompletion.Reading
