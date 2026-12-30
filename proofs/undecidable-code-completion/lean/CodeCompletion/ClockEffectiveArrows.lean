module

public import CodeCompletion.ClockEffectiveSelectors
public import CodeCompletion.Channels

/-! # The finite data read by the two channels

This module uses the very same natural-number names for the endpoints of
arrows and for the arguments of the exact-one constraints. Along and Across
are precisely the two relations in the grid readout.
-/

@[expose] public noncomputable section
namespace CodeCompletion.Clock.Post.Effective
open SubalgebraFreeness Universal Grid

local instance : Primcodable Sym := finiteCoding _
local instance : Primcodable State := finiteCoding _

abbrev Alphabet (m : ℕ) := Token Sym State (Universal.input m)

def tokenId (m : ℕ) : Alphabet m → ℕ := Encodable.encode ∘ name
def key (m : ℕ) : Wire (Alphabet m) → ℕ := Encodable.encode ∘ rename (tokenId m)

theorem key_injective (m : ℕ) : Function.Injective (key m) :=
  Encodable.encode_injective.comp
    (rename_injective (Encodable.encode_injective.comp name_injective))

theorem selector_correct (m : ℕ) (x : ℕ → Bool) :
    Checks (selectorSystem m) x ↔
      x ∘ key m ∈ table machine (Universal.input m) := by
  obtain ⟨_,c,_,all,header,rows⟩ := presents machine (Universal.input m)
  rw [selectorSystem_iff]
  change ((compile m).1.map Encodable.encode).map x ∈ (compile m).2 ↔ _
  change ∀ l, l ∈ (compile m).2 ↔ ∃ b ∈ table machine (Universal.input m), c.map b = l at rows
  rw [rows]
  change (compile m).1 = c.map (rename (tokenId m)) at header
  rw [header, List.map_map, List.map_map]
  constructor
  · rintro ⟨b,hb,e⟩
    have eq : b = x ∘ key m := funext (fun z => List.map_inj_left.mp e z (all z))
    exact eq ▸ hb
  · exact fun h => ⟨_,h,rfl⟩

def ids (m : ℕ) : List ℕ :=
  (names (Λ := State) (Universal.input m)).map Encodable.encode

theorem mem_ids (m i : ℕ) : i ∈ ids m ↔ ∃ k, tokenId m k = i := by
  simp only [ids, List.mem_map, mem_names]
  constructor
  · rintro ⟨_,⟨k,rfl⟩,rfl⟩
    exact ⟨k,rfl⟩
  · rintro ⟨k,rfl⟩
    exact ⟨_,⟨k,rfl⟩,rfl⟩

theorem ids_prim : Primrec ids :=
  Primrec.list_map (names_prim.comp input_prim) (Primrec.encode.comp .snd).to₂

def marker (a : Flag) : ℕ := Encodable.encode (Sum.inl a : Wire ℕ)

def pulse (s : Port) (i : ℕ) : ℕ := Encodable.encode (Sum.inr (s,i) : Wire ℕ)

theorem pulse_prim (s : Port) : Primrec (pulse s) :=
  Primrec.encode.comp (Primrec.sumInr.comp ((Primrec.const s).pair .id))

def links (s t : Port) (m : ℕ) : List (ℕ × ℕ) :=
  (ids m).map fun i => (pulse s i,pulse t i)

theorem links_prim (s t : Port) : Primrec (links s t) :=
  Primrec.list_map ids_prim (((pulse_prim s).pair (pulse_prim t)).comp .snd).to₂

theorem mem_links (s t : Port) (m : ℕ) (p : ℕ × ℕ) :
    p ∈ links s t m ↔
    ∃ k : Alphabet m, (key m (.inr (s,k)), key m (.inr (t,k))) = p := by
  simp only [links, List.mem_map, mem_ids]
  constructor
  · rintro ⟨_,⟨k,rfl⟩,rfl⟩
    exact ⟨k,rfl⟩
  · rintro ⟨k,rfl⟩
    exact ⟨_,⟨k,rfl⟩,rfl⟩

def rowArrows (m : ℕ) : List (ℕ × ℕ) :=
  [(marker .u,marker .ux), (marker .e,marker .ex),
   (marker .ey,marker .e), (marker .l,marker .lx)] ++
    (links .prev .here m ++ links .here .succ m)

def colArrows (m : ℕ) : List (ℕ × ℕ) :=
  [(marker .v,marker .vy), (marker .e,marker .ey), (marker .l,marker .ly)] ++
    links .here .future m

theorem rowArrows_prim : Primrec rowArrows :=
  Primrec.list_append.comp (.const _)
    (Primrec.list_append.comp (links_prim .prev .here) (links_prim .here .succ))

theorem colArrows_prim : Primrec colArrows :=
  Primrec.list_append.comp (.const _) (links_prim .here .future)

theorem mem_rowArrows (m : ℕ) (p : ℕ × ℕ) :
    p ∈ rowArrows m ↔ ∃ w z, Along w z ∧ (key m w, key m z) = p := by
  simp only [rowArrows, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    mem_links, or_assoc]
  constructor
  · rintro (rfl | rfl | rfl | rfl | ⟨k,rfl⟩ | ⟨k,rfl⟩)
    · exact ⟨_,_,.start,rfl⟩
    · exact ⟨_,_,.diag,rfl⟩
    · exact ⟨_,_,.fixed,rfl⟩
    · exact ⟨_,_,.order,rfl⟩
    · exact ⟨_,_,.prev k,rfl⟩
    · exact ⟨_,_,.succ k,rfl⟩
  · rintro ⟨w,z,e,rfl⟩
    cases e with
    | start => exact .inl rfl
    | diag => exact .inr (.inl rfl)
    | fixed => exact .inr (.inr (.inl rfl))
    | order => exact .inr (.inr (.inr (.inl rfl)))
    | prev k => exact .inr (.inr (.inr (.inr (.inl ⟨k,rfl⟩))))
    | succ k => exact .inr (.inr (.inr (.inr (.inr ⟨k,rfl⟩))))

theorem mem_colArrows (m : ℕ) (p : ℕ × ℕ) :
    p ∈ colArrows m ↔ ∃ w z, Across w z ∧ (key m w, key m z) = p := by
  simp only [colArrows, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    mem_links, or_assoc]
  constructor
  · rintro (rfl | rfl | rfl | ⟨k,rfl⟩)
    · exact ⟨_,_,.start,rfl⟩
    · exact ⟨_,_,.diag,rfl⟩
    · exact ⟨_,_,.order,rfl⟩
    · exact ⟨_,_,.future k,rfl⟩
  · rintro ⟨w,z,e,rfl⟩
    cases e with
    | start => exact .inl rfl
    | diag => exact .inr (.inl rfl)
    | order => exact .inr (.inr (.inl rfl))
    | future k => exact .inr (.inr (.inr ⟨k,rfl⟩))

abbrev Instructions := Equations × List (ℕ × ℕ) × List (ℕ × ℕ)

def instructions (m : ℕ) : Instructions :=
  (selectorSystem m, rowArrows m, colArrows m)

theorem instructions_prim : Primrec instructions :=
  selectorSystem_prim.pair (rowArrows_prim.pair colArrows_prim)

end CodeCompletion.Clock.Post.Effective
