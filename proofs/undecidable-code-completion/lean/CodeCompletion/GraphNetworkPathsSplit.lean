module

public import CodeCompletion.GraphNetworkPathsRoute

/-! # Decomposition at the central connector

Every composable word either belongs to one side or splits at the
central edge into two terminal paths, with the right path read backwards.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode.Network

open Reading Grid.Replicate Grid.Replicate.Blocks ThreeWordCodes

variable {I H J G : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {v w : View}
    {L : Represents A v} {R : Represents B w}

private inductive Split (A : Grid.Axis I H) (B : Grid.Axis J G) :
    Word (Alphabet A B) → Prop
  | left (x : Word (Tags A)) : Split A B (x.map (west A B))
  | right (y : Word (Tags B)) : Split A B (y.map (east A B))
  | middle (x : Word (Tags A)) (y : Word (Tags B)) :
      Split A B (x.map (west A B) ++ cross A B :: y.map (east A B))

private theorem before_west {a : Alphabet A B} {b : Tags A}
    (h : compose L R a (west A B b)) : ∃ c, a = west A B c := by
  rcases a with c|c|⟨⟩
  · exact ⟨c,rfl⟩
  · simp only [compose,ports,join] at h
    cases (ends false R c).1 <;> cases (ends true L b).1 <;> simp_all
  · simp only [compose,ports,join] at h
    cases (ends true L b).1 <;> simp_all

private theorem before_cross {a : Alphabet A B}
    (h : compose L R a (cross A B)) : ∃ c, a = west A B c := by
  rcases a with c|c|⟨⟩
  · exact ⟨c,rfl⟩
  · simp only [compose,ports,join] at h
    cases (ends false R c).1 <;> simp_all
  · simp [compose,ports,join] at h

private theorem before_east {a : Alphabet A B} {b : Tags B}
    (h : compose L R a (east A B b)) : (∃ c, a = east A B c) ∨ a = cross A B := by
  rcases a with c|c|⟨⟩
  · simp only [compose,ports,east,Function.comp_apply,join] at h
    cases (ends true L c).2 <;> cases (ends false R b).2 <;> simp_all
  · exact .inl ⟨c,rfl⟩
  · exact .inr rfl

private theorem split_letters {z : Word (Alphabet A B)} (h : z.IsChain (compose L R)) :
    Split A B z := by
  have one (a : Alphabet A B) : Split A B [a] := by
    rcases a with c|c|⟨⟩
    · exact .left [c]
    · exact .right [c]
    · exact .middle [] []
  induction z with
  | nil => exact .left []
  | cons a z ih =>
    cases ih h.tail with
    | left x =>
      cases x with
      | nil => exact one a
      | cons b x =>
        obtain ⟨c,rfl⟩ := before_west (List.isChain_cons_cons.mp h).1
        exact .left (c :: b :: x)
    | right y =>
      cases y with
      | nil => exact one a
      | cons b y =>
        rcases before_east (List.isChain_cons_cons.mp h).1 with ⟨c,rfl⟩ | rfl
        · exact .right (c :: b :: y)
        · exact .middle [] (b :: y)
    | middle x y =>
      cases x with
      | nil =>
        obtain ⟨c,rfl⟩ := before_cross (List.isChain_cons_cons.mp h).1
        exact .middle [c] y
      | cons b x =>
        obtain ⟨c,rfl⟩ := before_west (List.isChain_cons_cons.mp h).1
        exact .middle (c :: b :: x) y

inductive Route (L : Represents A v) (R : Represents B w) : Word (Alphabet A B) → Prop
  | left {p q x} (leg : Leg true L p q x) : Route L R (x.map (west A B))
  | right {p q y} (leg : Leg false R p q y) : Route L R (y.map (east A B)).reverse
  | middle {p q x y} (left : Leg true L p (some (.inl .origin)) x)
      (right : Leg false R q (some (.inl .origin)) y) :
      Route L R (x.map (west A B) ++ cross A B :: (y.map (east A B)).reverse)

theorem west_chain {x : Word (Tags A)} (h : (x.map (west A B)).IsChain (compose L R)) :
    x.IsChain (follows true L) :=
  ((List.isChain_map _).mp h).imp (fun {a b} => (west_iff L R a b).mp)

theorem east_chain {y : Word (Tags B)}
    (h : (y.map (east A B)).reverse.IsChain (compose L R)) :
    y.IsChain (follows false R) :=
  ((List.isChain_map _).mp (List.isChain_reverse.mp h)).imp
    (fun {a b} => (east_iff L R b a).mp)


theorem classify {z : Word (Alphabet A B)} (h : z.IsChain (compose L R)) (no : noEntry z) :
    Route L R z := by
  cases split_letters h with
  | left x =>
    obtain ⟨_,_,a,_⟩ := classify_leg (west_chain h)
      (fun k i hm => no.1 _ _ (List.mem_map_of_mem hm))
    exact .left a
  | right y =>
    obtain ⟨x,rfl⟩ : ∃ x : Word (Tags B), y = x.reverse := ⟨y.reverse,by simp⟩
    rw [List.map_reverse] at h no ⊢
    obtain ⟨_,_,a,_⟩ := classify_leg (east_chain h)
      (fun k i hm => no.2 _ _ (List.mem_reverse.mpr (List.mem_map_of_mem hm)))
    exact .right a
  | middle x y =>
    obtain ⟨t,rfl⟩ : ∃ t : Word (Tags B), y = t.reverse := ⟨y.reverse,by simp⟩
    rw [List.map_reverse] at h no ⊢
    obtain ⟨hx,hy,hxy⟩ := List.isChain_append.mp h
    obtain ⟨hyx,ht⟩ := List.isChain_cons.mp hy
    have ex : ∀ a, x.getLast? = some a → (ends true L a).2 = some (.inl .origin) := by
      intro a e
      apply (to_center L R a).mp
      exact hxy _ (show (x.map (west A B)).getLast? = some (west A B a) by
        rw [List.getLast?_map,e]; rfl) _ rfl
    have et : ∀ a, t.getLast? = some a → (ends false R a).2 = some (.inl .origin) := by
      intro a e
      apply (from_center L R a).mp
      exact hyx _ (show (t.map (east A B)).reverse.head? = some (east A B a) by
        rw [List.head?_reverse,List.getLast?_map,e]; rfl)
    obtain ⟨_,left⟩ := terminal_leg (west_chain hx)
      (fun k i hm => no.1 _ _ (List.mem_append_left _ (List.mem_map_of_mem hm))) ex
    obtain ⟨_,right⟩ := terminal_leg (east_chain ht)
      (fun k i hm => no.2 _ _ (List.mem_append_right _ (.tail _
        (List.mem_reverse.mpr (List.mem_map_of_mem hm))))) et
    exact .middle left right

@[simp] theorem degree_west (x : Word (Tags A)) :
    degree (x.map (west A B)) = sideCost A x := by
  rw [degree,List.map_map]
  rfl

@[simp] theorem degree_east (y : Word (Tags B)) :
    degree (y.map (east A B)).reverse = sideCost B y := by
  rw [degree,List.map_reverse,List.map_map,List.sum_reverse]
  rfl

@[simp] theorem degree_middle (x : Word (Tags A)) (y : Word (Tags B)) :
    degree (x.map (west A B) ++ cross A B :: (y.map (east A B)).reverse) =
      sideCost A x + (1 + sideCost B y) := by
  rw [degree,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
    List.map_reverse,List.sum_reverse,List.map_map,List.map_map]
  rfl

end CodeCompletion.GraphCode.Network
