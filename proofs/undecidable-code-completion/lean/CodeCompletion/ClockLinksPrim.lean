module

public import CodeCompletion.ClockLinks

/-! # Effectivity of the observation and complement equations -/

@[expose] public noncomputable section
namespace CodeCompletion.Clock.Post.Effective.Links

scoped instance pairCoding : Primcodable PairName := inferInstance
scoped instance obsCoding : Primcodable Obs := inferInstance
scoped instance ordinaryCoding : Primcodable Ordinary := inferInstance
scoped instance termCoding : Primcodable Term := inferInstance

variable {A B : Type} [Primcodable A] [Primcodable B]

private theorem singleton {f : A → B} (h : Primrec f) : Primrec fun a => [f a] :=
  Primrec.list_cons.comp h (.const _)

private theorem two {f g : A → B} (h : Primrec f) (k : Primrec g) :
    Primrec fun a => [f a, g a] :=
  Primrec.list_cons.comp h (singleton k)

theorem wire_prim : Primrec wire :=
  Primrec.option_some.comp (Primrec.sumInl.comp Primrec.sumInl)

theorem selector_prim : Primrec selector :=
  Primrec.option_some.comp (Primrec.sumInl.comp Primrec.sumInr)

theorem complement_prim : Primrec complement :=
  Primrec.option_some.comp Primrec.sumInr

theorem selTerms_prim : Primrec selTerms :=
  Primrec.list_map .id ((Primrec.sumInr.comp selector_prim).comp .snd).to₂

theorem argument_prim : Primrec argument :=
  Primrec.list_cons.comp ((Primrec.sumInr.comp wire_prim).comp .fst) (selTerms_prim.comp .snd)

theorem cover_prim : Primrec cover := two Primrec.sumInl (Primrec.sumInr.comp complement_prim)

theorem bindTo_prim : Primrec₂ bindTo :=
  two (cover_prim.comp .fst) (two (Primrec.sumInr.comp .snd)
    ((Primrec.sumInr.comp complement_prim).comp .fst))

theorem edgeBlock_prim (d : Bool) : Primrec (edgeBlock d) := by
  have endp (b c : Bool) : Primrec (fun p : ℕ × ℕ => endpoint d (some p,b) c) :=
    Primrec.sumInr.comp ((Primrec.const d).pair
      ((Primrec.option_some.pair (.const b)).pair (.const c)))
  exact Primrec.list_append.comp
    (Primrec.list_append.comp
      (Primrec.list_append.comp
        (bindTo_prim.comp (endp false false) (wire_prim.comp .fst))
        (bindTo_prim.comp (endp false true) (wire_prim.comp .snd)))
      (bindTo_prim.comp (endp true false) (wire_prim.comp .snd)))
    (singleton (cover_prim.comp (endp true true)))

theorem links_prim (d : Bool) : Primrec (links d) :=
  Primrec.list_append.comp (.const _)
    (Primrec.list_flatMap .id ((edgeBlock_prim d).comp .snd).to₂)

theorem equations_prim : Primrec equations := by
  have base : Primrec (fun e : Instructions =>
      [[(Sum.inr unitBit : Term)], selTerms e.1.1] ++ e.1.2.map argument) :=
    Primrec.list_append.comp
      (two (.const _) (selTerms_prim.comp (Primrec.fst.comp .fst)))
      (Primrec.list_map (Primrec.snd.comp .fst) (argument_prim.comp .snd).to₂)
  exact Primrec.list_append.comp (Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.list_append.comp base (.const _)) (.const _))
    ((links_prim false).comp (Primrec.fst.comp .snd)))
    ((links_prim true).comp (Primrec.snd.comp .snd))

/-- The finite list produced directly from the universal input number. -/
theorem compiled_prim : Primrec (fun m => equations (instructions m)) :=
  equations_prim.comp instructions_prim

end CodeCompletion.Clock.Post.Effective.Links
