module

public import CodeCompletion.GraphContacts
public import CodeCompletion.GraphPhasesEntries

/-! # The finite list of numbered prescriptions before spelling -/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode

open Grid.Replicate Grid.Replicate.Blocks

def inner (d : Bool) (v : View) := phases (zone d) v
def outer (v : View) := phases .outer (outerView v)
def core (d : Bool) (v : View) := cycleIds d 0 (inner d v)
def rim (d : Bool) (v : View) := cycleIds d 1 (outer v)

def entry (d : Bool) (v : View) (e : Entry) :=
  [edgeId d 2 (e.1,e.2.1)] ++ arc (outer v) (rim d v) e.2.2.1 e.2.2.2

def transfer (d : Bool) (v : View) (r : Point) :=
  enter (inner d v) (core d v) (forgetVariant r) (lag d r)
    (exit (outer v) (rim d v) r ++ [gate d])

def probePaths (d : Bool) (k : ℕ) (ps : List Point) (es : List ℕ)
    (ds : List (List Point)) : Paths :=
  ds.flatMap fun p => p.map fun r => exit ps es r ++ [probeId d k p]

def half (d : Bool) (v : View) (ip op : List (List Point)) : Paths :=
  (outer v).map (fullturn (outer v) (rim d v)) ++
  (rigid v).map (fullturn (inner d v) (core d v)) ++
  (entries (outerView v)).map (entry d v) ++
  probePaths d 3 (inner d v) (core d v) ip ++
  probePaths d 4 (outer v) (rim d v) op ++
  (outer v).map (transfer d v)

def middle (v w : View) (p : PinList) : Paths :=
  (crossList v w p).map fun c => contact (inner true v) (core true v)
    (inner false w) (core false w) c.1 c.2.1 c.2.2 0 [0]

theorem inner_prim (d : Bool) : Primrec (inner d) := phases_prim (zone d)
theorem outer_prim : Primrec outer := (phases_prim .outer).comp outerView_prim
theorem core_prim (d : Bool) : Primrec (core d) := (ids_prim d 0).comp (inner_prim d)
theorem rim_prim (d : Bool) : Primrec (rim d) := (ids_prim d 1).comp outer_prim

theorem entry_prim (d : Bool) : Primrec₂ (entry d) := by
  have b : Primrec (fun p : View × Entry => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp .snd)
  exact Primrec.list_append.comp (Primrec.list_cons.comp ((edgeId_prim d 2).comp
      ((Primrec.fst.comp .snd).pair (Primrec.fst.comp (Primrec.snd.comp .snd)))) (.const _))
    (arc_prim (outer_prim.comp .fst) ((rim_prim d).comp .fst)
      (Primrec.fst.comp b) (Primrec.snd.comp b))

theorem transfer_prim (d : Bool) : Primrec₂ (transfer d) :=
  enter_prim ((inner_prim d).comp .fst) ((core_prim d).comp .fst)
    (forget_prim.comp .snd) ((lag_prim d).comp .snd)
    (Primrec.list_append.comp
      (exit_prim (outer_prim.comp .fst) ((rim_prim d).comp .fst) .snd) (.const _))

variable {X : Type} [Primcodable X]

theorem probePaths_prim (d : Bool) (k : ℕ) {ps : X → List Point} {es : X → List ℕ}
    {ds : X → List (List Point)} (hp : Primrec ps) (he : Primrec es) (hd : Primrec ds) :
    Primrec fun i => probePaths d k (ps i) (es i) (ds i) :=
  Primrec.list_flatMap hd (Primrec.list_map .snd
    (Primrec.list_append.comp
      (exit_prim (hp.comp (Primrec.fst.comp .fst)) (he.comp (Primrec.fst.comp .fst)) .snd)
      (Primrec.list_cons.comp ((probeId_prim d k).comp (Primrec.snd.comp .fst)) (.const []))).to₂).to₂

theorem half_prim (d : Bool) {u : X → View} {ip op : X → List (List Point)}
    (hu : Primrec u) (hi : Primrec ip) (ho : Primrec op) :
    Primrec fun i => half d (u i) (ip i) (op i) := by
  have a := (inner_prim d).comp hu
  have b := outer_prim.comp hu
  have c := (core_prim d).comp hu
  have r := (rim_prim d).comp hu
  have x := Primrec.list_map b (fullturn_prim (b.comp .fst) (r.comp .fst) .snd).to₂
  have y := Primrec.list_map (rigid_prim.comp hu)
    (fullturn_prim (a.comp .fst) (c.comp .fst) .snd).to₂
  have z := Primrec.list_map (entries_prim.comp (outerView_prim.comp hu))
    ((entry_prim d).comp (hu.comp .fst) .snd).to₂
  exact Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.list_append.comp x y) z)
      (probePaths_prim d 3 a c hi)) (probePaths_prim d 4 b r ho))
    (Primrec.list_map b ((transfer_prim d).comp (hu.comp .fst) .snd).to₂)

theorem middle_prim {v w : X → View} {p : X → PinList}
    (hv : Primrec v) (hw : Primrec w) (hp : Primrec p) :
    Primrec fun i => middle (v i) (w i) (p i) :=
  Primrec.list_map (crossing_prim hv hw hp)
    (contact_prim ((inner_prim true).comp (hv.comp .fst))
      ((core_prim true).comp (hv.comp .fst)) ((inner_prim false).comp (hw.comp .fst))
      ((core_prim false).comp (hw.comp .fst)) (Primrec.fst.comp .snd)
      (Primrec.fst.comp (Primrec.snd.comp .snd)) (Primrec.snd.comp (Primrec.snd.comp .snd))
      (.const _) (.const _)).to₂

end CodeCompletion.GraphCode
