module

public import CodeCompletion.GraphPlan
public import CodeCompletion.GraphViewOuter
public import CodeCompletion.GraphPhases

/-! # Edge numbering, projection, delays and central contacts

The central edge is zero. Each side reserves six disjoint sorts for
the two cycles, entries, two sorts of probes and the transfer edge.
-/

@[expose] public noncomputable section
namespace CodeCompletion.GraphCode
open Reading Phase Grid.Replicate Grid.Replicate.Blocks ThreeWordCodes

variable {I H J G : Type} {A : Grid.Axis I H} {B : Grid.Axis J G} {v w : View}

def zone (d : Bool) : Zone := if d then .left else .right

def identifier (d : Bool) (k x : ℕ) := (Encodable.encode (d,k,x)).succ

theorem identifier_eq {d e : Bool} {k a x y : ℕ} :
    identifier d k x = identifier e a y ↔ d = e ∧ k = a ∧ x = y := by
  simp [identifier,Encodable.encode_injective.eq_iff]

def edgeId (d : Bool) (k : ℕ) (r : Point) := identifier d k (Encodable.encode r)
def gate (d : Bool) := identifier d 5 0
def probeId (d : Bool) (k : ℕ) (p : List Point) := identifier d k (Encodable.encode p)

theorem id_prim (d : Bool) (k : ℕ) : Primrec (identifier d k) :=
  Primrec.succ.comp (Primrec.encode.comp ((Primrec.const d).pair ((Primrec.const k).pair .id)))

theorem edgeId_prim (d : Bool) (k : ℕ) : Primrec (edgeId d k) :=
  (id_prim d k).comp Primrec.encode

theorem probeId_prim (d : Bool) (k : ℕ) : Primrec (probeId d k) :=
  (id_prim d k).comp Primrec.encode

def cycleIds (d : Bool) (k : ℕ) (ps : List Point) := ps.map (edgeId d k)

theorem ids_prim (d : Bool) (k : ℕ) : Primrec (cycleIds d k) :=
  Primrec.list_map .id ((edgeId_prim d k).comp .snd).to₂

def unpack (i : ℕ) := (Encodable.decode i : Option (ℕ × Bool)).getD (0,false)

theorem unpack_prim : Primrec unpack :=
  Primrec.option_getD.comp Primrec.decode (.const _)

theorem unpack_id (i : ℕ) (s : Bool) : unpack (copyId i s) = (i,s) := by
  simp [unpack,copyId]

def forgetVariant (r : Point) : Point :=
  let u := (r.1,(unpack r.2).1)
  if r.1 = 1 then u else if r.1 = 2 then u else r

def lag (d : Bool) (r : Point) : ℕ :=
  let u := if (unpack r.2).2 then 2 else 1
  if r.1 = 1 then u else if r.1 = 2 then u else
  if r.1 = 5 then d.toNat else if r.1 = 6 then d.toNat else 0

theorem projection (h : Represents A v) (r : Phase I (Graph.Copy A)) :
    forgetVariant (point h.outer r) = point h (project (fun a => a.val.1) r) := by
  cases r <;> simp [forgetVariant,point,project,Represents.outer,Represents.copy,unpack_id]

theorem lag_eq (d : Bool) (h : Represents A v) (r : Phase I (Graph.Copy A)) :
    lag d (point h.outer r) = match r with
    | .signal u | .delta u => if u.val.2 then 2 else 1
    | .beta _ | .f _ => d.toNat
    | _ => 0 := by
  cases r <;> simp [lag,point,Represents.outer,Represents.copy,unpack_id]

theorem forget_prim : Primrec forgetVariant := by
  have a : Primrec (fun r : Point => (r.1,(unpack r.2).1)) :=
    Primrec.fst.pair (Primrec.fst.comp (unpack_prim.comp .snd))
  exact Primrec.ite (Primrec.eq.comp .fst (.const 1)) a
    (Primrec.ite (Primrec.eq.comp .fst (.const 2)) a .id)

theorem lag_prim (d : Bool) : Primrec (lag d) := by
  have a : Primrec (fun r : Point => if (unpack r.2).2 then (2 : ℕ) else 1) :=
    Primrec.ite (Primrec.eq.comp (Primrec.snd.comp (unpack_prim.comp .snd)) (.const true))
      (.const _) (.const _)
  exact Primrec.ite (Primrec.eq.comp .fst (.const 1)) a
    (Primrec.ite (Primrec.eq.comp .fst (.const 2)) a
      (Primrec.ite (Primrec.eq.comp .fst (.const 5)) (.const _)
        (Primrec.ite (Primrec.eq.comp .fst (.const 6)) (.const _) (.const _))))

theorem text_power (w : List ℕ) (d : ℕ) : text (wordPow w d) = wordPow (text w) d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [wordPow_succ,text_append,ih,wordPow_succ]

end CodeCompletion.GraphCode
