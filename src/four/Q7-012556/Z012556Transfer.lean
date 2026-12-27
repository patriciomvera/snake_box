import Z012556Bridge
namespace Batch012556
open SnakeCut SnakeOneCrossing SnakeCross45Parallel SnakeForestOrbit SnakePairPacking
open Q7.Orbit012556
set_option maxHeartbeats 2000000

def Excluded (ports : List Nat) (budget : Nat → Prop) : Prop :=
  ∀ (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47),
    Good p → Shape p a b c d e → 2≤b → 2≤c → 2≤d → budget (b+d) →
    Ports p a b c d e len = ports → False

def act (f : Word 6 → Word 6) (x : Nat) := pack (f (decode x))
def mapped (f : Word 6 → Word 6) (p : Path) : Path := fun i => ((p i).1,f (p i).2)
def backwards (p : Path) : Path := fun i => p i.rev

theorem mapEx {u v : List Nat} {B : Nat → Prop} (f : Word 6 → Word 6)
    (iso : SnakeJointNormal.Isometry f) (eq : u.map (act f) = v)
    (closed : Excluded v B) : Excluded u B := by
  intro p a b c d e len ord sh hb hc hd bd ports
  have good : Good (mapped f p) := by
    constructor
    · intro i j ij
      have a := congrArg Prod.fst ij
      have b := congrArg Prod.snd ij
      exact ord.1 (Prod.ext a (iso.1 b))
    intro i j
    rw [←ord.2]
    simp only [productAdj,mapped,iso.2,iso.1.eq_iff]
  refine closed (mapped f p) a b c d e len good sh hb hc hd bd ?_
  rw [←eq,←ports]
  simp only [Ports,col,packedVertex,List.map_cons,List.map_nil,act,decode_packed,mapped]

def full (p : Path) := List.ofFn (fun i => (p i).1)
def runs (s : Bool) (a b c d e : Nat) := List.replicate (a+1) s ++ List.replicate (b+1) (!s) ++
  List.replicate (c+1) s ++ List.replicate (d+1) (!s) ++ List.replicate (e+1) s

theorem full_shape (p : Path) (a b c d e : Nat) :
    full p = runs (p 0).1 a b c d e ↔ Shape p a b c d e := by
  have h : full p = (p 0).1 :: sideSequence p := List.ofFn_succ
  rw [h,runs,List.replicate_succ (n:=a)]
  simp only [List.cons_append,List.cons.injEq,true_and,Shape]

theorem reverseEx {u : List Nat} {B : Nat → Prop} (closed : Excluded u.reverse B) :
    Excluded u B := by
  intro p a b c d e len ord sh hb hc hd bd ports
  have good : Good (backwards p) := by
    constructor
    · intro i j h
      simpa using congrArg Fin.rev (ord.1 h)
    intro i j
    unfold backwards
    rw [ord.2]
    simp only [Fin.val_rev]
    omega
  have revfull : full (backwards p) = (full p).reverse := by
    apply List.ext_getElem (by simp [full])
    intro i hi hj
    simp only [full,List.getElem_reverse,List.getElem_ofFn,backwards]
    congr 2
    apply Fin.ext
    simp [Fin.val_rev]
  have side0 : (backwards p 0).1 = (p 0).1 := by
    have z := sides p a b c d e len sh 51
    rw [side,if_pos (by right;right; change _ < 51; omega)] at z
    exact z
  have sr : Shape (backwards p) e d c b a := by
    rw [← full_shape,side0,revfull,(full_shape _ _ _ _ _ _).mpr sh]
    simp [runs,List.append_assoc]
  refine closed (backwards p) e d c b a (by omega) good sr hd hc hb (by rwa [Nat.add_comm]) ?_
  rw [←ports]
  simp only [Ports,col,packedVertex,backwards,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.cons_append,List.cons.injEq,and_true]
  repeat' first | constructor | apply congrArg pack | apply congrArg Prod.snd | apply congrArg p | apply Fin.ext | (simp only [Fin.val_rev]; omega)

theorem transfer {u v : List Nat} {B : Nat → Prop} (p : Fin 6 → Fin 6)
    (inj : Function.Injective p) (sur : Function.Surjective p) (t : Nat) (rev : Bool)
    (eq : (if rev then u.reverse else u).map (movePort p t) = v)
    (closed : Excluded v B) : Excluded u B := by
  have g := mapEx (u:=if rev then u.reverse else u) _ (move_iso p t inj sur) eq closed
  cases rev
  · exact g
  · exact reverseEx g
#print axioms transfer
end Batch012556
