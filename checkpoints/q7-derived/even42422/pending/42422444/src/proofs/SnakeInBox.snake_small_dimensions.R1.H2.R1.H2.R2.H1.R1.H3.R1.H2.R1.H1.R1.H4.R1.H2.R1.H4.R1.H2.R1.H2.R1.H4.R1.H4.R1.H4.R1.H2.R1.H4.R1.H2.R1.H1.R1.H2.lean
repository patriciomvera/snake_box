import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit333356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit333356
namespace Q7.Orbit333356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit333356
namespace Cert333356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert333356
namespace Q7.Orbit333356
open Cert333356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s39556 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 837759150552727568) (lf 1138821) (lf 1138821)) (node (lf 8633913990596238000266) (lf 107756703195156) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 110514274869385) (lf 747687700647411732) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104664576181) (lf 9224254832549881741348) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7527046280383705464964) (lf 900827139132686376) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781442908838841073806) (lf 1062924286098292744) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107619411) (lf 1071972167417741332) (lf 6107619411) (lf 6107619411)) (node (lf 68727732084845) (lf 9003083055948826001446) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5838725143) (lf 927848738104918074) (lf 5838725143) (lf 5838725143)) (node (lf 1107989974287310998) (lf 945832893065084940) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 138003407855819) (lf 1107967979624480790) (lf 138003407855819) (lf 138003407855819)) (node (lf 3473689) (lf 1099008059235991602) (lf 3473689) (lf 3473689))) (node (node (lf 270365) (lf 6420178589958019465240) (lf 270365) (lf 270365)) (node (lf 16980091037) (lf 747675606824828942) (lf 16980091037) (lf 16980091037)) (node (lf 68727060930605) (lf 1107970178647736346) (lf 68727060930605) (lf 68727060930605)) (lf 3359055))) (node (node (node (lf 40134926016521) (lf 837759151089598488) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318390292621) (lf 130849266090017) (lf 97318390292621) (lf 97318390292621)) (node (lf 8634058124478159274122) (lf 909818389160312852) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140204444672243) (lf 9076743930354720194596) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 113810124972175) (lf 954857689941966892) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879686313) (lf 747674506507747340) (lf 11879686313) (lf 11879686313)) (node (lf 134704470319301) (lf 6272586621870053474326) (lf 134704470319301) (lf 134704470319301)) (node (lf 2089087) (lf 7748515309948968140842) (lf 2089087) (lf 2089087))) (node (node (lf 101715094462601) (lf 1135017068199903304) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416622745) (lf 9003074034455920082956) (lf 12416622745) (lf 12416622745)) (node (lf 6376087631) (lf 9076707893861119770646) (lf 6376087631) (lf 6376087631)) (node (lf 3227943) (lf 9002920942854914785348) (lf 3227943) (lf 3227943))) (node (node (lf 810742502000967812) (lf 6862963500321660567580) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 17114325179) (lf 7305793436785970806798) (lf 17114325179) (lf 17114325179)) (node (lf 1135039063399170220) (lf 9002920919765170602010) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3506533))) (node (node (node (lf 900803498022609028) (lf 810737553593761820) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8707709976289488486564) (lf 675614712372822024) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758931085) (lf 1125993373518610452) (lf 13758931085) (lf 13758931085)) (node (lf 113643749955258445950812216) (lf 909818389160411174) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 82209907429036952849055752) (lf 981891932828155950) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 31339638464533) (lf 693631311784656908) (lf 31339638464533) (lf 31339638464533)) (node (lf 135254360342726) (lf 8707601875600417259542) (lf 135254360342726) (lf 135254360342726)) (node (lf 1056895) (lf 9003074050948594499626) (lf 1056895) (lf 1056895))) (node (node (lf 837756402579759242) (lf 963886881576763476) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 138001394393259) (lf 1107963581577723918) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990819) (lf 7305649328194964455450) (lf 1990819) (lf 1990819)) (node (lf 3359031) (lf 9002920943954426413126) (lf 3359031) (lf 3359031))) (node (node (lf 89462576903014139050622984) (lf 6862999537914772619308) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 104466222612656) (lf 8781596013080202592270) (lf 104466222612656) (lf 104466222612656)) (node (lf 1144046262788374702) (lf 7231871364596804927524) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3424633))) (node (node (node (lf 42333143965709) (lf 1144003926019784732) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403519221931) (lf 693629112761401352) (lf 131403519221931) (lf 131403519221931)) (node (lf 113813011087502) (lf 1107993268392067092) (lf 113813011087502) (lf 113813011087502)) (node (lf 140204713140467) (lf 7748524314949199642662) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 679959) (lf 1116991674574110772) (lf 679959) (lf 679959)) (node (lf 65424633258023) (lf 747674507313201164) (lf 65424633258023) (lf 65424633258023)) (node (lf 52232909905995) (lf 765694403380854806) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178765) (lf 1071965570347876402) (lf 3178765) (lf 3178765))) (node (node (lf 17044242358287) (lf 1135043456478969976) (lf 17044242358287) (lf 17044242358287)) (node (lf 8389107771) (lf 693632411296284686) (lf 8389107771) (lf 8389107771)) (node (lf 16644636840) (lf 9076545766473557393434) (lf 16644636840) (lf 16644636840)) (node (lf 3162439) (lf 9076897073632771997770) (lf 3162439) (lf 3162439))) (node (node (lf 11342749833) (lf 9372026947921477763116) (lf 11342749833) (lf 11342749833)) (node (lf 954875284410613892) (lf 1098960780235292692) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16443662547) (lf 882795691481907236) (lf 16443662547) (lf 16443662547)) (lf 3539325)))) (node (node (node (node (lf 1597579) (lf 927848735286345744) (lf 1597579) (lf 1597579)) (node (lf 59926672416811) (lf 84671052791834) (lf 59926672416811) (lf 59926672416811)) (node (lf 1663051) (lf 891802890870751252) (lf 1663051) (lf 1663051)) (node (lf 1135043461982863572) (lf 8781541981979301953572) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1171471) (lf 954870334661230632) (lf 1171471) (lf 1171471)) (node (lf 3288719401) (lf 1125974681821003784) (lf 3288719401) (lf 3288719401)) (node (lf 133605361377491) (lf 1071986461069115412) (lf 133605361377491) (lf 133605361377491)) (node (lf 14020102025498824900668) (lf 9224471006431507546150) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 118208171548823) (lf 981886984287633466) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825655849) (lf 1107962482066341900) (lf 3825655849) (lf 3825655849)) (node (lf 1126020317460381850) (lf 7748515298953851863062) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3391773) (lf 1108016358136594482) (lf 3391773) (lf 3391773))) (node (node (lf 1368227) (lf 9371657641756916432920) (lf 1368227) (lf 1368227)) (node (lf 4228341807) (lf 7748398200965493506062) (lf 4228341807) (lf 4228341807)) (node (lf 7315497005) (lf 7748515301152875118618) (lf 7315497005) (lf 7315497005)) (lf 3424599))) (node (node (node (lf 1188989886728962057) (lf 918823944382414872) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 130303739125925) (lf 945863679390810145) (lf 130303739125925) (lf 130303739125925)) (node (lf 42336231399437) (lf 1098969576328445972) (lf 42336231399437) (lf 42336231399437)) (node (lf 140204444672183) (lf 9224434976534976888868) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 113811198828687) (lf 981891932693938220) (lf 113811198828687) (lf 113811198828687)) (node (lf 16174686377) (lf 891789696731086860) (lf 16174686377) (lf 16174686377)) (node (lf 65426915254343) (lf 8707556839604143472662) (lf 65426915254343) (lf 65426915254343)) (node (lf 115457138711704186634616894) (lf 9076680883258471776298) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12349284488) (lf 963882483530252364) (lf 12349284488) (lf 12349284488)) (node (lf 16711622809) (lf 693632409685622798) (lf 16711622809) (lf 16711622809)) (node (lf 6376054815) (lf 9002956946363166375958) (lf 6376054815) (lf 6376054815)) (node (lf 3375401) (lf 8781596042767016542276) (lf 3375401) (lf 3375401))) (node (node (lf 161631833489447) (lf 9371846795140289593372) (lf 161631833489447) (lf 161631833489447)) (node (lf 12819226783) (lf 8781532962685419290638) (lf 12819226783) (lf 12819226783)) (node (lf 1648379043718479918) (lf 9076743924857162055706) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3285391))) (node (node (node (lf 9597722763) (lf 900809546141335580) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488437388) (lf 765686706262409224) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695823) (lf 115454224252948) (lf 1695823) (lf 1695823)) (node (lf 16712130745) (lf 1098969576328544294) (lf 16712130745) (lf 16712130745))) (node (node (lf 97316510998665) (lf 819754099167117364) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702859460773) (lf 9224065668171392303116) (lf 134702859460773) (lf 134702859460773)) (node (lf 135254360244374) (lf 9224110709665224228886) (lf 135254360244374) (lf 135254360244374)) (node (lf 3219847) (lf 9224471008630530801706) (lf 3219847) (lf 3219847))) (node (node (lf 981886983952621706) (lf 1117009266760155220) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 138001528610971) (lf 6124994650483552600078) (lf 138001528610971) (lf 138001528610971)) (node (lf 892965) (lf 8781388854094412939290) (lf 892965) (lf 892965)) (node (lf 3473723) (lf 9002956972751445442630) (lf 3473723) (lf 3473723))) (node (node (lf 101716168335525) (lf 7822230229749414133804) (lf 101716168335525) (lf 101716168335525)) (node (lf 1728707) (lf 9003083042754686468110) (lf 1728707) (lf 1728707)) (node (lf 1974385) (lf 8707610890496253411364) (lf 1974385) (lf 1974385)) (lf 3195259))) (node (node (node (lf 1207006484530167821) (lf 837759151492251678) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 105015105904807) (lf 738665109035188232) (lf 105015105904807) (lf 105015105904807)) (node (lf 5436465229) (lf 1062958370958917652) (lf 5436465229) (lf 5436465229)) (node (lf 139105067229403) (lf 9224263840848648126502) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 1946361877) (lf 900827140072210486) (lf 1946361877) (lf 1946361877)) (node (lf 93694038668630720082395158) (lf 9002758782482003574796) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 67626072694859) (lf 8707628897198181531670) (lf 67626072694859) (lf 67626072694859)) (node (lf 3211535) (lf 945866977925742642) (lf 3211535) (lf 3211535))) (node (node (lf 86441664369572614550798350) (lf 6420151563962208682000) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4094009373) (lf 8781343811501069385742) (lf 4094009373) (lf 4094009373)) (node (lf 15906726059) (lf 7453250302382673575962) (lf 15906726059) (lf 15906726059)) (node (lf 3293511) (lf 9076861049233799479378) (lf 3293511) (lf 3293511))) (node (node (lf 32438747504683) (lf 9371765740242601426990) (lf 32438747504683) (lf 32438747504683)) (node (lf 179226167279687) (lf 747682203089190932) (lf 179226167279687) (lf 179226167279687)) (node (lf 1126035163149394130) (lf 1062939679261081636) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3506559)))) (node (node (node (node (lf 13221568645) (lf 981874338628845584) (lf 13221568645) (lf 13221568645)) (node (lf 33538124898317) (lf 91268122558502) (lf 33538124898317) (lf 33538124898317)) (node (lf 181425459003467) (lf 1071946878649925652) (lf 181425459003467) (lf 181425459003467)) (node (lf 1135043461982617780) (lf 8707773020082839044132) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 43433863667727) (lf 1135014319756378152) (lf 43433863667727) (lf 43433863667727)) (node (lf 7583703085) (lf 8707809033486695284744) (lf 7583703085) (lf 7583703085)) (node (lf 1089990970954113218) (lf 1099009158747635732) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980599021) (lf 945849385739501610) (lf 16980599021) (lf 16980599021))) (node (node (lf 117658348617879) (lf 1135009371618508858) (lf 117658348617879) (lf 117658348617879)) (node (lf 8120639541) (lf 8707745985290935238668) (lf 8120639541) (lf 8120639541)) (node (lf 1794205) (lf 9076680872263355498518) (lf 1794205) (lf 1794205)) (node (lf 3522845) (lf 7748524331441874059332) (lf 3522845) (lf 3522845))) (node (node (lf 3020234789) (lf 7822230218754297856024) (lf 3020234789) (lf 3020234789)) (node (lf 4228309023) (lf 891790796242960398) (lf 4228309023) (lf 4228309023)) (node (lf 132507057873069) (lf 9076680874462378754074) (lf 132507057873069) (lf 132507057873069)) (lf 3539291))) (node (node (node (lf 92919001325701) (lf 981874339165716504) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318390243469) (lf 5682227753418909384712) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124497688531337228) (lf 882798990016725012) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 140204310192311) (lf 9224471005331995918372) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 927837191354318991) (lf 1144008874291871788) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3691421747) (lf 1071933684510261260) (lf 3691421747) (lf 3691421747)) (node (lf 65427317907527) (lf 9224065673668950442006) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204578889919) (lf 7748542331546732412970) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 50031738724379) (lf 1135019267223158860) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576050203) (lf 78068681179150) (lf 34638576050203) (lf 34638576050203)) (node (lf 1056863) (lf 9224434968838395494422) (lf 1056863) (lf 1056863)) (node (lf 3260715) (lf 8781713136357328388164) (lf 3260715) (lf 3260715))) (node (node (lf 95668787273890) (lf 6862972508620426952734) (lf 95668787273890) (lf 95668787273890)) (node (lf 1056817) (lf 7748524301755060109326) (lf 1056817) (lf 1056817)) (node (lf 132507192090799) (lf 9076861018447473901594) (lf 132507192090799) (lf 132507192090799)) (lf 3408241))) (node (node (node (lf 10403045515) (lf 954852741669879836) (lf 10403045515) (lf 10403045515)) (node (lf 25841409253391) (lf 909801896485748744) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197523471) (lf 135247849472020) (lf 61028197523471) (lf 61028197523471)) (node (lf 69827377979483) (lf 7453367402570055188518) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 96766755192968) (lf 927840490224205876) (lf 96766755192968) (lf 96766755192968)) (node (lf 134153036538020) (lf 7231862344203410636812) (lf 134153036538020) (lf 134153036538020)) (node (lf 5973401625) (lf 7305658333195195957270) (lf 5973401625) (lf 5973401625)) (node (lf 3449251) (lf 1062957271447273522) (lf 3449251) (lf 3449251))) (node (node (lf 10478020867438799962124) (lf 981902377450422358) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1126004373065261210) (lf 7305586271203111387150) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1603345246266621988) (lf 6272640667264605274138) (lf 1603345246266621988) (lf 1603345246266621988)) (node (lf 3408193) (lf 9003083073541012045894) (lf 3408193) (lf 3408193))) (node (node (lf 11879653543) (lf 9150395803058917769260) (lf 11879653543) (lf 11879653543)) (node (lf 5704884293) (lf 765694402843820052) (lf 5704884293) (lf 5704884293)) (node (lf 13577380161132323012656) (lf 765702099962249252) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3309947))) (node (node (node (lf 95117487743109) (lf 963877533244899358) (lf 95117487743109) (lf 95117487743109)) (node (lf 131404458746027) (lf 747672308289945608) (lf 131404458746027) (lf 131404458746027)) (node (lf 7583965261) (lf 1126008766681628692) (lf 7583965261) (lf 7583965261)) (node (lf 140204578660539) (lf 9224281855247157641254) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 29139004497941) (lf 963877534855512118) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669479) (lf 7305676342096147333132) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765696389844703002650) (lf 9224137731262988501014) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3375377) (lf 1107996566926999602) (lf 3375377) (lf 3375377))) (node (node (lf 105014032031887) (lf 9371720687753653223440) (lf 105014032031887) (lf 105014032031887)) (node (lf 12685107373) (lf 738668407570071566) (lf 12685107373) (lf 12685107373)) (node (lf 16846250187) (lf 9224137733462011756570) (lf 16846250187) (lf 16846250187)) (node (lf 3162443) (lf 9224471044914414518380) (lf 3162443) (lf 3162443))) (node (node (lf 163831125229611) (lf 9371864823832450269238) (lf 163831125229611) (lf 163831125229611)) (node (lf 117661167575234) (lf 891797393312530452) (lf 117661167575234) (lf 117661167575234)) (node (lf 68727597867061) (lf 1125990074983792676) (lf 68727597867061) (lf 68727597867061)) (lf 878287698908119056)))) (node (node (node (node (lf 882795696314450053) (lf 734172511369134104) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 59926672416805) (lf 107756703334433) (lf 59926672416805) (lf 59926672416805)) (node (lf 8634058124478226456770) (lf 765703198936973332) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1684415537923154006) (lf 9224281854147646013476) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1216014783430770703) (lf 837764099630121004) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11879702701) (lf 8707502790911056789516) (lf 11879702701) (lf 11879702701)) (node (lf 64327135158293) (lf 1126034055449444372) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664527037) (lf 1107978974740758570) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 13745439023113) (lf 954873083104755784) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639145) (lf 8707754992490189996044) (lf 12416639145) (lf 12416639145)) (node (lf 2072781) (lf 9224263832052555104278) (lf 2072781) (lf 2072781)) (node (lf 3522847) (lf 9076689904751377694788) (lf 3522847) (lf 3522847))) (node (node (lf 99517145063557) (lf 9297978751853001097240) (lf 99517145063557) (lf 99517145063557)) (node (lf 8523341855) (lf 1071934784022134798) (lf 8523341855) (lf 8523341855)) (node (lf 1135039063399416012) (lf 8781541976481743814682) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3440993))) (node (node (node (lf 110511187435657) (lf 756694358065217564) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304812884133) (lf 6051171642093026263048) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906480331) (lf 1062942977795899412) (lf 15906480331) (lf 15906480331)) (node (lf 1144050661371592886) (lf 7748398214159633039398) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 82208726765350394861289480) (lf 927848737299611694) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 33538661834789) (lf 6051207673089068548108) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804116164807) (lf 7231862349700968775702) (lf 135804116164807) (lf 135804116164807)) (node (lf 1148555360443678910) (lf 8707809052178392956970) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 102815008792731) (lf 963883583041880142) (lf 102815008792731) (lf 102815008792731)) (node (lf 67623924949019) (lf 945833992576466958) (lf 67623924949019) (lf 67623924949019)) (node (lf 1990891) (lf 6125057707475405668378) (lf 1990891) (lf 1990891)) (node (lf 3359023) (lf 9003083072441500418116) (lf 3359023) (lf 3359023))) (node (node (lf 26940786663461) (lf 9297996769550045495326) (lf 26940786663461) (lf 26940786663461)) (node (lf 1564849) (lf 7748542316153569624078) (lf 1564849) (lf 1564849)) (node (lf 140203773485263) (lf 9224470999834437779482) (lf 140203773485263) (lf 140203773485263)) (lf 3211639))) (node (node (node (lf 13624369291) (lf 1080953531236483100) (lf 13624369291) (lf 13624369291)) (node (lf 61026049777679) (lf 1098953083653881864) (lf 61026049777679) (lf 61026049777679)) (node (lf 113813078204559) (lf 945863679390810132) (lf 113813078204559) (lf 113813078204559)) (node (lf 1702429936701104218) (lf 9002893904764476096550) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 417813) (lf 963877534721294388) (lf 417813) (lf 417813)) (node (lf 65424767508519) (lf 8707601870102859120652) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120901705) (lf 8781397859094644441110) (lf 8120901705) (lf 8120901705)) (node (lf 3178761) (lf 1126007667169984562) (lf 3178761) (lf 3178761))) (node (node (lf 12684861595) (lf 1144031966183538774) (lf 12684861595) (lf 12684861595)) (node (lf 1548349) (lf 9002686725987477143566) (lf 1548349) (lf 1548349)) (node (lf 16711753897) (lf 7748380193164053757978) (lf 16711753897) (lf 16711753897)) (node (lf 3522881) (lf 9003074068540780544074) (lf 3522881) (lf 3522881))) (node (node (lf 97318121808009) (lf 9371783753541599313964) (lf 97318121808009) (lf 97318121808009)) (node (lf 117111747289221) (lf 909809593067159572) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175177905) (lf 7748398213060121411620) (lf 16175177905) (lf 16175177905)) (lf 3416479))) (node (node (node (lf 112711552868493) (lf 774711505823563816) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403384938639) (lf 882780298319118344) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965201) (lf 1098989367538040852) (lf 7583965201) (lf 7583965201)) (node (lf 9372081034554964132026) (lf 9076743931454231822374) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 30238650343447) (lf 900827140340645946) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505322647) (lf 9224137725765430362124) (lf 135802505322647) (lf 135802505322647)) (node (lf 14698569883) (lf 945838390623223830) (lf 14698569883) (lf 14698569883)) (node (lf 3522833) (lf 1098993765584617522) (lf 3522833) (lf 3522833))) (node (node (lf 104464276209814) (lf 7600977371862391160848) (lf 104464276209814) (lf 104464276209814)) (node (lf 12685058205) (lf 7748371179367729233934) (lf 12685058205) (lf 12685058205)) (node (lf 1941613) (lf 945840589646479386) (lf 1941613) (lf 1941613)) (lf 3293515)) (node (node (lf 129205167055019) (lf 9371873843126332932172) (lf 129205167055019) (lf 129205167055019)) (node (lf 99135164195684672269221896) (lf 1071941381091704852) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 68727329169461) (lf 8707745998485074772004) (lf 68727329169461) (lf 68727329169461)) (lf 774708755769425936))))) (node (node (node (node (node (lf 1335429) (lf 900809545336029200) (lf 1335429) (lf 1335429)) (node (lf 8633913991695749628042) (lf 115454224113684) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13490512009) (lf 765702099425329172) (lf 13490512009) (lf 13490512009)) (node (lf 139104933028053) (lf 7453376408669798318116) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7527046286980976582794) (lf 918826693899681832) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8781505959783715651726) (lf 1071931485487251464) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1522266157846528083) (lf 1098993765584617492) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 14020102025499227619436) (lf 9076870032243798425638) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 5838921751) (lf 954865386523361338) (lf 5838921751) (lf 5838921751)) (node (lf 1107986675685179542) (lf 1062926485121548300) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 120410684874907) (lf 1125982378402398230) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490073) (lf 1108015258624950322) (lf 3490073) (lf 3490073))) (node (node (lf 270361) (lf 7379409281792660979736) (lf 270361) (lf 270361)) (node (lf 9298010295745849426076) (lf 7748380186566983991310) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 62129722466349) (lf 1125984577425653786) (lf 62129722466349) (lf 62129722466349)) (lf 3539279))) (node (node (node (lf 40134926082057) (lf 878304192119652376) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304007577771) (lf 130850541649970) (lf 130304007577771) (lf 130304007577771)) (node (lf 1679437) (lf 945847186716147732) (lf 1679437) (lf 1679437)) (node (lf 136905775538391) (lf 9224317882944665042980) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 113811198713999) (lf 954870334929666092) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879686289) (lf 765688905285664780) (lf 11879686289) (lf 11879686289)) (node (lf 16443416773) (lf 693636809342795798) (lf 16443416773) (lf 16443416773)) (node (lf 69827243729007) (lf 8707746001783609655338) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 10268885128) (lf 1135017070347386952) (lf 10268885128) (lf 10268885128)) (node (lf 16711622837) (lf 9224434963340837355532) (lf 16711622837) (lf 16711622837)) (node (lf 8523604059) (lf 9224281846451064619030) (lf 8523604059) (lf 8523604059)) (node (lf 3260711) (lf 9076707919149887209540) (lf 3260711) (lf 3260711))) (node (node (lf 1368103) (lf 7600842270470639566876) (lf 1368103) (lf 1368103)) (node (lf 12819292335) (lf 7453367389375915655182) (lf 12819292335) (lf 12819292335)) (node (lf 1957999) (lf 8707809043382299934746) (lf 1957999) (lf 1957999)) (lf 3211631))) (node (node (node (lf 900812294115631236) (lf 819744752848519196) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 8707655931444491223180) (lf 693629111150739464) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 107756703334420) (lf 130305886822541) (lf 130305886822541)) (node (lf 13872528070710259286072) (lf 945847186716246054) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 79724190736521) (lf 1080971124630487086) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987297813) (lf 7453178237092054122508) (lf 64324987297813) (lf 64324987297813)) (node (lf 118211594469526) (lf 8781388851895389683734) (lf 118211594469526) (lf 118211594469526)) (node (lf 1056893) (lf 9224434979833511772202) (lf 1056893) (lf 1056893))) (node (node (lf 981871590655615114) (lf 981901277938794580) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 138001394393243) (lf 1125977980355641358) (lf 138001394393243) (lf 138001394393243)) (node (lf 133056612024482) (lf 7453223280784909303834) (lf 133056612024482) (lf 133056612024482)) (node (lf 3522871) (lf 9076707920249398837318) (lf 3522871) (lf 3522871))) (node (node (lf 10920688686960707141640) (lf 7379508371979579588652) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1614019) (lf 9002956941965119864846) (lf 1614019) (lf 1614019)) (node (lf 1080995317913600174) (lf 7305658340891777351716) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3449251))) (node (node (node (lf 42334217805837) (lf 878294296917508126) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524477583) (lf 7748326140072920563720) (lf 97318524477583) (lf 97318524477583)) (node (lf 130855776895118) (lf 1126007667169984532) (lf 130855776895118) (lf 130855776895118)) (node (lf 140204713140459) (lf 8707755006783841157158) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 417819) (lf 1135006073083625524) (lf 417819) (lf 417819)) (node (lf 65424633258007) (lf 7748380185467472363532) (lf 65424633258007) (lf 65424633258007)) (node (lf 67626341195859) (lf 7231889371298733047830) (lf 67626341195859) (lf 67626341195859)) (node (lf 3195149) (lf 1098987168514752562) (lf 3195149) (lf 3195149))) (node (node (lf 34636696870927) (lf 1144052854756982908) (lf 34636696870927) (lf 34636696870927)) (node (lf 4094074925) (lf 7231817309306648477710) (lf 4094074925) (lf 4094074925)) (node (lf 16040960235) (lf 9224119719063502241818) (lf 16040960235) (lf 16040960235)) (node (lf 3211591) (lf 9224471026222716846154) (lf 3211591) (lf 3211591))) (node (node (lf 12416524425) (lf 6862999539014284247086) (lf 12416524425) (lf 12416524425)) (node (lf 1630279) (lf 1107967979624251412) (lf 1630279) (lf 1630279)) (node (lf 16846348531) (lf 891802890870865956) (lf 16846348531) (lf 16846348531)) (lf 3359103)))) (node (node (node (node (lf 106663500660868) (lf 954852740864573456) (lf 106663500660868) (lf 106663500660868)) (node (lf 33538124898341) (lf 1125984577425514522) (lf 33538124898341) (lf 33538124898341)) (node (lf 50033081294923) (lf 909817289648668692) (lf 50033081294923) (lf 50033081294923)) (node (lf 1135043461982863540) (lf 9002902910864219226148) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 25840603766799) (lf 981877088682983464) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288719377) (lf 7748515291257270468616) (lf 3288719377) (lf 3288719377)) (node (lf 981902380739748034) (lf 1099008059235991572) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 139105067245805) (lf 882798990016790570) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 118209782161559) (lf 981891933633462330) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825655833) (lf 1125976880844259340) (lf 3825655833) (lf 3825655833)) (node (lf 1794261) (lf 8707745990788493377558) (lf 1794261) (lf 1794261)) (node (lf 3440925) (lf 1108019656671526962) (lf 3440925) (lf 3440925))) (node (node (lf 1400995) (lf 6641602569237720039448) (lf 1400995) (lf 1400995)) (node (lf 4228341791) (lf 8781415869095107444750) (lf 4228341791) (lf 4228341791)) (node (lf 68726792233005) (lf 8707745992987516633114) (lf 68726792233005) (lf 68726792233005)) (lf 3539287))) (node (node (node (lf 84122371432581) (lf 954852741401444376) (lf 84122371432581) (lf 84122371432581)) (node (lf 103915460059277) (lf 1098986069003108385) (lf 103915460059277) (lf 103915460059277)) (node (lf 59928551710733) (lf 1107976775717404692) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905775308983) (lf 9003083054849314373668) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 783713206245908618) (lf 1080958479508570156) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16174686353) (lf 909804095509004300) (lf 16174686353) (lf 16174686353)) (node (lf 65426781003847) (lf 8781343815899115896854) (lf 65426781003847) (lf 65426781003847)) (node (lf 115457138711704186097745982) (lf 9224254835848416624682) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1269787) (lf 981896879892283468) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 738668406630416398) (lf 1531963) (lf 1531963)) (node (lf 8523604047) (lf 8781713111068560949270) (lf 8523604047) (lf 8523604047)) (node (lf 3457321) (lf 9002956971651933814852) (lf 3457321) (lf 3457321))) (node (node (lf 161631833538599) (lf 9372080982320913285148) (lf 161631833538599) (lf 161631833538599)) (node (lf 17114325167) (lf 9002893891570336563214) (lf 17114325167) (lf 17114325167)) (node (lf 1648386740299874350) (lf 9224317877447106904090) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3309935))) (node (node (node (lf 10403029131) (lf 900827138327379996) (lf 10403029131) (lf 10403029131)) (node (lf 1433647) (lf 74770146295816) (lf 1433647) (lf 1433647)) (node (lf 61028197556295) (lf 129749620244500) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712114361) (lf 1107976775717503014) (lf 16712114361) (lf 16712114361))) (node (node (lf 792713258540826760) (lf 837768497676632116) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 103366442524836) (lf 6125057699778824273932) (lf 103366442524836) (lf 103366442524836)) (node (lf 1108003719927611542) (lf 6272640665065582018582) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3252619) (lf 891820483057057842) (lf 3252619) (lf 3252619))) (node (node (lf 15944730714125) (lf 1117009268907638868) (lf 15944730714125) (lf 15944730714125)) (node (lf 138001260044443) (lf 6272568603073497448462) (lf 138001260044443) (lf 138001260044443)) (node (lf 958533) (lf 9002749782979330211866) (lf 958533) (lf 958533)) (node (lf 3506491) (lf 9076743949046417866822) (lf 3506491) (lf 3506491))) (node (node (lf 92919941079177) (lf 7896017206044386557996) (lf 92919941079177) (lf 92919941079177)) (node (lf 1613893) (lf 693636807732150292) (lf 1613893) (lf 1613893)) (node (lf 13577380161132323242064) (lf 8781397866791225835556) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3219847))) (node (node (node (lf 95117487743115) (lf 878304192522305566) (lf 95117487743115) (lf 95117487743115)) (node (lf 96218744414351) (lf 9002749773083725561864) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436465225) (lf 1071965570347876372) (lf 5436465225) (lf 5436465225)) (node (lf 139105067229371) (lf 7748542329347709157414) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 3556974613) (lf 918834390481076278) (lf 3556974613) (lf 3556974613)) (node (lf 93696104730989123407855638) (lf 9224119711366920847372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 50033349713947) (lf 8781415873493153955862) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244303) (lf 1062960569982206002) (lf 3244303) (lf 3244303))) (node (node (lf 86441664369572614550765582) (lf 7600743184681767469072) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8389107757) (lf 9002704740385986658318) (lf 8389107757) (lf 8389107757)) (node (lf 16846282987) (lf 7748398207562563272730) (lf 16846282987) (lf 16846282987)) (node (lf 3342663) (lf 9224435001823744327762) (lf 3342663) (lf 3342663))) (node (node (lf 1342104577880981547) (lf 7896044228741662457902) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 179226167328839) (lf 765696601867108372) (lf 179226167328839) (lf 179226167328839)) (node (lf 2007157) (lf 1071946878650040356) (lf 2007157) (lf 2007157)) (lf 734170311808974864)))) (node (node (node (node (lf 11074117765) (lf 1116982327450206224) (lf 11074117765) (lf 11074117765)) (node (lf 59927477723179) (lf 882796790993436705) (lf 59927477723179) (lf 59927477723179)) (node (lf 181425459019851) (lf 1098968476816801812) (lf 181425459019851) (lf 181425459019851)) (node (lf 2023543) (lf 8781559996377811468324) (lf 2023543) (lf 2023543))) (node (node (lf 1215997190170869775) (lf 783720904101576748) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 3288670225) (lf 639588114242846732) (lf 3288670225) (lf 3288670225)) (node (lf 1744981) (lf 1108016358136594452) (lf 1744981) (lf 1744981)) (node (lf 139105067180221) (lf 1062942977795964970) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 963870386419859607) (lf 1135014320964337722) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 3825541145) (lf 8781532961585907662860) (lf 3825541145) (lf 3825541145)) (node (lf 1745101) (lf 9224254824853300346902) (lf 1745101) (lf 1745101)) (node (lf 3359007) (lf 8707755023276515573828) (lf 3359007) (lf 3359007))) (node (node (lf 3557105701) (lf 7379517368183718068248) (lf 3557105701) (lf 3557105701)) (node (lf 8523341879) (lf 909805195020877838) (lf 8523341879) (lf 8523341879)) (node (lf 139104396091565) (lf 9224254827052323602458) (lf 139104396091565) (lf 139104396091565)) (lf 3318163))) (node (node (node (lf 110511187370117) (lf 1116982327987077144) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304007577765) (lf 630578717978099720) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980293) (lf 891806189405683732) (lf 13758980293) (lf 13758980293)) (node (lf 1144050661371822294) (lf 9224480012531250675748) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 927837191354310794) (lf 810743601377476654) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3959873587) (lf 1098955282677137420) (lf 3959873587) (lf 3959873587)) (node (lf 65426780905495) (lf 6125057705276382412822) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204578824383) (lf 8707773023381373927466) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 3959676955) (lf 1135019269370642508) (lf 3959676955) (lf 3959676955)) (node (lf 67624193450027) (lf 882783596853755918) (lf 67624193450027) (lf 67624193450027)) (node (lf 729169) (lf 9003083047152732979222) (lf 729169) (lf 729169)) (node (lf 3309867) (lf 9003074065242245660740) (lf 3309867) (lf 3309867))) (node (node (lf 100066833784994) (lf 7379517371482252951582) (lf 100066833784994) (lf 100066833784994)) (node (lf 96718788214909369626001440) (lf 8707754993589701623822) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 140203907735759) (lf 9224434971037418749978) (lf 140203907735759) (lf 140203907735759)) (lf 3457393))) (node (node (node (lf 11476787339) (lf 954870333855924252) (lf 11476787339) (lf 11476787339)) (node (lf 61026049810471) (lf 945830694041583624) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929465358) (lf 137447141163028) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69827377979451) (lf 7748515307749944885286) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 96766755176584) (lf 954862087988478004) (lf 96766755176584) (lf 96766755176584)) (node (lf 1499191) (lf 7305649320498383061004) (lf 1499191) (lf 1499191)) (node (lf 5973385289) (lf 7453232285785140805654) (lf 5973385289) (lf 5973385289)) (node (lf 3482023) (lf 1071964470836232242) (lf 3482023) (lf 3482023))) (node (node (lf 10478020867438799912972) (lf 1080981571400237142) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 9224227824150619963546) (lf 7453160223793056235534) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16712081609) (lf 747682203894595610) (lf 16712081609) (lf 16712081609)) (node (lf 3440961) (lf 8707809069770579001418) (lf 3440961) (lf 3440961))) (node (node (lf 101716168335497) (lf 9371756731943835041836) (lf 101716168335497) (lf 101716168335497)) (node (lf 1459212463857270853) (lf 82466727706644) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 13577380161132188794928) (lf 7231889378995314442276) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3342715))) (node (node (node (lf 112709673787525) (lf 981874339568369694) (lf 112709673787525) (lf 112709673787525)) (node (lf 131403384971407) (lf 7748380183268449107976) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436448785) (lf 945866977925742612) (lf 5436448785) (lf 5436448785)) (node (lf 9372081034555501134042) (lf 8707809049979369701414) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 46731190542357) (lf 981884785264377910) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669463) (lf 7453250294686092181516) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765696389844702937114) (lf 882787994900512790) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3408145) (lf 1126010965704917042) (lf 3408145) (lf 3408145))) (node (node (lf 105014031999119) (lf 7600842263873569800208) (lf 105014031999119) (lf 105014031999119)) (node (lf 12685107357) (lf 7231862345302922264590) (lf 12685107357) (lf 12685107357)) (node (lf 16846250155) (lf 882790193923768346) (lf 16846250155) (lf 16846250155)) (lf 3195211)) (node (node (lf 102816082665643) (lf 9371900854828492554298) (lf 102816082665643) (lf 102816082665643)) (node (lf 117661570228418) (lf 909811792090447892) (lf 117661570228418) (lf 117661570228418)) (node (lf 8121131061) (lf 7305793448880598712356) (lf 8121131061) (lf 8121131061)) (lf 878288798419763216)))) (node (node (node (node (lf 1122313) (lf 756694357796782104) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 107760797122610) (lf 59926403915789) (lf 59926403915789)) (node (lf 8043708269824413548682) (lf 91262820859924) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1684415537923153974) (lf 8707809048879858073636) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 96216999387275) (lf 900814494413422636) (lf 96216999387275) (lf 96216999387275)) (node (lf 11879702697) (lf 675616911396077580) (lf 11879702697) (lf 11879702697)) (node (lf 64327135043605) (lf 1126035154961088532) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549821) (lf 1125993373518676010) (lf 16980549821) (lf 16980549821))) (node (node (lf 84628054252200188107210772) (lf 954873085252239432) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416639129) (lf 8707773006888699510796) (lf 12416639129) (lf 12416639129)) (node (lf 1679517) (lf 8707773012386257649686) (lf 1679517) (lf 1679517)) (node (lf 3178789) (lf 7748542345840383574084) (lf 3178789) (lf 3178789))) (node (node (lf 810742502202319010) (lf 9371765728147973521432) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 12819325111) (lf 1098956382189010958) (lf 12819325111) (lf 12819325111)) (node (lf 1135039063399415980) (lf 9002902905366661087258) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3490145))) (node (node (node (lf 110512261177481) (lf 774708756574732316) (lf 110512261177481) (lf 110512261177481)) (node (lf 130303739076749) (lf 6272532570977943535624) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980237) (lf 1071950177184858132) (lf 13758980237) (lf 13758980237)) (node (lf 1144050111280234678) (lf 9224137740059081523238) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 82209907356971112272592904) (lf 954858789453594670) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 29140480991253) (lf 675616913275142156) (lf 29140480991253) (lf 29140480991253)) (node (lf 118211661586583) (lf 7305649325995941199894) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204511772862) (lf 8781596028473365381162) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 120407060603019) (lf 981897981551394894) (lf 120407060603019) (lf 120407060603019)) (node (lf 67623924883483) (lf 1062927584632930318) (lf 67623924883483) (lf 67623924883483)) (node (lf 1925315) (lf 6272631660065350516762) (lf 1925315) (lf 1925315)) (node (lf 3195187) (lf 9076897070334237114436) (lf 3195187) (lf 3195187))) (node (node (lf 31338833174565) (lf 6641602578033813061672) (lf 31338833174565) (lf 31338833174565)) (node (lf 1548473) (lf 8707773007988211138574) (lf 1548473) (lf 1548473)) (node (lf 131407411798191) (lf 9224480007033692536858) (lf 131407411798191) (lf 131407411798191)) (lf 3252619))) (node (node (node (lf 13624500363) (lf 1116982328255512604) (lf 13624500363) (lf 13624500363)) (node (lf 91277957943850287122137102) (lf 1107960283042840584) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405532717199) (lf 1062957271447273492) (lf 131405532717199) (lf 131405532717199)) (node (lf 1702429936701104186) (lf 9076680881059448520742) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 679957) (lf 981883685752750132) (lf 679957) (lf 679957)) (node (lf 34638307680295) (lf 9002749775282748817420) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973286937) (lf 9002758787979561713686) (lf 5973286937) (lf 5973286937)) (node (lf 3211529) (lf 909835981346619442) (lf 3211529) (lf 3211529))) (node (node (lf 12684861581) (lf 1117012565295038554) (lf 12684861581) (lf 12684861581)) (node (lf 4094124085) (lf 9076473702282449567758) (lf 4094124085) (lf 4094124085)) (node (lf 16644964552) (lf 8707610884998695272474) (lf 16644964552) (lf 16644964552)) (node (lf 3547567) (lf 9076861044835752968266) (lf 3547567) (lf 3547567))) (node (node (lf 11879653541) (lf 8043699245025388494892) (lf 11879653541) (lf 11879653541)) (node (lf 954875284611965122) (lf 945838390622994452) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 132507124990128) (lf 8707628904894762926116) (lf 132507124990128) (lf 132507124990128)) (lf 3441021))) (node (node (node (lf 112711552966797) (lf 878297596123529256) (lf 112711552966797) (lf 112711552966797)) (node (lf 131404458745999) (lf 891787497708077064) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728595) (lf 1107996566926999572) (lf 1728595) (lf 1728595)) (node (lf 9298289549712696230074) (lf 9224317884044176670758) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 47830836387863) (lf 918836589504331834) (lf 47830836387863) (lf 47830836387863)) (node (lf 135801968320663) (lf 882782497342373900) (lf 135801968320663) (lf 135801968320663)) (node (lf 16846119115) (lf 1062931982679687190) (lf 16846119115) (lf 16846119115)) (node (lf 3375385) (lf 1108000964973576242) (lf 3375385) (lf 3375385))) (node (node (lf 104464276209806) (lf 9371873810140984098832) (lf 104464276209806) (lf 104464276209806)) (node (lf 16980091061) (lf 8707601871202370748430) (lf 16980091061) (lf 16980091061)) (node (lf 7584194637) (lf 1062934181702942746) (lf 7584194637) (lf 7584194637)) (lf 3342667)) (node (node (lf 6862972516324592599178) (lf 76974471151628) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12101460473106039095304) (lf 1098962979258581012) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 139104933028083) (lf 8781532974780047196196) (lf 139104933028083) (lf 139104933028083)) (lf 878297594512916496))))) (node (node (node (node (node (lf 1597573) (lf 900827137522073616) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 134148203487252) (lf 1417261) (lf 1417261)) (node (lf 13490495625) (lf 90163309215764) (lf 13490495625) (lf 13490495625)) (node (lf 139104933028021) (lf 7748524313849688014884) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7527046286980775231620) (lf 927848736896958504) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8781505959783715618958) (lf 1098953083654127624) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 120410953392339) (lf 1108000964973576212) (lf 120410953392339) (lf 120410953392339)) (node (lf 14020102025499227619388) (lf 9224443984833743274022) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 47832447049751) (lf 963872585778118714) (lf 47832447049751) (lf 47832447049751)) (node (lf 1107989974220062870) (lf 1071933684510507020) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 138003407855771) (lf 7305793441184017317910) (lf 138003407855771) (lf 138003407855771)) (node (lf 3522841) (lf 1126029657402867762) (lf 3522841) (lf 3522841))) (node (node (lf 270353) (lf 7600770210677578252312) (lf 270353) (lf 270353)) (node (lf 1564735) (lf 765690005334343694) (lf 1564735) (lf 1564735)) (node (lf 8389501005) (lf 7305793443383040573466) (lf 8389501005) (lf 8389501005)) (lf 3293523))) (node (node (node (lf 1188972293469110281) (lf 900809545872900120) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 103915460059301) (lf 134148203626529) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388921869) (lf 1062940778772611092) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905775538359) (lf 9003074047650059616292) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 113810124955787) (lf 963864889196724268) (lf 113810124955787) (lf 113810124955787)) (node (lf 16174686381) (lf 76969169551372) (lf 16174686381) (lf 16174686381)) (node (lf 134154714497220) (lf 7231817313704694988822) (lf 134154714497220) (lf 134154714497220)) (node (lf 69827243663455) (lf 8781532978078582079530) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 12349284502) (lf 927853686511222860) (lf 12349284502) (lf 12349284502)) (node (lf 12416524441) (lf 9003083041655174840332) (lf 12416524441) (lf 12416524441)) (node (lf 6376087583) (lf 8707809041183276679190) (lf 6376087583) (lf 6376087583)) (node (lf 3309863) (lf 9224281871739832057924) (lf 3309863) (lf 3309863))) (node (node (lf 30239724216359) (lf 9371756723147742019612) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819292319) (lf 7748515294555805351950) (lf 12819292319) (lf 12819292319)) (node (lf 1648386740367253582) (lf 8781596019677272358938) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 3244399))) (node (node (node (lf 900812294652502148) (lf 837759151358033948) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 8707709976289488486540) (lf 738665108095533064) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15906480269) (lf 108856349179924) (lf 15906480269) (lf 15906480269)) (node (lf 13872528070710125068344) (lf 1062940778772709414) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 97316511015053) (lf 1135002774548742190) (lf 97316511015053) (lf 97316511015053)) (node (lf 93091568025198314593222676) (lf 7748326142271943819276) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135254360342678) (lf 9002749780780306956310) (lf 135254360342678) (lf 135254360342678)) (node (lf 1056889) (lf 9003083058147849257002) (lf 1056889) (lf 1056889))) (node (node (lf 981886983952629915) (lf 981901280086278228) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105015911211163) (lf 5682272792713718054926) (lf 105015911211163) (lf 105015911211163)) (node (lf 958573) (lf 7748371185964799000602) (lf 958573) (lf 958573)) (node (lf 3359035) (lf 8707809067571555745862) (lf 3359035) (lf 3359035))) (node (node (lf 10920724719606218129416) (lf 7527082324569524437036) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1630403) (lf 8781713106670514438158) (lf 1630403) (lf 1630403)) (node (lf 1144046262788145326) (lf 7453232293481722200100) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3506553))) (node (node (node (lf 1206988891270283277) (lf 774708756708950046) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 131403519221927) (lf 8707556831907562078216) (lf 131403519221927) (lf 131403519221927)) (node (lf 130855776862350) (lf 909835981346619412) (lf 130855776862350) (lf 130855776862350)) (node (lf 140204713140443) (lf 8781541983078813581350) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 679963) (lf 1144013272338382900) (lf 679963) (lf 679963)) (node (lf 65425170161703) (lf 8707610877302113878028) (lf 65425170161703) (lf 65425170161703)) (node (lf 67626341195851) (lf 7453250300183650320406) (lf 67626341195851) (lf 67626341195851)) (node (lf 3293453) (lf 1107994367903711282) (lf 3293453) (lf 3293453))) (node (node (lf 52228882915343) (lf 1144052856904466556) (lf 52228882915343) (lf 52228882915343)) (node (lf 4094074909) (lf 7748326143371455447054) (lf 4094074909) (lf 4094074909)) (node (lf 16846266603) (lf 765696602404110362) (lf 16846266603) (lf 16846266603)) (node (lf 3227975) (lf 8781713144053909782610) (lf 3227975) (lf 3227975))) (node (node (lf 6789194545579406164104) (lf 7600869301964008489006) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 47834058006599) (lf 1125982378402168852) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577880275) (lf 909817289648783396) (lf 16577880275) (lf 16577880275)) (lf 3383707)))) (node (node (node (node (lf 9463472261) (lf 954870333050617872) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 1125984577896005658) (lf 24741897609229) (lf 24741897609229)) (node (lf 1486237360290627659) (lf 945846087204503572) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1117027414004367540) (lf 9076689887159191650340) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 43432789811215) (lf 981891932425502760) (lf 43432789811215) (lf 43432789811215)) (node (lf 7583703087) (lf 8707745983091911983112) (lf 7583703087) (lf 7583703087)) (node (lf 1089988771796639938) (lf 1108015258624950292) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 16980599029) (lf 891806189405749290) (lf 16980599029) (lf 16980599029))) (node (node (lf 118209782210711) (lf 1080966176089964602) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825639465) (lf 7453367388276404027404) (lf 3825639465) (lf 3825639465)) (node (lf 1794253) (lf 8781532967083465801750) (lf 1794253) (lf 1794253)) (node (lf 3473693) (lf 1126034055449444402) (lf 3473693) (lf 3473693))) (node (node (lf 1351717) (lf 7822194189957278826520) (lf 1351717) (lf 1351717)) (node (lf 8523341883) (lf 9002776797980024717326) (lf 8523341883) (lf 8523341883)) (node (lf 139104396091627) (lf 8781532969282489057306) (lf 139104396091627) (lf 139104396091627)) (lf 3359067))) (node (node (node (lf 92918464454789) (lf 954870333587488792) (lf 92918464454789) (lf 92918464454789)) (node (lf 130304812884139) (lf 1098993765584617505) (lf 130304812884139) (lf 130304812884139)) (node (lf 59928551661581) (lf 1125991174495322132) (lf 59928551661581) (lf 59928551661581)) (node (lf 140204310421719) (lf 9224443983734231646244) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 927828394321764490) (lf 1116987276527599660) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8855234388183685070992) (lf 945832893064839180) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 47834326425623) (lf 9002704744784033169430) (lf 47834326425623) (lf 47834326425623)) (node (lf 115457138711701987074490430) (lf 8707755008982864412714) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 32437673631771) (lf 1080976071694614604) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638576115755) (lf 747675606019375118) (lf 34638576115755) (lf 34638576115755)) (node (lf 6375989279) (lf 9003074039953478221846) (lf 6375989279) (lf 6375989279)) (node (lf 3195179) (lf 9076743947946906239044) (lf 3195179) (lf 3195179))) (node (node (lf 100617059377319) (lf 6641602572536254922782) (lf 100617059377319) (lf 100617059377319)) (node (lf 17114325151) (lf 9076680867865308987406) (lf 17114325151) (lf 17114325151)) (node (lf 140203907735787) (lf 8781713113267584204826) (lf 140203907735787) (lf 140203907735787)) (lf 3342703))) (node (node (node (lf 11476770955) (lf 918823944650850332) (lf 11476770955) (lf 11476770955)) (node (lf 26941189349391) (lf 882780298318872584) (lf 26941189349391) (lf 26941189349391)) (node (lf 43435743043599) (lf 130849266090004) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905708437688) (lf 1125991174495420454) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 79724123619464) (lf 900818892459933748) (lf 79724123619464) (lf 79724123619464)) (node (lf 134153036562613) (lf 6272631652368769122316) (lf 134153036562613) (lf 134153036562613)) (node (lf 5973401685) (lf 747680004871340054) (lf 5973401685) (lf 5973401685)) (node (lf 3350935) (lf 909834881834975282) (lf 3350935) (lf 3350935))) (node (node (lf 85835946946058649289785356) (lf 1135023665269669972) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 855787295844155546) (lf 675618012786769934) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 958501) (lf 9076536759274302636058) (lf 958501) (lf 958501)) (node (lf 3350935) (lf 8781713137456840015942) (lf 3350935) (lf 3350935))) (node (node (lf 11342766245) (lf 8043591158634331406380) (lf 11342766245) (lf 11342766245)) (node (lf 46734412161093) (lf 738672804676943892) (lf 46734412161093) (lf 46734412161093)) (node (lf 13577380161132323242032) (lf 9002758795676143108132) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3244411))) (node (node (node (lf 112709673787531) (lf 918823944785068062) (lf 112709673787531) (lf 112709673787531)) (node (lf 131403384971431) (lf 9076536749378697986056) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436465169) (lf 1098987168514752532) (lf 5436465169) (lf 5436465169)) (node (lf 139105067163867) (lf 8781559997477323096102) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 3557007381) (lf 927848737836482614) (lf 3557007381) (lf 3557007381)) (node (lf 93696104730989123407757334) (lf 765688905822715916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626072694811) (lf 9002776802378071228438) (lf 67626072694811) (lf 67626072694811)) (node (lf 3293455) (lf 1071967769371164722) (lf 3293455) (lf 3293455))) (node (node (lf 87421577519247) (lf 6641602564839673528336) (lf 87421577519247) (lf 87421577519247)) (node (lf 8389107741) (lf 9224065669270903930894) (lf 8389107741) (lf 8389107741)) (node (lf 16040943819) (lf 8707628899397204787226) (lf 16040943819) (lf 16040943819)) (node (lf 3424585) (lf 9003083094431732973676) (lf 3424585) (lf 3424585))) (node (node (lf 163830319906859) (lf 9150512897748741242926) (lf 163830319906859) (lf 163830319906859)) (node (lf 118211393167559) (lf 84665750994964) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389599349) (lf 1098968476816916516) (lf 8389599349) (lf 8389599349)) (lf 878285499884830736)))) (node (node (node (node (lf 13221601413) (lf 1134996725959720976) (lf 13221601413) (lf 13221601413)) (node (lf 59926403964941) (lf 882796795087323174) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410416455883) (lf 1107975676205760532) (lf 120410416455883) (lf 120410416455883)) (node (lf 69827109511223) (lf 9002920925262728740900) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1216014782356914191) (lf 810742501865848876) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 7583703081) (lf 6051171644292049518604) (lf 7583703081) (lf 7583703081)) (node (lf 64327135158341) (lf 1126030756914511892) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980598973) (lf 1071950177184923690) (lf 16980598973) (lf 16980598973))) (node (node (lf 117659959230615) (lf 1144016570873266234) (lf 117659959230615) (lf 117659959230615)) (node (lf 8120639513) (lf 9002893890470824935436) (lf 8120639513) (lf 8120639513)) (node (lf 2072789) (lf 7453376400973216923670) (lf 2072789) (lf 2072789)) (node (lf 3408159) (lf 8781541999571487998020) (lf 3408159) (lf 3408159))) (node (node (lf 3557138469) (lf 7527091320773662916632) (lf 3557138469) (lf 3557138469)) (node (lf 4228243487) (lf 945833992576712718) (lf 4228243487) (lf 4228243487)) (node (lf 132507057627309) (lf 7748524308352129875994) (lf 132507057627309) (lf 132507057627309)) (lf 3375457))) (node (node (node (lf 110512261111941) (lf 1134996726496591896) (lf 110512261111941) (lf 110512261111941)) (node (lf 130304007577741) (lf 7748263089678137262088) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871749) (lf 909820588183601172) (lf 130305886871749) (lf 130305886871749)) (node (lf 1144050661371822262) (lf 765703199473877030) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 1187857) (lf 837765199141748782) (lf 1187857) (lf 1187857)) (node (lf 1378133375436881971) (lf 1107962482066096140) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 103367511432038939215151126) (lf 6272631657866327261206) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310388927) (lf 9002920928561263624234) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6107160603) (lf 1144026466477916236) (lf 6107160603) (lf 6107160603)) (node (lf 32439015923739) (lf 891790796242714638) (lf 32439015923739) (lf 32439015923739)) (node (lf 1056857) (lf 9076897045045469675542) (lf 1056857) (lf 1056857)) (node (lf 3326251) (lf 9076861041537218084932) (lf 3326251) (lf 3326251))) (node (node (lf 100067236438178) (lf 7600878300367170224158) (lf 100067236438178) (lf 100067236438178)) (node (lf 1564861) (lf 8781541969884674048014) (lf 1564861) (lf 1564861)) (node (lf 140203907735727) (lf 9003083049351756234778) (lf 140203907735727) (lf 140203907735727)) (lf 3482023))) (node (node (node (lf 13624270987) (lf 963877533110681628) (lf 13624270987) (lf 13624270987)) (node (lf 34637770743823) (lf 1062924286098046984) (lf 34637770743823) (lf 34637770743823)) (node (lf 100949364644900102929432590) (lf 891820483057057812) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727731871803) (lf 8707745999584586399782) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 188437) (lf 954870335466537012) (lf 188437) (lf 188437)) (node (lf 31339772796967) (lf 7453223273088327909388) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901717) (lf 7748380190965030502422) (lf 8120901717) (lf 8120901717)) (node (lf 3514795) (lf 1098986069003108402) (lf 3514795) (lf 3514795))) (node (node (lf 103914386186381) (lf 1135024764781297750) (lf 103914386186381) (lf 103914386186381)) (node (lf 1126003273486385306) (lf 8707538820807587446798) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 16712081577) (lf 7231871359099246788634) (lf 16712081577) (lf 16712081577)) (node (lf 3473729) (lf 8781596046065551425610) (lf 3473729) (lf 3473729))) (node (node (lf 12416524455) (lf 7527109346167288709164) (lf 12416524455) (lf 12416524455)) (node (lf 117111747322053) (lf 882787994900283412) (lf 117111747322053) (lf 117111747322053)) (node (lf 16175194349) (lf 7305676355290286866468) (lf 16175194349) (lf 16175194349)) (lf 3375485))) (node (node (node (lf 95118293082253) (lf 981891931754414110) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015105872015) (lf 9076545756577952743432) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965257) (lf 1062960569982205972) (lf 7583965257) (lf 7583965257)) (node (lf 9372081034555501134010) (lf 8781596026274342125606) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 46732801187861) (lf 1135007172595253302) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642742935) (lf 7748398199865981878284) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698569931) (lf 891795194289471510) (lf 14698569931) (lf 14698569931)) (node (lf 3457297) (lf 1062964968028782642) (lf 3457297) (lf 3457297))) (node (node (lf 855771350710796430) (lf 9371729694952907980816) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16980091067) (lf 7305649321597894688782) (lf 16980091067) (lf 16980091067)) (node (lf 15772246187) (lf 891797393312727066) (lf 15772246187) (lf 15772246187)) (lf 3244363)) (node (node (lf 96218878664843) (lf 9298140900131284402234) (lf 96218878664843) (lf 96218878664843)) (node (lf 1646665) (lf 945840589646282772) (lf 1646665) (lf 1646665)) (node (lf 66528305913909) (lf 7453367401470543560740) (lf 66528305913909) (lf 66528305913909)) (lf 756694357259911184)))) (node (node (node (node (lf 22541666230281) (lf 774708756306296856) (lf 22541666230281) (lf 22541666230281)) (node (lf 90673421238059478307651596) (lf 115454224252961) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8634004080183119200394) (lf 882796790993436692) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1684412239320891446) (lf 8781596025174830497828) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 113809185431691) (lf 918828892922937388) (lf 113809185431691) (lf 113809185431691)) (node (lf 11879702673) (lf 693631310173995020) (lf 11879702673) (lf 11879702673)) (node (lf 14295916741) (lf 6051225692985136201750) (lf 14295916741) (lf 14295916741)) (node (lf 16980484285) (lf 7305793452179133595690) (lf 16980484285) (lf 16980484285))) (node (node (lf 84628054252200188107210760) (lf 963880284506996808) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16711622839) (lf 9002920912068589207564) (lf 16711622839) (lf 16711622839)) (node (lf 2072733) (lf 8781559988681230073878) (lf 2072733) (lf 2072733)) (node (lf 3162407) (lf 8707773037675025088580) (lf 3162407) (lf 3162407))) (node (node (lf 774711505958748292) (lf 6715326497336932417564) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12819325103) (lf 1107963581577969678) (lf 12819325103) (lf 12819325103)) (node (lf 1080994218401956012) (lf 9224263834251578359834) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3514795))) (node (node (node (lf 110512261243017) (lf 783715955829489692) (lf 110512261243017) (lf 110512261243017)) (node (lf 130304812884109) (lf 639585917232857096) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886871693) (lf 1098971775351734292) (lf 130305886871693) (lf 130305886871693)) (node (lf 2039929) (lf 882796790993535014) (lf 2039929) (lf 2039929))) (node (node (lf 82209907429036952849072140) (lf 963877534318641198) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 64324987412517) (lf 6051225687487578062860) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164759) (lf 7453223278585886048278) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204511707326) (lf 9002956957358282653738) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 102815008776331) (lf 1135020366734786638) (lf 102815008776331) (lf 102815008776331)) (node (lf 94905178124558541550665754) (lf 1071934784021889038) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925283) (lf 738675004639838234) (lf 1925283) (lf 1925283)) (node (lf 3277107) (lf 9224471022924181962820) (lf 3277107) (lf 3277107))) (node (node (lf 22542605918217) (lf 6641611587432091074604) (lf 22542605918217) (lf 22542605918217)) (node (lf 1548465) (lf 9002920913168100835342) (lf 1548465) (lf 1548465)) (node (lf 140203773255855) (lf 6272640672762163413028) (lf 140203773255855) (lf 140203773255855)) (lf 3277175))) (node (node (node (lf 1155085) (lf 1134996726765027356) (lf 1155085) (lf 1155085)) (node (lf 97318524510375) (lf 1125974681820758024) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405532684431) (lf 1071964470836232212) (lf 131405532684431) (lf 131405532684431)) (node (lf 1702428837122097210) (lf 9224254833649393369126) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 221207) (lf 981891933230809140) (lf 221207) (lf 221207)) (node (lf 65425170161715) (lf 9076536751577721241612) (lf 65425170161715) (lf 65425170161715)) (node (lf 8120901657) (lf 9076545764274534137878) (lf 8120901657) (lf 8120901657)) (node (lf 3293449) (lf 945864778902454322) (lf 3293449) (lf 3293449))) (node (node (lf 103364630364300) (lf 1135026963804553306) (lf 103364630364300) (lf 103364630364300)) (node (lf 4094124077) (lf 9224047654872394416142) (lf 4094124077) (lf 4094124077)) (node (lf 16644964520) (lf 8781397861293667696666) (lf 16644964520) (lf 16644964520)) (node (lf 3178821) (lf 9224434997425697816650) (lf 3178821) (lf 3178821))) (node (node (lf 101716168319113) (lf 9371864818334892130348) (lf 101716168319113) (lf 101716168319113)) (node (lf 918844288368394372) (lf 1062931982679457812) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16577896691) (lf 9002776810074652622884) (lf 16577896691) (lf 16577896691)) (lf 3473789))) (node (node (node (lf 6346382602072256233604) (lf 810740302842593320) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7010555477762724118670) (lf 909801896485994504) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 50033618231379) (lf 1126010965704917012) (lf 50033618231379) (lf 50033618231379)) (node (lf 9372076526007534436538) (lf 9003074048749571244070) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 47832447000599) (lf 918841538850160698) (lf 47832447000599) (lf 47832447000599)) (node (lf 855785096552431766) (lf 891789696731332620) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14698504347) (lf 1071939182068645910) (lf 14698504347) (lf 14698504347)) (node (lf 3408153) (lf 1126015363751493682) (lf 3408153) (lf 3408153))) (node (node (lf 104464276177038) (lf 5829873772398985314328) (lf 104464276177038) (lf 104464276177038)) (node (lf 12684992669) (lf 9002749776382260445198) (lf 12684992669) (lf 12684992669)) (node (lf 7584194605) (lf 1071941381091901466) (lf 7584194605) (lf 7584194605)) (lf 3391821)) (node (node (lf 8633913991695816810658) (lf 3355713556) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 12101460473106039078920) (lf 1107970178647539732) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 136905641320661) (lf 9002893903664964468772) (lf 136905641320661) (lf 136905641320661)) (lf 810737552788455440))))) (node (node (node (node (node (lf 1335435) (lf 918823943845543952) (lf 1335435) (lf 1335435)) (node (lf 26941055131685) (lf 134149076582420) (lf 26941055131685) (lf 26941055131685)) (node (lf 110514207752328) (lf 882795691481792532) (lf 110514207752328) (lf 110514207752328)) (node (lf 136905641074869) (lf 8707755005684329529380) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7527046286980976582788) (lf 954855490918711336) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8781505959233624260750) (lf 1107960283043086344) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605092925651) (lf 1126015363751493652) (lf 133605092925651) (lf 133605092925651)) (node (lf 14020102025499227553852) (lf 9076897053841562697766) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 100615985504407) (lf 963877535123947578) (lf 100615985504407) (lf 100615985504407)) (node (lf 1515577) (lf 1098955282677383180) (lf 1515577) (lf 1515577)) (node (lf 138003407790235) (lf 7453367393773962166294) (lf 138003407790235) (lf 138003407790235)) (node (lf 3375389) (lf 1099009158747635762) (lf 3375389) (lf 3375389))) (node (node (lf 1351843) (lf 9297870665461944008728) (lf 1351843) (lf 1351843)) (node (lf 4228341815) (lf 7231889366900686536718) (lf 4228341815) (lf 4228341815)) (node (lf 8389500973) (lf 7453367395972985421850) (lf 8389500973) (lf 8389500973)) (lf 3359063))) (node (node (node (lf 1188989886728896521) (lf 900827138058944536) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 95119232770189) (lf 137447141163041) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551710789) (lf 1071947978161569812) (lf 59928551710789) (lf 59928551710789)) (node (lf 140204444672215) (lf 9076861023945032040484) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 113811198697611) (lf 981879287706239020) (lf 113811198697611) (lf 113811198697611)) (node (lf 11879653521) (lf 882782497342128140) (lf 11879653521) (lf 11879653521)) (node (lf 1761367) (lf 7748326147769501958166) (lf 1761367) (lf 1761367)) (node (lf 69827243663423) (lf 9002893906963499352106) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 101165338640520) (lf 954875282128011340) (lf 101165338640520) (lf 101165338640520)) (node (lf 16711622825) (lf 675618010907705358) (lf 16711622825) (lf 16711622825)) (node (lf 6376054863) (lf 8781596017478249103382) (lf 6376054863) (lf 6376054863)) (node (lf 3326247) (lf 8707809066472044118084) (lf 3326247) (lf 3326247))) (node (node (lf 161631296618535) (lf 9297996768450533867548) (lf 161631296618535) (lf 161631296618535)) (node (lf 17114325175) (lf 8707745986390446866446) (lf 17114325175) (lf 17114325175)) (node (lf 1648386740367253550) (lf 9002956948562189631514) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3260783))) (node (node (node (lf 900812294652559497) (lf 878304192388087836) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8707709974640019669132) (lf 747672307484491784) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062962225558880396) (lf 111055640870932) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16712130805) (lf 1071947978161668134) (lf 16712130805) (lf 16712130805))) (node (node (lf 97316511015049) (lf 1135014320159031342) (lf 97316511015049) (lf 97316511015049)) (node (lf 134702591025317) (lf 8707556834106585333772) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108003719927611542) (lf 9076536757075279380502) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1056881) (lf 9076897056040585953322) (lf 1056881) (lf 1056881))) (node (node (lf 981886983818403978) (lf 1080980469741125716) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 138001528610987) (lf 6051207674188580175886) (lf 138001528610987) (lf 138001528610987)) (node (lf 892997) (lf 8707601877799440515098) (lf 892997) (lf 892997)) (node (lf 3391803) (lf 8781596043866528170054) (lf 3391803) (lf 3391803))) (node (node (lf 97318121824421) (lf 7600869300864496861228) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663171) (lf 9003074035555431710734) (lf 1663171) (lf 1663171)) (node (lf 1144045712696787118) (lf 7748380198661611896868) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3187075))) (node (node (node (lf 1207006484530069517) (lf 810737553727979550) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 131403519221903) (lf 6125057697579801018376) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071970524325265550) (lf 945864778902454292) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 140204713140411) (lf 9076689888258703278118) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 679987) (lf 837769597188259894) (lf 679987) (lf 679987)) (node (lf 65424633159703) (lf 8781397853597086302220) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909840411) (lf 7748398205363540017174) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326221) (lf 1126008766681628722) (lf 3326221) (lf 3326221))) (node (node (lf 86441664369572614550798358) (lf 5829855753602429288464) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8389107765) (lf 8707556835206096961550) (lf 8389107765) (lf 8389107765)) (node (lf 15906726091) (lf 7231889373497756303386) (lf 15906726091) (lf 15906726091)) (node (lf 3260743) (lf 9003074072938827055186) (lf 3260743) (lf 3260743))) (node (node (lf 1400875) (lf 6863008546213539004462) (lf 1400875) (lf 1400875)) (node (lf 179225630408775) (lf 738675003700232212) (lf 179225630408775) (lf 179225630408775)) (node (lf 16846315731) (lf 945846087204618276) (lf 16846315731) (lf 16846315731)) (lf 3408255)))) (node (node (node (node (lf 11074084997) (lf 963877532305375248) (lf 11074084997) (lf 11074084997)) (node (lf 59926403964965) (lf 91262820859937) (lf 59926403964965) (lf 59926403964965)) (node (lf 181424653697099) (lf 1062939679260966932) (lf 181424653697099) (lf 181424653697099)) (node (lf 1135041812513849524) (lf 7748542328248197529636) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 43433863553039) (lf 1134999476013858856) (lf 43433863553039) (lf 43433863553039)) (node (lf 3288703017) (lf 9002893888271801679880) (lf 3288703017) (lf 3288703017)) (node (lf 1089990970819895490) (lf 1126029657402867732) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 139105067245757) (lf 909820588183666730) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 100066162573463) (lf 1116994973108994106) (lf 100066162573463) (lf 100066162573463)) (node (lf 3825639449) (lf 7748515293456293724172) (lf 3825639449) (lf 3825639449)) (node (lf 2072795) (lf 9002893895968383074326) (lf 2072795) (lf 2072795)) (node (lf 3490077) (lf 7453376426261984362564) (lf 3490077) (lf 3490077))) (node (node (lf 29140078370853) (lf 7600842268271616311320) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228309039) (lf 882783596854001678) (lf 4228309039) (lf 4228309039)) (node (lf 132507057873101) (lf 9002893898167406329882) (lf 132507057873101) (lf 132507057873101)) (lf 3391835))) (node (node (node (lf 110510650499205) (lf 963877532842246168) (lf 110510650499205) (lf 110510650499205)) (node (lf 130303739125901) (lf 630578715964833800) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249124497688531386380) (lf 93461844148244) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 140204310421687) (lf 9076897052742051069988) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 927837190414786698) (lf 1135001675037114412) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 32439284441139) (lf 1062926485121302540) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426781003799) (lf 9076491721079005593622) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204578889967) (lf 9002902914162754109482) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 50029859676187) (lf 1117004868713644108) (lf 50029859676187) (lf 50029859676187)) (node (lf 67624193450035) (lf 765690004797292558) (lf 67624193450035) (lf 67624193450035)) (node (lf 8523603999) (lf 9076861016248450646038) (lf 8523603999) (lf 8523603999)) (node (lf 3244331) (lf 9224317900536851087428) (lf 3244331) (lf 3244331))) (node (node (lf 819750800968704162) (lf 6862963501421172195358) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 499761) (lf 9224254820455253835790) (lf 499761) (lf 499761)) (node (lf 132507192090831) (lf 9003074042152501477402) (lf 132507192090831) (lf 132507192090831)) (lf 3375473))) (node (node (node (lf 13624254603) (lf 927831143905607708) (lf 13624254603) (lf 13624254603)) (node (lf 34637770743847) (lf 891787497707831304) (lf 34637770743847) (lf 34637770743847)) (node (lf 61028197556239) (lf 134148203626516) (lf 61028197556239) (lf 61028197556239)) (node (lf 2056315) (lf 7305793449980110340134) (lf 2056315) (lf 2056315))) (node (node (lf 96766755192972) (lf 918833290969448500) (lf 96766755192972) (lf 96766755192972)) (node (lf 134152768102564) (lf 738667308058443788) (lf 134152768102564) (lf 134152768102564)) (node (lf 5973401673) (lf 7231871356900223533078) (lf 5973401673) (lf 5973401673)) (node (lf 3416479) (lf 945863679390810162) (lf 3416479) (lf 3416479))) (node (node (lf 10478020867438799962132) (lf 1135023667417153620) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1126004373065261226) (lf 7231799294908138962958) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 565285) (lf 9224110711864247484442) (lf 565285) (lf 565285)) (node (lf 3375425) (lf 9003074066341757288518) (lf 3375425) (lf 3375425))) (node (node (lf 97318121824393) (lf 8855247897879028072492) (lf 97318121824393) (lf 97318121824393)) (node (lf 5167980613) (lf 747680004065902612) (lf 5167980613) (lf 5167980613)) (node (lf 111225898279995991998988336) (lf 9224119724561060380708) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3277179))) (node (node (node (lf 86321394720901) (lf 927848736225869854) (lf 86321394720901) (lf 86321394720901)) (node (lf 105015105904783) (lf 9224110701968642834440) (lf 105015105904783) (lf 105015105904783)) (node (lf 5436448841) (lf 1107994367903711252) (lf 5436448841) (lf 5436448841)) (node (lf 139105067032763) (lf 9002920926362240368678) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 5704491029) (lf 963870386754863158) (lf 5704491029) (lf 5704491029)) (node (lf 101717107859607) (lf 7231889365801174908940) (lf 101717107859607) (lf 101717107859607)) (node (lf 67626072629275) (lf 9076563778673043652630) (lf 67626072629275) (lf 67626072629275)) (node (lf 3326223) (lf 1098989367538040882) (lf 3326223) (lf 3326223))) (node (node (lf 105014032031895) (lf 6862963493724590800912) (lf 105014032031895) (lf 105014032031895)) (node (lf 12685107381) (lf 6125057700878335901710) (lf 12685107381) (lf 12685107381)) (node (lf 16040943787) (lf 9002776804577094483994) (lf 16040943787) (lf 16040943787)) (node (lf 3490121) (lf 9076897092324469669996) (lf 3490121) (lf 3490121))) (node (node (lf 163831125213227) (lf 9371783759039157452854) (lf 163831125213227) (lf 163831125213227)) (node (lf 113263121064130) (lf 882790193923571732) (lf 113263121064130) (lf 113263121064130)) (node (lf 68727597867093) (lf 1107975676205875236) (lf 68727597867093) (lf 68727597867093)) (lf 734172510832263184)))) (node (node (node (node (lf 13221798021) (lf 1135014318145765392) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 1125993373518610465) (lf 26941055082509) (lf 26941055082509)) (node (lf 113813212455051) (lf 1125990074983677972) (lf 113813212455051) (lf 113813212455051)) (node (lf 69826975031351) (lf 9076707901557701165092) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1216014783430656015) (lf 878300894926897196) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 7583703057) (lf 639588116256112652) (lf 7583703057) (lf 7583703057)) (node (lf 46734814781461) (lf 1108019656671526932) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549869) (lf 1098971775351799850) (lf 16980549869) (lf 16980549869))) (node (node (lf 117659959279767) (lf 918844286085726280) (lf 117659959279767) (lf 117659959279767)) (node (lf 12416639157) (lf 7748524300655548481548) (lf 12416639157) (lf 12416639157)) (node (lf 1745053) (lf 9002902903167637831702) (lf 1745053) (lf 1745053)) (node (lf 3490079) (lf 9002902928456405270596) (lf 3490079) (lf 3490079))) (node (node (lf 1315079681447624741) (lf 7600878297068635340824) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8523341871) (lf 1062927584633176078) (lf 8523341871) (lf 8523341871)) (node (lf 139104127393965) (lf 8707755000186771390490) (lf 139104127393965) (lf 139104127393965)) (lf 3408225))) (node (node (node (lf 92919001391241) (lf 1135014318682636312) (lf 92919001391241) (lf 92919001391241)) (node (lf 103915460010125) (lf 639585915219591176) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 945849385739436052) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117028513516011702) (lf 7231889380094826070054) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 9346855575561) (lf 918829992434565166) (lf 9346855575561) (lf 9346855575561)) (node (lf 1482805) (lf 1125976880844013580) (lf 1482805) (lf 1482805)) (node (lf 103367511432038389123694614) (lf 738672805616582678) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204511772910) (lf 9224281857446180896810) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 6107389979) (lf 954876383787122766) (lf 6107389979) (lf 6107389979)) (node (lf 67623924949035) (lf 909805195020632078) (lf 67623924949035) (lf 67623924949035)) (node (lf 12987084340326780502048) (lf 9224470997635414523926) (lf 12987084340326780502048) (lf 12987084340326780502048)) (node (lf 3457325) (lf 9224434994127162933316) (lf 3457325) (lf 3457325))) (node (node (lf 1384489) (lf 9297978755151535980574) (lf 1384489) (lf 1384489)) (node (lf 1564857) (lf 9002902898769591320590) (lf 1564857) (lf 1564857)) (node (lf 132507191861423) (lf 9076897047244492931098) (lf 132507191861423) (lf 132507191861423)) (lf 3506545))) (node (node (node (lf 11476885643) (lf 981874339434151964) (lf 11476885643) (lf 11476885643)) (node (lf 61026049810447) (lf 1071931485487005704) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405532717255) (lf 909834881834975252) (lf 131405532717255) (lf 131405532717255)) (node (lf 69827243499579) (lf 8781532975879558823974) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 221205) (lf 963869287243235380) (lf 221205) (lf 221205)) (node (lf 65424767508531) (lf 7748371178268217606156) (lf 65424767508531) (lf 65424767508531)) (node (lf 5973385241) (lf 8707610882799672016918) (lf 5973385241) (lf 5973385241)) (node (lf 3547567) (lf 1107993268392067122) (lf 3547567) (lf 3547567))) (node (node (lf 10537361549) (lf 1135024766928781398) (lf 10537361549) (lf 10537361549)) (node (lf 1126004372998013082) (lf 8781325797102559870990) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16174882985) (lf 7453232287984164061210) (lf 16174882985) (lf 16174882985)) (node (lf 3506497) (lf 9002956974950468698186) (lf 3506497) (lf 3506497))) (node (node (lf 11342766217) (lf 8855274919476792344620) (lf 11342766217) (lf 11342766217)) (node (lf 112713432342661) (lf 891795194289242132) (lf 112713432342661) (lf 112713432342661)) (node (lf 16175194289) (lf 7453250307880231714852) (lf 16175194289) (lf 16175194289)) (lf 3391869))) (node (node (node (lf 112710479126669) (lf 1134996726899245086) (lf 112710479126669) (lf 112710479126669)) (node (lf 131404458746023) (lf 765686706799460360) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436416017) (lf 1071967769371164692) (lf 5436416017) (lf 5436416017)) (node (lf 9372081034555501002938) (lf 9002956955159259398182) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1237015) (lf 1135014320695902262) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 8707628891700623392780) (lf 135802505322663) (lf 135802505322663)) (node (lf 16846119123) (lf 909809593067388950) (lf 16846119123) (lf 16846119123)) (node (lf 3490065) (lf 1071972167417741362) (lf 3490065) (lf 3490065))) (node (node (lf 87421510402190) (lf 7600869285471334072336) (lf 87421510402190) (lf 87421510402190)) (node (lf 12685058221) (lf 7453223274187839537166) (lf 12685058221) (lf 12685058221)) (node (lf 9224444023324234301610) (lf 909811792090644506) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3260747)) (node (node (lf 129204361732267) (lf 9371927876426256826426) (lf 129204361732267) (lf 129204361732267)) (node (lf 40136939708425) (lf 1062934181702746132) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389566517) (lf 7748515306650433257508) (lf 8389566517) (lf 8389566517)) (lf 878294295977984016)))) (node (node (node (node (lf 40133852274697) (lf 810737553325326360) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318390292645) (lf 115457378631730) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634058123378647646346) (lf 891803990382395412) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1684415537855774774) (lf 9002956954059747770404) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 96217938927759) (lf 927836092177694764) (lf 96217938927759) (lf 96217938927759)) (node (lf 16174686383) (lf 738667307118788620) (lf 16174686383) (lf 16174686383)) (node (lf 16443416787) (lf 6125012669280108625942) (lf 16443416787) (lf 16443416787)) (node (lf 1139548161054703804) (lf 7453367404769078444074) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 84628054252200188107194376) (lf 1117002669690388552) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416622761) (lf 8707809035685718540300) (lf 12416622761) (lf 12416622761)) (node (lf 1135026967093543068) (lf 9002920917566147346454) (lf 1135026967093543068) (lf 1135026967093543068)) (node (lf 3211559) (lf 8781560013969997512772) (lf 3211559) (lf 3211559))) (node (node (lf 810740302977712260) (lf 6641602571436743295004) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12819325087) (lf 1125977980355887118) (lf 12819325087) (lf 12819325087)) (node (lf 1135037413930401964) (lf 8707773014585280905242) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3539297))) (node (node (node (lf 756688309946753156) (lf 878297595318222876) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 6936768500368374268044) (lf 7231763262812585050120) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15906480325) (lf 1107978974740693012) (lf 15906480325) (lf 15906480325)) (node (lf 13872528070710259515448) (lf 891803990382493734) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 82209907429036952849072136) (lf 981880387217866798) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 64324987412501) (lf 6272586616372495335436) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116066455) (lf 7748371183765775745046) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204243271870) (lf 9224317886243199926314) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 120409073901723) (lf 1144027568137027662) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916399583387) (lf 1098956382188765198) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990851) (lf 7231862351899992031258) (lf 1990851) (lf 1990851)) (node (lf 3391797) (lf 8781560015069509140550) (lf 3391797) (lf 3391797))) (node (node (lf 31338833174537) (lf 7600842279266732589100) (lf 31338833174537) (lf 31338833174537)) (node (lf 1515697) (lf 8707809036785230168078) (lf 1515697) (lf 1515697)) (node (lf 1144046262788374734) (lf 747687701452734500) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3408249))) (node (node (node (lf 24740957921293) (lf 1135014318951071772) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318524510351) (lf 675614714251886600) (lf 97318524510351) (lf 97318524510351)) (node (lf 130855776895174) (lf 1098986069003108372) (lf 130855776895174) (lf 130855776895174)) (node (lf 1702429936633724986) (lf 7453376409769309945894) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 417815) (lf 1080962877555081268) (lf 417815) (lf 417815)) (node (lf 30239992635415) (lf 9224110704167666089996) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 9224119716864478986262) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 1062958370958917682) (lf 3326217) (lf 3326217))) (node (node (lf 1302559) (lf 1144034163059310682) (lf 1302559) (lf 1302559)) (node (lf 4094124061) (lf 6051225688587089690638) (lf 4094124061) (lf 4094124061)) (node (lf 16107765928) (lf 9002758790178584969242) (lf 16107765928) (lf 16107765928)) (node (lf 3293509) (lf 9003083075740035301450) (lf 3293509) (lf 3293509))) (node (node (lf 12416524453) (lf 8855419034664868462636) (lf 12416524453) (lf 12416524453)) (node (lf 954873085387358340) (lf 1071939182068416532) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16846332147) (lf 9224137738959569895460) (lf 16846332147) (lf 16846332147)) (lf 3506557))) (node (node (node (lf 7526974222789667537028) (lf 837761900606865448) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8781505959783715651750) (lf 945830694041829384) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107603027) (lf 1062964968028782612) (lf 6107603027) (lf 6107603027)) (node (lf 2072701) (lf 9224434977634488516646) (lf 2072701) (lf 2072701))) (node (node (lf 3691241495) (lf 927843788759089210) (lf 3691241495) (lf 3691241495)) (node (lf 1107989974287311014) (lf 909804095509250060) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16846119067) (lf 1098960780235522070) (lf 16846119067) (lf 16846119067)) (node (lf 3424537) (lf 1071986461069115442) (lf 3424537) (lf 3424537))) (node (node (lf 270367) (lf 6715317487938654404632) (lf 270367) (lf 270367)) (node (lf 16980091053) (lf 9224110705267177717774) (lf 16980091053) (lf 16980091053)) (node (lf 68727060930637) (lf 1098962979258777626) (lf 68727060930637) (lf 68727060930637)) (lf 3457357)) (node (node (lf 8633859947400709554314) (lf 8657453076) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490512069) (lf 1125984577425457172) (lf 13490512069) (lf 13490512069)) (node (lf 136905641320629) (lf 9076680879959936892964) (lf 136905641320629) (lf 136905641320629)) (lf 878301992559493136))))))
set_option maxRecDepth 524288 in
private def p39556 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f60c280bca0571b1c81543dd87860f7220ec3c7083907f60c581fc83f7062c0fd448d87921232245c3c909150a56363829487b70f0c1ed43f1878a0fc21f7c3c507dd123e1e4848e89230f242484419878e1062210c3c7084106c60c481b088370f1c20d441f878e107a0d9c189036506d60c481b4835f06240d7419d830e06720cdc187033506860c381a08403062c10042038316080a0ffc18b03fd42ae02690aaa0670f0c8194fc980b63f223f1cd3d20fe32da270c6a109be138433e86ab06561f8c0f787e504261d3e3a783b28eb30ecc3ad8758a17305b405650b788ba0fca85ac04901860202859ccbb1a8242c60b69020a0ff014483f4287895613a47c6428185020ee4143470983161c2239cc7e50e7142be1e19012a0af062c0299056a15b0f1c210813f01653f662f385428ef3197c7ec8778a157062c2b4822f040142a602b826b20fd429e0c5826b0369429605b8096a14700343e350a185a6129c83d46ef8e9a1bba7e5cfcb03551bb63c986eca13f12cc1f547bd8a0610823d4c7a90f791f3e3d487cea13b0fac84dc7630e594266226907aa12f01c4124509587d616a43d28764a127422c1f547bba10e1d923d2c7bb0f494246351865ea11f108c2cc508d89de104a845c76521131a8c843c7bb0f4a16aa842c20d03dd420e0b681168e6b1cd432f874d0fa5420635185aaa0ff05b4059507d8ee616ac3d1c7cb0f4541ee7d581aaa0f3129c1f549a193aa2684030896ea0ef10ac10a8fbc93b7195c4ed4fbd9f7a07ba83ac18101e60c4c08f50738546033a838c5a920df103c836cf910f5541ae15580d08ba31b1c2e845cf851a173a834c1f32021419e1518244a0cb0db43435033802240ca831c5530aaa010a3c8c3cd08de10c21fcc4d3079a0fe238cc18106be04c40a744f182ce13c43c88718a0c306140308152a0bf06041b4805f02a5417636185f90d11416e15e82c3188941661278fc0a0af09ac1015055809a002a829c0f320691bde3db879d0ded02f614b8479017940a6814904d0d1141461e2801108020f72827c36d0d12053c826c7df0e1f1e74387504b8bba150a824c3c50a853dfe1e285e11efd1b5e36b87189f7f3efc2e950478802010a822c33b03dd410e1e283ff07bd410626a8181062a03cc08f86fd029d409e1b68685204e190281fc05b001540f6188818109ba03c408d41c183821c06380872b8f6a1caa81ac18320691d4e1d9811d0ea61bfe3e186fe9fbb3f7404b47438dae1d0a3a0c7e50e811e6e3cd8150a0771f14381c79d0e0540e614685d2a06f0154005502986da054a4d4c5f120511bd61fb89a88da71b4c37a47918dae1e423d7c7af0e271f943895035823e1bf40a947b98f961ee2035c06b0015067e0c3819ea06710141ee470980a6002a37cc6d70df11bf638487d90df91ece36987b2a063004c005502f80b2002a816c75d0ec140ae14b84790ba540a61b38688a04f1efc3ebc7d90fad1d7e3c9875ea04b17842a147058dae1c1201ac0350015408e7e187bea04301440a44fa982da050a3e3c04b00151c76013871d0db31f1c36c47278e4e3ea41f4501f89760fca80ec0510015406e1cf813d02f54036804900c87e70f141f95019801640141e184068e7f012c04046a98d82195c29b86a920061e52367c3c909850b16367873f05891f061d987c10ea5405e1b9901587360f024c0c08f011a2602809c5df0a85404614c824487ab0f542034fb984a23ee21f0c3c30a1614341f04415882a1182807c9850116263a3a8c751076540360da81e4a0170f0c1ef5009830e06240f2500787860f82802c3c500151f0632186d18da21f023cdc5370e121f643cb414d9fde053236ac6d50f3614da801c7e50fc5400671184eb1c313ffe19c8aec9ffb0ce47454ffb8aca167a7fcc5650b393fde2ac86089feb178c2a14ff38ae6150a7f8c5650a853fbe38783b30daa1d5a7f6ce930a8a3a5a7f5ce491fd315147224fe787360d327f2ce310a8a38a27f1cc390a8a30f27f0c5451c213f7e2078f9303dd3f7620786e98dd21f2c3b94fdb8786150a7ecc7930fa13f5e2a28b029fab02647e9c6eb0ec93f467bb87729f9f15d42a14fc586da3f127e6c56f0a853f2e04c87210dd71eec3754fc9878e15d421047458fca1d127e3c56b0a851b2e37586cb0e42069a356c6c10a561ab27e2c6c30766054c3a88fc38fb21c227e0c6c70ba23efe1d987b30f6a1d523e6c7bb0f991e1e3f287868f031f943c04fbd9f2610427ddc6c903d93ee63648fb49f6f3e8c1f347698f261da27dac25103e11c6e38d871c9f6701247cc46cd8d9a1cd27d8c4131f5f3e4c0f84f899f120f9a7d6c6cd0e4d3eae39383eb1f531b343b54fa78f961ba27d2c4bb022d3e8e3b487930e493e863b984128eeb1eec3ba47858f261e127cfc3ff0ab53e7612981ec9f3709640d54f99802a002a39dcf770e751c6e3e3871a8dc31f1c370473d8f521cf27cbc0c3009202ba7cacf9108253e4e3998f918f261de27c7c44b1f1b104c7c5c3eb1f131d8c3b9475d8f8e1d7238fc2531ee61b2639686c90e3e069a034c21b0856052c0344f878092002a3b1c7cb0ec51cbe3dd872e9f0b3dec0f84f838d921c7c0d54f818a7614e47bfc4bb09213df61298f731ef706ac7bcc72d1eef1f2c38f4f7588960faa7b9c25303e10a5623a82950ba1) (ReplayFast.packedGroup 6 0x44da89cc5e7227244ec6fe513d8bce44ee27b849f091d44e62f383c50ad6150c00190fb87fe43ea89bc4f7091d13c629284f08fc712843f1513380ee44cc6fb5135a15e151470f513380ee38742b583c50a8a387c80983ff000644c6251900aa25f1284803512d89be129c864512b81e2047a894c1e30c99449e1fa83dca24b0ffc891c01507b94476250848ca193179c24840778a8e01da55cc1d5036101de2a4807721911c5e0ea82ef03650b660aa814080ef2ae416c871700ee432e225840f0ee63e663b18f7480ef01dc2a48717223a441a16ccab900ee152438b911d094e12ac25790cb01ca06242048d411f32085489181ed22321ccc224844f1f222dd4208908320fe0b64177826321b1448e2d1824b04ae44245ba4ab9a24610ac03b85490e2e44742d1818908124494399858903da092c12b80e50312039c0708ab91a793e661e18f989573419454a9109157144961e1876901ca3dd47cccad31f323502891c42b00ee152438b911d078606242558ad3002a1f1c0728d40a23b168c2bc83ff22020fbc2538449223a103c3b987b92232092c0d881b503a20b4c890c61d0c7a447e2ed855aa23b108c21583dd002a036c54f511387720efc13281d1060206ba38bc0770a9215140c487170ad64332887c56b215d44362a28e0aa1ff0994859c1d103611e160ab81428afb039c298c0db1885120e376873280ef14c403b81e721fe15248868253221e444c24180e50afa1cb43998f771f22103c20884490896113c6a08b750e96014465d82d902da41fc1a480ad053a09fa2bec25303da15f4838844b220d120e1298423085616242bd81ed0e5a1ccc3d187850b52112c2058ad32166120a889d10f2225446e202900aa22712ac883510f84a6443c88991152233103c838877b0afa445e36681eca22b0ffc8565113884616242bd81ed0e5a1ccc3d187850b52102c241849322230ffc1ed467987fe0fba33bc6790a7219da887c4a7220144362a490cca213117c83f50c784ae07b2861c011201542ce24987e3802a401a3a5c2e703551c5e85780e71bd901de03b85318a92151c86442d989be13ac85942138e2e0eca104c4df082501de87f853101c2085410491090a92441c2c48f8b05b2039c5b88cb7159e012400a80e51a7a05b410981f10e5a1ccc3b18f9107d20fac20883f50892137c1ee80ad00ee050a109c0e51a7a3e2c5b8832b09fe084a16ccf8b0496039c5b88cb7159e005416c876307d20fd487d42d98ee6103c072844905b114c687f820922121524070856b08f6184c3a5872d0ec63ddc3dc80e5220e0fac224844d0a62092c0d582d305c22dc465b8d3d0e9f130484145318b8e1a8430f82e10a611d2e0f781ed0496094488380e50656039c5b88cb71a7a084c83f84df08923e323a2c7630f72431c1f545318fc62dc216cd07f1a79084e65b90b11a7908262a4856b0c9e0ffc1f780e5089211748868251218607c40f682090426162420787731f4e3ddc04b8099035606141c882e105ce0b6419e874b0e8a1c5c3a7853102cd430e1e187331f22103c2a2842308560f74001801521862af2886c0e716e1442e12881aaa213129c88084ab0a92441e0738de2a20b3dec0f6510381b62a92880c3ff07e143fe2a480e71b7d43f62a28dcca1f7402c87cc51307b943de2a490f58a8e3702879c72f03d91fa612881ec8d571fa435550f181ce43be06d8c4ca1db06dc0ce50eb9e2e26045d550e9a1b243727c5c44d1f16103a873c77b081d439602890e382da02aa870c1b5036205c486fc319060143661a190d8a1bb177c2b5867d0cf61acc34783c0a1b70b1c0e4819ea1b30d241e050d78f7e1f5c34250d584ca434e0e381b0a1a3110480350cf816e019a866c0e71bd5432e25584af197543260738de0a18f1124862c61f0d42171a861d0af1f322b6a860c4a7217f11241f950bd8dca1cca7ccc04b1f3142ee13c81b0a15b11241f750758bbe1a3433d5065809600541e1800a89c315ac1e2902685af193c30e861905ba0b5c27047e98daa1fa2829d07f2162092c19581f0a09f005c8035047878a26a60c389a8a073005c0d05029881e0fd421183dca04f061c809500f878a1f1a7e2c42b081d26a600987c6930311341f544f182fe13c20a6c18102991aa61c686a88fcb016485647d98d86409a3e5c18120511f0e26b90528f7b060482747b59302403a3d0c1811f891e7e02c87bc8f3b135c83a45cf8d8e173a1fcc46f07f11e6600890468f271b0c832476f8d8a26a23adc6c72071191636286448c871b14321463f8d8a18fa0a8c18102a1053e0c0814e82a706040a946ab8d821aaa05cc185017102ee0c280ba8c831b1432040c1830a03022e6c6c70b99172e36385ca8ba71b1c2e9411f8306047a08dc183023504760c1811c8d0b1b0c34246898d861a22341c6c30d051a1e36186868e231d6c388474d8f3a1dba38bc79d0e2d1b9e3a686e68dbf1d3436f46e58f261b9236ec7930db91dfe3da877e8e6f1ed439b47898f861e223b6c7c30ed91e3e3ec878e8efb1f643be47478fb21d1a3c6c7e50f191b6e3e586da8aa31e842a845378f3e14da3cbc7990a6d1e563cb85368eaf1e5429b43b38eae0eca3aac75507653ece1e18fb282cf05fc0b3416982fe05a205fc185017d05ae0bf816a87bf005c1ef506986e241a282ec36720b9)) (q (ReplayFast.packedGroup 6 0x15f25e0c42b084e2bea16bc4951851031606282d722a2031416b8077049643e473a825117823bdc00b83c3030e038c80e8da4a0f3349c06a8c809e930c840924a15854a176a16bc24b05ae094450a85471e2b3b3c6ccc0d918b12ed60098b0095cf03645564a158ad601dc0c383c3002e42bc2a28bc31df2038c80e8da685af01dc87c82d70e9f151c72942d780ee43e42b58187215e151473b42ad8ad601dc0c390af0a8a3d22062c077049643e48908187018a0ab425582d70e9e44fa509c7a90e451d3e3a780e701ca35f23a7c077002e0f0c0c3901d01ce2e6216bc2511f16151c072842b1cae35748328ae6855b399412882ad0a8e3c52156cbb500ee005c1e18187203a03946cc40c580ee15148af80e7018a151c0728d72818b01dc2a3854522b2092c89084ab22be43e416b8a1301ce184c50a8ed5018a0b4c173874f19e503160c3856b2026184c3a28773055a061c2b59013000a103c209842b09be031457d4a1581ce2e3a509c54700ee43e40738e3c85af12ac2b58077030e0944226824d130228545098e5901ca1d943b385df2026355439787750f5200142098e3d09be0b5c83c863d03b6458e2eb855ca2bf092c87c856b030e42bc8af916322cb039c0728d7ea2c7005c1e1818701ce458680e8b9aa2bf09448aec0e71c9145662a285470ad644848ac915a855b112483f8303099623c2062d07903b6175c06282310559456e0738ecaa2b301dc0c390af22af039c7714d179a2e03546365155971e0fdc51e51538da219128a6c4ab07d1448603b9121229a43a48a8c5471e51453603b84e121d2452e2a385451e55448603b912121d244fe2a380db18b9448603b84e121d2445e2a38545222b039c76a50f9839a06c2874c3c5002e0ffc87c83dea0f343a47ccc1df16eb0b1c0cf4a9581ce38fa477c0131f0d19b607380db1835187610a8066860b0784201855e80ef15242a391390a8a445403b8549060a1874336857a8fc7445c3bd461d860a152403b91150496094c12b87e30a8a179c54a821516ea1874336c44b2292382a30ec5a30812103c7ef87730ec61ee47cc861d213e19b42508cc5221223ba336c5e7091a129c7ba461d8312179c1e48e0b094206d42a1848f091a0b4c33684a70c3a18f43044f998bce2df4250848f0a0a452a5bacdc31b9a112c250840f091a1dcc2538f98952b179c890818916ea112c20787730ec62a547d98adb094241e42464a95952a2df400a84a107ce0fd4805512196de2b2c6e68fb30942450a3f1c545084610ac89081890fc63ecc2f3913b15b51f8e54a87e316f9448656587e31b99447e20785830b512dd65ba8fb315a5445688a80770a92151c2a2913d1bf944561829115227e01dc18285a30af2184c12581b1036a0b4c88f83ff220219e40e884a70892103c3b987b92241447e2bc842307fe44041ed84850cf2179c24790c909420fb48a081d1223d44fe03b8549060a151c89f8dc104a615ec224901f19720354603513f8a8a01dc2a48305227e37348a4c4a1229144fe1299115a22a15ea03bc54900ee379c88cc0d9181915ee88c857b0b1216a40f691338d9a1eb2896c44b225a3dd2182c549060a151c6fd8549060a44cc2f38545227d430e20290c2810f12ec0434305a266179c1e4830503123f1a8a5cb5f066a2dc2043c4f72191020e0438001010545262f39136a28f19d41d386bea2830c7432651358102452c03f5133860a01dc2a48e1d2266151c6fb51338ad6062403b9134898f113435943058a9244cc8a485470a8a0c142f384c72281450e2f39146898f151c26391399bc2414e06c8c06898f179c1e4856b0a86000c2a284c705c237b4814c4a12289131e2a385450ad6131c82985e722721d943b3876b0e5e1ea47d690290356129c125861f0d42171c224840f0826162426f914303dd44e62f3914d0822137c2479139094237b28a6c5e7079215ac2a18003084645341ee51398bce123c25090c581b2304a829c5e7079215ac2a180030ee61d8c81484a707d21d141fa82e11bc244e46f650298bce1234864850511de12846f08b7981c634fa477cded0c07038c6a544c78ad6179c6f98e0b0942451c7ed43058a8a151c8a491330a9201dc70e8df71c0a387c2b58de705c2180c18287650ece1dac39787a91f5a06ac1259029081e1044224915121890c1603b8549229238742a38df7226638142a28e1f0c0615ac6f382e10bbe3f6c00186b3089211345bc83050e5a3ddc3a281ab0966038c1258cbf20fe3512182c0770a9244cc70291490a8e37dc2a28e1f0bbe38742b58fdb0006180c359844d16f211246f382e10c2640a420884df22a2038c6a29053098e23bc181c305076e0c0a8a8c4df089a2de422484b3197e414c0718d44a053177c2b58fdb0006108c25190068d6740a41f346038ad6379c17085df1fb6000c30987730ec63ddc3a281ab0352129c259824b04a206dc65f8b7901c63514841907f02da112408883e706360fd417f900b0ac21acc1a486030ce9453e26f842308211d167bb8745035545362f383f507d2129c24e848ca2970df4120474584961d128a4c5491b9643d403b8dc70ad6179c1e485451b9a12842a1914780064516803850d091d450e195867ca25b44b420951338a8e152489951398942402a899d1330bce151489c91419bf644fe715913b8942) (q (ReplayFast.packedGroup 6 0x67291bc00f03ba067a91ac2270026465c18f81a0a46702dc013523184f206d2917c19d06ee067a916c1cd036548ae2b48225077a0ed40fe82010002014c0ce81cd050948a602d841c97832f0457f522786f20212912c6a10cf9488e192810ea41f014c135856f241e415a910c5012191487e101837103fd4876246850b0921486e0eb81b0a433113c2095217845a48561a08200a4270bc41e0520d83624834101521180b615d48ce920f836248360ff920b87360c648fe5209840647f40ff5207874a04340be5205889e480e20986e9013148060268248a03715bc1369201073e406c0be81ff036a06c417791fca40315bc13686e304060e9402b817aa33f15d48cf51ff889202d405751fd85420dc41e051fb89de197a8fcc1cd0ac147de13580aaa3eb166c28c859c8dc709b40da46db8db61b8a8f9c501083d47c6213840ea12f0a8c84b51a581a6033414e91a4a3df18ac8a051ed8ad6404a8f5c0f109a2046a8f4c0630b1641360a8904d0d0d479e08381248c630e9c31886baa2d310d48b451e5865204a28f1c2ab01a547862c885b10bb5477e25f83f2a3bb1bf408d50bd842a187485e81eca3b714042f3848ea247110c89151d9809a07fc1ce8200a3af17542ad86050b3547562ea91d3075616fa8e9c5d50b8547462868513091d473e042807f054603428e6c5d50b39472e0ea835785e206ca1aac33706762fb2168c355076a0d5a167c2d107760b3a8e4c22303fd471e0ff81b1036a088c8e2c3190781470e30b85aaa38311642105055842a07b24cec18b20a925fe4ce80fb12fd46fe2f38ff2a37b178c7f951bb842a3f7a8dcc0c3008146de2b9834b040102f60a880bd0da61c328dac017033946ce0068588a3630cec0f851af87ea0f9a85cc051217145de2b99176a35b12ec24851ab89de0cec7d851a9842a1f8a8d3c04d010142d600690b4a34b014c0ff51a380b2140c20f51a1890602628cfc05b0401467602d8202a3370fd48ccc44d1f11465e1138013033946561b6879b80c21e6a8c8c00f23213fce0c58ff2a3270b8483d518fa31e166a7d7cfaf081d46460e5819ca31f081421187e2a31b0d2c855518b8ac6150a3f1c7e3081d46262b487448e6b1cd40f851878f9e1cc28c2c3010365460e12c81a6a303062c2b48542a2ff15a4117804d03fd45f61e281890a8540c60c39030a2f700bc06951798fae1e527cac051028201bc055461b9f2a1cca2f6c5ed0c3545de02b834b040545d62258f899f12103a8b9c1891f6545c60e581b0a2df1594813516d8ace013c21e841ca2d7158c2df51698ace10728b3c5bd0d7d458600b83dca2bf0a7c2ed515d875205ea8adc03d064a04a28acc5e70a0a123a2bec3f50abd031606285470afa3c528abcd8922a3038c76748ef830e23ba8a6c0db17dd15f6062857ca2770a740695117816a019a2bdc44b081d03160628077002e452488b90e922764534071857a9f77094c7dd457b9c86094c2bd844b1db945366ac914b1b2944ee03b80c5222e44ea8a5c253089615ea89dd0e9002e452487683c3030e44ec129857b089640745d8513b830e40745c1511780ee005c8a49117227545260e6913fa1f206cc0ce819f22430a6418b83a3224144ee03b80c501ce43a489d82530af6112c0728d74a27703946a9511780ee031487480170786061c073901d21da2e44225857b0496094c87c8b80a22b0e8c18050f18dce1dea876c44f04ae15ea86ec129021d2c4e3eb8750818b01dc86e80c5002e151c5e48ed2818b2c4c86e80c50a8e151476985e722763c1a7a8cfd1081d2c4e86e854716262f22592c0e31b192c4e86e80c500ee038c1ef8545030e2c4c8a48b249793036462e4b259ea236d428284e121922f242538f8a962715142a38187084610ac592912f16250f7e1e483ff093a0f7a589cb130b123632875c49309192c9659285891b69437606285e7079201dc0c38fc69787179c1e48744976b129c3a7c50521911d160c385428c7b0814876461988920faa2c4c3c90f8d13861e4901c818b13840628ef701b23202156c37705320f02062c4e1018a01dc30c82ad0a8e452c3a287250e423e4439781ed03e2081410a8589065618f420881df03b6445a3a2c1ab05c23b3a31ec19d00262b9c5da42ad80ee15ac0c383c3002e42bc87482ad0a8a3be417080e30356369c39287691f22131c80e8bc28c3315ac27080770c321d3c87f90f904ee44fc8a546198ad6138403b81870a8a42bc73b81cd21aa005c0ce819f036206cc1bb8277062e0f02270d0f1018a01dc0c3856b09c245448ab85470a8a186400290132229186603b85450a8e12ac1f18619036e077c0ed81a70e4a1c843b48f910e5e03940f681f10b120cac20884df21ba43ac6c790b11a1e035462f4619895615ac0ce819f040a0ddc0f6872d0ec61ee43a2914d13020fac17083f5089215842af863d0646175c30c86a10b8e2e3c13d83c0a2af01dc255856b030e0f0c00b80e5215e15140738d7f22ae1cb40f6821520ca2c1a8abc763130245828a8c4e1018a15f403b856b030e42bc2a29151039a45728a8c0170956067410281ed0e5a1d8c4c080e71c922e6c13c90f889c34544270854722b5445e26f90dc89c301dc2709116a2a301dc2b58187215e43a42a29156a27f07340c39013000a067c0ce90db22430ddc1e0457d8a8e) (ReplayFast.packedGroup 6 0x3d1a9c6c50725c94e2e283841ea713113c8385387818601fa9c2c4fb270710ec20f5381874609f29bfc45924914df631b83a70d794dee17192e680d310ac03490f108213e362268f8c8e73075c85d425b8e72096a9bcc33703e14dde10a81eea6eb0b0c780478d8f1a1a1a9b9c15d06e64dc61be82008fcb4af4139845b0fc94dae24b936aa6df125c24a8c8aa6c70fd49b1536d857a0aec61e478d8faa1e34279536b892a30f29b4cfd507cd4d9e2838420a6cb0aec61c5363816a010a9b0c25708a242529afc6eb01314d767558d93066a3b629adc0c300f94d6617881b4a6af0fdc1f3535589363d9a9a9c125007d4d4614e83c0a69f12ac1f5534d80fa146c040534b89760fc29a4c37704814d1e1de837906ee4d16068807ca68707441e0534186ee0dbc8cf533f894e18da99ec6bf0ce946161dc83bf03a2461299dc3ab0c694ce613481b4a66f0fdc1f450df836a437c0d8533587364cd2911c2ef244606ca99ac39d03694cce0e981b2a66301fc1be80809323048c4c8532f875205f2996c29d01a14c969928b3f05762e6a995c371010548560269214964f037c06c8b26847b0eac35e4235847a08d41e0532981b62cc2993c0db01ce2cc2992c2bd05862cc2991c45708424c86286841c9ee70cec7b9531f8a16144c20f51f3a54a47ca98ec40307e14c6e25f83f0a42b08ac90a53198a1a108297ac22104c207fa8e3c569238d1d4e0c187529f7f06147df526b830a4bd2382c1830e0949161cd8300a3af158c8eb478580961e12354c5230d510e5e1848396a2e345c493541f983f2491291fc05b247d48f61ce923ca41b48340da47cb86da1f2a88ec5e122394a0e18c9282a557061c95553178ad63fd28f5c30f23d5469696091a4a3d30dac8f45211a42206d28dcc00d23711ef636187bc9f9f062c7e7464389ba190a95fc567257d49f6293927ca4f3137493c51d38ac6474a8f3c31b23cd483e9079230a3c30a648f051d58ac6475290bc573242d47ce2b891f2a3ef014c8fb479f87921e7a985c57526151be61d086f8a5870e9496152bd80a64af298ac3ad0d754c4e1d6817ca36f015c8db5311865204928cec57523393f3e1e38fcea61f137c2538490a61b06740008200a617016c20f53098baa1572983c2c9033548562b99214a60b114412c907aa6071e94390530185f606d297fc29904f94bf619082cc8df7060c18787508ba3004c11d819c851b0a342e841ad85360e8c0d6827c89a30efc1de82ca872f0e5c26880fd0c2e069408e82ed0e821bea37cc6710d79190e18a8642803f007c23b86f90a6d1d4e26e83150ea54bee2a784309f7f0a5c23c8fbea5f31af435d92f78ac6412a97ac293003a0c4c395c7550e560712979c04f083d459e33d86770bc6459a978c5650baa150c97586610b314bbe3308fdaa5db1aec975c5630baa1702974c5e509721242951c45b25454b9e351861ea5cb159c027843d083d4b8e25092e18bc2123a96fc1e103394b76323855aa5b7191c2ae52d984a21f8a3e0c44f04ae1f8a382c31509ba1f0237cc7050df24b6286bd0d70c894b6608f814b01811e263cb878909694b5e2b7904aa5ab0ce4277908d0d461de2969c0d701ca3032968c29904914b3e2869074a59b4b3460984971bf94b3624a8499180d4b2e1908128a59309ac0d852c78ade170a962c2570b514b0e0868178a45315d491452c18546034a95fc435083d4af62b7827304054aee17d9230a407113c12c9202a5730ddc16552b786fe4ad614c823ea567178c2b2867ca34346840f852b18aca177c345867aa55f0f242f08744a55b012c04252ab8316090c44e4fa980023ea2954c26f04be0f02868c01521a14a9e30483230c1d4a962f391d0a54715b42104f87801a3e1a950c5df1fe54a7e1ff855ea53b07342af5127a24e0f9a94dc76907cd46be3b491aea533191c30552978bca150a94ac52f073205a2949c36d0d094a4618f831703654a3e29c837706f6167a946c01304760682945c051251305b485892878a220502942c40307dd17fe2ae83230bfe0b32123d073007d090e12183bd048d4a0e18b819ea5030a5c23c85d0a4ff0f141e385b308bd49f6296852b10e20eb44ac439587920f14260416b81160e540b5527b878a0f1c2305279862a190211bc23904660f02118c231046e0f0293bc05508b2107293ac3f30b8617142b58630a4e715b422d841ca4e30bd40da526ba1aa032a8b8c00f039646448b890d5033e09dc93582aca243072c00790f9033e464489081b2a4df025c375926d8eca0f9a935c00f24d60c840cf526b819e00fa0fbc1f7033549869309269a4d2113c2288edaa4d33bb42268ee0a4cf0eb40bd5265833206c2922c1f504ba07cc92252638402080c112821f04d20f02930cb991722112c5c941f5839a00040ce81f521f1497e0e6831d036549760f990f8a48b07340ff8201245a066c1348317248949661139258a4b708a42ce525983fe08048ec923ca4af0a7405180cea4ab0a7c2cd5253802e016c2ba923b03420674100836f247d49461d386baa49f0e8435d524d80b615d4925c017200e142c20f52498aea48a42868fc8a48f08a42cf523d8026089c8cb9235247a0682922c36f078148f61b7923ca48715bc0ff52418696051a91fc575233e07fc1ce923d85360f0291dc1a1063e067291cc00f03ba)))) (q (q (ReplayFast.packedGroup 6 0xd4e1d08352a9ef06cc14d81b4a9eb15948a354f3839e098c0d8469f8d3e143c14854f1873a49c2a77c2a701a553b619d83371a7953ae1da82caa9d30e9408a817693ab0da41af89d4a9cf111ca72c5190b3540be1e3902e89e7102c3ca878f09e511561f28454a9c7013c00554e18a76146c2cf48219042208c0055351881613ca8a9c00f033941ce1be823e945b0e8c9a8486b90d221ac0054a2b80ea41ca514d1530fb5280e1be81fa940328045148a03093628b2500d4e11402126451554e1892a125c50254df809a089c0fd54dd843e07640ce54db868a080a39bc3790595173e25e874e8523127c970421d85221cdc3d9821d04a6173a80ac3172029536612981a6a1a7098c86954d78a164ac23d3d0810d461e9aa6ac27724e1534e17d81b2a0d308dc83454d184ca07440d7548f84e2523a800d001299f533c27584ed1e49533e79784ef1e3540066c98d8909d2361a738ce6b1a9e35142748d429cd7400427784ed1c1d355e6ab8e7b1ab213bc7354d579ce213b42748d569ce339c46b154cd8b6e457a923c569248d532e02d857503fd1e9e32f87cf0f4d5316a628508a9030974a4054c98ee6531e3d190808e931ecc3a4537180ae4dc40a042d785ae394c72c849918390b5ea6382d71845531e24d84971ced53162869228a9870a8c03a8248a903071ca4054c182f202aaa5fc2490ad2080aa40c21f290152f615580cea9770e8c14f83c0a3c307340cd91e121f152e62ea85150b3152de0738e34a96b10a420854b3831238d406c8c18a9630c5c18e860aa95f0b441a7839f028552b61b782ca9c770ce471d54ab84a2095c73a54a98312002a9c8c4952721526e14c949aa94f094412c8e94a94b096485254a380b2016c69d53b780a24eda9c1c04b2705515e0099456a7e301649f84fbf8d8e3efa82bc05320ad518e0269462a94306247fa549f8312412a7e6c18b1f9919be2b3866ea7430f1c9d053ab809a4eaa3f2c56d0fc91f2e36187caa6b3014c9ac53b180964ec28dfc3c9237d46ce0c491b2a5eb013497a538b80b24e2a9b3c05926cd50e602b9438a93b00340618042803f061400f549b82920ea414254998132137c195815f0291525e26f8148a70713f49c1503f878e062c81f5495809e4c8aa49c26d036152462a38e06a79b0f1c9e6548f84c20f02a46c5df0aca45f29d2c0532749522e1b8834ca807062ca0154898d1619caa38cb2b001e28da9acc26b26b251c2a43c45707e552162018560a90707342e85343a59251540ea9342a903066c932819ca8ff131498e547d878e06242b89012a8f7075c0d950578ae6415a92cc04d24b151e60f0800f033d51de20193d8a8eb014c1005473800a4522a38d2c904d6515490452d783164b5a0b0c16110e951be11484390b3949de02a9276a8db062481bc3c7206d51ae22c83f2a83350642be4ffb8d163feaa34c2e12215519e2ea855aa8cb153474b54638ae64962a10c57128415186114945f8d16166aa10c5df284115f63b18f7707ce15f40d3505784d6415c96481ff068e07548fe540d8bbe50329c5c57127154d9e2b89366a8bb08a48db545b85ce442aa2cc5750ace3a4aa2bc19f03420724118545585ee09d40da54538d821b0c32d54518ada412aa27c7d70d114a662ee9298a89b159c825544b8a8e3b02a13c575045e509aa24c5dd0c8e1822a23c5471dbd51160f085d09d6f13ac75b54438d161662a20c54f0a96352aa1fc54f1bc950f62a39432a877152c6f654398ad208b419f8200a86f152c2a78deca86b152c62754338a963c02a18c54f1bd150bea1785650ace3bcaa17cf050ae23baaa16ca1325cd4fc62b393f0a8571a8c39a54298baa157a85fd0bf2101508634594208afb06dc2be5427887a167a337c22f21564b9421e866f0b3d50961d686bea847152c6e65421a63e183aa0fc6990c2150762a58e2ea363095c8d8541b8b3a50662e485a8a82f152c60954158aca404aa09c2050b395046339867b07420d329d4c68b27524ac2a07cf771f355036345860ea8170b847cd54098a8e31d2a03c5570b4150160e6819ca633177498c54038ad2412aa00c22903394ffe2a58e14932303dc00d811913212df62a58b7ca7fb152c71853fb8a963ad29fcc50f0b314fde2a58c82a7eb0ce476153f384ae07c29f8c43927df13f420f4bc78a962f1a9f6c54b1ec54fae2a58c98a7d3152c64553e78a9634a29f2c5470a9634b29f1c54b1a6d4f862a58cec99b7152c66d53df887213f49854e7189d639c233fc67f0b354f761519348a1e7094c8794fd98ad63f6298cc64727764c629edd37d0c654f6632392dd27af158415485daa7ab457c2ae53d38f524b9a9e8c26d0ade48329e7c5dd26314f362b88ff4a633191c306527788b24c6493b53cb82ae473a9e4c44923bd4f1e12981ed0c7a069a9e2c22703414f0e3238632a78315cc10153bf89de10429dec60d2777145430553b98d1a182a9dbc3c125524ed61a281faa76713f420d53b1867e08ac0fd53afa45e0b329d6c4a725cd4eae2b79258a75319cc9d3c3a10d7d49d622e827924ea48c29d2c26b24194e162b89384a64715b499153a3866a0ce46ef53a18ae23f629cfc2bf1c154e761d585bd0d794e6e1779332a733096404c539786de0b329cac2e718a14e4e10781eca723126c61b538fa6824a441654f47889e) (q (ReplayFast.packedGroup 6 0x1c16563820f157d0e1e01e9008803b000c00380850a7a107c8038541091e062c1db83bf060e0c7c1908317069e051c00e88a71062250c495885701e6018c5558aaf084e2a9a00ec003000e02140c481871ce2355c00e883b10b620e440c8843108a1b1414781bd070e0d7438282e70ea50076001900720020074069801b0f861fac3fa892f1052275447d813120811fd60318429085a20740798c748fd7228403189268f87495c3e189030262151c56347c38006001c0798497104204c4562401d8312355c0c38e71000600fc00e87f9100e202c3f587f506d2018c0de87c2803b000c80390010312355c0c38e7124f2495c40d89031056221c098801d1461206e0798497103606f451a527980be018444e525795562adc2778a9c9cd7061c0c595871cd6146428e869727b939ae1bb81830a82061c30ac60906460b2a2c2c53d030e062c30a8242830714f40c3818b0a26145492b858500ba060c12183770c2b1664152823e8b0b1614285957b24ae145c28a85130a7a001c98f8003030e062cabe95870b3e16642f5860725720ddc15283b7060e0c7c1908317047e01fc30a885710ba206442d958109ba28a434146158bd61504003853d03160604ac48615126225744b086c509ba39ac1a6834f0256050c32795850ce539ae47a888f12ba06040c480070a7a061c83a8147122239ac7388d5706be0e1c0a881b91fdd18562f5853d03160db434487db0fbe1b44387815102560d3483a8e6b11e6256c93c86130c2a1aec4af4e6b830e39aca67c54f299d56260018007031620c441a836d0d121f7c3878151025604c41a688208b0b145c2898187031615e42c293dda7ba090aac3c187059d5616279893d2b0702842d9846289e7148423484f2ab03062c3278655069e2112abfc189031616dc13f557d8a2e144cabe93dd8006001c0c3818b00fe4f74042557d8a1655acabdc18705220b3a92bc18709460b3a0c1c1830a2e20ec289889d00c21fe42c2850b114e14f428a859f0006001c0428189031655ec214840b1caa3a8c44f9257112609445d380a110ca050c0978d8aaaf7061c29e8007263e1454289859f0b0a060c44e8ac32af3153c78e458583061454289889d0b0a22baabbc5491be9060e0c38183059d55d66ee854b1ba555ce2a38ad0aae3061c0c58ac3041a55be75984291d452b0e6fc84291c210b962a78ea2852f153459041838a7a1454289859f0006001c28b80850a164c7c3038297093e2b0c0c1836f20ea051c172956f12622574488806302622b1aab7c187031655ac031892b11f639c432a90d7841a3b0a172c007028e061c42b8e7105bb153c80041839586181c2f5853d0a2a144c2cf85170312061c1658307063e0c8418b90d710ba216c41c881910861b0c1b58689051e060c3ed87e10eb21b4493c82e505ba391286bcac3093e181c14b85eb0a7a1454289859f0006001c28b80850a160da4ab7956b00c624ac86b892eaadf061c498806320472c442a78ad89587181c14b85eb0a2a144c00180070a2e02140c3818b2ada0da4ab7893112c2018c561836f05960edc1838321069a20d409584dd02a2408c3224ac38a1614544ae85131262127c28b853d000e4c7c83a8147122240040988427158555be28985150a2e55b41b4849f0c0e17ac29e8003000e0214285931f030e162c495892f21ae0dbc83a814711f639c432a813104362b2286bc18703160b2c1db8307064220a426e90d70c9e19541a788fa89a3061c268556d90ba162c426556b963e039c58142978a82000c25190070a32182205fc297017d55a61de83bf0599559e00480071f8d54f6088953d022d55960b68110aac7309406c8e44aac3050c1b9834eaa3712ec90e463985f612fc31c539da4f6474a9b8c33f26e118e61f983f1036a06cc2ac951b273a18e2a64c22104ba07ea39dc44f2992104a39ac6a30676094c39a41d385c206ac39d82b4839f073c0e983c0aabf557c54282c31495557e15e82bb14b1555600090fb0a9a153c6c795550bc245346c455558a9e55746c4921d09765552aaec54f2299556e16992e6aab31a5c30755578bc240a2aaacca501aa2fbaaa9c3c90bce3fc2035c3c5001a061c96f81e100d6554620180429a87367c2a48d42aa9f153c750554d9b560cdc6bc51a184a24682aa5c5471b5d55262a78d66a337401c80584232335551e7d581a6a54710d4888470180aa4a8a0e2c30901fa007408d87010389551603c92c0aa87005c0ce91610b2a157aa09c7a50e5e114412b92c503da1724a0954078a2a501aaa0c4ab1f1554fe0b69083022254f618d8128880310049a5553b8aca5282a9cc623098954de25c874eaa6b004481b5533889a103aa98c3c3262d54be225908caa5b10d42b38598aa5713a420855299f2215ea96fc00f25bd007e26d801ea4e701549395527894e18eaa92c5390b3d548e2b3859eaa4309b4921551f841a07b2a8ec5e11f9d546e2f18636aa33062c2b78fda8e4f1c9c0d55517841a3f7aa83d5071f69545621a83dc87b30f64247551383123f6a365c6cb012d54460de81a6a6370ffc98d550f8c6a16b42ad51a9885609448d4550d889e095c840550ba6120912a84c7e92a0f3de488555058ac61d12a81c4df243154062b28fda8c37186c0f654ff800600142a154fd84a2069aa7dc3f71f1153e6129844b0fc5) (ReplayFast.packedGroup 6 0x1c1410a8d3a896b061c0c58e71041a160221dc9090006001c29e84ef09da052c097886b24ce02842108c7286d31cdc04f850d03d20aac077832f042e0dac00381470a824744001853d030e0da421d8909108a017c0a5812f100221ac93384b5014208342108e70887707a40038737013e1434155814701de0da402e8187031610ec6ef821b1b4210fc2a78eaa86d7001c0a3886112be2454098865506d1085e1978737013e143415582170ca61944484421783d20cbc1b586c301de001c39b809f0a1a0aac0a3854123a200740c195870bd639ac0c386850fc20da410b8909108a052c25a8215041a39c421c8e28896b062c620421780ba1504304853d030e062c1c6843b2966285c6ef8217043604dc3ac8da10376166c2aa888a8877061c10683351be10da60c3818b06d10cbe07780070e6e027c28682ab028e07a400e818703162174488895d02620cbc4b1865706d335c41068d4e865f00740c1894d013e14344ae80070e6e0aac0a3854123a2244442e81310fea11f44aa95870c120c8c0c3862729d61aea077c0070e6e027c28682ab028e07a42a091d1003a060cac3860901de21744a6891112ba0da409881510fea12d438384e308fa195c389895512c6189c26286bb262a03dc1c2816710ed03be39b809f0a1a0aac0c1832f01de240c4a181310caa12d2197c0070e6e027c28682ab028e07a42a091d1030e062c42288570caa12d41978445087639c42bf8eb71d7d15fe19a820f1e090cbe0c5832e896b001c39b809f0a1a0aac0a381e90f86111456440ef83d20dac04f850d0a8200740c195870c120c8c0c380ef0afe0b2c1da84b50caa194c439895f071604b435d81510c4e18a4383895111e61c4c294810502cd12d60c38541003a060cac38609064603bc2bf82cb076a07a41b58737013e1434155890910d21944292812f122a054435d87070c26189c3148787120a239c23e8105099a12d22c0cd6909d235aa2bfc0ef013e143400e81832b0e160432a86530afe257a2c0c737013e1434155801d0306561c4848651122a15fea24931488ff062c10c8ffe81df07a41b595870bd64a4c3ef870f01dd0cbe1978af883d3027c286854123a21cdc00e8e6b030622bc450847f03d10aae003818b055511fe00e809f0a82060cac38609064614f40c383f9a95a4b3a0f4c007031607a444c82ab86de52ba0f4c8a71076001c19581310caa051c23f8daa813f1cdc00e8e6b0306000c003853d200e147c042859f0c2a027c44e88af107622640f480610ff20fe42bf88ab055620ac2ed43f987f2062c2c084290b0e3a4c7618eb3067213f46b645878b0e3c14775833b09fa35ea2c3c337066a36cc27e8f5c8b03062c41443f9831613ec27f83f909a255bc19a8d8b0852367a268ced108523baa1fcc18b085a10ac74f8ecd066a361a0f4ce6b003a027c457873710760db430a88990306228444e853d0b3e000c00380850a3e401c2a095870c120c8c2f581e90c9e19d494987db0fbe1db4387815102a604b481180f310ca15fc268881d1156176c98881290212154c2d9801b114a226c44f83e507f107a61b6882103d20cbc09584fd02a21c3c3ef8685066e2f02197c21916160cd4564421986760cdc56041e98316275457c409f8c2a14f4735801d0b3e000c0038737010a060c28f9007013e2174498891100c607a417284fd09f60864421833b13a90b960c3818b05aa083c577842715e50b56568842715a908660c3818b0e0a2af20f4c821204613fc40d409f8c2a14f4735801d0b3e000c0038737010a060c8038187146a23ec04f81e91042368410c8337041a37a210cc18703160b920f4c09f0c2a28d447d8737109a060c00e95870bd6000c0038e6b010a14f42cf893506d61b0c2a08609030e062c2c0892d03d249e410d8215100e37446ef94bd067234ec323814102e21aea0f4c8fb030e210c51888fb10860cbc4268181000e061c0c594b3159a2bb410c83390e0a05440a0870f262a0ecc31482d511d5027e30a8a3511f61cdc4268183003a561c2f58003000e39ac042853d0b3e147c49a900709fe161c0c3818b103604b44369267204649e4403809f116e07a4172c2e51bb5408e0c58b03066a2bda51ac53d1cd600742cf8003000e1cdc04281830a3e401c2c5902309f655c451a5023ab0e17ac1b5858b0d121f7c3878183003a1cdc00180071cd6021429e859f0a3e18548038b232046062c410957109fa206c19c833b1d2524d61b585410a7a19d449a858b0d121f7c3878b232082218448a8063104141061b5865320472114481806301df03bc0a94b239b422c8c0318844926b061c0c588fb126a194c6d08843043608546ef4da1830e062c41090d71c5118561b7801d0306061c2a086152b0d2b7e2a38dd2946b061c81147378a8200740c195870c120c8c0c387369463083c19b8ace93ab062c5778aed084e0ce457984fd157d0cbe0c58333065e2bb2421c18703162b7c1078af8905722740c38061085a10ac3fc80cf24e655da414cf371d460cdc768482183162c8c581833715ed206e0c3818b0e0a351a40cc1310ea612543fac18b2a9a35aa3e1c187031636cc6a7820f1ae11d4e0c581311b7235bc19b8d7e8c0b36846d384e91b7100760c382cf0a1e14640c1851d06f639ac0c386050d2e1a3400e82ca8e0b1c1410d820d1ad9))) (q (ReplayFast.packedGroup 6 0x11c42e68fc10f62093c3eb88930d1216f415e889f08163baa15cc1890316176c13f88ab112611c412990588557150400180070a7a061c0c583710b0a160402e807f0c9e19cc15183a104820f041a685990256050c15582bb057a0ae42c381510f961c1c385893112ba1e043688333284a184c324863f12c10cce2d185b50b662314199893c8b0f14f42cc885d0d0e1f6c36885868667094419945878baa509430986490c7e216a155c53d0b3206240c582ab10ba1b0c1b386870fae175413f883d04a6093c5108750855714f42cc818106ca05443878fc30fbe1e4c2ea8189031609fc4628253049e288c3a8409f8a8214f40c5888f10720d9c155809f0afe0dc42c0864f0ce61a1c1d087df069a1c3c09581508b03001c0c594ae8aff000c003853d0b3e0214581409f80ba083404f8878829b0cbc2858183003a1504003853d0cf6051c0a6887d111e20e443f888b026219546c182ab85760af4155414d800e142c0a3853d0a8219ec289801d000606e40dd814d0b3e02142bf818f115e20ec44c88a70b0e04c432a82bb1b0515fe4658895041a20820a6c1bb0372142c00e814d0326238c42088cb06da1604196857e8b0f001c28581470a7a150433d835b0afe0cd419b8bfe8aff001c0a3853d0a8219ec198857f0d86160442b86550d0e289c58945818d8606043a887d71f861e4c19d814e8aff21744ae818102621c645048fee829b144c28581b90376053400381470a7a150433d931f003a15fc471885d1222257415d82c3026235dc6c1875309d2127c6bc457f837606e4003850b028e144c00e86c3087606041b6857f1196236c09886550f26360c3f0832d0eb115fe36181bb037206240c582bb05861a243ea87dd0fc21e043d98759049e0cc448488fb116a12d497f82990b4602242e6890d2afe23fc199c52108d2102c229433186620ccc6c1443b800e142c0a3853d263e0074420884510ae0aec16186551de6360c78684eb093e3bf20a6c53d0a8219ec00e8385076a161402e814d08761b0c2bf8841108a215c1b382bb058619545138b130d1115fe361801d03020db43a887d71f861a243c9815105860cec465443b800e051c00e88e310ba24444ae8365057606040988a091fde05420a6c007028e14f42a0867b003a10ec471885d122225741b28131029a283419b8a088877001c0a3801d0d861e84420884510ae0d9c32a86870fc21d64513833514150cbe2a6832e8767000c21f9006865f060c00e832f076621f441c80f5110d0ece00e81b903760ecc21d88e301ea253221dc181003a1b0c1b686890fba1f843d98759070a093c2bf80d90a82183c0c4853d03163c0421d827f096a49522bfc8b301ea22ea25ac18903160a6413f443b8b4617542e688df01ea251a1d9c1bd037606e400e85410c1e062429e818b10822174428818f06ce0aecaaf86c320ba20ec5128f010fc2430c3ac8ed5070a093c24b883d1df20a6413f91d106d317542cc432f803a000c2a0860f030606240038187031628146458c4f140e0aac0dc81bb037a2964197884110ba21440c782b920ba20ec3f08759070a093c196883d108a4bfc14c8371047e11149c3432f803a150430781bd037606e45038c4f191628140c3818b065e238c4a6818f057222bc1b4814f0e161c3c37f83b30f3a0e1416d824f065a20d447a88c512220c6c14c8371046a08fa1b4c18b02560cd44888371069a3f9c1ce88f5034a2312197c0e30f790aae0c3818b111e20e415587cb02560cd402e820d10fe21e41b8834d077208fa0c1c01d030621f4447883906d2221c07a85f9065d0da600e818310fa223c1b388390312001c29e931f0a26142c441888b0a9a1a243ef870f06d20aec7248e410946127c71e8e43085213ac0a84369830615340c482ab01c6306a174c371028d060e2a681828583007446788e306da193c1a191e90f2622543ef85850e1e01740a841838306062416082e90a26142c1b482bb1c92128c1fcc54f1c790da600e85410312001c29e88e31082236c1b686890fbe1c3c0a8805d041a22542c283710cf6232c0a386551ac50ba600e85410312183c73e8d5f1c920aec46982e923a210fc16b42e9803a150430780030312401c28f84f905ad0b060c1801d0a8206240c5812b05820aec19a88411196052c16882e90c1e234c73e8ae9088a434428f84f705ad0ba60c582d10a82000c0c480070a7a144c285867307420d341b880850b3e2b92160c01d0a82000c0c480070a7a062c5088e491c8a283c307860b093e4c7c289850b1c8639042cf859909d60a9442b895d11b60d940a582c101e21a2457088310faa1f8403f931123ca0ca43a080f7018608d41c2875905d20a244799381117d0cbe2a081890c1e30a20c1c54d003a15040c48c290c1e128c077c54f1839027e1b88584803b150429e818703060074ac386090646027c1fc80ee8557223c3de8838842f2b7c6ed41e9a1ea3722077c09f0a1a1cdc0c580ef065e0da410b865510ae07a419c833b029630ba0f4c09f0a1a060c1978369042e19544a1873710ae03bc00382ab028e07a42a091d12b0e17ac0c3818b0fea0dac2bc843f0f7a125c6b3820d1a7d0dae02e8187031615fa10bc3690e6e027c28681e9055603bc197821706d6017400381470a8247440c3818b1212211402f8801087612d421c857f9036) (q (ReplayFast.packedGroup 6 0x238c04f853d0b3622541038555041a0ae640f88e101e617bc3e5424f830e062c150824e840f00740a9809f22b623341928129006e1ff423b801b11a6060c0a688e306da14f42cd88950aaa083410388e1018217bca2786f2849f0dc411f421d91b61504003853d119619ec0a388192001054e0c1814d013e00742a080070a7a061c0c58153043a16642cd85130a1a111421c82a1047e183c1b882dd0cf6051c160421d800600740c1814d013e001c29e818703160874229931f0a26142c25182b9010a0a84120837120ea051c076824e85730ae415d8c5b18ea2abc106842925550c461928003000e021403f82a1006e402216ec541000e14f40c3818b0b32166c28991d10a1a111421c82a1047e0dc433d814706660d541978911120624242fc860485732c0c10684d1255506ee2a78ed082a7060c0a6809f003a15040018007055206ec15c8325070e402449080370aaa20544b0860b09b2054c15d82c301ea2534289893100fe01845834153862220541b2818703160b7432287bf1f86054c830905f00ba24c4457859504850b7640a8003000e0af42fa894d0a2624c403f806115490ae60c1814d0376027c1548835061e03c415c9009003615544b084dd023e1c0c3e2854d0c890ae60c181bb029a20d4078830f003a027c2a0818906320c9c47a89610c1613742a68c4f18520b7c170903d207619020ddc6c3013e0aa40c18365029a00742a085550aae182c0dd891f05720b743ed87dd0fbe1bfc3bf870f065a24bc289821d1292165407a88ad041a054a196c70f06ca060423786d5065a10bc0a8879109ce2524285895a865b0174030881329de006c01b8833061e44aa16ec3650006001c29e905d0f261a244a4864f057a4c7c289850b07ba24bc4ad8655121e16041b8859f09a215fa15cc18306ca053404f853309a6136c4a488330a16144c192895b125e402401b881300c20ae43c986890c9e195415e890f0afe0dc42c042b980c21f743bf92fa83770d9400180070ede17c415c87df09b2137426a870f104a246419285132012245c01b807f1006018483082bb160d060e04f801d108206ec0c1885d0aaa155c42d884909b20ae6188876f0be228a20ddc01d1082027c2a080070a7a061c0c5818310ba06ec2cc859b0a2647442868439088a0a84307885110ae08fc2fc83710cf6051c42286050caa0cd478641bb803a21040c1885d06ce216404f80070a7a087498f85130a1621340dd885708e20ed41de83bb201240cc15c87b10fae1a1c3448655057a211426883710afd0ae60c4818b0b961d6c2d1827f107908762a0860f08a506ee42c884d08e20074420818310ba0d9c04f854100060624003853d08a617ac307860b0d12142c19387dd037619ec33983a123fa0f04042883b0536083441e821d15c906ee285853d000e4c7c2c081470876093a0c1c01d1082150400180070a7a143c28a8519091e107c42b8851200e161c0c184530d3616040a39001049e0aec24b8ef48307000c28a8519200e143c42b853d000e107c2a0848f0d3a16040a382dc813f00742a080030312001c29e81870316027c28785150a32123c20f9007029a21044288839109a215c2c3818f061a20ec1bf8581028e21146ab835b0372060c15c88590d8e3efc0dd87ef0f660a8c3aa82410d2e280215cc37f030e062c2c982a5048106ee23885d283070cb4198414d8006145428c9007003a1504287848f000e062c15c88d311b605341dc83bd077e06ec346869103060d34333814311ca1734079881f024a479c08488c911ae18ec30b847d1ed1173662d936f18fd060e287801d11b6145446980030a32401c0038147119604c40c141bb8a1e007446d851511a6000c28c90070a7a001c20f8541091e16040a388cb200204c40dd42b98a1e161c15c83750b010ae62c3850f000e051c15c45878d1a1a44229c45305764dd2229cc4b057a322a15cc0030a2a1464803853d000e143c20f8541091e0ae434b82c106660d541978903121218145f7849517e90cce62982bd19310cbe1aa890909de13b463942c185760b0c07a8eef1e1a35fc27789428573093c15d80f51e0a35ec19d8902849f2fdc63a8c8f09de0d54484414d8006145428c9007003a14f4003850f083e150424788d311b605340a388cb0262060c80081bbaa9a206424b869717ed060e34686911b5e362c24d8bf6829b007428a88d300061504287848f0a32001c0c3818b06ea160434686910482021444a820d155e2c8424c8b1e813f007400180070a7a062c0c1832f263e144c285814d0656027c471884110fa233c46d836d030206e40dd81bd0572093c16885810256050c1b8815f0b3e021444a820d16360544205870d2342234436980b9153202843fe424f803a238c3618541031214f40c5864f0ce61a1c1d087dd0fc21ecc3ac824f116609fc2d185b50b9a237a15cc01d1082062c1dc83bd0b020aae1a6812b0581027e0a6832f0a16144c29e8007263e060c0c5809f037206ec0c782ab0b3e22bc41d889d114e1b0c1b3818106660e8415c83bd0b020d34327812b0d0e1f7c3f0870f0eb20544127806111260a743fc4333914e22bc2a0853d031622c4339865105a23c1409582bb057a1ef215cc3670d860e8415c85a3066622ac2da85b31126227c128824f0a4211a420587590f06114a199c5a306ce) (ReplayFast.packedGroup 6 0xcb629e80070a22146c20f8541003a183c127c05f013e061c0c1cde51c2a0afc605414d8a820074307805f013e061c0c58dd11bba0afc601405f813e007400180070a7a061c0c5832d00be05340c1851b0a22145c4679007083e374c2138dd683070cb402f814d003a238c04f8541030e062c0c1860f11a63774601868109320d6c6ef8dd92286374a0c1c32d00be0074285824f03050d6e196805f013e00742a081870316124c24d860f1bb90cb604f801d0a82000c003853d030e146428785150a3a401c20f88db091e234c198868d0d360b767388581028d017e04f801d0a82000c0c382dd0c1e234c02f851b0a22401c2478330860f5044738405f803a0b7446985410c1e027c0018187065a0d6c02f83e109ee0cc202fc2dd065a0d6c327801d0006210446985410c1e238c04f8007030e062c46d848f0a3e0cc421f84412016090c44a838701e6207c02f814310ce04bc1b58abc80bf027c00e8189030e479c02f88c9060e0ca447085ef09aa1f646e682e11bd90e1e6078215153d017e04f801d030e049409481090072235c3fe847d00be2b5a1adc01d11a6150430788e3013e061c0c582d106b6123c28f858106620eec21f8387182e38c424c8e22870f007442088d3013e061c1c3881f01e6304c3408c0e870f430c094435b813e000c0c383e109f20cc2196c01d00060b7446985410c1e027c0c388cb065a0f8419884f709f20ccea76832e86634b346fb8e1f09363032197c187031637c49d18d4e865b0074465884111c6027c2a080070a7a061c46d81470cf604c432a8d4e85bb027c00e8541000e14f40c3850b0a2e093c46582dd028e19ec19a83371a9d093e00e85171082144c28588e30a7a0cb42bc824f0b3d0cb600e85171082144c467809f0006001c0c382ab112a02142c5806315b10aae0018007030e062c121837105550c462a080070a7a061c0a3867b1ce10b76465884111c61504003853d11b6051c33d81310caa360a161c4ef058506e60018007030e062c28e808500fe0dfc0dc42c386762422160c5471885027e2a4809e855701fc0dcc2a30481027e155850b0a2e1454289853d000e4c7c04f814d031600742a081b90b32167c15282c105760af49b68c350c16127c61b82c30b0a017416e84eb09d22fac62081470c96436216ec8570f962572161c00703160dc40a380e517d50b06155809f029a062c61782c31d2e128c15cc54f1d150aae04f814d031606e414b936d1d2e0b0c6174297803a1504aac41b983164d94749414d803a06e446985410006062c14b814d0c1e1a5c34685190d3630e434f90071d72125c7514297803a06e446985410006062c14b848f228a13dc27c82d111960aac24d8beb18820ce461742ab83163a2c75583391acd0a5e00e81b911a6062c14b83b31d72126461c4297a7223a8424c8c308373007400180070a7a062c28985150a2e142c46788410306093c44a859f010a018c57b418391b621044718541000e14f40c588cb0cf6051c09886551ae105362a0818b1d82053475e91d10372123c28b81828373062c74b801d09ee13e41688ec91ade0ce44654183803a21042a080070a7a1454285859f11b6093c465867b028e1d4a0a6c18b1d8200742a080070a7a053498f85130a2a145c2858eb50b3e210446d84e9049e19ec764414d803a062c46983b326d63a9a04fc01d0a82000c003853d030e062c04f85170a36144428e860f200e123c20f814d0b32167c152907300ba01d40ab818311a6236c0dc821d052e125c63c84eb17f50a5e79084eb1b1d087677c820781b2320a0dcc09f0a36007428b85110a3a1504307853d029a167c0c581870b320a94839805d00ea055c0c188cf0ffa11cc00190070312123c46982d711c617bc470855510fa06e40de80c10de61df43c885531199060e29e8007083e15042478003200e060c16182bd1892310c6238bed09d612544a141838a7a001c20f8541091e081c10e81831df20aec641418389d6060a10ecbfb057635fa103cc7905763bba0c1c95d128624ac40883670d1211cc3ee877f0862125c0a9c0e7189d053604f85410a2e007428e860f08a6027c28d85110a82145c2478003200e007428e860f11a605342e6936f26a905367938f330932316a04fc01d0006001c0c3818b013e060c0a68153040e0a5c46982ab0542090c12090d107760dc4804821d0a1a233c03f83110076207c46680f3079a316a155c01d02a60a5c469854103060534307820711c6027c44a820d0556474415c8f671642322c24b90d11e650ae646980030bde23842ac900b0b9a126c24c8f268557000c0039007010a2c44590849b155d0a5e1038183029a00740a98003000e144c285821d049e2254042820d052e127cab5421d91b6238c2a080070a7a232c33d8147026219546d9420782a6060c0a6809f003a150429e82070a26142c2cc859f049e08742aa860a849f150429e818b06e2160433983a10555087600e81530306053429e82070a16236c0038541119619ec0a3854d0ea5081e0c1814d003a054c471809f0a82062429e81870316183c1d988d3040e0a8415c823f049e0ed410e8599119e15542ab85d511c2233413f85ef079a22cc72c82531e71087600e854123a2143421c821c8573007446988e30a7a017422285990622155415c4207803a054c4698183029a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e5c3ab876d0f020fec1c4801b0112023c0304293877a0ed435e86930bb50186835896c807711bc0c081310cae13cc2918455138e14dc04487110dae00ec0a889ad00c202844b6416986fe0dd41bd89c1071a00e44e1808313a213640608381133e06041de85190d3a143c4e285db139a11bc2d186570a461aaa041c3bd06fe0dec44a88970106274c14985430b1a176c2d185af138e11e434d816888f314ac1bf837506f627041c68381133e184c356850f0fce14644e6878f138a04c432b935085270dfc1bd8897112a020c4e9803913860e044cf818106ea27042fd81690c26188c4e585190a1e133c4e289cd08de1aa20b4c3bb0c9903061bd837f112a225c36386c10d8a273c4e989d101070ed434a86bd0d7616b4310854280770e2c0b4403987020dfc1bd899f06ea27041dd8359077a0ed428c86950a2a1a7428789c5139a04c423e870b0e1a3f0c37f86d30072020c23c89c1133e273409889c9138a262c01d80d301a201240428015028e2fbc2038bf7084e2fcc22c841a8077006c01d879d1375020e4cf89c5007227044e6813113920604041896d00c211cc060898b153a2adc4fd84d70cae1e544e984e309ca1af45568aab0ada468a060c129003600f40608293137500e607a812922b6006c01c89bb12da01842398293018111f60a8814f00c203d44b68479807204a2238c9c1025a1b140c08359139213543ca85371f861b5c0a780f513820e2c09683bb02ce03dc092445588de1e547e1815100ba0184067896c81eb03d44c580f3139103d607a80f11319114e3828abd1a7608546a3443baa4a1822218c39f02f910be7d4901c885b003402490b506fa01fa205c37326550ece194864c8713149c22a40bf88f202fa1c3c389070e3ab410d8af08713381c56982151ba90e1e107820d16310dae5c194ab1c710d9e1b7839d07810d6e02b93d0866717548b5433187c24afa197c57526ce45dc283834b22cd0cb622582531f610c4607180d718090c361de83b5040207ec2b7828485cb014c0b9816d0152080c90f835085bb12ec98f848a85ab114412c86ca858750746ff42ab865a37b214bc16d021d093e242860e83730b7c1708be28307039c622414d99a233742558cd4813f03645f14063998e017e2a78d10803b53a40bd40038006001c29e8187013e007428985150a2e4c7c0a681b9010a167c02f8183126222bc0318ad9049e0b5202fc53d003a1454289814d0372167c00180070a2e021498f805f013e061c426883b2ada37a456c8ac30946389415f8c0e8307017c04f818703160aac0c185f71bb9060e15582970a7a007428a8513029a06e42cf805f013e061c0c185f71c49060e0a681b90a7a001c00e931f0a26017c04f8187042a2274215818285570a5c29e801d0a2a144c0a681b90b3e027c0c3818b09460b0c6e882ab1bd10b0e00e8187094614f428a8513029a06e42cf809f0316085c00e8187052e128c29e85150a2605340dc859f013e0aac06c8c0e855705340dc853d000e007498f8513013e061c10a889d085a10ac6fa42978a7a007428a8513029a06e42cf8003000e145c042809f030e2b64ab9824f8006001c00e85130a2e05340dc8085013e061c251836a829b007428a850b013e150429e8187031619ec0a682970556093c16184ef1ba24e8c484424f803a142c148853d000e4c7c12742ab803a142c0a682910a8214f428a867b00be027c0c38df1182e0afc7184297803a142c0a68291000e145c0a3805f013e061c69e8d4b057e2f9a0dcc53d000e007498f85170a2a144c285805f0a82000c0c582ab06e216042bc85990b0a193c339805d00fe0e841a6812b028606e4ac18297109e2174426840b0a420d9c3c642978372007428a851300be0d940a8870d0e1e1dfc3ef8793126224f42058469085d06e600e85170a2a142c02f895d10ae0d9c826414d8a7a001c00e931f0a2e1454285809f0a82061c0c581470cf60c44484830d065e374419c8d3a803b027c2a08003000e14f40c3818b003a1464287851d200e107c247814d0662250c14b88a106fe0b7434881b904850b76003818705b90a5e00e8519030e027c00190070a3a1504287848f029a0cc44938851000e0814031808506d505362a0801d0a1e123c29e80070a32107c00190070a3a027c0c3818b0d1a0a5c34d81b90b02090c0a38e7110ae24ac453890900c60b9440d847f1645007604f8541003a183c0a68187218a37b2196c54b1bc10c1e19b8c16829b017c0c3809f029a00742a0860f060e434419883b2829b053402f809f0a82062c24784f909ee0b4418689110bf2240a186c18706650c1e00e8003060e0d6c2a0860f00be027c29e8187065a14341f08331129a214449387eb070e1b0c1b385f1030201842c285991292202c1da83710aaa478c48188870036175418684b511760e24144872a865b053400e83070a82183c02f851f065a0ece2fb894c870f0d6c0a6805f013e061c0c5824311420e1c10a82bf1bd10cb602f809f030e062c2fc833110ba10fc07a8243070e22ba183c541003a183c02f809f0006061c28d9007060e37846fe82bf180d0c1e2a08511091e000c28d9007003a183c04f8187065a0cc4493894308520c1c1b5c35b15b50c1e29e80070a22146c20f809f0a82061c0c5815b02ae0c1a1adc05f013e061c54f82bf159d) (q (ReplayFast.packedGroup 6 0x1d06a0687a10bbe1a2c30483230aca1ecc2cc87b50e824ae23dbc3ab05591d0600482370a360e841d68140834b1d041c781a48f6b143436947b38aca1a2c2ef82a521b213fc33d47b1801202cc056829d06cd1e867fd85650d16166c2ef94490baa14349d4470da94e22e2360c7b512d6259c04889688a4f2d4c5ab8b4916a20cb45a5446b8a9e341207eccbf0a9e342207dc0fb020a03f44c2898312fa149c4c340fb92fe1e8429480fb0e1a264c4cb89990d8211ac01d47a1936a26cc4db85278a4e11ac361803a8c8745bc165411b8c86137481d811a8f3b0854867479b886649323cbc2f724251e5633192ee831715d40c583c7252d1e4e02a93228f234fcc12b94c70e591e3e2f284908f1b016c3c3d2bf0a164a8a03cc787199e40cc20292df28f2078403c8f49008d013e02790308f0f151ca228cd68f0742ac91e917e8f03151c66b477f879233540738ccc8efb336c667476f868e0f023b6cfc5085602dc3b886e10c391d6e139805303fe551405747598092030ca6046c984a21b243f4475783c21014aa147558a0601648d18539091e1d4e28b84308ea31d4407180df19551d4667e80dd1af91d3617081a88b5311448c182590e421e942d4474788a200042b39515086a0fd4a09926c8e6f2bfc2b385471605195e32b85aa8e57035c5604719879217948c547118002555a387c21b0856433a386c99b020a262224ac49517c2343c24b8d28892b12545ed849b1a11125624c849517a911de23b879481430f141e380a108c11c2e01080230fd91c1e43187f7011621ea382c69907811c0e0dc8bd28dfb094c12c8b4a8def55a40cd46f39892313c24a8c42861703cc18546d78ae21062308c423224d0aa632392dd0ac20aa40f240d18d32182494786108147034405182a703611b4e2ef856529111b4628584188d8f1794a8d46c58c6a0e8435e46ab80aa47ca354c49d091d1a6e26283f08d2b02a499743d9894217841ed83d920151a3600b91488d1304548f286368d0f12fca43468589be3e3232ac27524e1194e1cd83a5028119460ed819c8c8b179c1e48fc68c83012c0a4463f86020ed416646278a962d62310c5471951185606b80dd17b5181683e921880db075c03645f9a2ba142402a80a9264117d60af84a7022d17c602a91c085b30f0486c82d88bdf142c24645d38bca12e490e45cd8e8e0cf22e5d1ed0bb50c2e18580fd0235164e2b491c88b1b013c9c2458b86de4052239c4730f350d9636184692329053e078836523d61bf40a745878bb615722c2c29b077e0ee42b992088b03430c28990508aff0ffc25c83f0830f191c2ee93db07da4f62067c18728e6150a04dc04f23e501b60d883c3080a004481980432952026c03680ce8a830ed41de827c8a7b11341f345378a36050a299d0c708a2426c1f340a381464cb2295d2e5002a0f82291c457249114862278429081d147e02b84f78ad208a4a00820103fe068491d829b06cd13ce91d948f248513ae05b842b2179139e376809689c715c42ef917c89b353bc05544d7a4e20bd41d4810e89ab016c8f94431828610c40a344b580ae4564282834b0a2e051a24fc427233111fe02c8507248111f69e48c8488f311e469084bb1e8511e625c84bd1a2911d684f84b30ece1ea49bd4179875a05e2237cbd117a60cd4237447185524712237c0f323ba053a176c6af0ad617020d2c309034a0bb222ac3b5077a0a0a1fed01105320ed414140cf853a033a1fdc3ff094610cc1ed43cd86a20b441ce81fe85270eac35d4219893a0f6c1fa848b094e413c00183c308920fb48689007091e000400885390bce17842f2841f0992117c23085a301120a4c08683cd049609cc2db85bd014602a413d83e5043210bc8588159069d08661688d43043236746c18d63232636ea1f2c599256e167210cc24308a60f941fd82191b62356c6cb91931af50fee4ec896f135e4a543d792808433086421589db13b9086610c8abe87cb277c4eb865713c10f361f684c908be11841e691e301a617041dc86ba879b02ac0b6931525d60e0614a83811a960e262a48dae870315141b4c0d91af50a565fd854517ed043687f923104f2034c08680aa8527129c14a829286b3038c06b8c1a852b0fa43b2877501ae038c623908d18a50a4e14980d918da153460442939bc60a362a68ee28303106c0b4c001200d05467cf929f02630c9c32641258ac61a5c1b44109aace4c8a07ac375078102fe94086f7017d03062af855b0536023e19383c0810703c407988d480c30e8497c403b830245e43c9403980c20dfc1bd808313a603041bf837b0072270c1c0899f06ea27041ac83bd0a32145428789c513922734269803a81070ed434a86bc80c3143c041837f06f627342d1837f06f600e44e18061139e11d40608381133e0dd44e083bb06b20ef428c8515138a27241e684d30076274c2de89bd051a1edc387874d0e320ff407a801b0251020e2d1837f06f600e44e18061139e03041c0899f06ea27041ac89c70a1e273428a89c909a611d40c081310a421b5429b87b70e220a54940871902a226ec4b680f500ba00dca77406181820dfc1bd803913860e044cf818106ea27041dd808313a213640b489d30526168c2da85b3137a271c235851500c2272c28789cd0a4211c429b89ad0e221c6407a81090249018623583e50a4e) (ReplayFast.packedGroup 6 0x328a436c0e5025d21560ce922f10a905de2a48b1e81a308fc2a980d0825f4c8c02c812f02ee001c2a388688437086c1078af490c7349406f8ef48f3b151c73947938a8e3bd2316c62d08ae15b42e182930b7d05de27a886d08ae15b43cf841925c210e40bb86818a96552a0bbc0dd10da115c80f856d09ea1064970843927c904be431879d10da214427a8457203e15b43cf8ca50c5a344c3c98fc908324b840bb82d110d610e46878d0b0d02146c28c89b9134e04bc4fa479d88ae15b43ce8419083a142c02c91570212401a3cec439084618b422b879326465254291885100b23a847938ba51e5e2c3c6c48215067607bc39986e50f3a4a14545486d88ae15b4a4384850a261062431c85110c521ae9ae886b06760cdc6b9486b9ffa359a431c0d501be310a30fc2e70e96284c30f462d800615b41e3901310a2001c31691db10c621ac79380db18b521ae003862d23b6218c22b936710d2039ca1948699b46219e06b8c7e90c7115c9b388510c5a476c2a388631e29219606c8ece90c703948a648618a8e15142a48dfc90bf036c30a80e11795217606d8c4a90b73a2c5c782511c791b4653b8a3d04a229c2316c4570ada144c368410980024c8a003c4570ada474c19985d5000e0a4c084866108721662003c45706660f1c9919487000e18b48c548598846433a42bc54f1e5d21568088245054a170a428c4570cf1213e9ce948f0c92078c98441fb87460e6c1dc83b5297e07ea426c1c703920f02425c1c70392515c424c2c90781211e2b493a4908b0ffc3a0442d818610b2421c05506610b5605b82d49083177c347860a8543031463f408f8542023a41ed2730a1a1c02156c4ab130109be12f826f055a0d9ca3a483b8d46169a2c9c593078120e60d588378892092c83f48358bca4872419c51b028d20c62539082905f14740a3482b88a242749f94829889a0a1a413c2e1066e541a412c05923e51a1688e92e3094e1a12411c003262d206600688189043144414840f5873a03d2367c3c50d9d00de01b810e903f08ac026830c8a5b14b40b346f986fe165c968467180a202ca1a9c6f90ce24b1c1a9481d8ac6473240dc1cf036120661e394e2902f113c12b8fb0902b05042888148902710e420f48118a8e3302406c547181d202e2a58e1e900f37fc2a38e26900b0cec3c848038ae242ba241c483012d20061258257241a3a823ffc0d51a091ff61cf80aa8ff30cac912455ba7ae156a3fbc3cd04011fd6323937d0f7d1fce00183c50bbe462a3f8c25927111fbe36181df03b60f023f6c6bd0bc61afa3f5c4470a26446a3f3c299053a4d323f0c0492782485495447df85f6045a3eec6470fb7101c2b047d9a9ae007a3ebc57528dd0ec62f583b08eb715bc3ad463f862e18fa302c44f0c091f562b194b88f971594a3047078aca1c1a3e2c3c728a11f0e1ce9068809f0f1c027461581ca18523dfc5dd27851ede02694c88f6715a492d47a1801e53723a0c45d07dd1c762b792f48e27483c80d470b8bbe4ee2383c5df27511bfe32385dd0c120dec9e746c385921a6494c46c1888608ec29a468384ba164a321c251089a3d440d34535a36a005c803940722c114a638e81a68a4f3b442a48de089b715246c544d3898618ea266c281053a4764142449b8596183223bc549178911ce0718bfa88df31741298c3088d3153475743b18de6126424d8ece872f29e41c2c54b15090d960778c0082d705ac771905b1bc50d866f7854f1dad0d7e22d9366868f06f418ac20d1f75046e18a811a8617108c7d742239c0a07162a78f10830b03e4710414d829a061473384ad1cf1061625784b31cc105fe67f82e11a6905ae0b582bb057a31b20b5d39f181105762a48e92825b036c622411d99e6153c65b410581b203ee0738c8481f3153c79640f38a9a3ce201dc3ab073a19d200fc68b0bbe182400f940d0f420ddc191864280470e74156401fa81a1e842ef868b0c120c8c95c940d0f420ddc2ef868b0c120c8c1a382a507820e142a985550baa1654a24800904461d041e483c50aca15e42f5864f031a17440ae80230cea451c93f87b7098250940598117297a4c4407c812d003e208c489890111f2211c47e84db0d8611a401d401f803e205c40687ff0fda1fcc3fb88050fe20d842698309020a03cc237401f803e1b0c1d88535129e224447b885f106e03cc0e2401f830a03ec3eb86831246231c44888f710be24cc41b84cf05160c241af801f08e503ee08e80fb06c2248a096d27d0a5221ba08ec0fb110249ac41340fb830a133c23b40f990e224a44ab89411272203c48e890710aa05fc296812d09a60d92011c7a1068e1a2c3a0940d06ee177c30485550ba205742b280cf06460a941e085530baa512400482230af217ac32783a1073e162c1ce86d309be0cac1e483c5078e0c8c22f84c10f62045ca5e9311072e1a0c3ea87db0e261bfc0118871117a23c44078959105e14bc07c816a8047008c48d884b11d2209c266830a80470f141e384cf01f6149c360870700460c4c08e439792462594463889111ee255c41b870b072d0d1e2ef868b281a182419187a10012088c2b285990f6608dc28692cf07421b4a111c3770aca088c1e083470cea1edc9e047b38e821e843d9940c8f6b0f0c1e284068f671a2c2b28599088a1a2c2b2859906ee08fc1dc948b259d))) (q (ReplayFast.packedGroup 6 0x5062358c6470bc634fc6a38d491a82109c4c182d3267e432a331c00307923fd432385e3010e12e43df86370d62198ca5882fc93b7036c5f4436986d227666a980d917d125be2a68d5e86d30da44b78d8093af039c6d4496f81b22ff21b4c36911e7036c0738bec86d326f44b788f3139a0da44e849d581b22fea1b4c9cb078624d42f084a121860f641fa836914c2258e06c8a4286d306f44ea89630a920da45fb4963800646048c589d70e9a03643908beb17f21cbc4b149d79afa35d46b2844b1f6e53621ecc4a113920f624eacd8313a703645ff49cd939a27462a68bfb139f03646bf49cd9122272e6bc889f81b22fd22c7c0031fb60ffc2c7889e91230ffc2508891139314341ed49c788960a1a4e2c3c32301270e00183c3231527062a28d4a937b34f44dbc0d917cd269e2a48db092df23cc4b789a7136e26f21c4c54d071126f62a480db17ed26de1e1895d136d26eea14912928cd26de2a69164934f269c4db89b98a92368a4dbc3c3136b25744d6c54d1b4d269e49a89a7135926ce26f89af894e3e3a4d6c0032aa60f0c7ec91bf0a9a15246cb8daf1b5a35b4250844b04a6430c532911d037a129caa349a78006021caa9854917ee0354654497f800654024b7cd4d126a25bc4438d4492df000caa9897e91e723cc8a688f312de24d469f8d89133e36146aa8d891b22364c69f8d7305c2000c1e4854d0a92363c6c585e12302462c6b389871b19267e6b989998a9a363c2f0951b01be3292441c6a3110523ce2a788f285270ccc14991d2932f4944975496384a64de2479c88711e6258c2a78d450792151c2a58d471a9626362f0918092c725bc4b1488f8a9e223a4c3c253131926164c38c9c92c7258ca2089350a9e26124c9c4bb0bdd26160018d451a9e34ec1e485e1130a462c44749859a92094c4c28987193a546c6a0898d8356112c4c4d0890e41261e06f8d3c930b0b8469e4983800647b47f98d491a76112c8f882531f061dca4bfd1bf12cf259c69d497d9a72153c6aa496f92d2557444344db8a9e136a4b5c54d1b1d25a600189691a7e3624aa984da92d3153c4b447ef88461fba4b4c0031a8a554c447496780ee351a4b2c5471af5258e2a78d3892c3153c6a2495f84da253631792ea8d87073491691cb129a0bdc36149578c6a08f40da494f8c8e17744ab91cb03a2253c25186fe92bb000ca0a495ba7a61d9a4abc67907fe06c494f94cd12ab128c4a8c43f07b5253e3cb83c1267606d24a6c1b10bba4b6c3238949053e16c42c347ef840a20722e5c4ab266d15868a09308854b000c1e185e31fe24b6c15285ca860b175411491f48553000c1e185dd0c8e412c1548561076e0c6418f86352a1e4a643ca86bc813b114412c954680d7000c1e2800f0016003c0f0928500d60c14aa8809d29791b0e36187ef0782176496d4949800641222a1c0030a85251e89081cd0d1a1f724a1c40723f124f637f82cb279d24d649a8d768bdf17842f78f7e926b03645f949339eea112c3dd493180060f1ca26492f85f651ea496c2fb0dc5206600188189257146420f49298976122a493c44d1f61248e723892181b2309a3c0c781199d247e90393130c652476103891b81b63be2103c0e7040d246606f8be0922f153c76a49158a963c2a489c3371055244606f8ef0921f036459e490d8a9e2e82484d561029124161dc83bd069d240e76b80df1a212406688854b1a691c0e9439020837306e49ca870291ff378c47ec54f1d9523ee06c8bea91f3153c67148f781c6329247acfab035123ce2a78d4c91d7153c43548e981ce36aa473c0df194d23960718cae91c73594470c0dd19c1237e107820d1605236e2a78ecc91af153c6b948d390e635e2468c54d1afd233e2a68c4e803b007408848cd8a9e3b62465c0d718a514962f2931f091d06260c485249193232446593f51ad9232e19b83351b6523267498f05067635ea462c22928e922fe10686c89177376465a91ad1ba922de84090c125cd22d625d953c916704a4091831b1f4922c61de8284914322848d14755aa5a143c95f441b80b2140c8d1841b1f021d520c0c4f504320602322c0030c891066458841909ea0862458c89d0a7213d424848af802e147a456c50d0a26122a153c01109c101ce1538073005a034a455d56906ee0912453c0112951229681c923b272d228629c848e913b227421983ed113f12741ed489d8866127427a8180883313d420c421b84362c7c1068e1a8437085410d8ad69137015427a91d108351d5622c87549133146c2184897893a434244ac20f0d91224e1ff855a91230ffc1ec488384a6187a436c24325a24f0242ac0032025214627d930a8e2b3b643518ed28d0f000caa9462d8ace4a8c21a850b257e106400083ed2a291736125921a8a4b17848c5429da03a014483f80ad053a45ea291c2292071115e250801e8717179c24e913686bb0944882910b2a0e3f2c1ae872507163e44209852502ce13c438a80e70b9904be98984d28213016427e8420800f04bc072856d08ae042443694950a46001c1f786870c5a155c42a932300b204bc428888b1105223e2a38d469117153c443c0e71a79220e07295551a7d22062a38de890ff151c67d487d8a8e3a4a43dc5471a61217e23d885e8c5f18bc92848798a962f82436c86d00b24c8a436c86d025e21de073887381c2) (q (ReplayFast.packedGroup 6 0x10d4819435386a6171258dc54f16352c7e2a48ede963715247894b138a922efa588c0d718cd2be62a48f4495ef038c06b80dd17a52bd62a78f1895e7153c2a68f1695d3038c4e64ac78a9a3be24ebc5491de9273606b8c4893973bd453f89b7837a2252470c0e311c126ce2a78f289333014c139924292af096439d492d81ce3562474c2592101239e88e89b325c5234e274844b04a6104c30d89990ee5136e129844b09b5198e06d8bf089b73dd4aa38765032243ca1eec2e106b90e261c884f086d30e0426d838911d20da41e186630a920f74a0189cc8703136c474838911162b441c0445386d2114c46946638cc63512229c4db11d2222c6bf854d1a790da61b488e912ae0e2417d8835125a114c47389cd10e7177443948e791d220d4473445391d220d422949a78022002a474cac712ae0e2426d8369126a272c4d389b715d2275c474951912be2bcc2a48b671b6620a46d148e995e62bd44748829113d2bd65b68b69138e2d92579c0e71b292bc62b7826d230a1b8c55c8301076a0e6c101920103f926de4e589a7126a2b1c4db84db071215342a489d50bc24b8c88e89c509be129c5b38f8d1b2d26de4db8ac6934f272c1b48957071224d456d8af3134e483c57885491b6636b46d189c71b2d2bce1b48389274a14e485392c900a609ac26d806d109e1364961921c9397136c1b4806d13960e22578cd4f1a82351457489c7241e3522563c36909b60e244ab89d1126a2b1c69e8d831b0235d45b088291af21a1446843dd87ba368a574cd4f1a9a35045af88291a8927064e08d46958f0da41c48adb135a34f24e8c06d1397440487d801512ce4b2485394ef258647da4abc95709b60e244e58573140a27362a691651b4d272e8df838892cf43ec33c800127a2118a4abc3891a7a46fc473c0e71a890e264738ae5071121ce32389568713239c43989670712136c6bc888b11a126162118f8892cf2614473c389106a114c43bc0e7113d114e4798d7887130e2443b84530712261426d89cb11ce259c57484da939735e457488d088a70e244c289cd09b50e261c489d113790e2647989bd0a92272c1b4871709b601b41c482d10bc212841ec92e1228a14342878511002a18243078ff70aa64ae40d885a12276114c56388c913412bbe07a89b58baa166a4b3c54d195a03545fd438991e6136c1e18935071235146b58da900ee26d46d143898bce25fc89e8aef0712259a4d3c9a71a992bbe1c48d4c95d3132488e4ae581be27745e54adf8a9635fa56dc56904d6014c853917f243e07ec8e346b184c642ca26dc6b12aba136a443c74124ea155c85d46b1910e136e26d86b095af178c5068009242e1a0c8e583c10f2e4ce226dc4db1ae6267e06c8bee89b7136c2a7899e95a735ec5098d7c933f20d44c2496f899212324b5c04d12d3003400544db937a25bc4cf8969137a0da449a8ad31b0a136c1e48ad7230217844b54ad787922b5c0c4896a95af36446c9886b1b1a1a8c225877909be0a444b5499f937a267c4b74ad583ae52124cfc9bd133e2b4e2a789bc93b717844a4497d884620724b7c54f1b11257e4af86e28d3b43fc2b185d50e2e535425d83c1115a1a742cc47798ef2104a1b4c2a713b625f41538d3906d23564445896e92fb0a9c4be4acd8bca2b32531c443045e02144dcc517200d26b62a48d7a854f23cc1534961889627847d043dd81c232a2153c2a706d224d41ee89bd12c236ac6bc89ad0bba298c4dc4abd8b020ffc1544a63938627146d28d6b04a6037c9bc8ca70e5a4c6c4f08d9492c326f44e8888b8bca1284a24850f091d1e562a68d6e87bb0f0c49a85e3237a208c4bf83dd111625843ca838893bb035406c8ca28f2b178c32384a10dfe51249e782cb0f2a0c5c31a49619ad636946d189dd1b29222e2c0857f14c635ac6d28da3037a083c7dd43dd8bc625fc1e191bd1046351469d8d491a8e15fc1298d4113c2112c39687731f8a103c7ce8abd0846447c00a83dd235e1eaa153c2a711164532447c6470bba258444749999eee0644a6c488b91160a9a4b0c5dd1292477c25f85b90f7d223e25f93da8cc7038464e42a7854e0da43318d891a7e136c49a85e507922b445098d671b1a094c4358d7303e21cb44f089991b09198e44783690cc62584568c3c90bca4602331c2a706d2153c3314acd89721fd2331cd451a7624d42f283c91a9e284c6a482530cc6350422589830e5a4de469e46638bca546c4c242a78cc6453444586628007000c153429d80060a72564c0032049200e00188028e33000c38c479580061e5255fc003221d01860018060885f000c21747c580061f1254cc0032a6929960019530946b000c8174a31800640da514c0031fe9289e00193a0944b000c9e64a2380064bc2510c00325ed285e0018f869427000c8c54a11800647b2507c003214528360018ff08b13000c2c444e180061382505c0031fb528260019064806b000c01a4a0780064072502c003215d2806001900e93f7000c82547c780061f1a4fac0032009213e0018fb28017000c00540c18006002490b86af0baa4bac13982710182213c80c49e184a6112c4c149df8d4224ca331c6b10006198caa984db0006554c3408d3e8cc7198c358c9611b11198e0018369126a0f24aa98fd90cc6136c3584835897a20d24eec25308964e4c39689838f46) (ReplayFast.packedGroup 6 0x159480c9023204a0f143438855158d409676e85050e0e0a32811c5650bc625243438edca04315347835019a032407606d88cea037172496250198aca177c4a4812ca02b178c505894911f9404e2b285df0d1600ea5c6c54d1719403e674854719c5402e0808fca9edb15242a68f6ca00b15242a68ec09fff01ec7cf8369200a14143a784a71ffe12d47474fff9726179c1e4864f04a23ffc72c8edb172615e45098eed24c2082c1f54fff8bce1a1ca8d92e91dd633dc7788fff28b54026303801ea00b01ec6d4cda91dd106b60d68560a00317542b592ff04fa517c3a4c29b077e19348b1433d88c2474a105c7650dd61cbc3d2845127e6431c96280970b560e34105902b0e920cf27ffcf7916a13ff62a48c689fef15246444ff58a8e2e5a7f8c44f081d3fbe07180dd16993f9e25d801d2a7a05ee0bd81289fb7151c59d4fd9969e151c5aa4fd58a9a153c7904f3f9f464d5a68ecf3f2a3634727e3c5471dfd3f0e2a38a809f8331b46378a2118d13efe8c1809d0e4a129c7c8950309213eee2a68c3c9f6f037406b8fb38a9e2f527d5c54d1a1d3ea62a48d0d1426342a7d2c64518753e863228c6a9f3f038c5d080d70a9e0e2c6214f9d9e2e1dca7c3ca131d293e0e5098eea9eff153c6834f6981ae31127b3d4471d953d962a78c549ebb15145cb4f518a9a320a7a7c4610b8d1e2632387bf214218d2267c4cf0f113d0e2a28ede818315cc2f18a1329fe030279acef704b211340d1918129fe260c00487730af614842118b01045e13348d341378ec604c409ac3f50a7904ce12881371f4e026409981351f6104de3968773026e3ed2098d4290262519a799c56b14153c5e12c844d0ec63ddc3d1898123863e6a78ac54f1e353c4e11083c0977b152c5de4e598a923baa6d4c0db188d35a62288259130535162a48d449a9f15347ab4d258a9234926a2c54d1ecd34a663f854718b104de09b8412994f0f145094bb78a9e2e8a5a4c5490a9a3d624b4c3c512d12c462a78e9e90cf15244334a9185a63e6a512c54d176d227e2f1897e8b1b153477744378a9a3cca1afc3c512b9086e2a68f20811f50a4047946682ef0394588414581ae2caa03dca270b1a01ec72c8d45271610cc03d858d1bee2894405409b8a9637da03dc54f00f64e2c952858d0866353a03dc09b0d5634a42c6889f013601542c681452716141c1af92a51dee01ec748854f1d9e4afc21b821b1f7606f454c8a7e80f7141c9c5936700f60cba0a2c09b0d5634a42c68d788137051404d858d1a5205140bb938b271a10dc71141778a9e15c45a48d88828b16342a7814527164a940bb8ba5086a2c4a0bbc58d0a9e05149c592a515222c3c21a8176952316342a78145065e329c9c592a500b20f1c6a78435195a15244d38a909a9f28946b44ca7a7164a9475084351a9d05162a78d290b1a3c4c0a28ac581b22ca20a2cac50b1a34a42a781451e26329c06c8a9c994f179c280820d01be124424784a7093a3294653864519563632562c58d1a52153c0a28f130ae20f1c5628b65041a28a46d482e12a113c4e6bc85e70a02123c24e8d72994f179c28091ad091e12746c241459a52153c2c68145113e179c28084d5091e12746b341459a5216346bc84d51ac901ee1a59177236e02a403d8144936f2e3c53c89b71da1198e2a78ca68b1b16343314e9d8a9e3a7223fd38b08fe01ec8db4ebd9aea001c6be46638cc6039c7384b7d96fa2dca715c54b1c5539c606d8c048cc739c475e86629d5b152475646638cc63c4c283938b00aa14dc0b68e6781ce036c0708bd2944b15c41e388548cc7036c07386630ae2289473893672716141c02c832f089210d4733815d1e2e34fa738ce7111e528960738e71144a0cbc46b4a2581b6039c3318f151e263b0c512938b0a0e01649b384491e2f094478b4f19837a551a78bc53718a2057c7ea934e9e2b039c15c4f1381ce39c446b4b6b85be12b483d46f98a9a2daa197c50727160d2c8bb91b70df20cbc1d586769d87153c5c74ebf8a9e2d8a331ce7d0cc63af6219938a8cc739f47388663083f107c75cc00121f5107e2b884fb0866107a75bc54f1d6703846794e7d81ce39ce2a785308eb7116c3ad92729ce311ec72c45f588a220ac2fa91a090db4f041008299050a0ed44364e6b8a8a37b2733c5e31415214621988509cb334a49694e238a9e36ea6fec2e7096623d26ddc5491e4d34a669480e50a9e15c45a4809b22a136ce2a58ef89b5b15246854dab8a9e36920bdc3b702f536962a48ed09b47153c5534da18a9e3b3a6cfc54f1ad136762a785491e69362e2a38c4a9a5334a4072805523e62ba26c3c5491ec935de2a48c389ae32c244fd8b069ad732444fd8c929a5334a407180e501ae13546244d698a9a3caa6a7c5491d7134a66948d4381c6035c5984d3f8a922e5a694cd291a7e350c07180d71549350e65680e301ae292c06b80e3206610d42a48c4a9a7f153c69dc0e31a73035c6214d2981c6345606b8c2e9a0b153475e4cd18c8a2ea2656c1bd117d32ae228909d1f39329e2a48ea297e7152463f49bf88a209644df4bc18a9a3a9a5dfca8314262a025d0c0e3139b03944e64b6d989a284c62544cd899a07fa5b4ced301be34325b3c54f0a9a2eaa5a8c25127252d2600a843707c24bca591c54d0a923d3a58cc54916312c86251801e8b8b)))) (q (q (ReplayFast.packedGroup 6 0x3fcc5068d768b9f068c6428749187d08260d182e10ff208243a787490c8a129c9828c3a84130f0c104824b04b245dc75d8a111a09082622682e103563f2c392815f1f2230dc02b834b04120522105c2db011e3e7c2e7807b01ce082c1c5885901be0364642889f2636349242cc3ff0c9e0b8406f80d918e642b41ae420b81ce0f0c10580d918de178c5068ffc841709441e1864f05c251a406f87250e423e44397854901b221640f6835d1f6a0814227854d065631b4508820b1e99173e16d808f01ce0f0c1c585cf2542190606c8f508b9f037c06c864089b7036461942db811e01ec7cf836905b6173c5db89250a9e039c5d2874f094e039c5d284db19a1173e16d854f170e0b6c047807b1f3e0da425a80e717490b6e047807b1f3e193c2e7886d124a0ace128844d01ce037c1ae82db05663ec427891a0924b023c2a780e701be03643f9489597ae12f4637486d8a9e217606c8c5690b331d43438c728b9f01ec7cf83690b9e023c2a78859231a12d40738dba90b3023c2a787f181b230c23f7c74f0c8a12f438345cf811e03642e7470d8dca21622e7cda3011e01ec7cf83690346173c07380df0ff21fbc38687f08ff3068c61a874918e5173e12880e701be547c3968f7728d2153c62c8c610b9e2f523f9cc5518b2021c5ea47f1986630dc5e884bb0e9d1fbe36987498a0a1914492470d986230dc214874f0c8a129c8658c3a8da7153c62c4641986630dc0438bd0881b153454243898aca3feca2f8423055b1724838420ba562453c7fd40c1841a186a047c07b1f3e0da404780c1096a040e0f289d6818303042b5808f1ffe01ec7cf836904161034327844d055a0e243208251020519062b58e910bce1d3c50584a71d16109c7c54389889a193c77a8e930e9e094425389811f1a41ec3b286eb013203fc1c442ad8a9211342b58e9304a20ab478185e30d5e1e245058f010a963b42156c251089a0ab2206cb85172e01dc5ce85e314163b0a107c5490819082e060808f163e15241e28a11081903060478fff00f63e7c1b481a301820f8c930820b22ee46dc4928299050a0e8c1d58d3f0a0a137c0f28ef70e1a3e3c2f19526841734fc32794a703ca1904105810396a2083c39691050c361d8c7d389810132040c1c4420b8c9e3bd477f874f094e082c4c046419d2a3a4c74885e70e9e3efc25381bd1f1629dc211842720663a2a0f2c54910b90306047807b1f3e0da40d180c10ae6015c1a59177236e21b449282990a0a0a141db83ab03ca04b60968edc83cb0f144b488550a1e079433a85e30b5319342c340c1811e34fc7ff808f01822c7c2d48dab071616044e545a99d223a4c1c584818a8e3a2a060c0c1090219042e487490b524c6c2c086d3037a152454045a98b52245a3a4ce951d261fc4211842708563a2c8928aec8c830574320891726364a7c0db86d3912a19960708cfa8c83068c55e85a9a8ee153c4db44819dbe3b848768e8c881b153478040c182ba030409bc0db18a1030603b885c811f3ffc03d8f9f06d2120432285d50b520f8c2068b950cc23a4402b834b22ee46dca1c824b04e2023c1fa864108c20ccc06081368cc311342ea82510afa1cb43b987ee881b17542b2840d0bc61abc5058661122d10361f185d50da6015c1a59177236e50e41258271011e0fd432084610666165c09bc5d50aca11349b4813702be1dcc0a484df0cca423c20646d38da6165c55f8ec28da7175422686d3026e1cb43b9874904a21fbe0f687ef081d1d2622683e31d323a5c255854b1d1604c4202833d14ee092c78c46d3889a15943458abf28be1664102842325b20ae22d4c07b1f3e0da47ff84810b522e443f985968b53159480a85a88cc3159434586d30a1a16622d4c07b1f3e0da47ff84810baa15942d48057069613fc34881470a361662320c565003e1a2c28985988b5301ec7cf83691ffe12042ea8565034616a41e289490fe605443fc82510c82170c8ea90008c831124330854120021d241a483a90c82081411f861b0096525a320c5d50aca20742cd94e70cd21902330c5d50aca4bac5118661231d245e2a689168ff31fcca3245a9851a2afc47e4481834612045cc85a908ce2e4493089830ff22e54282874f124a129c26d8b8493072e642b281a30bc6282c5148b8f13be45dc8c6892504962a5c26f89830ee652d24efcb9903460a045c2825311711fe65cc8b9d0956153426d8b9b20262e122d4c565078a21542cbc54d173512062b281a320320f8c22684670902165c2f18a0b14521a1c7678ef71e6a096414088b88b2f165c77b85050e0e40822cbc5650346096438689250b2e16a477d85e70e9e129c41587f9126516a678b872d0ee6431c7f8820508463fe40c885c90b51249602b834b22ee526c8db470d89be141490c8f9d1df5165e74885050e0e5192240c44d0aca068c78485e3141628a42408ed30b2e0a0438645978aca45dc8db918d05322c1414284290076165c49244818aca28a422681a304b2260c45c8773050248641a584df0902277c9594f09889a408c12890251e120ab615684ab0eca551c397819103d9409606d84db09563142811d0231d2a404c81049a78786269a811d0230a9a153c74b8f0b1daa015c25583c3134e02740de8a84a047404c74c84ab1f1a137c38350138d16177c2b2834b22ee19d480986bea033) (q (ReplayFast.packedGroup 6 0x7342e987f3128e06c2861c5471c6a39142b492af2183152c72449478e2e407c4c9864d08c616dc2ae47f3a292004c91681cd03620e8c8c2830107760c5c18e819b0fe6161c13690108fe74c24114828288a714e492c40a38146174c86084530fe60e2c0438d11237e01dc67147f38a8e4302229d0c10fe6174c204838b01ba114c2a3894700ee3b5a860c7f30d0e021c67d80d518951fce1c5808708f60f8c06f80d9179a153c3f94947896a3a2a4a1d1211285227644e900887630f2c1d846c38d86251a55ec94f1579204e2b3881293bb035c4ee50b581ca23ca462c569118942ce21a952283130f240c4418188660602857c3c9159142b61e29402a1430df4a61408f831a023a2f7d4231b8101c62b7807086cb15a490640a3814617bc1b283ff26963ce65e78f38a13b054444985db077e1932835d06b19bd3ede2bf889102a10d9605185ef1e6203641b24f3187f236fa578ce3d11c3151c72245ef881217bc80491010cf212ec34e8af111c20da22f7c4091e620da47db84bb0bde428484e80e31bc142860718916a0d3037c5a34fb79f6e0f2483485e12141428e9fe8e00a143422484ec0e3286d2bc613686e30ba649449758af09e6f152479b508981c603746794f3188120f2484e805721463cc48c090a10792422483290ab81be2202844d0891bc1428684e840921464282798c5d31e61428e1ad905ca143015c2e990a11e6317848008ad507923cc400550a1879246046d6c54f1b56037c6d64f319e62006284ec29110b255d2847c54b1d2d423606a8c2ea1130f24a8d80df20c941f623183f2a0f73a9c2a28ea2a0eb332c06a8c18a0d70354616506981ba419665c8cb5230220422c7c891141605442c78576a0c3153c72a505b8a9634ca7ffc2570e75102e27c86a8814710242058fff20b6028c828505f9c02151c71443839bf61e446ff413d897622b41c140a3897617bc1f981e708124c74051813d08c5416e205840920a23ffc20584bb0812440482e84f9115a24a43ea81e901b2416a82ec463203d416e25d84f9115a24a43ea85491849416622a94ba9fff102c2048fff20a3038c1b44fff88163ffc824504d9992331c5a383372097113c3c8504981be03645e64fff9ffe102a800c64d228207540d94fffa0023fca5e7c0df01b22f3a34ec4f921f608640008898852313e4148440b9ffe12ec20591010bde0aaa205cfff097644042f78916870713e410c413d8e2e12ec88083c921fe535427c869d115a0f0449482cf116a056428a840b0032090c005813d0705102e025840b028d3ffe7ff8cb701ba34f48008de109f20a44a1d4fff88123ffc57b8368a083543489990c6a07b1024804503b9a02035462850379a060354629503184ae5434899951ea05f33cc812c0d51885408e5098daaa013118c33c4fff9ffe40061ff90fb093a00041ed84f911313ffe27c8291122d3ce666680d518353cc6025815709f210c26d1c44f06b901c61e2870908ba1d040298273015e07fc01780712581031e06380aa96d72bec50b8a78951b15345834a058a0a3aec8ac4985853a131238dc44913091bce02889a68c83128486145cf8a8e3b32047c5cf1b4612d4379808f140a190407386f2832f03645f9408f811e1bcc2e78da3096a065c1a5c0e71b3d065e80491b7040a45dc12590230576153c2a48a8d037a069c38d8196811f1bcc2e78da3011e0d2c25a917700a201ec4d38fff1e6240046cf808f00a2269c8bb824b06964af4579854f0a9a3ce42258b6b2516343a800cf3100a2269c7ea4f3180a2269c25a9009202a388c1a592bd00a2269c8bb8fff20122c6c125854f0a923cc42258b6b2002342a811c5490a9e316a80cca1525b540562a49578a0130d2c3ec46f38b9e368c3798a05096a40745634a058ae62812379c5cf1b4612d469d44978a623b3a1d8c6f30762125c77c5001869613fc8584fff80a24a147e5c0a90e05368e6d1838b1f953ff606a8cf49ff303642a68c789f97173c6d191590a0a0f240478fcb1d763fce2a780d901be2f527e5c08f0b9e368c8ac850507923aec7cfcf9d0a9e03546794f9d8a9e310a7a6c54f01be341a79fccf71e2f03546234ebb8a2e10ba6d1cda3011e173c0288cd1134e0f0c75d8f171e6a06f406c884f155a0c54640854d1422081a79ac0d914a53c6606c8c729e2f3aec6d18f0981b230da75dc0e71b47023c2e7805119a2269c1e18d771b46153453f8ef9037a284477b8315109e2c0273ec0d519f1368e04785cf00a2269c1e1854d0a92036c5258c4f109e06f42ef8aa5062a2db26bbce9101b630ba14ec16d0539334673e8cd11a7739f46d04d258896094c83d4cd18a9e36625e0d009261128362a68ab28b9f28341c585ce976f036476d4b518a9a32422e7c5cf00f62ba657483689447211477b4a0d8a9e01ec69d836893bf4c3c20949cb894e4cda4dbc5d70491260e2258f3f29b125a633993a70cf525260718eca924b134458140f38a9e03ca436c5490a9e3cc242cc54f17811fe62a78ed28fc3005487d47498bbe25222e7c07b05b703941b442b3a42a1dbc3f0420b8886473a104c54917b9023e03d82db0412023c07380d91f3e0da42a68b390a0a4b8c59f420985b6023c03d8f9f0c9e082c10482b301ce03641c58c728413082c16d83c3011e01ec7cf836901ce036410485cf0bc6) (ReplayFast.packedGroup 6 0x2d2c5abc0a316ad2d6e6fa8b598a8e38425abc0df1e2d2d5668385471a352d2e683854f197921ee2a28e548dfb13bc39a42bf857e373215ecc01057a30a2205cd931b22209c6b343df8892407a153c4bb263903fe6098545181d028e07f8bc701461794a8d83df054e2d3a1efc57f01450a9e05185e52a362f1c07f84090a96102c5ac40a38146021c05180ff178e0a9c3438b54854f03fc1ef8bc70812402469b40a390f60a9c2f083df2a3603fc2f080a3178e2d345ab8b5b16ba0b841e2918116961bf4313cf7b26f10a9e15390e901fe0f7c5e3840920ba189a69bc547169d0f7e15383df01fe2f1c43d8ca70bc2158c45686278c4e2d3a43dcbc701fe21ec44889931fb121ee07f82a707be21ea699cb3f1a57151459d4d118e4a1ccc9e34bc781fe037c06a8b3090f721ec5d38545175521ee2a38bc681ff03fc343887a99db43cc781487b81fe44f443d4be58a8e2f5243dc0ff071621ec07f808715234f946fc487b81fe0e2c06f8fb68f3332242a28c908d43151462d40ff88121e6420580ff0f321794a8d86a119fe152c2bf8cf28d433f9c07f87990bca12e4051887b17ca096497484df243218143b986a11eee2a4431d4be58bca546c2bf8d0c957703645ef487b81fe1e642f2951b078a21ec9f2854b230234dc676833725d2137c40b487b81fe1e642f2951b1fce416a3ccc4091fce41747f380ff01460a9c43d8d011a0633f4227825921021eac3d686ed1f223eb404b8ff1230602d421181b717ca174455d8521016e33cc3cc8a5e97cb33ec43f854519e633fc00b912e90f703fc15380a310f6344407180d916fa005c5f2851f1795344643d8fe701fe0a9c0518d2b0bc23444697c017205134466868d1108c6344a695c87b1fce03fc44e8df890f73f9c07f80a3078a21ec69580d90bc246045f24d2b8a9634cc69b84631a6921ee43d85471a56118c6974fe78ba603fc1e2903b1fce178450988911326410a7f3d03b01fe0a9c7f38563115a33fc2a583df19e53f9e81d8fe7054d3edea1e8fb69fcf50f47f3503b81fe028c81d85e10b72264c06c8be4a07703fc15380d9207641942b188ad21d22f525f2cbd117ca209c5f1506581b20a9c832813d20d3316c2a28c5ea0cb0f7c6fc503b81b203fc81d8563115a21e2826c2290f06539c3d9503b81b23fce2a393e882a317540a84df99a1e151468540ff81be37e40518ff301aa4ba426f80ff1899402e2a58f069fe737e407b80a301be035462682591fe606e47cd4ff3889e1c843d285ab20761a8c81b4df9854e37e406f83df20493f9e1ef8fb79daa15147684dff8d9a1fa26fcc2a7078a037c06a8df92a0a362a6fcc0d50bc250d26d1c5e1142522ee06a9434854f028c153808f11762dc405182a7011e22ec06f8087168d22ee05182a7011e102445d9537010e0da46d180e3196d368e20495371bf1301e22793989177028c153808f1f6e3fcc60388bb198e3f9c6ff4c07996e3f9c6f048bb81460a9c6038ff3011e179c327840908f60f8c170900b01c60da428291ad1176368c661500b854e102425a90509fe7023c06f880c9f6f028c153808f1f6e179ca8d868710213ede05182a7011e1a1c8554ce981be37ba603c645054d203606a8c04900f16842bb47bf9b3a201a34ec80d180d16e61e28fcc8b5f1b347da440182a2282c1ff85af07dd0a9e15384010812102e25c85b90f7d0a9e204869d08162dc4153854f20122e3a205c0a30d3a0a9c200840913264024674854f1bde37c46f58cb70d46102a674ced719e63b4c38a840b85ce113c12c900b0c3d0a9e34e84010bc2028c0d18409078a284c4c98ce9196e37a42a380dd1bc2102c1534ce9878a178450988911b551a7634e8401132633a483484092012264c698c54f01be2d3a674c40113261a7483484010d3a264c1e285e11426152406f8b548d3b100434e8ce91326178420483c52012037c661904d20c933a64c9840920123fca5bec0d917a91a76200869d0146264c4ed856f1312037c66488271969262606f8cc68d3b0f1420085e11426264c05185490a8615bc34e80df19d2209c698469d9326037c04f4463889e09644c4940a81ff4864901877301fe503a200c69d0802546c29c88ad203e102423148ad897622b2200c40116fa22744594b7d8802037c5be4fab8b2e2dc25bec89d05552d9e06b836888031a742ea8fb7080222ce459854f1f5522ce662854b1971100634e85d51f6e037c155c917055505ee5b38b7c827b407c25d8401027a00740bd88b2a08721fc679469d8d3a410c21b83ff269633ec2a28cfe8d3b102421b83ff269619e434e90508b73179425c83c50a8616e41f9489d913a4402821c0f7081210dc33c869d1bf303741b44861893a410a21bc8611c4a10dc6fc4e258a96153c712512584ae481288fcd7b01ba33ea88dcaf717d9443e67980dd1ae543d667f80d5189d42368468ce0a1e7151c76b45b98b72118a86bc4231fe13f9e25d84010e9e3f9a494c337102d028e20480a3128e24a479c934b07fe336e71e8cd781b23072494c5470812028c4a38cd71e724174a8d85390976440472a88ad915a24a266bc4090146251c66b905d1e71335e20480a3128e335c25d951b0a7222b4ab189298baa1f542cc850f1251335e0518409128e435c66b856313b6336a86bc409218b251c07b8f38928f))) (q (ReplayFast.packedGroup 6 0x62e051800716d2028c09e818b1206102c1ef8479199e38ac679447988161a8c051813d07be058c2ba80df1c7a35cc12c874b0f3e1c842249086881704f40bf8d1301be3b621efc0a3027a062c23c4163814604f402d83c502c60c26592800a82c704f420080a3000e05fc095816305ba08a484480dd01c621fa175c5471e050b7602d85752996467c1ce88b1079905fe26a80a282c710042e987f2827b028c1e285b902c604f42f2951b0d8e32942a385430ace32a209ec1630ff216e409e80a302fe0b740b282eb0a96151c6bf88051af50bae0518165000e0bac47d83090a96151c6db88051b610c2641389d285d735846b18d511bf2357216ec6c7195e32c46518ca1104e327a0bfc1630ff216e409e80a3113a05946aa840b1ae5059628180591f020b720b1c0a3000e1fe414085b9027a11ec1f1812b05a205fc30984b90bca546c31d80e3199a338467e8d03294e3dcc19d89eb1362541c396816502c63ddc25b91830f160c243a182ea82ff038c0bf80d718a105fe456817f01c62334051800711960f7c488c0d71899232e071813d11952336051854b0a8e3a5ca2c89da82ff22b409e812b05a2028c00387f9050216e418180e3199a338468194a70676279c2a5854702fe201467d48ad8b7204f40518007119a1794a8d88ac919b04ac0718ed31d16353476c48ad81c633ca44ec6c719491fe62e980a308021fcc59291488b73028c2dc84f525d118ee9338175074a18ea2dcc0f70d8e16e406e80df1b0116e609e80a3000e1adc07b86c707c616e4181828101ba037c6c18d531d7a0b9ca5386a313d11b1e0518059083516e607b84798fe6100209eca27014711e40518b930b7211e4051813d01be2d4a2dcc47901462d5c5a98ba313262ef22bfc5050e0d11e623c90e9080111e65668401014615fc23c85b916aa178469844798afe11e456680a30ff22334a8d86c70a7222b444e48cd8146174c69047f98afe11e456689471222028c466854b0ff233dc4c98eee8ff31fe44138eb4919b15fc23c8d228aff11e45668947122210040518d070afe264c4668b558ade0c1223ccacd078a028c23c80df0a96151c7778da31dd511e60518478959b346c05183e31a6e2b3468e85e10a963d7a566cd371a362d544888b5d1bf62b343638ad127c937ee0518d211326152c7b04b5d928e09647098d3716aa028c1e28dfb16b9384e69b8d1b1a4724440518d2313264fb269bcd1b014641746834d318a96151c7ac4d1b96aa028c1e2847901be2d762a585471dde26347754b5596ae028c48889470afe2d5467b899316952d56051894712222d5c2bf8b5516ba209c82e8d21159a342e2a58d1e96bb028c82e8d2296ab33944c993fa8aff341c2bf86c71e452d2e2a58eee928f10044a380a31ca22d54669899316952d5686284009223028c043868716ae2d52466cf1d0a8a3c8244ec5471eb521862a38eea8ff317ac4c988cd104e33922bfcecd1e4a209c74f447981be3b32218cb5d197910063fc843108021fe405183e30afe4404488847888031fe42008431800e2272200c6130ff2342c1ff900911224d2c43084012202000424484870862146c1ed4d0b8ff20da41ff934b15ed22662a28eea8ff3028c3fc80071efe1fe400380a301be226465e8f7b1be92d2e2a58e6e919b001c69189931ec5226605187f9000e40547ea85e1194d1fe668588990ff22d2c4668b25196d342e07b88990ff200045a588cd083632e606e8d3c919b2d2c44c88cc969722640518f7e91332d2c3fc80a31a16384c06f8b251985106e281889908352d2e3fc80a319722d2c5bb80df164a2d1a5a5ccb91a3634c40bd8993169534c6051905d16a5346e65c80f71a6132e63fc85d30002342c06f8d3723e632e468d8e2b164a331a715c2591bf70b84a0587210e461e943d488b6997332e45928cb299732c9465c88b30a8e1784660856722f934de06f80a320ba32f268dce010a8e152c71488051c61342e3fc80df1a362c945a5c54f0a9222cc4028d0a964b0004a8d853909ea0b723fccb250ff23b4c2a78dea8ff32c9469b87f9119a2dc23fccb250ff234dc5a58dfb1be236fc7158cb7146a174c81f8d3d1bde0f7c6e84e2b84b2037469e850325d237bc351861f0556129c2f084909bf72c944668d369b9b159c2a148cd855636ac402c56713b50f7e1ef88048917129c24547f99a6e2d2c59287f91bc2151c6f4856722fa1784a1d47f9919a1fe2664c64d0ab923362e9903f146a3b0c66488cd0572153c6a6ccf310d6373476b4cc981ee153c8874b2581be2c946a68cc9168d353659280df0a9e2d3c664c99302f52c9606f8b25199237ec66189931c55332659280df1a6e2d2c1e285d3146a002c66480e3294632746fc8d4c99933324700899327f92c9669b8fd9146a153c5924fd981be34dc5a585d3207e28d47ec854f10d63f9c0718d909fcf038c6528d671b9b373480f4fd98a9e038c6c94f7fa87e3b3278bc2bb184134de0518d371e2e37941e28e5500153dee4c993fe9e2f34dc05183c50016236c72ac05720a1086e6838993043534de0518b4b0ba634dc68d8e131bca32f45bb8dd71c32385c6fcd01f066e373622487909a37028c68d84bb1efd34de0518b5d0146037c46d4d1ba43a17847ea4b4b944e2d2a5e3c5710bce45f25aec0df1bc92d2e2f3951b0146) (q (ReplayFast.packedGroup 6 0x68c15e84bb216e152c0718db51b6e36e4170951b007a407c29c82eb1add0fc603884bb22020fc401981a3054e0af4293cd391ae50fc603884bb22020fc225cc071003a029480f4479916a01c21f8c03303460a9c15e8087003a01c42e984bb216e038c6c88d931b1a0b84a8d901f0a7200f46b382eb85ca22d215fc40920a10af600e80710ba612ec1e2816d00a2281cab2908306360bfc1dc83a3073602ac7ca80d2807b094c313403582da014450395652106048401582ff074602aa019c2bd054e0f440198087003a01c42e984bb216e152c7448e491d0e3a0480f84492a7e4b546af403380e2264c01982eb286e102401982eb057d00ce03884bb07e20fcc00e83c5007a002c01a8033036202a4088403d80e212ec1f883f3003a02940538111007a06c215ec0710976440415e82a7010e007403885d3097642dc1758e5d1cae396c71e901f089254fc96a8d5487a3264c03842eb80e212ec00e83f321f202a445a41fb80a65594841831b03f60bfa15ec2a7003a01c425d90b70ba60af44c982ab08120afe00e8071097654fc82842a7854e01c2043c08700e3174c03841eb8aa616820ecc0d71aa90566277833b20ed048e0ac8146813f17242d24071813e11e42938071024643a476b4123878a152c785898d05d501c629390e9003a027c29381d9060612e423c80710b1e187c03591bf02461adc0f58eed19ee29f46238ef305ce0f420f5c06b078a048c8df84b9057e33cc2a38cfb131a07aa15fc01d00e20f1417382bf0c42263445d4621857e111c7e18621085226544f88119189a1a8c6294621960a2c2c1e88aa4857f310c53c8715057d187e0f390c31c79163e1e288ef0039149e23c801d013e01c429385690b1e0af430f458f803a027c03882bd0b1e027a30fcde10a96276c6f6458f8a4e15a423c858e8b7322046f0458f93b6245a293c01d013e01c415e84790a4e151ca1844b9a6fe007223cc01d013e01c415e80df01c603645ea8bcb052221e220dc05304d6429c55c81fb0601086600993c483b3014c13592c9214e448455c8301266a0e94a6f84d8813f00740ec809f0432106c22e88451dae0a4c175441b813e076468082bd1dae03746c08291122908660ec809f0d0e0e2c676409f83b2007420d809f08ba21143228cf3052621fa04fc1d90836338410c8cf7013e333467e84791a060af4679854b19fe0a4437e8ca288f31a1c1c590428837076423c801d0836211422e8293204a168c1e28547287a178406a8b6c8837076423c84b9057a163c2dc841b0b1e12e417382530e961c8439187a50f5222dc0ec8479206d16e638a8ed91da6094c3a5861f0e42129c3d290be8b1f0af40ec8e8b0b1e0a44847458f81ba359225cc09f03b211e400e84b908ba211471e829311c112e615e81d9013e38f406e8d5305224302242c54f1b7d11e61c5868708f20a447db44798d0e0e2c8128547223d102e2a38e3c83b300740ec884501be117432282930b1e121442288f683b3076406f88e50522102c48041d983b20b8406f8479097216e4148840b0c42094c82d8d0c8c43189c9f18d128b73076406f847909721adc04f830305a21d4417080e319620cdc35189ee89731a1c1c584b90b1f0a44548458781c624d225cc38b11ee1a1c242c0e30c4111e606f81d905c2027c1818ceb090a1adc67886a309720a442058478897333c425c8ca0890b1a1c1c5900e87a31a8c15fc1191335076604f81d901be337215ec8910815076604f80df19b20af435b81d90522102c3be41d99996086466982bd19be1a8c64f833505a2076496a84ef0fa211244fb8f910cf20fcc24293bf199e0f444f942bd8d0e0e2c3c042bb857a0aec15f440b87fe127420544b985a20ce44f743df8bce14142b2869112d1085e102915283b31a8c8fd416383b2454a04fc09f02c60f7c1c5821687bf221c00e409f803a221c04f83df1da6106e80582910ea10f7e04f80df1575027e2d183df013e058c10b440b87b610fc84e4309a9ca0f9204fc3090816027c6798ca3052207ae2a58cfe813f102c1ef830908360a4480084791166073491690f90aba092c31f85c9033608145be809f27c61a8c19b85a7226607aa25bc30102e2052223cd3e119c5106e06c8bca88170f7c20580df0522400420c90250836073491690f90aba18fc12585c9033608140f689150e5a1e8c2d3854b0d463c3220dc40b01be0a441554419a11e3a2a205c30901be03545f644018ace49da1efc3090b462f1c00e8687230a0f7c200836887bf1a1c1ef440180a214148ac913d2002145c0a390d903aa161a1efc1cd0b0e44f480043098b460864184821704320c2406e83df01c633dc6808cf31a0613bc19d942b0a9e092c87c8cb687bf33946708cef19e2338c19c86a325aa13bc224865f07e6153c3e484a7196a1ee4aad922c86130e2c2d18687230a44f48008587039a10da10cc01d08b249dc29c889a842f224480083ff220219e42c7855b091210fc10c418b857237420bfc54b0a9e37720b2c59906fe08fa09ec663042d028e83d854b2895007609e80a302ca12ec200806b164a4d2c00e92cb22b6067a09ec17f027a1b1c5b080df168905fe09e8fee82c710cc20c413d880243a405183c5027a016c1848163014604f40bf8575000e10041ef818b08160b7411489db0d01102e051805b0835) (ReplayFast.packedGroup 6 0xc408a49a38792151c4d19436914301541e4850302da14dc75d88a0952327a46f2406f82da0124858842f06e601bc1a7839d01552806281831093df0cdc06c8c1516561e462288790937b352c2f085471b9a351a188c311137927b64668df0934737a44c7c5e11b99258609d913891f72dbc50b8aca91634d9c05486888f73130408b44d785f64c04a6987b929ee00c426b816d05051ee617d94d30062043a344c0592716141c29b41cf88aa073a1f5c3f7016e114412b926e8563137c3c7413b827637ac47d813b82760ac46e843b398260354662413b916217cc1588c050d120ac44588de513de0fac0018b710d0a0b3c1f1926108ce095c036828113ca30144d380ed13460ecc09d878f897a1e3a1f5c8b107d617ce18883688bdb447470a43eb952227bc15888b1180a0fac6df83b30bca258426f80d5092212f465b43b3856236fc12989ef180a239c1678ded089622c41f18def140232dc2f68467050227942f980eb13da0ecc4c745ed91ce37b442785ec87d729a460283eb1bde1964344c0d5196d19662f282fb097a1a221f5cc0511ce37b406a8cb714122b3c1f585ed16e10fae2258257016e025c37586ed0eca1eaca8683eb176a37c22f6c44b07c6274c26f850508263e3c6f887730eee129c35187b90f9e420c32c82d30bd92a4615888b11bc9289e3b5877b098d18ee39787750c7527be15889ef1bcd280625982e71a4927c619d877893df0ac4738435d9fa6025a196c451060f095c84942b1912641244589051116222dc4f789f101ee0f8c473830708ce0a04167812b089603645958c0104ae2794158803d06b90c1e4f883e3109e03644e98c0109be1414183832c93e327c4828806d1412112c06c8a4516562a7c12b80b7012e1bac7d387650e5a3dd49bc84a70e9e305a4f8c9f120a127de53689f3866e1a8c3bc49f182da213c22583e301b2274c26f85051f1e305c25383370ef21f7c3518c148beb541c16985f493df22c44f449eb9c32209c70b49e981b2302a4f3c257016e025c4edc6eb1f4e1d943b984c693a70f0c75d816d00a214dc1ed845f053926c62ef95129337177c2b29512932b039c6ec4993893a476a4a3c4f5257d245619b937690e70bec4394903916e22d67388de6916322d4458889d116a224445bc0d901ce3032458cc05116e224445849019bd623ee06c8c1091ef036460048e99bda23962a28de8919b036460b48b5916a227445a88bb1197016427e92be9177036407f48b59bda30142a28de9116a22de06b8d3c916b10d42b38c05234622c606d8de6915b01644d3489d81b2038c5f3489b9ba2224e06c8c029123140c971488384a606aa43fce270a8a38ba43cc5451bb91b1632386c4908b12cc441480588a2096484947f98f5a1fce22888e8828b05145af47d188a24b123e4c4a10301164ea4785928f53035c49a478b8a8a33023c0d13b2171110600a804b08824f2a3a5cc8b0baa32423a1c0b5217112de02890b1096d1c8e1ad82da8ba7039c23cc01d22320fc6310801d0ba60fc406f80d908f254643a1808f003a17a42a48c7f087f10fc09244798ba611e41f880df01b21d2c0de801d0e4632143a1d31b17b51c8e06c808f003a0b843a687230f52320464393ad22011bf68408f2c8ba718842e986fd0e863ae49e846fd8ba6188400e86fd0f0239d45c187c90fa22af43c547d1803a39ec87d80010cf2112488084a707fe10241e28e7925aa0da43e883db0a163aec34d47d19cf61124211850d081e14dc3b9816d0f724dec66a47c9803a15cc3a4878b8a9a39da3c0d0fb002a44041ff8621081211e400e878120124b2442390a729de224c8fb91ef0c8e05b434d478188122744310477da0ae259a3a8c0d918451bf6044903d0ba51a062ea94e51039174e31081e7081241442a785d28c430074310911889b313640d84621857e11e400e86810c420fc406c86fd0e86023c3a581bd0a9a0ffc64182a9190a2ab46438827062a0fbc59c845d19011d2e00e8a528e87036400e8c228dfb005450046e98a9e394a363cc8114423212340c621003a0fc42a686810fc219e41ff844901b22ab400e8c83291a321c251833707b6108ca8b46818a92007432fc0d918fd18fe5048aac87e3153c1f8463ba432113c12b949927e518ae00e8f348c430074784461f8dd2025a2e9c01d1ca637dc75085d3003a36ea2e9c01d00ae15a4a1c8683241a09a41e080df0e2e3422019c58100d611e401985310a9e39c2019c01d00663b3a2d2cd7300ae3a2a2c7c20d08521f0223cc58108f11446a058fd11fe112ee253803488f3039c0358479003a03642a78c0c8973037c684447981ce0fc600e8d9887a34c74a3d862b15a90bae00e90b9057b13141f942a7878209a493840879fe23e4468840718092143428893868067153c6f3401d80e212ec00e946b054e00cc0438934854f0a9c03884bb2a7e0072043c2a7078a021c15e801708f212e400542bd80660f44071821b96963b32043c08700e212ec880408787a200cc043809f8a96153c70a4087806601c407b821b1be900ce01981a307e20a9c15e83d105d62b7c1f883cb05d6021c00e8071097642dc01985d308120f441e2854b286e50f47868f0b1e0e23bc27786a32a362c1ca5a8735203e14e43b98e97089241343d1809e85d7007403885d3010e0fc415383d10066)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dc40808acf045e25ac534422f88960fdc9ab849f23321d946f484230f4a15a48bf822f0496506a080c44b0a4210a43b991991f163e9c7bb87a307ea0fdc2538a69134636fc6038f9b02be04041698117196d268e90d81d70496025c04c9081016a04046f78043006232da1d9c145006a0084481813b13de27b41d98adf15a22d1a1d9c40920a2015ca1c854b07921f7c4c683b2828b05146f280211346240a0a2c9f9006a240c09d814513da29b409d803512060f8c4de831094db2ddc6e2838314dd05164fc80350042240c1e4813b13da05144c6809e828b00844818145027526f62b489f6828b15a40a28a6d01c6152c1e489bc94db152c02d856907922aeca1c898d1c5e1f7c23a8cc4828b1124228879f0289299e27887d093f300845ac8903027615d44f8c3c90a8e2b2471242138aea27da01ac02112060f2409d8213089627c46f8888115b600d45678a1722fe29a412593570eca1e9456890811bdd00d622583c908523e2486583f7094e2b44534880d006a0c424f8c80d042627c45ab89ed13f2240c09d8ad112060f2409d8a1716ba299a4fcc13b1206084c4f88b5713da29b48bf824b13f2112c20492d521260da4253953e94db04ec4818ad1004204ec5ae8a6d15ba2da61fb8b5f885245d25aec44b08120f8c96a836903f6129c849824b22112d5e09d8adb13e1084e1098903027600844408a39286d180e2a5860296a7487c566c17306a1084e109880c94df2b4470b42138042240c5378213013d29be09d8903147227c601089ef8796036434e4021804204ec48185f3896a0c4229ec26b0e22269c427853d223a4b0c0da402194de008489c89030276239c5688acc804329bc01091388a7b09ac26c40218812240c09d89f10be6112c02b89ef15be27b44d38b471bde29a46df82590fe61eac3d687690dda3eb429e80970042460a4f7c05711ce20344f78acc968f0364600838318292b3607f80d911d127c620485f30812240c40683e313e111fe25d847e9577140c2924a6f952229ae481813b07c615d453589f7062129ae109880c94730f244c64a0380b6251a4cec015133927de232879e93e3213c27c89d293df50e43ef495b87ee29aa49ec7170aea016c9389209036124a64ad8f74844308840ff48fb8636559244dc5752749220e25982e712b6427a40bc0b709cd1f7e34182a78e2e0a9a3e8c2dd04934b44124919d07720d42353c05304d64d0c19f8a03028d1a9600a8443045e45fc99691a68c0b11948b444f18aea016c1da83bd050a487a23fd17308350cbe23f832e8977117c854443182be02521eed1cb12790e363b59356827704ec4804383a8164c0c3f9413b8276226a018c4bd05f6534c01886588277203409d8903086212ec07b838307ba18144818431070603dc18882570c9e112c23d812b0e9e129c4158f8f1eea24cc1c684f08c0b151c3438b7a87bb193c225847b1bc22dcc12b83dd2192129c4158f8f1eea24cc1c6833509e31d94278935e87bb102426f8505102e0cd41b44383886212ec481813b0fbe112c1c1844b07ba1e3c26f84130ee61dec36687a31f4e03dc2a389ed15be095c3029125012e1f448d886a70d4a059c3d7902a87bb27c407b844b07ba1e3c26f84130ee61d8c9ab8a3914de24a453443dd88960f7456f89ef04ae23ea1eecb7f1be238cc6e7813307b91f7e09d89030862112c25d8383110627c40e7c4bd2602534c3ef83a9039d27c61e48adf062227b450789ef159e37bc290906d2a190e0e6f08e0116e60cdc1c189618562205a441c44b11062b7c32c825713da27bc47dca691bde422c9ab48839bc238045b983370cb20e0a25dc4bb101b41244068cb68977240c4f88903086212ec2048369089620d40718df1102237ba25dc9030792220c50b8961086227dc47d8acf0852432c41a84ba91f70f2447d89f9906a299a47dc05102da0224225840907c6184c01a84a70d6e2aec6e788fb0d4627cc21484df0a6e117c4fc4abb84a6464a4fbc9030792281c44184310896135c35584df08261dcc3d189f71be237bc2e6908093ef27dc533c0d918291aae1e486aa93ef112c4f988cc9107258421889030276220c4f8ca050621263e2b285e7091e14544b44883889610244f6888306d22044a9787730ec64d5c41a8a6c9107112c1e4898f00de137c2098f8f0ee6129c3b18f7721064d5c169888314cd01be503806f0031263e4f6844b0cb210bc26f84130ee61d8c9ab89f714d110be1e490b1085e0dcc1a783b707720bd41ce900d0365204635184ef13e11aae858842f06e653c41a74431957610c455d896112061aac4084989a1364d5a408c31100b2140c8f9898f131214942b3881101be268a4c4c98919d22b3406f8b709313331c5668b468d572aec3558989197232da4c4c0df01c63272355c9030d5625844c789a312062aec4b0813b16a626242f2813b12060f242a18567052210da5a9cb530a7217845ab4b538792150c2b38b5296af1e7c224847511652d4e06f8810931f0f242a585471c62263c7144b25866e1e4255dcabb164a37925a2c3c91d76123a592cabb13d128161e48a049577258455d8903164a0c42595c4bd260245743ef4b258a061e3c02c91f313da2b7c5668c1501b237ba566cacd0f212b7e5b880d916552b3619b89a29577240c109c8a10621084610882128063) (q (ReplayFast.packedGroup 6 0x43645b7867a90d30f1c2a6885712ba217a433c6891162218e0b690e090bf153c6c74857a8fa10da408c0e5006e15c41e394a1006e23cc02a89a722e622c40e847158e2a3b5a3c0c9bd1c591de62a48adb1dbd1d4e2b38b1a8e733a4423c8eb08e0b0cdc8424703a30e4242039c07328d91a9e25f86158ea6379a2f9ced91dae271c766441b84f2074620d816d03a117c6028816d16ba42c226cc50d00fd106e0da90df074a07421d9c50b00dd074602884d880df515435891cb0dfe0f0201bc03703a201bc135921105d718541b4422f88f23d52037c03700de014c4fa81d1045e09ac01993430d4e4ec400c850d0a164442117c26b157206d420d821d86020d143c041d1806e01bc1359211108e483c0e8821d045e42d41d98ef705d638721d9c9bd13ae174c78a42eb84d6484442385d3202908be01b85f100dd0876029833f251101be01b920f13f201bc44d821d06d2211c433421d80de00dc44d82da80df00dc03793590aea4b24029826b241e4d0c35881d727622dea037c03700de09ac907821c80df226c01bc037110e01bc11785f3137a0ecc62482bf05d50ece01b888700de08bc1d985f39dee387415f8d8708023d521d9c9bd045e00dc03783b316cd12fe78a84791b410ece2008e2308b219e2117c03700de08bc6068c4907e20bae639840117e508be0378037045e11e402889f5110e0bac5b68e7c85d708bc01b806f08f2379c1758da0845f01bc01b8887045e3d5470e84011b0d08be037822f01b23ba2117c9bd006e01444fa806f080211641f7822f1c4501be85a8037110e01444fa806f16da399a063c54d193101be06d803700de0144063888701ce31346288c4718a61a8c27480e117a64a2419587790a9e112433c8c4285d700dc1ff80370d360144019816d0caa1c0c91183bd21ba2d5c286850b07b501be03790b4830703945f6406f806e060c03742bd8a92323a0c1d46b097e399a068c54f1e6d031e01b8887137a4332037c45907de28c4175802f057a11641d9806e806f00dc0638c6701b23b72063c03701b6060a01bc0d1018e00dc574417788962042063c0d105b600de0288903018e05dc4d3954f0be6034401b80c700a205dc4d3890301c223e201bd2bb006d17ce06381771206034439c8051134e553c38280db187631044e38c3e82ef031c42b85f3257605da42bc0c710ae30dc06c8e9090af03442f980371ccd1c160738e8e8be7031c2ce81779cce30dc06a8ce6818f031c13c921b018e05dc95d84b79cce17ca0bbc0c704f22ae491880510b3a05dc86f40c7818e12dc2f9cb7719f203645ed40c7896e034448180370b3a01444d38f1502da031c38b947b16ae137c42b854f1e5a3ca42f98ece806f01440b689d105f6534c01b867188be02b2063c263018d12de25b8e67125e274227ec0c3001a4d4a25bc0d101b6039c6288c4d18a6271c623443b8186003401f421da436167422f867082ef49141d284b681a30344a36807302ee27e427e85490a9a10ec10e89311dc508762a4854d087624c40718d9a82ef51b403981770042034427e821c887b15247b5421d8a9215344348931043905de27e90b481a351b4039817701a213f44fc854f129236120bbc0d109fa10f40bb8d94887b10f427e885e887b51b403980d113f213f45c18549087731a406b8d9681a313f421e946d00e6034421d87050042153c4318f288e0b00844318704887701cc3588019243651ec13a830107760c7411f8b7d00aa159ca7f85e9102610e498f850f08750346358805528da45cc5da8567257e10d4a8985e90a1e142ca9690b301a20f6a21ec4fd177a51b40398021216a153c8ab42358ace10f411a4bbd89fa51b45c18bb580e6008485a8ba38a9221a25c1ca9900aa159c95f8435168e143c28585f92a5a0f6c2ab81b096ff4f9c6844b6d89ae274227ed46d00e613f45b68e6720f101ce02a845b04f201cc93947058a9e038468644fd878e13f450b870513a226f48b9854d0a9e399c71189311e551c1638284fd22e626f45bf854f0fff1ffc62a4b7fa2e6218e4de854f1b5a45b42248e671a123cb479784751d9d1c1627e83c7142e16760b68b46846b08d42cf859d29fe176438285e889fb218c5bf921b00aa042405484fc96ff218ca36801900aa10cc9f74b7da8f6075c90d831d27a9218e2b38b6d137a2df42a4886296fb399c5b6c05502da13f627e8b6c96f7117c06980ae8ce343843384b7781aa037c6244b738592183a5b7c375105d01ce057807303612db60a48b5d82860dcc99a834e96af052480b81428e070d3c3814b47898254f24dec5a313792b7606b8d4095ab50b40d54a6fa0de4202536c62d220127e601091071c09214656a931d28fa47bca3d477d90a21df24f7c749055527b6054853693a305b417d922321b926f60108903134700744b5cc0901b2378a480d083097a383241bc5451c0d1ede8868e0684270074109478184d64ec47ca87b702e22ae41e0475388f2383a2f8c9d10aea1164a6285f083a34b240e882a68be70cdc2f944b7a50e12da2f9c9f3106e50aa290c05907fe0fec21984fd0ea60f6a1fdd10107f64c6c316909c876701641e3800b07de08be1eb93b280df0f1c27e806e828b1e0483f41018bce15cca8940219202240c09d85f3004100d61e7857a8043008448183c9027600d40a283b31be2) (ReplayFast.packedGroup 6 0x54fc2538f8f057d03061e4801b0006486c125854f1da62dac745844b01810afe77f8f0707ae3b4a10ec021006e07442a685490a9e3c3478283d71db1074601b81d104d6483c079840924360874828424f806e483c35880f3081209ac90d8053003a2dea086c279243648c44cb8037003a04f480291730e22447408684c883a303cc204905103a207ae13c9231132e106c0f5843683a307441c082bf006e153c2a6801d049e11d606c8c54849f00741eb80d918d907461c0853d01e60afc20480370a9a153c127844b03a20da423a83d71d564b5475444759d924b54763424f9d8a0f5c75241d180a20afc2a7854d0d6203cc01b844b0be221647558ea908ea338c0b687170caa24241e084df0d32093c20987730f464204125921b03a117c61eb857781b230f229ec0f30812414401b82bf0a9e1534079853d0aee19ec2f880d9192119ee06c8c5e8be3112c19b917300da074412593791f621cb426f87a301be1aac2178d348aef036464c453d857e153c1c080370a7a15dc1eb8bc88aef00dc079844b11ce036463080df13e62f5426f85f08a7b0afc2a7853d01b2325229ec03701e6239c06c8c62870303cc20480370aee0f242a185e1070110be225908087030afc1a1c5490a9a036464542db8a9a15247b842bf857e10bc16d42bf806e007415f920f03a90afe079840920a200dc00e82bf068648c413c8ab90d62014440d84f916ad0d0e01087b6857f03cc15f81eb81e6102401b83c90bc2150c2bb82791572486c91886b100a213840e8881b1f2a2d5c287839b248a093c1e040f3806e0d0c3438037068603cc1c08de50a9a153c7778ecd03d63cfa1c0c343070210be13c899724610e061a18847068603cc29e8037003a0e04588834301e614f401b801d07023f541a180f30a7a00dc00e83811e9a0d0c35880f30e2e19541e086990cf64144127c0370792285c02485e102da10bc0aa84ff2a7a0dbc127467b868603cc29e8037003a0e0433d84df0d56414233dc54f1e4a3c8c78f8b0d066e1c0c382453d806e00741a180f30702153401b834301e60f5c7b080df1a3e3d8c8b98037003a0e047af8037003a2c7456d8eb5066e42140718731126a1f3c4e984df21210f5e00e911d099207ae25095570bc21ac438b865507821a64307860906ee0f641eb81ea89ff05b40a040f3806e1a1c27f854d09fe159c01b853d01e612ee1e48ac9122d03ce01b853d09fe159c079854f07922b2479d40f38a9e00dc29e807301e612ec0718d8e8a7b01544a340f38a9e159c02a801d07922284281879f257e150c22485e101e62bcc68784751e7913fe0398037003a29ac26b44bb806e0ece2b390ae86870d0c1d9854d1fc111fe5358de2876701cc01b801d0a9a29ac41b434386860ecc70a85491eb10ece01b8073003a0ecc10780370a92037c69688a101c636ba1d9ca6b1c150e060108e0286870e041d9834328fa39621d9c34328fa00dc80a84a122b241421c0c34328fa00dc00e8e03069b1914010434386860d3403980370a92405420d8c7501ae0e021a6c34300e62a421a1c2db0a9e0d0a10ec3c900a6002c1358ab9214e007425d821d03a10d0e16d8343006e17841e485430aee405401b801d08fe14f21a1c0370f9215246d582ed81b2316a16dc03705b300740eac02109ad048e78d84791d9d046608c82431315026e27f90d9024500de01b90570135065ea3e8858818b51f4579409b85b6065c04d8de7006e368455f8ac68137065c16d809b1bb2553c6ec8037157e341204dc09b032e00dc16d80c514ca388c0cb8343006d031604d819705b619ec2a7803705b2075479680c51e4e1a3c6cf42d9806e3c6c55f8d4e8137065c01b827905b619ec04d86af14ca4bac17684368137383c01b8e21018a386c3478e1f0136075620d9050832f0b6c01b8903032e178c0ea89d712fe36820eac19705b6240c0ea8d9f1c460b642a784b885b3515401b82d90699075616d8903032e00dc2f1897f1a8a065c01b85e312fe0b6c4818ba30f2e00da0cbc2db1206065c0ea8da1006e266c56341d585b6240c1d98d9f0cf6065c01b81d520a10ece481819707661a4e2a68206832f0b6c481819713ad11c67a580771e89065e16d819712050b6e33d803701ce1f6423883430d1e0aac16d841ba2e61bcc20d468fa17648c4349803688e319ec07387d9120611c480e456b81b6313a238c3b3006e11c4a2a834d1d6e0b6616c89d088e3217c16d43b3933600da176c5df0ad642ec918827928aa0bb4357847107661a3c33948638a8e3b2a420d1731b551f6607381e512051e5e02894550d62472c32383c121b221041bc83b3028d135e4de8e08868709e43ec42d9a9e60d0c02884d702da0b64005814120e61474a704343868643643cb933290bf00dc0eac68b0bbe1594358885f036a06cc13a81d521b24cf242fc68b0bbe52c486c94f48fb3175417646938aca1f64345920b13690d363ec834d0d261f641b7929885b353cc028816d2736195416c481b84f2218a344c5471d9d19ee33d89030d1200dc408d47d1b3d1a2633d89030d12015401b92bf1642240c283854d1906035c6d34689806e51f46a243b18926007c1d8467b81ca240c408867b006e0f1c42b938d12ba153442f467b806e2044481946d003221a4a7980550ae2141c34488b110ce05c455c881b0bc6))) (q (ReplayFast.packedGroup 6 0x42c3c68a0b0c46156a19cc0dd00ee007477e825d81b6314a06ec0dd01ce0074084c0d9167104062ea83e481bb0f5c080807701ba153c003801d01be039c69383fb1e5103762a7801d04ba036407381090c7212e4003801d0a422f6c06e8bf482130cdc9f9872d0f46095c00e810b1e5a42040718e23089236242b3810884bb00740738f2f1d721e1c21e410b800e00741ff83fb0d35040603b81010216039c00e84791771042e2a7800702162e2c5d480070f1a11da085c01d02162e245d2878d1625042e00e83c502160ce45c38baf0aea09745d6863913f62d3c599938f17561294992835484bb49242249211049615245d393f104ba2d8a19cc007003a3ae41ff910107f61e1c2ad869b129e188c7e78b8c8217001c00e8047147e28ec1ff910107f61e347e795390ab504062a7810b0202007407381228217040400e8077000e039c4d9854f003a3a840858b0f0672038c6c4410ba492112400e805b0aea20040238a8b1e5e02dc06f80971a121bb431c87ab0df9011e00e83d1263a075ca3d840328fe042c023855f103252f21aac49913210ce62ba938284bb0ce427687a682030f5c00e80071d720ffc88083fb0f0e156c262894f0c463f3c8024077820201dc6f18209803a240a080c077020223f403b81010a923b7c1e1895d0519040603b82090202523469f41018412523403b8dab0412523400e8077020216044018e5921f619e400a844903ca29fc77a876d1601082603b82ab041201dc44f820e841301dc1558209081201dc10781512011082603b858d00ee107c155407784ba01dc10441c58aca113c12b8389040a431c3e0872d08461e8c80d9442818b075c2b0947a80ef097403b80c50bbe15245d9897f1219031612e8a2500ef097403b80e7018a177c1aa868712fe07121aacaf91636082e00a9556818b039c03b80c504ba038c1b4820b00da46cc0e2420b80ee031412e80e306d22c8c57980150096110c4dc820a83d754ec2bf407780ee039c12e8b1b0d0e071203bc0e704ba01dc58b8687163101de07380c504ba040407180df01b20da463280770d0e09e203bc06d149e0f0c0f583550e9e31a403b889486ab3d141aa876c83d719144118470818b097406288b701c620946a040c584ba03140738571078e097407181eb086a264c9c58d94865f10d49c5425d84ba0cbc073801d0d4d0e06214842715b10cbe073832f003a37dc271880a865f039c00e881084bb0404073841f03ce188400e8f188203040412e88ff020209747468573065e26c4771432f8a9a378a12ec10104ba062c2b989ee84bb04043be801d1aed07ae42a8b22820304040f58dd5003a2652104c4d701ce191470241eb83d6302426b826d22ee2b720f5c0d90efa00740f5861503d61c8c0cb41eb937a0cbc0039211207e35248ae826904ba0374661863924461afc1e0921508d200620cbc9bd18210406080819704123a741e1854d03d63aba104c01d01ce1ce20cbc1010412107c0cb410182021df4080838110a2106a234d21104ba09a402d8573273613ec1e0892b068219da20dd03f003219bc42b438182021df41c043d7803a0364073847918e50e0608085730e92174c7ea410184f204042a7847486ab3d1c5d842bf8a9e039c788427981b2093e0738c66841351f423441eb92ba3ab20e8c4b509aa0da20ddc0df01b22f5a079c54715f501be74788911ac9000e079806f006e030441a80031f3d01ce2a38a131bd101be01b80c1106a000c2f28073138620342a4854d00de3c02039c0370182000c0398021106a06ec0e8854d00de3c1a0e8c8e701aa233a0ddccfd0a9a239c67f4073800606ec0398de511b6000c0398de5006e03042f289c31cb106ee0dd8037018220d457b41bb800600dc06088351e7e000c01080c1006e07440dd8daa83a300dc06081bb000600840e88503135907462f286a8800703cc01b80c1106a000c06f80d90e320822001c037018220d407981eb01c6037c06c81d106d2000c7d941d1806e030406c80df106a074407941eb81e6030401b80df01b207ac32c8fb30cb2036406f8bdf11ce090e2a68be083d700dc06080d901be03cc32c8bd903a306ec104406f894201ba0ddc0550ace13d429240f38182008495d880c8183030482b80f3006e00740e881bb1d1a3b9406080770d0e3b7a0ddc1bb03a203040798409006e42346178a0516cd06ee01b80c10c8a03cc0e880c103d606ec03b90f2837700dc0f581d101820d3434381ba83d700dc0e880f301820d342a481eb043b1a1c10741eba5c6115c88e84df135e3bfa0e8c0f3081203048288037003a1d3c50284c8818300dc00e81d1018207ac3bc8de283d70304907802103a2093c56d8840821b158c4e1862f0b8103060e88037003a03046f1801d0a9a15242a78ee31dbe0f5c76540c1818209e49188997043a07ac168923104f2265c35881d1006e15240868dab041e23248b9955725c60f6441088df1606090c286917b134107ae0f580c0843b074407984091bd237c46e885471bc245cc20d8acf06d253b427790768183087406080f3006e00840e8854d0a92153c15f840906d254bc3bb87cf09de035c6288c2f06aa4242060c02103a203cc01b80c10a9a15242a782bf0a9e153481788e721e9030601b86ab09be00840e880f3018200dc26f802103a203cc2a685490a9e) (q (ReplayFast.packedGroup 6 0x153c06c83c91862263462d418782ca02542f080770062061c2a784c709c640540c486871e3e3c9406f83370f220d92271c3c900b247cc28184d70a8612442b384a701a2244c43644c78a92224488e84a1094e456406c8c7d18ea0cdc0c4882b18ed0d9679186591a0d061e0b280950bc20f2403b85490a9e061c1b2901523023a7a1b2c3c91f9e150c2b38ea2830f0f2444880d9186a263463a415f8c8e178430486ff0d3d02560b2807700620d9427180e70a9e037c06c8c59089a079c2908c8714a62f6c5048aad041a1c1405b872d0e6613b43b18fa71f223204263809508265354000815f030d148655f8bf3038a3202271c36502ca01dc06c80e709c615242a78c5901ce03642f58c7301ce036409580590672321c19b8c7f0a564afc26f8aad041a1c1405b87330e621b943e780650f7a1972271c0e701b2059403b854909c631cc27dc5df078e141c26b953b0e0d138ea3e8f5286cb01dc2a480df01b2039c61b805718fe50e43ef8bda82f745dc1368ad7202505960b2854d01b22cfa0b2c0770d2600c40bd854d0a92153c1b284e301b2037c62f81e7089a32646458be1066e19645048c971566412ca8b8c910e96108c2b1881d21fe0592271c5490a9a03643438c8a86cb15242a680d9187a322c02b94390fbe24621a5cbdf17c61c645ee417b82f63fe21a1c0150f8d05ee03b803106860d2c0bd850306ca4b9421b436586ca20942a6854f086e2a3c58a84e30ace0834399870d23450d962a6854f07c60d94753434b86860d2a271cf3d0e0a2c521a1c07700620f8c02c812306850ce606c80e714a501de03b80310672138c1b4852511ae42d46bc85e10a4213ea292c4e300ee2342290cb610a4226b227dc4d71af9138e6a184e300ee00c4292853d09f6035c3428c468a7b149427180770a7a24c45958549223d14f6018807709c6149419c87c928fa15242a781e710d63b6476b87911da60624768452580ee2732290c5a307c61d1c30244ed88a2095c24190c6867301dc19c8d6506d215d427690b5215e35e2276c07711a20ce603b80310672138c68a84ed09f7035c7ce44ed939a1c449e880d7188e239c62644e380ee035c467433980ee345403b857509c60ce425d833900ee03946d0433980ee00c4a8e857507c61524276947d067113b60728ef489c701dc48b805b00620f8c271916927a21192271c20f00ef01dc071836901ce2d9437c87c91d7d01de8288031097e038c03b84e30bc2135c2a780d909da2ffc19b8bf91056129c88e8bee89af0f1c26b44ed81b2264c5f744e381c615344ea407781c612fc03b84e30f925522271c0e300ee1e5226bc56d0a8513262b690ae898b11449ab44bf81c621da25cc0e312c512660718ae488ef42bc5fd44758a9e317221fc0e7190107462a48c8a80ef00c406c807707c6038c1b485750a92153c5fb833917dd01de07180d901ce07445fa4031806201dc4b542bf929a06d203bc0310411011e0c485608063011c15f8c4501ae35d40188a0911f900c615f8047188a035467a8b9100623a3423a80771dce2bf421f865908ee0a340c48b1e88ef3b941068ee12082153476d854f1dc61f2476544718a963b8a234c503083500c623a8047057e01dc2388c451db60f245c880d701aa35d467a805727a2002c9348467006211a44ce88fc88d33b9c02b93d11dc23b943518b9115fa153c76589a714f602dc2348edf0d06032c35b897a88eb011c15f812c887f011c15f843e88e3011c15f80770aea15242a78edf06723b2a21fc54f00da3b2a15fc047057e036459a443d898618da208c3c313390afe02382bf087a104407180d906d246cc632843f18662aa42a68c6d0c8231542c7854718d60624634443f81b20f2402b88a71ec9104621e82bf008e01dc21f854d0a9203642088c65186631c46368c6918de0cdc0c4904b18d510fe21e804701b215342a4843e88d33f14878870e887f31b451c8c68887b011c13c441f84da524c37195212416080a20dd31f25c10afe023841b083e0afc20f8753215d107e06c80e304f222445f8441b808e2bcc06c80e304f22fc42a480590a064afc634441184f219640dd436580b615d428191a313ee1c4c29b4339878e016c2a1895f0c09048e3aa916901bb1754232404781ba107c06e80470fc2153c085c01d092d011e2a780dd008e00cc19c8077003a042c7748efd14fe2c04091820d0cf211243b68ef516ee33e498d8efb0a9a3be4820843f1ded061e26f89088217106c12e80e10a92042c7668afb19e636ac48b84e9041a18e438b8ed71ffe3b4c87f94d50baa158c1e086990b32108c20890f1219d042e06d8679188e2a947338c4b089213a4106931b0c36092c12b81b5132e3132023c0dd00ee011c00e810b1b41011e19c807701ba153c1b281e7000e011c066843d02162bec7698eb3041a02dc12b86390d6e1c544ba897108aa4ad2085c007220219e4085862d030e083a21ec00714f20fec733433981ba0ce420fc01d06ab4ca45ca433981ba00746bb8355067200744b384be8673153c19c43658fc214c219cc33906aa03744b38ecd09d2039407083690b4a33cc1ad86391da63b5c39d824b06ca36aa20dc0330807036c525435581ba00742018e9106aa3682201c0dd08060ae400383fb0a42238a201c3551ce50f468408ed686ab15d400383ff2202) (ReplayFast.packedGroup 6 0x220204fc0250052027c0188b7100ee378401081230c8a01b46f28a69089a00841888dd114122b3c05b876d1bd2270c15f81010496108c7ee41239bc2008406280210ade5464857895f11d103162f38f32813f009401480771bc200c401084c91bda23940918077804a240a014c029004a2b7a014c025018a09741848077046a00c401080e306d223348298893066e036401491b3013e1c64605844d070217347d7409f80ee46cc19b8309046a00c401280210a8e027c90d81d728f6092c023844d1f5e2b0c56c4029912603640108029089a027e2a3809f03123842014c3370686152c1e783e70ec21d943b386d90e5e1f3439e81f103de514c1258255049a06c40da81b705a60ad41b18a4500520c3c16286fa868700841a181890d390d0e2a5809f12b63e22080c56302020afa184c031004a00842b68077061208d482980590a06106c185c0d9282d0c260188025004208d45bc856d00ee42bc301425d80620094010835b20a200c4012825d004108d6036823485db10ac8dd423585da005411a83c30f8e4142176c235018a00c401282ed0042270c4af80d918160084601844d0ac6270c60b83370baa0afc125830b07c90bb611a8031004a0bb406c89e9089a300c6078a9f0eda2912176c025046a00c4010835b20a108d60188025004215b403b81cf00ee009409180310042132407189c0824700c41f184350246000424e9006839f10cc8d140c580ee00c4012834c80ef22dc012c025061208d476140258a9e0d0c176802500ee06240624077861200c4012823505da0d0c03b83551d9a110c76c91b315f60f2476982ab131a3a2c817820d039e410476b44438aca12ea1aac3e30ace28d402c85030f3e53fc20d835508c910c64888d7c881b1bac31d4343861208d469d43338b924b72184c2ed004a10c41e4830903121032184c54f0686038c1b48025086246cc06c80df05da08d40eb947b24360e8c1998283053e0a642ae829106110cce02b94390fbe2f52184c30923de14e490e40c5a8f6075c98480c5081a18a493d83328863153c11a83648687153c1a1440d94260d560eb947b018a18949844343804a0d0c176823506aa0d960738d9886ab062438c80c48687153c1a182ed004a159c1e381d728f6486c2a183a305060efc14f82990aba166c31285fb0c990d0e11a80e301b2039c5f7821318b10bb611a82ed1b550cc62268fc485db08d42a7854905d90c1e071899e850f1e4c767425d80b64f4211ac06d004907ae8818b0081db399c076417b93ba446a065c4232a65025602b89a680df01641984025819601bc04a802502f606242cb4187802a110c3ea900682f702540128d3e81970254012835480df02540128ec3019601bc04a8025173200c44738596819702540128ec3012a00945ca806f006210241f1926101962e7c1438b9d0a9a0c1c5cd40cb8786009404a854d0a922e6c4ae8b9680df02540128ec3012a00945c9807700b200c41f181231a7d009604a802500de032c2b184bb0a9e009404a8496819700c4065806f004a025403b817b0a9e0f242268ed3030e3b6415585e1230240bc745865904ae3b5c849930f0e75061e0f5891682f700c403b8095004a01bc065854f08123b4c76780e119e60aac0bd8ed90be613a42ee82fb0c8e4cfc7c6417b838a05ec74540cb819601bc01280950a9e3b34081c5670975032e0378025012a01dc06581030a9e3b3476784fb1262038467994d5146a1c5c11a8018820702540128916819701bc012809500ee153c0188ecd1da63b3c1e3856708a2245c27d949f1db23b5c25590930496095c745893d1d6501be01280951b550096018809500ee009403780cb0d0a0f0c0c38abf0ac628842a1810304ba312406a8cf929aa28241ad8b011d2202dc10685d504ca1c5c1e086990b32108ca9990f100cd09761e18a21157e09720c3c3c312ba061c183887301d90c1e4398e66830f0f0c4ae818704ba3bdc77d8e911dfa410410683431601097609b882904b9061e02b9439030e312406a87df19f1061e3ef8186843b100c53f40cb806201bc01286850195061e81b80e110523402081ca7f151220a454340ed96ee33e2075c3f5226101be01283c30062025403b812b07c603ac2f0911d0942224425391591de60f7477885491dd606248c092691dda0c1c03740eb80ee025406588cb1b51032e04a810280cb43bc77b4039868a1aea012c21d030e02540188077098e0d942068521059e11341f185250ac6270c27194d5141215346278e97160e175438b8265016e0f0406580250002466c4ed8487086254f2012c0b7041a00e40c980ed01d6019436d8024807325b44bb803920e60dc42cc8415028d149610e8187012a01dc26383650a42138c32c8a090a9a3c3474b8f071e1640c4583452180ae1a0ca1c82a709c7153487a421d898e025410e426584ca2534a6844c7812a2b1c04a901c86cb02541074187812a01dc01883e30a9a083c777816580b2048a04ac0950a9e0d942a484c7012a0594018818709c60624473890e89c7036459d41eb879206240f544c7812a059403b81870a92153c26380d9166d131e2f083c91122150c2b38ba686cb03645994187812a03640738b38812b05940188095030e0d9434285490a9e037c06c84c718b606243438c5d164a318a263cc610cb22f521b2c6850a92)))) (q (q (ReplayFast.packedGroup 6 0x152ca1e8cff0ace22843cf8b9b0892185234dcc4f1896159c20d46998ace15b477f46938792314c6278c4b17da3dcc2f08a1318991a3e2a383c90a96036407180df04aa2ffc5fd8bf7066e24c42f08bfd14260b847be8bf884ab140c12a82e10d1e42bc64c8be1104e228459f468f8a72159c2b68491191e3224253825315a90956281868f215e095464b468f8a72159c2488c8d097a2f72341caed0cbb0364551465194ee18be06c8a488c5b0ec401345cb81ae3592201c0d901c62faa1d8c547076251642a590af1d2d0ec606c854b18720ecc61e4027804e0ec479a8a7e8763009c0d6c0e70805009e013862f07ee06b41d880d901ae2c040768da91af210a48cc8f890b962e521d8c2bf07ee2ab46248c7317b6038c214919917ea18b47c441ad8ca2036406b8d790a8e06b41d88ef48ca331242a380e318fe2fd40d68493003e4fda317c3f7004e18bc73380e701b636a485a8683154918be07380db216a06b42a383b1189506b61fb9367271611242119357205a0f4a013c629035a18bc5808a7f07ee19440138ee9085246647c48b95089205140764027960229fc77e85471dea152c77c8651057e03b44988efb004e3bdc12986a30ae22e540a284490f764d5a013c12b07ee287c50e82930892116c9ab8b95004e1daa317c1ad0c5203640718bf50c5e038c5fa8c87066e037c5ed8a530a96151c1038c7f1262321441382e116721974396866f03e2094c64041ad81ce18a406d8aa514960fdc070943517a606b40c18c470d0710a48cc8f89083b172c59841ad954a292c62980e5216a06b402c8b310a8e312c2b389310cde314462684ab04a6424c2248439083919be22d82928cbb1d8c7bb883926ad195685a86398c721946624863b81ae35e231cc0d901c62fd2317caad14a631cc1fb842901be46647c48bdb0c5b2ce42e5c449028906b61fb80e113fa27fc1288027035a1dac22885cb0a96313462887c5189d18a63118d768c4b0f04000816f102a162c86e462381ce3c22310c0572769187e0ce922f20ce00fa058c5c7026a170c98a91e30161186e3f98ed6826b0f2409a461584a206b216ec00705b90d6e02b948f06b50cfe02b8225067e0c32302c22925bd180e02992a906b517ee02991a501550d6e101835b03fd17ce10286808bdb17b476945f1847617b22f7c33b09de3ef22f6c5630d01174e766858f1d151736688844b253516e6a948d108b5b11c476545a584a242622c7cd110ed23e4489645738c9a4c222b8c4510359156e118819c8a8709ec0b980aa8a7b08dc328827c806b112c68887691f2200d41f344e7816e0944688844f09cd14be3668fad278d14b67f683811e0e151477f4527849644121a1ca271f5a1b341a194fc8a4b3d5c2a28f528227129c0894521869a3b7a27dc8991ddd087e10f81db0ded13362a28d7a898f1b34513448780a22422221ca7d195a2bfa1f8ca0712690f967d68a26879f3de438243999f5a53f21c8c3a3046d0e06688844b0ed23e443594363a32e089c0ed93b686bb523c2b7805709e6080c1adc21f068a0f021aac56d24950d362a28ee2868718f43f4409b8776026a187c01d11290c2e00b88a4861317743fa42d9860e149a162c07b06d10b0e8b8802482f712640bd42bf81c22dda147c18d0ba509760c683f084ab016455d4071801a01c2108c0371b8d000e0018024818303040124181893a060201bc0370049013602684cc8247048c56f41bf89d2255a049c61f0825009e05b82510dbe1bbc7d686cd004e025c049910b0fd20a3c0df8391042214b2126c25126f108d619f881e83d300540268a628247048c45b81231169073e2ea856d08724fe440941ada6ae02dc1ae41238246268a0b4c3c90ada04d62f28542824705a40108135024615b40e7889c82d3008409a856d0246282c2f08ded11ca059e21a85d50faa05a43aa4135824606b40b381351c2200842a28e1503af1784a8c413582ce04d40f4812282cf048c126813513d2008438c801d02cd04d60128123035a04d46f2868511d104d601080c51bca36fc01087190ade225c56785d50622015c4d38a69016e04d401cc24b040600e49754135889a025c36586eb036e1d9409a855e835b048c01281d7035a179401089c3046a384406f8cbd0a8a12f42f642358bca00844e181e98d0a22ea0d6c021018a06b412a81e9046a1a1443f88271fc909560d68dbd1b8a37246e7844d066e0bb456580152aae43f20d6c8f7035a09362f38f33004106b60d681e993d6375a0d6c1ad1125075e012812303ae07a46eb82359bb61a1443c41e983ae36fc6f2844d1bd246a4567820b1cd5075e6df8de51ba206b633080208247268c89c81230bc20c2c15541678812027a091c0210246059c0bfc56f0792150a0b3cdd302ce17840bf4167827a00841e485791426376a091c2d9003a048c6f9802502ce5242091c02502460f24411802502ce048c0d684370f8a2d6a0d6c167024617941e4844d03d209442dc905f086e150c9bc87890e5a16b42be41678e32048e322812302ce16e43df882720bd059e0f481238792048c2f38a128247158c85782ab0bde428c41382c2820332fc00e8cba813f1184149409984ae4d8404b80990b5640ac29783990f5e059a03bc5490a9a322a018c1ad132d00a6025840c804b0094014809f00ee00c401094370312) (q (ReplayFast.packedGroup 6 0x3b6424b902f05b20f242f08469140e2e3c50983091da63b5c29787f888d30b6481784971db22bec50c8a1b1d9615e42f5818d0002169476983091dae1c5423484a91d9911a62b384688953094c22589330aa229bc25884a9084a1b522d2c49708af0f246d1403d804e00f407380d909b615fc1e1801708ae09e431c832f140e31cc1a18b388aff037c06c80e7060e31545ea8c590a0a2814412874f0f1e2ccc62b84a70b4a3182280c567086a492a01ec027007a136e31180d9186212e600b95568667281c5f5403d804e0ccc1e485e1142634bc06f80d918c631745ea830918c20b8401e435f940e2ce2199c02704f2039c06c8c590c720f0c00b8a07167201bc1a18c72804f0ccc013835f14f611f6525801d0713036c53f435f804e0ccc1af80e70c550d7e06c8a4e8667009c199838908fa0f142a5854706be036c625895d189d0d7e00e8ef906be3bd223ecc450a8e3b7c2b280db01ae3b746ba84718c8a107609a83de87130ccc20e838888bb0f143a0845d05391076073801d078a03642a38c7f0a9625741034389804e0e241998027083a09e406c80e3104a2fc220ec27901b2038c06f81bb18ca2fc450284290e9e2cd418785111f410cce0138333083a2a9457e801d01b62c0220ec389003a0ec60738ae68713036455443338666009c1c483b108e200746d480ed085211f46248c53216a13a4a9585470a961dcc3b88c4b189e1e8c370888f18a212e462682531ffe107484044b98ac60a4c340845d040a433c598447d803a36a421480ed078a036c2a38efd0c723bd42a58ef9111e3bec23e8ef704a629bc224844f07de0a745ca447d803a158c14986810892117410292d9172911c6622854b1dc6036c06b8edd052235d2184c4bd06110ec61d8801d01ce036406f8c73190e2f6c214833708e23204129803d1f5e0b8423e447181ce007406c8c870a8e31fc1e285a30a96081c51086c70526209c22e8b38876309e406c80e301be06ec6388bf10a8e31a41d88c6b007a0b842a58c6f061e11961848c6c8763158c38c8c6f05c2209c3138b35049601440b680ab25821a021c4c3890762007423280db0c72151c9f88ef488cb007462490b50a8e4fc462543b1988a036c76e85471dbe159c857847087130e2406c801d01ce18e42a393f118fd0e2613c80d918e2037c5eb80e317e2140c450878f166a0e164138c6e8667009c314801d09b63a320e7c1cf08c9009e1d8862d07620ccc0138501097215fc53e84290c8a2a0c129914b29f2112c540820507120e122bfc0d901c6037c5288a43148210a43a78a05094e3e2c51b44b9904a12e434e8a4a8973209425c45018ca20ec6199802707920ec434185010b962a942a3854b16062c1c2b28645145215fc39545cb81b2037c34d8aab15361d3c282878f140a129c55a8a930b4b0b842d24501904a1a7c412869a87630ccc01383b10b9614041fb85470c2a19142188b5f0f52311a30ac54b07ee193c1e483cb0e9e45642538493266e1d843ae83d308521344a178eef0c8a28a42bf45018a0220940bd878f244247cc2538001266e151c3b586450a5e263c77f45cb87ee151c2e580d901c6037c2a58615126a10a4322917517f118561fb874f22b214142538493266e1d843ae83d3085231d45ec87ef18f1172e28088250a960364071817b17ee2fec3c786450e0d0ec61998027076230bc1e485470a963a4c74b85650c8a28a42bf85ca87630fdc1d886150852466406c80df08062cbc5028bd08c2b036461a4333804e185432b862d079219443478a8914fa10a42a3854b150a17845df8253089645d4537907107ea0ccc543468f81b20f2452e8a51066e10a42a5854714b229542f08a1314ae094c2258fae8caf1854013868f0cae1a4a34fc72b15491a6e06c80e31539195e1e4869b16162bfc2a3854b16062c1c2f08a13160a094c2259357071a1d9436687750f4a07c432b84128d370f2406c8ab71556151c557854b156617845098ab104a6112c4c493788d271a0c347c69f07ee185401383c90a8e1a3c34d86930a96035c49a8d7f085217848ba8ad28d27314c6238bed08524efc2a5877b0d9a1a4a34dc0d90a8e0fdc071893517ee10a48ba8f890d362fe2347c69f07ee185401386a70a961aa421491751f12112414883cb1f6e1a3c78346a985223bba353c54707ee0f2406c80df0a961a9c214919922ea3e2422486a90bc21aac3598a13191d1ace1e48a1317ba2cec0b6907f2a7a092c25e862705c23232355cc9517be2cf40b6907f2a7a092c25e862705c2324a354c54b19161a3c64846a7879231f463c8c7517b20cdc2f08a1318ee094c2b881f1166e1cb40b68763139654f234fc3f70c2a009c1e4869f1d1e21f42a584291d2e45d42f08f868d3f0fdc2a380d9186a30e421491751f1230ec34dc4490d1f1c64149462d945e036451946158c5a1854013868f0d351a7606b8a608d37152c2a38a8507662a02347c4b90a06036406f8a5d148222843c78a37104e296a30ac62d004e18543478aa50a962c1c395840900b2140c39b841a8d1f036407180df153a152c2a382548c2b18b401383c90a8e1a3c30a854b0d36035c6bd8d7f0ace178456982530ae22d8402a84f508351a6e62783b318951a666a18b608c2b151c02c85030a961a6c06a86150836159c34c8cfb04a622842b88b968c2b) (ReplayFast.packedGroup 6 0x2c600781e125be51e491788ab059a0c8c984403d801e078496f8647245e458ca854027807a02c423e803d016229ec0138a79002e0f0c5258a77035a29fc06b8a61140e28f41a1818114f902c601e862f016200f401381cf01ba264c00b801d01b2038c06f8a4f14a2290c5208343140a28da06ec01d012502c601e862f004e00f406e80170786073c00e80d901c6555c5278a430162281c5288343146d073e01e833881bb036452640a586be18e2037c0e301b22ffc5038b42807b009c01e801d065a00f400e8027042900f6037803d014a005c0e7899301ba0d5431440dd908603720e7c03d00de073c3148e8f185e2bb4746908d01ae3594502874f170a129c05b844d13021d9437580970c8a529a0e7c0a5007a01bc1c58133802e0f0c6d4812d068612a2052c03d00de009c6218afb014a3b3406d8ecf104a0b62052ce8b1d96068c0528b8f0b96113476881330aca35cc24b86610839029616c8497140a40ba01ec06f007a009c0498017039e02944c980dd01ce0364149820681bb10d41f086910dae0374a9640a5839e009c03780a50125073e013806f0126073c07380d901be0ccc3148403165e30cc5e885050e9e1e3c2538c3f05c24c147d24333802e0ccc6328c730c8a1942199c01706660d0c328864516710cce6338b351552139c7d041cf804e01bc04980170786039c06c80e30666281c31c893517e2163c3228bf8812703642bf8c3080df00f401380930162073c03783f103020d52037c017086a01bc80390b5093a18e20e7c497205e0b644508fb700b2140c2b381cf084102c6013809f01620fc60c086288163009c04f80e301b202940588295004e027c00b8a348527151463f40cd867a31b2058c017086a54540b3806f0a6a0fd45fc8b2917e2081429940a5802e28c204fc0df01b2039c1838c3118b2318c2a88bd4812700f401380930c520f240528e8b185e2bb47468e8f002e035c6b28a07170a02dc22689db1fda027ca538096814b0f2406c840318622a8c6198c3d186a005c5038b2f016e11344ed8545012e30e412c809f1875024e01e80270162024c24380a5014e033427d8f4306863d72066c03d016202940d182931b522bfc5c98251016e033404f828108ce49844b94293807a02c405280270126121c1498c4506862cc2149c0db007a02c40498027090e02941e1829307020d0c5cc809f09510a4e01e80b1014a024c76e8b9115fa139c770809f8e32027a053ceef1dc60d0c5cd40a5804e024c24383c30c2a029c0528a07099a035c2a28c4a814f311c06b83f0814b0f0c04484a9097a05ec005861b070210c438c82a5014a029c14940a58baa158c052461b9ed235d225ec3c30112138425444b19ffa3112243cecb092e2bec16c8ed51d9a0f245038545171e3b4427386611da5024e01381a3002e3b2c24b8ed915f640bc16c8ed51d9a1514768848710b62e3c05b844d012e024c33086ed09be3b4c3d5878f0c35121e0b684831dae3b6476586231da6094c21789870f560b4c3b48486890712f4a9e40b1807a009c06c80e30962120c1e180b1052a281c086833d0c56151463a462b868634aa19ec54518d102c606c80e7016218ac328833d16860d0c63e46518c5a31dc5558b3704a6344422888168c5b0e041a18b3c867b0cf46398b370e32189e4138c7a867b0d0c59c871916820b84313824b067918ae6338b3518ca31c4554882709ce31bc38c8c6a821b31e459f834318d902c61e180e301b2039c3158639093224d45f88bff0702002c5fc85630e322ff4170862704960a942ea80a5821a02c4052810e8c570f0c503448381b2039c1838c57154e315462c8c630792281c5998251049a02dc22684828963037c06c80e7007a009c00b830718ae317c62a8c5918c62f5431586a118c6158c09a8623096118ae62e846f26f227843964623800a0a941988a128c3b14047eb453da3a6475429e83bf04f918566278a070b4b035c6bf448981ae35ca243c16d2106043c25382a51eea3b4a198c16d2aca043c244894d0746121a152d1e528ce456c984403d807a007401382a5065b43a424b42a5803a085607380d921d2316201ec03d065a0f0c00b95570c520d5407380d907620cc431c8c7f140e085459c95090d920b840db82a519090d5600b83c3025a12a412883431b5207ac1e18017095202dc2d280db216a312c02c8215217a13b42118355189916961e18017095218e477a8059042a42f4276842306aa3bda198c0172aae0f0c07380d904f20ec431c8c8718fe281c10a8b39104e0d0c05b8c8518e613b43e28c80854b0a948da432d807a009c0d1832d05b20cc47688497205e20942d28ecc866315fc26d432d807a009c0d182d906623b447658e8b1db2125c81785e10b4a3b3428188a1215e12443c78b8f0ada129c76b832d1da516967458afb0b4a172e745885b09d62e3a2d2c5e1168a137c83b832b25150cc607380d901be136c62d8c63154e31545ea8c59122a1ccc3728f910662315c2a8c50311421e3c258cb33104e3182198c42b1f8a0cc430e84490e862cca234c00120aa10ac7e2824b23fe187201ec03d08d2005c1e195570c5204b425483431b5201bc32a44a98952036c85a8a07166112a631c8a07172911a601e802708d2177c2b2868b092e40bc16c83c90a0a1e3c509896888d300f40138e8b1d96))) (q (ReplayFast.packedGroup 6 0x24d2272c013188e36a406b83c9126a012c507934484374a342e8831f059a0dbc1bc80490436037c27280e3126a13fc68544e59a0e13fc2c344cf81b2039c6394487813e1b04086c0a7021a121c0738524890f0434053809f0026038c2c48934821b13ec053c0a7013e121c08686c1099b036410380e70703152c62c410d890e0e0404f80a7090e004c26684cf09ca43ec19e810c89cb036424344cf87860d0c24c44cd813e004c05384870786022424cc0e70525121e053809f090e17440f08498897b01249ad4499a51a174418f82cd002612649a3804b0ca9126694685d1063e0b341b78379009203b427f8654890f029c243891b072f151406d8ef4819b004c04484a8814f033404f9445014d03361cb80b1093203341c0c0d9066503361cb801d013e12f40668013070219143cc44bd81b212667db8397003a027c00986450a5a14821cbc01d013e029c94685d104761b0418f81b7059a17c41bc839701b2085412994d90e421cbc9bc8c71097a29721cbc01d0d824a342e8831f059a0de42f881b704760e5c24c85ad097b004c4c185b905b2108c9564499a01617b2053c09f014e036419980d9003a004c42780cd068634ca243cc4b0a8a313a053c0a71f6d11f65c78a0705b1029e00e8521003a027c009834308fa151442780a688fb213c5cb409f813e019c74b8027039e152c745409f813e019c0138eef039e10962a58ecc813f027c20ec033004d02c62b28bc2813f109420e802700ce003c04f80b108fa3b8c0e7848888fb0e042dc84290ba6125a04fc027001e019c57e81cf013e11f2212c41d004e019c2438023039e02c421285ac8913152c765442584a611ec0078579089616e401a8d110a5e109476c8c431436286424487690dda3e4406a87ad01ae10bc90c809907ce139426740b180ce009c0e7849901623b4a24cc54b01623c1a244c48909c22e3a243c027001e019c57e81cf016211f657d8465806a2c12218c0d91b5110862708d74883b0fc40338fb68807152c57d43f1839e009a1f0c44d2351024e30d80d901250e16009855a84ab078427e825483bf077c0cd435f987a152c6184355878e159c3a2434b865a3152199cff320d10cb62a58c6c861f4fdc62c42b58a162d12158cc9114b22da463c42a1894e24ca14eca1318b50a561ce8162842b31742a58c9082c70f0411881628047009c0078023007b28d432a402380ce07ac01381cf00ce04b4013803d092e03b46d48429042a036c85a8c510a8e550462580231661085624b800f1b5200d403280ed0c72151c77a866100462e5201ec067004e003c24b8da9006a00f403241efa5be07840f78214852703640524255801e0784a3c8f490c3d01ae0f0901925bd019e033806b080508560f092df007a406204fc1e1013e51e2011d2df0466003c0f0922f28f205b494580230b160b34190810e80d7085403583cb00ce036426d8fe2842b009c3ab806b80d6009c051c00f146901ae033806b014608542a384da842b036461c406b80ce009c007806b09c21fc4033865d0a96019c2bb83c90bc2036406f8c3517a22cbc5098429106a30ec2888c3e83df04d42c892da80d7019c314402380a2003c00592df28f23e6411b8171102a008c1d087b125d6117a033c02700d6019a0e7c757001e078496f8405245e419c021409381c62fc2033c02700ce024c06c81cf01ce0e2c1e1800f014a0d0c10a41cf871609e2049c067004e024c07380d901c618e43208067004e1d5c14a409380ce009c07380d90de6024c007840903020852049c0d900ce009c0078093039e0a4c12a81ee8527037c06c800f068631f45ec8c77066e17d212ac0df01b22f5c6388c6b18ca09e419b8960839f2cd43168b368127024c06c8067004e003c0e781ef0686189c63e41ef870a31c20e7c0d901ce019c1e18027001e029432080b0812700f40134067804e01ac0338093004e003c03381ef01be038c06c80e725be081412a8293053a03640e7869a853b003c14e82a1146248844128b29094e32ac5fc42a1926a2f642a3850518ea1e3c1ef429d879210a42c78bf90e9e281c2538f8b16790a4e06c80e70526320212ad47903c2003c32280b1007a321410a8bc1054107be07180d904f206ec5548bf10792179c5028825166a31942148547010e31a45098c6a839f2ac441280351555027e5e080b080df144c7fd406780ce01bc06c8aa680df019c0e783c9004e003c06c869b15522adc5038a93146a209c5558035156a00f45584067839e0f24013800f00ce036406f82d9013e31546318bd5140e315c19b8b3304a2209c49382b118c1019e1e48027001e037c06c80e3061e019c0378bff146a31f401a8547192a19846474067866e151c07180d9004e037c96f9479040a0adc0f787310a961cf415a82e100ce0a74196825509322fec1848bfc865b31ec41a8bd8853b02c401e84c918f5019e96f820503de1ccc7c886e503c20f240078429006a52d4a998fdf00ce0d2c26f8449016a1e3c0218bfd053a2d02187c0e301b20f246388bf109c2151c59a88270a9631bc1878fc108c9073e0e78364807b00f405841cf804e073c149c00f01b209e401a80e7042b18e451a8c72839f009c00780df01ce036431c827917b632042a38a3518fe31cc0f092df016200f43308b75014a2ce411b928b02da0e6c06ec395022d) (q (ReplayFast.packedGroup 6 0x17842148579177e035c06a83f715a633f47c48449028a4982002c5690452027c2f58b051616112c96f8a3326ae1d943ba87a52a5e2b0402b851f03fe0014125842f1ae107be212802700de003c22b8225085203cc2bc809f079217840f783cd07be035c56985b91ac90f36013806f001e115c112842925be08140798579013e0f242f081ef079a15ec2dc80d70ee63a6c6b28e990f46281c3f98b84879b0f2474a80d715a613849308b99294e1f8a112c027001e1194576406f81e62d54112401f845201bc00f422581b603cc11283cc89031134128847d8c8618f43f14457860a125c182809f06bb0a4416c422588ae027a079c0d901e5085e112930681e7036c182809f042e03cc06b835d1da23bd42688d7b0792015c2408eff22ea0fdc540800f00150d761828689060a11f4148809e867f15bc7cc835d067e0d6a244cf9906b912061e483e18bc23f3210bc305004e003c07980d707c23bd474984d11af613845cb844d0c8609440db82170fc511f62a382d887c30c14079802707c21096011862887c3003c21283e1090110961e4854708f903ce0798b02860b036c06c83f1060a027c00b842508e7147caab8654884b555c77a44199dea1a145cb43cd80463a42182c0d906090d764cc822506b90c3e0ee8b74860b0ac40968579002e0c3c18282b107e210c406d8017078629fc1e68ef70896106425443cd802e027c7cc83c30346035c6bc8709067e0d721c0c0950ca90c3e3f59032860b07ac158c017048f555c04f41fda756320204fc1fd01ce091c04f801d060a0c3a123d0e9013d07f604f8305189e43a4123409f83fa027c0d19259043248d429d82cd06de23bc40f41fd83fa0c141588381189e081c18281fd06660c14627809f0452532c24584e708e50e060fe8381056210921c0c1fd0562027c18283cd09aa0e021e6c30503fa0ac41c081fd0562027c2ba805b060a04d419982290916532c8cf84e704960f349a083750336166c0db85c9034e1c843d2854b042a318c41d8c6087a31e8400794cb233e48e41b381a0872f039c62542b18f36027a0fec1fd060a027c244839703fb07f41828c4f01ce07f41828ab318da027c1e88c5f056215bc2a38c8b04521754a73881c87a307f41828a5918da2acc04f801707a2322c1148569280212748fa81b7167e0b543a543d1802e07f41828c8307922acc52c8c6d18f2313c04f81a308561c2459f844d016e289c07189db012e1b9c5fd8259219e015c19f8c91040a13ca0fec1fd060a027c1e884898c0a0cca1e8c1fd072f0f4404f41fd83fa0e5c212c30501ce091a1cbc0e7002e0c1404f80e517da151428f8c4a83fb0c140fe839709120c14212854b18ad10961828425013e0ccc10a854b0ad231645688c6101be0c1c19e82e108c62f54a1c89291666129c30188fb210513ee62d8b69191112262a58c54872f0e5c0fe809f0ade0c143408332867b316418384b518c50c2e2a38aa683fb0e5c182809f002e40e4185923b059a07f4915833d0616027c81c801724760b3491591b5036e0f0c18285451912295455782d50e122cea0fec3972072005c91d82cd06f6068c8da81b706160c1404f856f257a07f419f824b136a024c0d387250dda151463a8a55155e2cec22690a4872f0c1404f8229072e0cca212cc47154a31345258b69188510664ed94a4872f005c1e1809f04520c142a28c7518fe31a4384841916750c1604f83050aea496406d8425072e027c18284890452122ca6584e701ae273a244c48901b250f2244c0d90911139e2ba805b09ca084a244c305013e1e6c76a4425813e0c1402d84890a0210942a58864884b027c10f83050452532c0d1919f073a122c142805b0a0215d409a84d50a961092272c503234627b43cf442581b2467ca65839d0d7215d402d84250e2a035467988a126e635cc3fb814b26820dd44d585f71349122e2ea87d68913036404f83050f363eda212c05b0c3a2bea1cbc0d91df10c16182891d072e0c142a580d9092d103e00784f6872f0c141cb891c88073b740198a7e872f03641828397002e027c28f8654860b036418243d1802e4b7c0f09479080a089497e8044860b027c18287831f6e027c1828227034640e41859235059a213c40f4305813e0c141e885a51dde2c1c76a8429003a3b8c02b8fb7045215a428f81ff001e2a141fb8b5f23323c1c1398b9a87a30c14212830507a2152c16c43d1860a0074244809f09ca15a4114805703fe092c25a83050806103c1e884230852491c3d98ed30a1e17242258515091642521e8c54b1da63b64225857b0ee61e8c56883d0881f092c139897d0a962e3c226840f0ee617542be44e59f6e0c1618280d71afe027c00b83c900ae002a243c9a715090c1600b809f060a121c1148523061648ec91582cc893b0c2ca3a4487803a3d0c18280170792027c2a28eeb16063bfc22580d71af61c2402b8b97134e276c12c90a515010c1604f856f060a00747a1809f09f6151400b83c90e122e5c20cc49d23350d7e2a58b06848f152c621409f813e013c013800f146251e40f092df245e4bf4123421b946a0b62053c3c911dd027e04f80a706be036404f80a70831027e053809f0d823f8c06c809f0d82029c7f6410da08e1952053c09f0026029c243810d251a174411d9569063e0b341bc821b09ca07849a280e30096) (ReplayFast.packedGroup 6 0x4a6035822501d5044e03580eb013e005c23940eb80ce008e0358005013e2a946228023045203ac621842902263e241fb92df1495044e226844b1662266462640eb802e555c28f81831891008e0028c45154a01ac04f8c2f004e073c96f8c43040a10a4a7c8c4d0ac642bc0114087803a133a035c00500d6021c62b800500d65022043c00500d6311c04f84b9099d01ae002811300d603ac09981fd18b6027c63481291872089c9d5919725be32240db808714aa112c64693571f461d32094c013006a3224094809f0bc219140538c8f16760954126413381d6044c002813301d600140ed80eb0226001410c80eb00d6044c002847b050e151c04f8029076a004c7cc8c312756021c183836302dd0a1e8a585470792027c62e8a11049f027c2f083c918c60cdc4778b330b5e03ca0fec01d025103ae035801321f601ac0898005013e03ac127808704f2518c1e18013000a039c24c81fd190e0e0c642424f849e004c1e583c3013e12641a184da81d7027c03580132aad01ae089800500d60074094806b01d6044c0028133803a0862075d0e900d7044c00280eb02662abc63480670252316c214809f079217847e684fb19122954007806b0e1232342888b3a826703ac0998005022608662a381ef81ce3162099c0eb000a04cc0edc54718a904ce089800502660c2a0b7cc5d067a31841c18b32826710ac04f85e100ce0f247e681330a8e037c23d8c5d060e0cf46308bd521960e0c2538b33056a1232099c09f0bc20f247e691bd0612037c5f240eb8226001404f801701d6555c094c0e718fd03ae08982b104f20ac4089800501ce019c00b83c3013e068c556842b01d6321414984bf0a220cfc64040eb87864b5c0758c808227001462582c1013e044c25190d08227001408990e91889044e002811318a2312c552842b002e027c1f89557189212acaa090cb01ca2cc4626848917d9044e8748005013e0f0c1f892d7189a312c552842b002e3114075c0eb22e903362ff819a800b001401980cd02262d5406c83c5013e257400e918101b6027c03782290ad23bf477d8ef70d46035c6bc851f00ae50e410081ff0656092c0948fad034e03b40db819b058e18942ec85fe82531eb43e985a70cb6172433f41138226107400240cd81b20332043d3ab0432518c22980290772191c043809d29bd044e002810d803a0432066c00521d2007400fc0db050d001600f8bb701b20014066801f08621b0476687831d1e17440db809f079217840f08a1314fa3bb4a6c8725014e1da49309356819b036400f8431003e3bac2e78133000902761d1933a810f17742c586c4809340640ce402980263e6411883850342076c424401f81b2007c0028013013e00a41138219246a4eac8cb82c9036e01240438edd01ca0d8c6ba4087800a004c11393ab232e06dc05380499dc22e44930918304b21b2c39280b51f22435c8d34029825a3a3404f83c90bc2029c5c880491dbe174450981b71dc2035ca6c8d7500521c82024c09f0026555c431401f800a007c11392df000a007c92c853b0f06004c024808701b612a453f8ef507ee127a043c09f000a007c91a82190592465c0ed83c1009206dc9d58227010e033432a80ed00ca18840b7809d02520e8c08940cd971e2e54072844116c1021e92c853b01990126002801f232e06dc9d584530f0601240538ff51f7e3f1a024c09f232e06dc9d584530026029caab8ed31f7e2e3a00fc005003e021c96f823b03de21f496f823b0026012406d8ef5172a109c240404983c2004c04f8f99009252741fa85cd00c907be96f823b10fa027c05385e107924b7c10281ef0fd2095636680f2810f007c00280870c52004c06d8a7f07ee17340328255172a127c3308ef484ab004c04f80890952151c77a928d04761ed48eb4087803e001404f83c90bc2021c53b83f7014e2e1424f8e930ba2284c0db8fbf1d29021e04f85e10792007c00280d7014e021c2bc85d1142606dc930825513060e341cc8b9884ab0f2451e8fbf177d021e04f85e10792004c04383f70b9a3fd424f858915a5021e0d18a3d15021b442138086848f284c5cb41ef941e1a6200fc005003e07ba024d2df046208ec02482550186150a0f7c4970026162416c401f800a007c099c013048d03ce226876b0ef6277c4c04087889a11f200fc1330c5100160028bb701b203cc0438305000a027c76585471dbe007c0118e8c81e703640438645000a03cc2b2813507be035c6ba40f3800a0c147b3406f8ad217744fd94ff00dd021e002808701b204b2043c0d9060a001407981ef013e17841e48a1315fa3b9c770842923023a34013800f25be021c1028b910bde10820f7c0d91d9503ce182800501b23d9a002c0d901e600141c481ee83bf0b1c0ef43898862089651c809e83df00147758305000a173a079c00501e63bb40138e8f001e035c2978d1104a624d46d4876b0dda13845c9926107ce025c0f0936281e70c1400280f31d9a2d5443040f3800a3a3c1828ecd013e008c1e485e10a8e3e0a002c0d9000901be00484f6800b03cc04f845700de07bc114801f000a089496f806516be0fdc1c4422588ae03cc03781ef013e007c00284290ad208a42f092df044a2d7c86583f701aa035c2538a6114be1244a9e8057027e0802112c0f303de115c037809f003e00141e4822925be))))) (q (q (q (ReplayFast.packedGroup 6 0x3d40b28005059e03ac00f8123016a152407a80fb04a2023c0f381a305a2059c140854d13c63c3419d8d7e81eb312c06d80d71dea35ec448820e81d7001400f8123016a03ec12881e7034603ac07a810d1b521134330828108ce01944f28113041a06440f594fd002a0f92089c1e7000a14cc4df83f525720ddc89183bf047d0436342820b0c82110a07ac01f016a03ac002812301f609440f381a3059e03d4140846724c2279207dc193032a1b2207ac54d0cc23bba075c005024615247758c4b01b6106410740b5803e2cc405a80eb000a048c3e48596816b007c5988b91172602d4075c0db172902d61e180b5172e03ac2f088e714262e62075c0051f5502d600280238a92048a00fc01f016a125c0968023153220f407a8ef714fe06f418a8b010a56275a011c02301d603d6427865500ca036c0f586f3068e292a075c08f1dd23bdc77e8253089646ac6bc86f314fe213c0de83151601008e01183c301da03ac04480f5002212a207ac59d0ca903ae2a683c303ca28842b540238786023c624854d0a923be477a8a21098203b44278b01041a035c01190831af102d6002801f120500f61b984bc80470b4c2938996803f007c1e480050046178401e8ed71d9637840478ed9016a1324769884519e6228416c40b5800a37840478ed91dae3b3405a8ed30e2a094c422898702ee24cc67982d310620da205ac0052046378201ed2e309ea4b8c25085e103ce001401e81d5011e0f648e8850f0c12183c32585532572201c505403d800a44742539557041617841e4829106d20f6450983f51ed20fa43b0876501ae1b843978775188e2a942348c4a804f015427a881280470014155801f00460154013800500f6083c2a68567086a4afc7868f0b02ce468c26f803d0e6a35fa013c00508fe2804380402387920014011808f004e02d43798a1706d22a3410690330846153478685ef1ddd02d6011884f011e079c002820f0a9a2c1c6278a8501aa06f467f80d7062a0da478382a50661009e00f8023011e0f2400280270de60da405a803d0a9a3c347778ee302ee3c2a013c84f0046009c2a68f07160e0d1c54240278792009a05aca13041d009e5098026804700140ea80c5000a075460281e701d6035405a8cb700460a941988b6681d7001460286f316cd02d600281d50792284c011406b89f22d1200fc01f011e0f24002882303a9007e00f806b016a0c2481740b580d6027e00282aa80d701ac037c4a102be1a5ca24406b800a007c0ea883509c500f6002902103a9007e1e4803d003e28846d280051bc1007e2f283c91426007c01ec5e51386222c013c20f00470014474401f886e0016002804f000a027c0d1801f004e019c01a8023000a009c00f8229233e0caca65824b013e0f449298567078e17ac0d1893103be021c01e806f00d613c491f819b056e074c6378d6b156a296c2b88b40807b0364011c09f000a007c01381a300ce008c01ac2290ace49dc9f882dc8047027c002801f004e28e411494cb04960f44929805b0ace00f45528c451892310c52583f7006a31442558727037203945f694390046077ca478b310ae23132033c229233e532c02d87cb28420a7c1638366807b007c04f8005004e28e411494cb233e092c1e8856700ce077c035808701b600f2043c26115dd01ae0138005003e08a4a65919f013e077c12f80f50872491a033c09f000a007c0138a390452494c24b403d9dba2c0453f8ef70ae22e52013c005004e003c01e809f003e0ecc0024035803e0014498809e803f001400f800f006a40fc033401f803e001404f80270aea00d403580e7215e31fa01ac01f1b1600d2035c547006b007c002809f006a15d403580050f3600d601a801f00ce073c6214035803e00d4037c005004e15d404f806b9886039c8578c58806b00143cd8026804705b49b885fb102a180c0f981de803f03640118035003d008e00280230aea42bc04f4035800a1e6c011c005004e003c1f88023146a035c4b24023804e003c10d8005800a008c6238087000a008c62384cf000a008c632806b188e00d403386c118ae17440f08a5107ee06dc11d8013186a027c1e485e1142631dc12994d901c614a43928935016a1da43af873f266e108c25390eb07a500d6002802318ca311c035809f0ad208a403781df18f6038c2678935096a50e4301835b18fa2cdc1c18c768053329c2b186011369008e014810d004500a60758029000a01ac01186c10f06004c07d81ef087e09e401a862881f701ac11d92df013e4a34360840723ad03ae03580b1000a0f24035809f0bc2284c014802304764b7c2e881b70d821e0c07d80df01d6044c6198c6b066e1c7a089c013013e044c0538309025230fc61d8463165d04a601a83371f722cf2089cbd1006a2f7a075c0eb18a903ee6388c63188232544c18a5c80530014035802304764b7c04f80290ba206dc3608783188a30bc6218a4b13060fdc626881d0e364752075c24f1861008e0358005013e008c1e2801d12ba03ac8568b550266044c07d80e7190e32042318b38822731246288c53189a06fc59840eb883a008e035809f004603ac0898a3904f1044e002806b01d608a496f8023013e044c0378b55025204cc07383b1067205bc5b48c80826708a40ef8569118a014c0ff825f255209bc07a9307248e166c2898555283d) (q (ReplayFast.packedGroup 6 0x80c8bf81ff06a242840a142238b6a0a120c2c26f024600241e38909069e0a6c1b4412f878a19241e4853f087904761e482be81fb14fc48f40f9879214fc1e28063062610f2031c327065210ea02fc3c9032a0f14265830300be03e402f83c9032a0c0c1e180fd07920f1426583c30239017e1e180630792065418183c5099604bc1278ee51c1a0b7c02f88f0825f0f241e1818482170f241e1810b025e088c0708184849f0f0c25688f105be0d82111c3c300c504be1e4810b032a0c0c1e284cb078603e4097811d823a11ac65d411d878612ac47882e1023904be1e483c301f903e61e483c3078a0b9c47884b3095e088a02fc3c90786017c07c83c3078a12b457a405f8786017a085c3c9032a14fc1e28009078e042c127812f0246030c7cb80ab02e20bf426982e90d5e117a174c0c30012003419282e8825f093c08583c9032a14fc1e28009001a023c09780c3015605c417e832509a60ba617486bd001a030c192800907821c741a7822b82ae051a097c24f07920654004812f05fa055c329412f811e093c08583c90a7e0f14004853b001a04bc115832107820324192822112110c96004815709b10c8600481550282050c1b882eb8a1a0212115c3c90a7e0f14097824f001208ac40a424f82160bac091826f049d0bae1e4853f078a00240618759015607040bc84d2849f042c1e383c90a120da412782d105370a6c192890a85370f0c475424f8a7e0f141e480090a760c84101921f06a208ae1d084d282170f241e382eb009b0f240ca83c500120f1c02680c3007a042a026c3c9032a0a6c11a822b07920654004853b001a08d4100948f009a093c9a9422b879214fc1e2829907820e8c1d584d2807b002429d800d255208ac01e8200864b0f241e183c7299d0a6e1e4819505020034192827d01920a6c9a94325879214fc1e283a30d6a134a085c325021605c4338410b821609fa192c009001a099c13d807107820ba60aa82e909790c86004853b0406487c0ff839b1e250c5646e888d031e22a2182c30506270c6c18c843a860b0e6c006901707820dc425e42f7818600241b782c706ce1ff41e042c786420c7c21d42bb86f212f2151c3c30dd1070600483a3074a02aa0d7c3c9078a0f1c233836b1171047e1899035023e0ebc0e04109821200940d782c682134c9c0848b94835f0bdc2f581af004a0ad415d8277804a0734151827685ef08b42a58ba50bd606bc01281cd056a03845a794d304ef06c438b922d08aa52ec66441b3836600940d883a3050608cc37b41af804a07340d74265893212a20d7c1af29a60aea0d7c1af060a158c01280cf04ca4c2492f864d046e4c1c1e041af860a09dc0d782f7132d0c2e0e4929103350c162b1819300490b762ef80ce858f091c15b40238a8a0adc1238022858300745e28bb3174e54744738bba848f091c149c6991a862b12123c4b9000a09c42f0801d0792063414989a9048e03645998b35152610a42a38b3b22925414a38810d1679091e0028271079226a414984090972178400e8b8f17222a5c2148547048e448493091551f110aee5938b3101aa2d32149c4b905760ecc14942bb966e03645c942b7967e03645cd42b5839a52041148569261a48b4158c58b03350a8e8908658850f0a1c01282a3002e452401242a38d0e0a4e1498547167603645cb4293966603645c7428784de09c659680d9170109be002808f0245098619a8e3a84bf00747214255873a0a12127c39d05360a12116c68d004907ce0f9822d24523f242ca8352849b4354a6a83c105de09320d6c2ef03590936a6a884d0365086602882190546438a11fc0370cb20302113c02525760302112c4cf1b51086e1908325033d086606990e2841b016c20f42098026436c425838483fb144c3ea41ef84e2016c2c9822d010e467a0f5c3a125d907960129359018101ee002807a83b726f46e541d386821dba0dfc2bb1e6106e625281b789960b5c0a6894081e30b3c01b800d087600fc0918a2b011e0b5c46a882d10a60aec0788c1a82d305a43374193819e178c0c941ad85ea08da0cad121006d064e06781cd0bbe4c2492f8572832305b40c1c0710f0905be20289ba82cb00144494133811e00142048021024609cc8bb90508253209c01941138226038c49641139aa60394721410d889653ea085c3bf053613f2081c54920c103ee2a78e4e81eb509c28792e481e7128c951409f800a04f2019c09f0a9e00ca032c6c718fd00ce019810b003d00ce00f87e1003e160401980f3013e007c00e80db03d606b46568b308067007c01980f3013e007c00e90b501da07ac0d6845d037a0c5403240f3803e007407987e1160103ce00f801d07c6100c04f801f003a06f445f831514462e52075c3ff12a9027e0028209003d01ce0028780803f007c2a780051bc6007c2a7809f003e001401080b50792178403940b5800a240a04fc005286e007a015d0830056129c30c90b8803f001400f8123016a027c24b854902063b4204fc01f016a2e3c0028123011e3b647658ecd0a923b44330809f1da603ac4698ece81d717847df80f3032237fa05ac0eb025a03ac07a8005003e048c05a820b0c822bf46568a7a81eb03ac002801f051a048a075c0b5000a007c091854901d603d42b3852b01f642bc32a81eb115a32b410e40fb81d6001400f81230a92) (ReplayFast.packedGroup 6 0x55c1758146808b01c40df86b500fa03241e0800d0012011416780810a261bfa022c071037e1ad403e80c90782003403f80450a76018c02685c30d5e0104044812300be0f240ca83c3078a00241e38083017202141bf85532532047404640b98112048c1e483c30a7e0f141e385190153144c050c60f011b0b5c46a893702d611340dc408382aa28ac0c84081a572489a03fc071037e1ad403e80c903c60f0429d8063009a170c2aa861300be0f240ca800d02b6020403f82fc810301c40df86b500fa03240f183c102b614ec031804d0b861554309805f0792065429f800d0c6e1b3c03fc0f707920f0c08e812f05ae0b3c429894b105a020c08d407d837e14ec031804d0b8601c4357803d00be0f240ca8009001a418c2ea85d7226a0f2429f8009078e146428685130a36182403e824106e2051c127404d837e01c435a8041011200f41e481950012003413e829901924d32020c07100c606fc01e805f07920654004827101863e5c056804d217201fc02681bf00c6002406180ad0a7600342df8081020e0102040c53b037e018c2df80c300e214fc00690630c6901fe1e3836907920f0c29d86af05a217e403f404d837e018c7cb827b0012030c05680710792065429f83c501f20bf4269804d02f101c603181bf0b46017c1e4819507860f1402e801b011a02240618f9700e21dfc2658303029a24e4478880f08da02ec3789003010225642da80bf12a502061c986ad05c63cc2038c1bf00c602347cb827b04ce030c02f83c9032a0f0c29f853b078e003485c822302420f0421680810b7e418c28c811d01fa0b5c03889450ce6355a040c08d037e018c7cb827b04ce088c09083c1085a002406180ad217200f402f83c9032a14ec0069315010219340ad92cf291612f204dc3a70f71023603181bf001214ec006808d0bae1f9c2e1408d811a02841e483c501520484260809b075a0e9c08b409b87920f14260819500120bfc1e0811724ce026c98a40a9811a0f241e280b9022a028498a808d0152048c1e4819505fe0c7418b9207021603c205cc0a1011a02a409183c9032a043c08882ff063a0c5c31881e301e102a61d683a7021d01060208557007d0236050805f079206541388063007a0f14265814d262624e44388091011a22f440783ab019209f2050c05f0792065403181bf007a14ec2e385bf0a820a7c9c0827d073a0edc1e4819504e2048c1e283c705960284265814d127223c448388d9055e06e42268e3e81430ea406e406380be0f240ca8063022502061e483c3023a04bc16b82cf031501fe6ab890b10d609842424063878a0f1c0c1807f010206fc2d1805f0792065429f83c50012017400d927b011202ac871817100c60bf405084d30d5e0ba2050c3c9078a132c0a6880f11e20a2c05c838f04b61bc2031c3c9032a14fc163806301f202a49dd81b680ff01fc00480a1045502a61e48195058e018c07c818e814301c493d407f878a0f1c0c18081001a00f40df807f02ae0024054814280ff04ac1e280090a760f1c02e80a1073e04fc09c87fb00fa01fc41f8371069e1184044827f0b82230c33380bd06da231a13fc53f0a7649fc28c867281530f14004807f01561052040c081078a0f1c054846081030f141e380810307030c2304081878a0f1c2308183037e16dc2de803d078a002429d83c7001a1f9c230827f00fe0204998851d0b32090213fc071007a017c1e481950a7e14ec1e3800d0a3611142898519097a4d243078673049f355c0ba423d87920654004800d01863e5c05683a904fd08d611a8e5f089e399211ac451089a39b20c8c3c9078e14246ab831482c3355c0b0403d80be0f240ca83c3007a0642110c66d03a71d44721403d80be0f240ca866d00be0f240ca803d0546048a0dccf171c8106de1e483c3078a06e20c7c3c9078614fc1e2860d036d00f60c783bf007a017c1e48195078614fc1e2823d257a0bdc03180f9277a06e20bac3c907860b5c252894482c309c43bf817502c1063e1e4819500be044c004853b031e06fc38e948f29b60f020dfc05f079206541e1819199a2076a0c7c3c9032a0a1411a403d80be0f240ca83c3007a048c089918d020503c61e483c301e21c2c25240f180be0f240ca83c30a7e183416b80f111aa22240c788a2822b130408a418b837e235201ec05f007a0b1c031818b01f20f240ca83c3078a1c2c0dc418b807a04840c5403d801214ec01e82210565062e02f83c9032a002421d82230b0a0acc1798297022506160108dc280bf0f1402f81850322062c11e808f1bc6008495e871d03a60c14090824f044508f614d8273007a08f409082228317064401983c3031509fe3f3827e847b14fc14d803d05e6192411e86348537030c004853b1f2e0b940554285801214ec1dd803d243d064614281850322017a142c3c720a1093e21d91b90a7e1abc2ac86348447030c1e4819508760e5408a810b03820bfa0c2c3c902460f0c668414f86ca125a097c53f01fa126a08ec3c9078614fc00484a50a2e144c28a80852572182a085c1210632045207ec53f0c1a0dec304405f8792065429f800d02160edc1df83bb00be03e41378649023a04bc18b831b063203f401f86cf0c66053c0c282230ab9053e1e483c3078e1424285812b02ae4c6424a885311aa25040a7882c830b09bc004853b030a))) (q (ReplayFast.packedGroup 6 0x20416e8079010201c491681ad0ffe152c68b4079811a15943438037280a033c0e6922d010a00042ef819b0dee162c03c8832811b15942cf8687006e0216a0280cf000219ac334882e81031a1c01b407f810201fc0588dc281071594857407f81f601c604883c300fe020c197808d0076025c147808500e2039c730409781220f0c03f8083011a02142b28e3f0e920132048c08d010a227c1e1807f0106370c0ed8abf02a10216042808d80fe023c0388902810b0f0c03f80830cda0f0c44f807f0106021402092a100e22afc197803b07c6390c73a8e39038a037c1388cd500a2022e0b689a7168d02162a6807f0786020c038889f07c6048c1088185157e13040b782a501c255946594071878601fc0388083aa760302038c07f002a0074322807103a901fe343807e81032a54730407f8d1a0014110407d8a9a370203cc50d0b3d01d60028075000a306a03ac547183a01d40738c2280eb0014039c01500b901be92f855c80d7112c4f34069802e00741e18e3f1c6a3ce40348e4d00d6391c0378271140e354c0bb88351c9501be00e8e3f00d6391c2258e35002e095c4ed90ed012e39143608ae1039e02dc538406b802a01047f48e3500d201ac2118e4d002e0f0c2b1806f140e354c2f985ee80df01ac00e8e3f002e09c4289919a80d700540208017200e15140fe8e4480d301a43228e4680d301a47c88769003a38fc00b844b0c2215ea034cc1b1e7203dc71a801d1c7e005c1e187330f561914723844b01ae354c3a78a07094e09c48659361218e276c2c18098802b00542f091d0802b1284827806b09420f6c971912f002a413c3e4806f00d217842878291254e182430783690aa64ae42d080e300e600ec7228e3502b22b82039c0331a2901be88e85e123a2129c0eb806f00ea128400e92e3209e137c06084f5007613e41b4809301c63e3c723406f8bc2546400281a300ea01a438885e1094200740ea89a725c6123410584a709ea0a441ec836900de01e41fa845f254e183c1f482cb0eca1dac1de80730f4a3eb406980af01c6092c0d381bd150e2a0c2178a7c80f34b8c27a8a39000a00740ea836901c62c7a03ac0690c9e1284568815e80e70ddc1b7830c80df143c9714069894201a425c806b87ba0302034d13d00de178400e83c31cd230b403992e3041612e426f8aeb1b9e13d401d868511ce09c4742806b1426358c0348e7e80e701bc89e906a80df0074002806f011e19140ea406f803a01bc773801d00de0364638406f8bc21284037876b091e123425383e907ea2722037c0050c8201bc0398075119a3eb40de874d01b2326a03ac0d914b901ce03a8033000a01cc0eb8dde80eb00cc2f083c31d3615248c08f0480e3023c02640638a9621ea02fc54d030901762a28040809b153402040498a960102022d52f1f264112020cc2901b2392201fd5190bfa519a004c009141d00ee72080d9184100360be81408013003402e801b07860f240ca803b031a001400481dd043648e41879237007e01d425282d70646214c416888912961374074811e80130f0c1e4819500760014004807925be08ec070879d1ca500f62a38e62801300ec02480090a7600ec92c8005079206541e283c7007a09c402083a9074a0eb41ca927b0b8e08d40d788b9127e23b449c94b70c2e095c741404180120f241e2809b009a010401d800507920654004803d0a7649641e287b9078e09c41da83c50a7628b42e38044809b002401e927a808300ec00283c9032a002401e8271078a0f1c026811707460e9c23083c50a760f1c2e38040809b00241ca4041846a22e4404808b10dd00f6061817303820372004c009007a030c020854300760034118816305760682020c3c7078a00f422f853b0076496411e403d878a0f1c01e84670792065429d803b24b20a040028271046a22e430980f7031a006c0f08385110a0be414481c311da0694394403d807600f4020804983c20e12020c3c50a760f1c35a8f4e807b00f401d80050792065429d92590a7e00241e38541009a058c1d4809d008205246ab864702e901061e48009078e14240ab8140807b14fc29d80490d5e0104026803d0cf90106020804980760034a3c81e1288a01249d7404d8a7600ec92c83c9032a150414a403d878e0f240ca853b007649640028271078a00f40208467008b011411a80e7035d01161e283c71c6a390471f844d1c8e095c45c4041878a14ec1e386af1e9d00f61e481950a7600ec92c853f05021abc287867480770f240ca853f0a76017c01e81bf00c601c40208089008a171c2df8541053e09f41db83a9073a0b2c026867d0a1e00ea026c3c900120f1c02692870a1101361e383c9001205246ab931902e9011603881bf0d6a01f4064800d008a01fc1e0804d0d5e0104044806300be0f240ca8009078e056c0408083028e499c6ab893b1182024443a408382b6022409183c9078614fc1e28009078e0dc41b7837501520212040c08902460f241e1853f078a00241e3850d0a16143c04080a080ff0f2429f83c50242192418d843c808b06fc03886af0d6a0104044803d00be0f240ca8009008a0eec1a7807f05e64c4c40a83c9078e0da4284816080ff00f403881bf0d5e1ad402283bb069e0034324807d019214ec031804d0b86010404483c90a7e0f1400486370986043c2ea92670482) (q (ReplayFast.packedGroup 6 0x319c64190ad157a34a204ec00d000a065c04780c7001a00140cb808f0a9e318c1e194030579021e0068005032e15340068087000a065c2a78c5f0a9228e462d4087801a00140cb801516a200540068005032e021c506800d000a065c00a80a9003a0274008808703ce030c52c8c6d192e06f416a80cf056e31e42258dfd17c2313c07182e106d202fc47a40c3801a00142a68196817f129c07440a995a20054054800c813b021c00a800d003a0f240028197011e027438490330846030c05f8ad100ed030e00680050346084c2788a030fa102fe047854d193231b463c82b7192e54cc83687f2813b021c00a801d0792003400281970a9a29646368ab3037a0b5438482b6810f0054006800503d202c2042c2ef05ea0f0201ac3c3010d003601a808529020ad40e681f5259202fc061826903f248b403e80ff078207dc1bc809d05f600340bd409d810a00d40e682b529020c0404e85a880fb01f418540c3806a43e404240bf810a00d413690f8813b00d40429481039a085c1534087802e002a042c035004a09ac0609301006e0074001810a810701f40e68a15199101f650a806e80f305b402b856f257a09cc4cc9371068a17ec8bf90e50e3a428484b83c10286002c287853f0a164a9a01ac03500f219b4611407981b6019c01ac035003a01e201ec03d1c9d017e3438ad103d64baa01ac03507920f8403e805f006a01042a6806316aa370203ec07d002a01042a68545006a048c5aa956280fb01f401a856f026a00540208545257a2664139924f010608a4ab14083808215342a292eb1b9101f6062803480bf00d41e4854b018500d601a8e47124200d601a808500be010400a8cd6806b02142a3807d010612d400e854f030a021401a803b0896037402b85690452103c0ff824b010e10a42bd810d0ee61e8c568908114e9021e3c1809c810b0074042818500be010400a83f8810b017c02080151c7a020c02b8085081e2382042ca71010a151c3c18e44810b00d401d83f716be2b82041c35913b1017e00e805f1246152c0418cdb0792005c38440838106179c06e85e50a72152c0428545010e391460d88af0225021e07180d917d222bc6124085806a00ec22585eb1c7a396c96a8d5500ae018c114821f03fe09541004083879246242a2956280fb036461240499142084a01ac049006a020c02d857500fa02146ad85032346106c020843300c502160418035022901f6041805b009215d42a285470082005420d8c1d0a060762024c1170091019e06c8e42806b045c01a80498106074a01ac3b30106016c8f98049006a153c00e812302d20612024c0830082060403e80358106016c2ba82290a0207fc01a8a390082122c273854b022100d608b808300b614047298575045208040ff854b0082077c0438e7500ce50e408b808300b615d411485011ca6152c020840f14e6013c571804903fe092c0c6803503be02fc301857104e1019e08b808300b615d4114820109ee308c2808e530a9601042078a73009e2b8c02480dd03fe0e740c68d59010a1fdc9b9814b03320eec1ba9299021e166c01a8e790d7239d42ab80bf0d461bd2024c05b0a02045c04191f31ca6019c02440838aea020c0f24117822e19b2037c1c900dd045e23d8083006d045606b8c248227035c6a941119aaa035c60e410f8ada07ba03bc01500ed042e0dd84b0820f09e409640ffa4c6079207ec05109fd03ee00383fa81f3001416240f7849a089a078c005007503a606081fa81bb30b406c8e4c81a707a458340cf802a30f450180b08193005461e40c387c2010205fce05000a398205ecc6118b6500c62f40bb800a05946e840b999f2007467a40b180ee03fa054c0050152153407f40a9800a0744609408580b615d43fb93410335020ea40805b0aea0ad40e6820d0bb6020c91682b1233d020e0e6855d24ba497c931407980f2307a040c7d507aa04c203fc015009901e606c8e3e80e3020c073807907c6020c038856500fe0204a418085224251cc0c990270136152c298409b9e0e2c1c7778a8516d23b5203fc083017219b203cc0b900e2159403c809b1c7a01fc3a48048813702e403c80710aca0204a41945d039a51cc0c98a29204e026c9b3808508b206ca04dd121039a026c765922d0366450404c91f918860fb406a953f19e5026e1af8b4b085207342a58ee31e0e48b40d881b32282092c04c855d08920ab2041c0b900e21594058808300f202ec06786870bbe36cc76740838136020c1f180b1017201c42b28e431d9e44840c99483010a29fc77b8b0116d23ba2041c3e30162517403885650106033c34381932906177c04280a907c643e422f9121245a0e8c141814501be2dfa042c565019e177c05481cd224201c428393672716105c0468595033a066c948926506ce0212041c0b9010502c605c80810106020405880b900e20fe205dc0b900fe01e412f40b9800a023c058c09b1205007e002801f1ba102be0738032815308cc050c1c70ded020e05080e70092020c3a840a180e2335a04ec0d91541025e09180971965026e2b28470812f2814108407980f20074038814f00f2025c1e2895d0091026600e83c507de26141f94097803a523403884cc80f301e403f4091a2420236203929c810b15940a3851d0b36021433b85b30fd902161a48677074e0eac0da40798aca) (ReplayFast.packedGroup 6 0x27407f80ab00a6153c33d4053801a031404e807b01e6014c22680cf010e03fc05580d90032322c4d3818714b2017c55940c5801a01ec04e80050812395204ec07b01fe00342048005013a005462780c500ae2d9a062c09d019e03fc00a8f01001a02ac0628f0701a601ec0798053089a021c4d38a8500bf06f405b86cb0496017c10140c5801a02ac04780ff013a0054786805301e601ec204800504b203142f28f0b0fe6255c3d684ef1f5a0da4a888057090d031604e808714150276063809c80a7014c07f82b7017f178400a83c91f9a0272043c0ab0a9215bc05480870ade15a407f80c5001a02ac0478f01061233ea043c56f0ad214e402980f3001a02ac047807b010e033c5cb8eff1e0a02fc781408780a615a407f80ab010e033c7b780151b39033e2a480aa810f02ac0678549010d033e2b4800d0156023c06780d1002a0b6a067c56f0ad202ac03d800d08c63db400a886c810f15bc2b480ff01560adc2a782c080a70394029856f0151014e1e4805301d2014c0068005013a09cc95e805f086d014e07a80e500a60034055808f134e213c06c8087133209cc95e80cf16a617ea07ac0e501fe031407a810d002a03645f0410d81fe03141e48d0f01d30f8404e40e581ca043404340e5801a001403d840901ae0da402980ff01e60314055808f021a027400a89a719fe3c3478380e5041e05b44278f0b0ad217ec07486a304960a82086c0ab018e09cc95e801500be083a07fc54d015503ce07980ab003a03ee2a6854f18aa007400a8c6c81e7036407940f58a9e02aa079c01d015603cc00a88fc81e7007414680aa81cb02ac568820e81c33f3400c40c5818a035404340c7801a00141e483e10555031606a856f01be02ac85788ce81674bac4db85c0815702ac2f0800d000a03140bf80208157031c06f80ab001a001409180c500424af41398cc500be1e2a055c07b001a03140638133000a00842b7812300a609cc90f8999257a0f2438480b305ca02ac02f9096816741fc56680b2819f213c10c40c7801a00140638de1002a37b409180c500424af4139854500be37a2063c00d000a048c062802104e64af402f800d000a0314010856f13e103160068005134501ee0068005018a031c067812300f60082067c0c7019e0384072801502ce083a072c0cf018e15d425d40e18092031a067c0c72a3a031c00680e1000a079c2a680d9019d03862a7854d0cf5031e063854f01c2031c0728f1d002a2d22072c549018d038651c80c70b1a3fe4063c0c5001a0014091802104e64af406380151c2a151402f8e10818f031400680050042048c95e82731bea017c006800516b103160068005003a0314701854d0a9e3d0400a8f0e818b0124006800500f6048c2ba80c5003a059c8578af2818b0034002807b0246030e00e8b23002a2c6a03dc00d00f600144cc92bd04e61f9422d875b06e207cc7cb8248813b006406d809d0a9e02a4767809d06ba245a05fc2590e764c3c40240bd803a08bc77b409d8092003400289bd03aa0f5c6f54049801a00142ba8049013a048a024c04927be195402483b30092280c05489168117153415b4049809215d400c808b017a152493b80d91dbd02f62ba800d000a027693b81d481170064006800502460274006801900921044045821301b2001409185491dbe3bd407d86648153036400c4049801a006400280210092027606c8daa8117003403d80050346299a024c01901b2012400a805b001a00144eb80208093016c0068005004200642a680d901ae035477c8d7f009233fa02dc0db003300340028197013a15241cb800d000a065c04e80190a9e039c62140198032003400281970a9a054c04e40198116016c8b48449013a006407085c5001a03d42ba8087000a065c49880a9189a2a945e98c51149612ac0de82d50caa551c598816d049617ea054c0e701390066045800d013a006400281970a9e15246348c5b01f6399a00cc08b001a00140cb854f010e00642e2814e8033021c083800d000a022c07a8a6d003240fa045c08b010e089204ec08b010e0034002819718e60f1c2ba809d13f63d4204ec08b010e31cc02d800d000a065c0478c871902321462482e10a9a15242a78c8318fe316407980f50b8a45a46338a53089202741c181bd01c62f6c59c88f5017e2fd204ec08f190e220c2a4854f089231fc8b48c588117021c0068005032e02740548c81017a0034642808f190e319c225888317b6153c62c8c4907064b5459c8bf500a6022a05ec25d189102a60068005032e027405480bd0a9e15342a480e718a2310c6258c4f138e03ac62240bd801a023c0738c52815300340028197015231ac1478c4c81530274649800d000a065c0478c950812021c1f18829167a014c2a78c5d134e039407083690b3a2f7a04ec00d000a065c04e8475013a0034002819716a2027400683c3000a065ca018ff6813b10240068005017a030c04e80e5012a0da204ec00d000a065c04e80a9017a030c2a684e90896039c20987730ec60f9c1fa800503460aa462740c3801a021c0028cd1032d02f60068087000a065c3698087001a00140cb854d190617744e28bf28153003400281970a9a003400281970152153c2a480bd18da315463485dd138902f62a785490c26003400283c5017a4c6c55e80e117c102a6043800d000a)))) (q (q (ReplayFast.packedGroup 6 0x24019402d8062014c00a802f001200b40264031805e063400a801d00060024146402f805e00c401ac68d000500c6004802f003a1a346f1402f8302014c00e802f0012007a017c03b0012014c0348dbe805b00cca32402b8a96169462740238086081488b401b80de3322005c26304ea0f02004c01d001206ec004802f01be03645ec800b0012006c06f80d90d1a2f542a5854717c22f7403d9121039a2f7c52085d107ee2d7c54d400b8012006c0028bce801300b4148801d01b2002400d800b002e0d2a005c01b000a036400e80092292307a004c02f003600240008031005a0024028801b000a036400582710212008c59d400b81b200b4004804b003600140158aa1089a014c017800100a2002c01a801d0c8a037419b82ed2ac6118429e4035800a00d2005c0090002006c00280d900a6002c01ad1491831002e0048001005e006c0058031a29203c2005c00b079600b4004805100960364018874f00e20a1c2538547008e3e2a018c00b005a0024028801b000a0364018827102123f6a018c00b005a002402580010036001406c844d2292309c55080dd04ae10a419b8fae801700b40048051000200bc00d800501b200ac0788c1d184e09c41c580dd066e002a015c0090002452400d400b898e4fca004c02d09f200bc016801b000a0364029801d07921e3c00580f11856306403a956300e2037419b8009154200ac60e80170972269c5038a4704e201ac8cd8081184d0026002807101ba014c60c8013014e00242e8928d04e20c7c9a38791059a021c613402b800a152c015400b81b2006c017802d00a60f244d4800b006a003c01885e1010e12445a284a7048e017c4c08f8b0eca01dc2068c5d08522ac203bcc3108522a8a02fcc3518ae2aac63b83eb14a100c600d83c90016003c01689a9005e0074018805f08be051202fc05304ed011e62d8429155d00c600d8035005a03643c780530c8a5354484816d006100be06c8181003a00bc62a854718d20ecc196402f805a140c017878f11422094029801b0302001406c8047186230746318b3318c20cdc3c88c5d09ae1784018c333006248b2023c02d0a0600bc3c788a1104a014c00d818101b2152c2a380471872323c1998b3b191a0cdc2f084d70f223222023c8a101460014029801d0766010404685d504ed00be0c080df01b22f542a5854717c20ecc5ee402d805a006c00280d901c62fa434683070a8e2fdc2a5856708ed00b601680e3126a036406f8bcb003600145f4883522920734890922d0d1a004c5218307153a151c1fb8b5f17ee011c5fc402d81b2038c00e8bf08037038c00d836901b2014c00e809306222fac0018be901f22ffc19b854917ee159c09a8bfd05c204a47be829302d22fe200dc0d9003a006c07d8c0880370364001801b00be153c063401b8006036400d8c010a9a00ae14880408037006c12982510496037c06c802b052202c403b84e10de622cc10a90e50baa00bc016855e80ef022c091402b8036092c06c8053005604ec091880d052228140b680b109060a944cb82968057092c06f80d900a60f242a78549005600542f0829d08dd00ae2a4854d011e322c15b8be119220a94509894d052d006e06c801b005629142a6854f14b20054526402b8522037c06c802b04862f32015c0d900a600ac7dd8c02805701dc06c809709c2281404e833703e21cb43b18f7703560b4c0158296812f0364091826f0a9e153404e8c5f056e0cdc45680111f6a131c63c40778006036405f8c008037000c06f805308f6006c0558077012e02ec6de40778156000c02980770a9e01fc71b40778156006c00180d9017601c403b81028157006c06c80c52a22023c390872f0a9e031c05581f0818f15340298c3100a60322062c00300be048c00d80d9101a05b45028483015630541708f84817702ec00180d9180202ec00180bf81b201fc07740bb803a02ec11f810a817702ac0f8872d1eee036400e8a4f01be036400e8c1f003a11ec0d5951105a60b840918901020102ae05d80df066e02ac06e80bf01b24fac8a4801718c502ee06f83370156037405f80d901c600741e485e1017629746388bff07ee26a455b8547191e0d545098c7d16be325205fc01d000608fc68c40bb802a318a055c33701b2001404e85e1002a00746388c6300a60f242a785470276284c714409d800a32642a68c16810f01ec2f08015003a0f2450990af015603dc04e81cd224243e422390bb260e092c2dd85b1058608141bf929d16e60fd42498087017603642a38c7514aa2abc6348b3b016e10a42268978817702ec0f687330ebe0f4c2a389248177014c43e4087802a021c42e8ecc810f0f24508801500f602ac07b81cd260e0df4029809d21761c5c87c87c30496452400091210bc2284c00e8087028e137c05d8c31188631546318b33066e249a05dc0150176036476840bb802a03640298a79171e3a2c2758afa8157001400a8cdb079217845098547000a558a04ed4d50411021e00a82d880f7021c04e880d000a01ec79c409d831a005400e809d01be00cc2a78e3d00063b2a04ec5a30bc200541e4854f1f51021e2f083c91426021c00a80530279021e002805320ea01ee2f0801d0d8625bc88981cd2242062400a8053003a1f6c92f8607245a067c0cd830100260ed4122405f80a602ec6de4053817e) (q (ReplayFast.packedGroup 6 0x3ba40248549002e3bd201ac00314fe2e54010800d000a379c01a8b010d4a275a01ac003089a008400680051bce06f4047805705aa152405b8ef71dea1b2c2b78038800f000c010800d000a379c53f81bd00362e540478057000e10445808549016e3bd42b494390cf21124365824b04b2080c0ff80bd249e02ca018c00301d9006e0018021001a00146f3854d1df2006c2a480eb1de9006e00186f3189203542ce8cf88033000c0178021001a00b41e18027011e036400c8bf5006215346418549003631fa018c00300420064006808f0786001459c8fcd0bd200c452981bd0e9a15243928c7f0dba3e443528017155a31cc919847907ea007401f80cb07b500c604a8020805f00b40738027005e000c0108049001a023c2a48fcf0bd2036c00b8c4a805f008402d80e7004e00b4017802101b61534627854918960ffc01f8950805f008400680e7004e023c00e802f0062036c598882918a500c60018224805f000c010800d000a0da402b8027011e00b41e189a71f9a17a403c80ec804f000c0138020805b000c015814e800f001c024402b8042153c0018027816a0032012c3550802001c14184550bb208cc066402380264522010c0030c51007e336800303a50076001810680374af4139806125d5005e21a8124802b000c01b9149002607340d881a3001a0eec185925f26124042007c239033500260828003801215240048053001e005c00d80150cc600c4001401b8006003c02980311d81005e2a680088007000c007801e8013006c00180090246001401380030012048c002802f0041002600e80170012001401180530a8e374c00a887880470024029800f000a00740188dda803b003c0298017003a0054802401d80a6003c00b809f0011005e01880098012003c00180171b92040c00780030012005c03f8dc8802f000c0398009000643da004c009001e007400b801500060f240118c2501ae281c01640238006017200fc009003d007601d80038036008c85d801d039a000a00ec01d005620d4004800f1dbe006c03d834c804708b40048025004600d2015c0c1004600ac0048035801e3eda015c68d0181008e011801a8043003c031401f9c8a01cc205401b803e0024007803511c2006c010802a806b006c00f8021001200d400a802b1c7900d6004800f1f6e006c01a801f0012003c7f5402ba45a000a00fc009001e014c00e803302ba007a010c01b0012003c029803d004200ac019815c8057006c01e80210056010a01ec005005600240078e4508160024002800f00e6391201dc00f15e100ae00d800f003a000c015803d0d1a250c2f291ef243900ae00d80030d86006c00a8003039a0074015803b008250140ef819b260e4994a5d80908083006c001800f00a60ff487c403b802a006c001800f003a08241dc85db012100ae00d8003039a003c03e90f9222a002c983837106fa03f400a8009001e0b642a3802b1af5006e020801b007648b4060401b8076002400e80452396006c76540418076007402082f10012006c7658045803a003ca23401b906a002423d80b9001e014c00e801500da1a3400d812714f60b3c0b58c45070e0462020c03b001e00f400a803b001e00f485780c1003a024450a915f23c24994a02403d8182073404180a103360c5c2d4403b803a003c01d803d000a010201ec015001e007401e403b80760014007801d0083030c0ea403b801e007402e8e62805b003c0298d6d0066356a015c00f01ae312a00dd1730049003e00782910035003e004800f003a00b42d6401b803a002430d800f8012011c016800f0056000c01d8ed30312006a01dc02d008e003c01580030a9600ec783801b839a175438c801a807700b4023800f005615e41e485e10312313406b829115a500ae00e8053003e36fc71e8e470a96009e02080238bc2135c043400f8096011c00e8053003e1a1c2d1813b004603740138a71001e078496f8205005609c451884e101e201146a9402b8a664d8c2764027805a011c00e8053003e008c71e86870b4604ec2a5804101ba012c013827107d6131457087651e72013c3d2830901e254347254027805a011c00e8053003e38f41fb85a302760f244778ae116be009c01d4023808e014c2d1813b005a008c2b3802b215e014c87c82d90a061e7c8d180590a6e139413b86948057011c02985a3027644842a5804700a6168c09d8023009e159c025802b021242bc54283eb160d00ae857805521f213940154023808e014c2d1813b009600b40118ecd0a9644840e68eef14fa174457f8c4707d60424869922d01aa33dc026c1ad260e0212011c04700a6168c09d912100460134016804700a6168c09d805f1886035c6b9902f039a014c00e865904ee1c5c028816d1992117c8f180ac80bf00b41ae404d808e014c2d194830275008e02380530b4604eca41854b0896011c02985a3027600b4343801d00462c2c5839121039a28cc3ee935716121d9435181b10f4a092c2d540238a96112c02380530b4604ec5af842907ea432c87384a70dce01340e59191001e008a026c04700a604ec016809b0bc242bc8fc929d091a181c8f0404b808e0074029801f005a374471a8e8b0a963a5c2f08189224207341aa8e9514ee174474783f716be2bb2023c02d00a6011c00480330571011e0c68003008700b400483f88063) (ReplayFast.packedGroup 4 0x6c0018547004e000463f800301b23bd2000c003004e003c2a58c830056008c0d681cd004a0004014819a801f000c01380d9004a005431d800180e245240078000804f00840158071004a452400780150003000440a920720f900562b190f9002a0e443404025801a073487c83a30049008607380db1b15004e00b922d0031002e00c8017003648b40018021002643e400582c90d620d9c1bc8027099a00c2013c0fd0055008e00184b68043000c0e6819b002643e413a823700160df401187c300420c0407e8654804342ec80c94d3066603549f2401383920084009913e804300340e4835707760edc010922d2506000487c8027005601c404c834f1f9500ae0018654804f48b418e89428043072485d807c801f003448281cd21f248b41ce858b001e0d3a00dc003029d006600b801900360014336401b800600146114019800a000c06d8066802f000c481400d83ce001e0018ba1000600ac0a78027000e0f0c006854d0a92005c2b5800707860034013854d0a92005c01085dd01b6038200bc00300423be4a018ef4801b039c00680d900063d44013400d80420f0c00392d70151001e003800d026e001c004400d8006001c77d800301b23212003c003005a008401780191af20e04001801b004200340028de70a9a3be4003801d006a))) (q (ReplayFast.packedGroup 3 0x184c2a4854d00320cdc06c82070e3e019200cc00b001a000c00980d9190d00560078003002e00541e1801104c9005e000800319a1005600080030a9e053c000800d0016001c00180050026036464383371f6a1cb42a4854d0c260f0c2c08c8318fe00746b486c68027039c005400d800a023c000400b800a00cc0034005803e00140018036800b0634000c001002e001400f80030d1a00da000c003002e006400d91210016004c000800d0a8e008c01280210cbe0052012c1cd009a176404640158006008477a400f80060ce410e400d80460bec1778003001a13340e690f919923edc2b0905880030064009800b002e) (q (ReplayFast.packedGroup 2 0x460018015029e002c00180d901ce006404483c30022029200cc013001600641e180110012002c0068003000e001407380d904ca04a46434019800a001c00a8003001a002c00c80e71e5e04a45d24019802a000c0098005000e02bc79640158a9e0002009c001001600140038003002e0f0c00a81bd0026) (ReplayFast.packedGroup 1 0x3400880130006001400580070002039c06c8c87002e003c0048655037a0b8431f83cf0351)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39556 : (runProg 6 (evenMask 217) (s39556,get4 s39556 0) p39556).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h9 h50 h67 h74 h89 h110 h115 h116
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s39556 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z4006,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1093,(R Z6193 u74 74),Z1093,Z1093⟩,⟨Z1848,(R Z7202 u74 74),Z1848,Z1848⟩,⟨Z2979,Z7530,Z2979,Z2979⟩⟩,⟨⟨Z296,Z4276,Z296,Z296⟩,⟨Z1197,(R Z6834 u89 89),Z1197,Z1197⟩,⟨(R u9 Z2096 9),(R Z7274 u74 74),(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z3163,Z7627,Z3163,Z3163⟩⟩,⟨⟨(R u9 Z525 9),Z4524,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R Z1409 u89 89),(R Z6985 u89 89),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2338,(R Z7351 u89 89),Z2338,Z2338⟩,⟨Z3436,(R Z7724 u89 89),Z3436,Z3436⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4923,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1561 96),(R Z7096 u89 89),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2749,(R Z7442 u89 89),Z2749,Z2749⟩,Z3680⟩⟩,⟨⟨⟨Z160,Z4078,Z160,Z160⟩,⟨Z1124,(R Z6517 u89 89),Z1124,Z1124⟩,⟨Z1923,(R Z7219 u74 74),Z1923,Z1923⟩,⟨Z3026,Z7550,Z3026,Z3026⟩⟩,⟨⟨Z335,Z4342,Z335,Z335⟩,⟨(R u96 Z1238 96),(R Z6904 u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2170,Z7295,Z2170,Z2170⟩,⟨Z3211,Z7645,Z3211,Z3211⟩⟩,⟨⟨Z599,Z4582,Z599,Z599⟩,⟨(R u96 Z1451 96),Z7028,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2403 48),Z7375,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3501,Z7745,Z3501,Z3501⟩⟩,⟨⟨(R Z934 u114 114),Z5091,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R u96 Z1602 96),Z7128,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2786 u114 114),Z7465,(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3782⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4138,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1143,(R Z6748 u74 74),Z1143,Z1143⟩,⟨(R u110 Z1968 110),(R Z7237 u74 74),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z3075,(R Z7580 u89 89),Z3075,Z3075⟩⟩,⟨⟨Z379,Z4404,Z379,Z379⟩,⟨Z1321,(R Z6935 u89 89),Z1321,Z1321⟩,⟨(R (R Z2236 u108 108) u111 111),Z7315,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7679,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z665 u73 73),Z4652,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1501,(R Z7051 u74 74),Z1501,Z1501⟩,⟨(R u113 Z2519 113),Z7402,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3572,Z7773,Z3572,Z3572⟩⟩,⟨⟨Z1010,Z5432,Z1010,Z1010⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z7154,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R Z2835 u115 115),Z7491,(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3860⟩⟩,⟨⟨⟨Z262,Z4186,Z262,Z262⟩,⟨Z1178,(R Z6782 u89 89),Z1178,Z1178⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z7255 u74 74),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z3132,Z7598,Z3132,Z3132⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z4458,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨Z1375,(R Z6960 u89 89),Z1375,Z1375⟩,⟨Z2306,(R Z7332 u89 89),Z2306,Z2306⟩,⟨Z3372,(R Z7701 u89 89),Z3372,Z3372⟩⟩,⟨⟨Z735,Z4722,Z735,Z735⟩,⟨(R u32 Z1523 32),(R Z7071 u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),Z7421,(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,⟨Z3642,Z7815,Z3642,Z3642⟩⟩,⟨⟨(R u116 Z1031 116),Z5505,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1763 u114 114),(R Z7185 u74 74),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u113 Z2927 113),(R Z7512 u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4020,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1099,(R Z6307 u89 89),Z1099,Z1099⟩,⟨Z1871,(R Z7206 u74 74),Z1871,Z1871⟩,⟨(R Z2993 u114 114),Z7535,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z300,Z4288,Z300,Z300⟩,⟨(R u32 Z1206 32),(R Z6838 u89 89),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2121,(R Z7283 u74 74),Z2121,Z2121⟩,⟨(R Z3184 u46 46),Z7631,(R Z3184 u46 46),(R Z3184 u46 46)⟩⟩,⟨⟨Z545,Z4534,Z545,Z545⟩,⟨(R u32 Z1418 32),(R Z6990 u89 89),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2347 u111 111),Z7355,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3452,(R Z7728 u89 89),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4936,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u32 Z1574 32),Z7111,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u50 Z2753 50),Z7446,(R u50 Z2753 50),(R u50 Z2753 50)⟩,Z3719⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4086,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1128,Z6541,Z1128,Z1128⟩,⟨Z1931,(R Z7224 u74 74),Z1931,Z1931⟩,⟨Z3032,Z7560,Z3032,Z3032⟩⟩,⟨⟨Z346,Z4352,Z346,Z346⟩,⟨(R u96 Z1245 96),(R Z6908 u74 74),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2197,Z7302,Z2197,Z2197⟩,⟨Z3234,Z7650,Z3234,Z3234⟩⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z4600,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u96 Z1458 96),(R Z7038 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2408 48),Z7380,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3508,Z7750,Z3508,Z3508⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5156,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1606 96),Z7133,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R Z2810 u51 51) u53 53),Z7472,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4150,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1147,(R Z6752 u74 74),Z1147,Z1147⟩,⟨Z1977,(R (R Z7241 u74 74) u89 89),Z1977,Z1977⟩,⟨(R u116 Z3087 116),(R Z7585 u89 89),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z391,Z4422,Z391,Z391⟩,⟨Z1351,Z6945,Z1351,Z1351⟩,⟨(R (R Z2240 u108 108) u111 111),Z7319,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3320,Z7686,Z3320,Z3320⟩⟩,⟨⟨(R Z670 u73 73),Z4662,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1508,Z7055,Z1508,Z1508⟩,⟨(R u50 (R u49 Z2529 49) 50),Z7407,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3594,Z7779,Z3594,Z3594⟩⟩,⟨⟨Z1017,Z5436,Z1017,Z1017⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7167,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2840,Z7496,Z2840,Z2840⟩,Z3867⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4210,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1185,(R Z6795 u89 89),Z1185,Z1185⟩,⟨(R u48 Z2032 48),(R Z7260 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3137,Z7604,Z3137,Z3137⟩⟩,⟨⟨(R u9 Z460 9),Z4476,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨Z1381,Z6968,Z1381,Z1381⟩,⟨Z2312,Z7338,Z2312,Z2312⟩,⟨Z3384,(R Z7705 u89 89),Z3384,Z3384⟩⟩,⟨⟨Z748,Z4737,Z748,Z748⟩,⟨(R u32 Z1533 32),Z7078,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u113 Z2714 113),Z7426,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3649,Z7825,Z3649,Z3649⟩⟩,⟨⟨Z1044,Z5531,Z1044,Z1044⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7189 u74 74),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R Z2942 u89 89),(R Z7517 u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4030,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1103,(R Z6407 u89 89),Z1103,Z1103⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z7211 u74 74),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R Z2998 u114 114),Z7541,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z320,Z4308,Z320,Z320⟩,⟨(R u32 Z1216 32),Z6864,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2135 u73 73),(R Z7287 u74 74),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u110 Z3192 110),(R Z7636 u89 89),(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4546,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1426 32),Z6996,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 (R u110 Z2378 110) 112),Z7360,(R u112 (R u110 Z2378 110) 112),(R u112 (R u110 Z2378 110) 112)⟩,⟨Z3458,Z7734,Z3458,Z3458⟩⟩,⟨⟨(R u50 Z896 50),Z4984,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u32 Z1578 32),(R Z7119 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2764,Z7451,Z2764,Z2764⟩,Z3741⟩⟩,⟨⟨⟨Z181,Z4102,Z181,Z181⟩,⟨Z1133,Z6716,Z1133,Z1133⟩,⟨(R Z1950 u46 46),(R Z7228 u74 74),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z3044,Z7565,Z3044,Z3044⟩⟩,⟨⟨(R Z351 u67 67),Z4366,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u9 Z1257 9),(R Z6913 u74 74),(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨Z2206,Z7306,Z2206,Z2206⟩,⟨Z3250,Z7660,Z3250,Z3250⟩⟩,⟨⟨Z628,Z4614,Z628,Z628⟩,⟨Z1480,(R (R Z7042 u74 74) u89 89),Z1480,Z1480⟩,⟨(R u48 Z2459 48),Z7391,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3522,Z7759,Z3522,Z3522⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z5224,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R u32 Z1640 32),Z7138,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2817,Z7481,Z2817,Z2817⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4162,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1160,(R Z6756 u74 74),Z1160,Z1160⟩,⟨Z1996,(R (R Z7246 u74 74) u89 89),Z1996,Z1996⟩,⟨Z3108,Z7589,Z3108,Z3108⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4438,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R (R Z1358 u74 74) u89 89),Z6949,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u48 Z2249 48),Z7323,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3333,(R Z7692 u89 89),Z3333,Z3333⟩⟩,⟨⟨(R Z695 u46 46),Z4674,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R Z1515 u89 89),Z7059,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R (R u50 Z2548 50) u52 52),Z7411,(R (R u50 Z2548 50) u52 52),(R (R u50 Z2548 50) u52 52)⟩,⟨Z3615,Z7791,Z3615,Z3615⟩⟩,⟨⟨(R u116 Z1022 116),Z5440,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u50 Z1729 50),(R Z7176 u74 74),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R Z2865 u52 52),(R Z7501 u89 89),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z3871⟩⟩,⟨⟨⟨Z285,Z4232,Z285,Z285⟩,⟨Z1189,(R Z6807 u89 89),Z1189,Z1189⟩,⟨(R u48 Z2044 48),(R Z7264 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3147,Z7611,Z3147,Z3147⟩⟩,⟨⟨Z471,Z4492,Z471,Z471⟩,⟨Z1395,Z6973,Z1395,Z1395⟩,⟨(R Z2318 u46 46),Z7342,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3392,(R Z7710 u89 89),Z3392,Z3392⟩⟩,⟨⟨Z764,Z4812,Z764,Z764⟩,⟨(R u96 Z1547 96),(R Z7084 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u113 Z2724 113),Z7433,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3661,Z7847,Z3661,Z3661⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5679,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z7193 u74 74),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2959,(R Z7521 u89 89),Z2959,Z2959⟩,Z3980⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4050,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1108,(R Z6493 u89 89),Z1108,Z1108⟩,⟨Z1918,(R Z7215 u74 74),Z1918,Z1918⟩,⟨(R (R Z3020 u51 51) u57 57),Z7545,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4326,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1229 96),Z6896,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2146,(R Z7291 u74 74),Z2146,Z2146⟩,⟨Z3202,(R Z7641 u89 89),Z3202,Z3202⟩⟩,⟨⟨Z567,Z4562,Z567,Z567⟩,⟨(R u96 Z1444 96),Z7004,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 (R u110 Z2388 110) 112),Z7369,(R u112 (R u110 Z2388 110) 112),(R u112 (R u110 Z2388 110) 112)⟩,⟨Z3467,Z7739,Z3467,Z3467⟩⟩,⟨⟨Z923,Z5000,Z923,Z923⟩,⟨(R u32 Z1582 32),(R Z7124 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2781 u114 114),Z7457,(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3760⟩⟩,⟨⟨⟨Z185,Z4126,Z185,Z185⟩,⟨Z1139,Z6734,Z1139,Z1139⟩,⟨(R u110 Z1958 110),(R Z7233 u74 74),(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨(R Z3050 u115 115),Z7571,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z374,Z4392,Z374,Z374⟩,⟨Z1312,Z6918,Z1312,Z1312⟩,⟨Z2229,Z7310,Z2229,Z2229⟩,⟨(R Z3259 u128 128),Z7668,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z647,Z4628,Z647,Z647⟩,⟨Z1485,(R Z7046 u74 74),Z1485,Z1485⟩,⟨(R u113 Z2515 113),Z7398,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3536,Z7763,Z3536,Z3536⟩⟩,⟨⟨Z990,Z5266,Z990,Z990⟩,⟨(R u96 Z1645 96),Z7145,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2827,Z7487,Z2827,Z2827⟩,Z3852⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4174,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1167,(R Z6761 u74 74),Z1167,Z1167⟩,⟨Z2016,(R Z7250 u74 74),Z2016,Z2016⟩,⟨(R (R Z3126 u53 53) u57 57),Z7594,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z4448,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨Z1369,Z6954,Z1369,Z1369⟩,⟨(R u48 Z2259 48),Z7328,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3351,(R Z7696 u89 89),Z3351,Z3351⟩⟩,⟨⟨(R u110 Z707 110),Z4692,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1519,Z7065,Z1519,Z1519⟩,⟨(R u116 Z2674 116),Z7416,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3619,Z7809,Z3619,Z3619⟩⟩,⟨⟨Z1027,Z5463,Z1027,Z1027⟩,⟨Z1756,(R Z7180 u74 74),Z1756,Z1756⟩,⟨(R u116 Z2879 116),Z7505,(R u116 Z2879 116),(R u116 Z2879 116)⟩,Z3875⟩⟩,⟨⟨⟨Z289,Z4254,Z289,Z289⟩,⟨Z1193,(R Z6829 u89 89),Z1193,Z1193⟩,⟨(R u48 Z2050 48),(R Z7269 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3155,Z7616,Z3155,Z3155⟩⟩,⟨⟨Z518,Z4516,Z518,Z518⟩,⟨Z1405,Z6981,Z1405,Z1405⟩,⟨(R u110 Z2328 110),(R Z7346 u89 89),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3399,(R Z7715 u89 89),Z3399,Z3399⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4868,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u96 Z1557 96),Z7088,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2734,(R Z7437 u89 89),Z2734,Z2734⟩,Z3668⟩,⟨⟨Z1083,Z5795,Z1083,Z1083⟩,⟨Z1840,(R Z7198 u74 74),Z1840,Z1840⟩,⟨Z2965,Z7526,Z2965,Z2965⟩,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4010,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1094,(R Z6205 u74 74),Z1094,Z1094⟩,⟨(R u116 Z1854 116),(R Z7203 u74 74),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2984,Z7531,Z2984,Z2984⟩⟩,⟨⟨Z297,Z4278,Z297,Z297⟩,⟨Z1198,(R Z6835 u89 89),Z1198,Z1198⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z7275 u74 74),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R Z3179 u46 46),Z7628,(R Z3179 u46 46),(R Z3179 u46 46)⟩⟩,⟨⟨(R u9 Z528 9),Z4526,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R Z1410 u89 89),(R Z6987 u89 89),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2339,(R Z7352 u89 89),Z2339,Z2339⟩,⟨Z3437,(R Z7725 u89 89),Z3437,Z3437⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4927,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1570,Z7100,Z1570,Z1570⟩,⟨Z2750,(R Z7443 u89 89),Z2750,Z2750⟩,Z3688⟩⟩,⟨⟨⟨Z161,Z4080,Z161,Z161⟩,⟨Z1125,(R Z6519 u89 89),Z1125,Z1125⟩,⟨Z1924,(R Z7220 u74 74),Z1924,Z1924⟩,⟨Z3028,Z7551,Z3028,Z3028⟩⟩,⟨⟨Z336,Z4344,Z336,Z336⟩,⟨(R u96 Z1241 96),(R Z6905 u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u110 Z2179 110),(R Z7296 u89 89),(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨Z3222,Z7647,Z3222,Z3222⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z4584,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R u96 Z1452 96),Z7030,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2404 48),Z7376,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3503,Z7746,Z3503,Z3503⟩⟩,⟨⟨Z936,Z5107,Z936,Z936⟩,⟨(R u96 Z1603 96),Z7129,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2787,Z7469,Z2787,Z2787⟩,Z3820⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4142,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1144,(R Z6749 u74 74),Z1144,Z1144⟩,⟨Z1969,(R (R Z7238 u74 74) u89 89),Z1969,Z1969⟩,⟨(R Z3077 u52 52),(R Z7581 u89 89),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z380,Z4408,Z380,Z380⟩,⟨Z1327,Z6938,Z1327,Z1327⟩,⟨(R (R Z2237 u108 108) u111 111),Z7316,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7681,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z666 u73 73),Z4654,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1502,(R Z7052 u74 74),Z1502,Z1502⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),Z7403,(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3579,Z7774,Z3579,Z3579⟩⟩,⟨⟨(R Z1012 u52 52),Z5433,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7155,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2836 u115 115),Z7492,(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3861⟩⟩,⟨⟨⟨Z267,Z4192,Z267,Z267⟩,⟨Z1180,Z6786,Z1180,Z1180⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z7256 u74 74),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z3133,Z7600,Z3133,Z3133⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4462,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨Z1376,Z6964,Z1376,Z1376⟩,⟨Z2307,Z7333,Z2307,Z2307⟩,⟨Z3373,(R Z7702 u89 89),Z3373,Z3373⟩⟩,⟨⟨Z738,Z4730,Z738,Z738⟩,⟨(R u32 Z1530 32),Z7072,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u113 Z2708 113),Z7422,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3644,Z7816,Z3644,Z3644⟩⟩,⟨⟨(R u116 Z1035 116),Z5510,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1765,(R Z7186 u74 74),Z1765,Z1765⟩,⟨(R u113 Z2930 113),(R Z7513 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z4022,(R (R (R u65 Z34 65) u67 67) u73 73),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨Z1100,Z6345,Z1100,Z1100⟩,⟨Z1873,(R Z7207 u74 74),Z1873,Z1873⟩,⟨(R Z2994 u114 114),Z7536,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z308,Z4294,Z308,Z308⟩,⟨(R u32 Z1209 32),Z6841,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2131 u73 73),(R Z7284 u74 74),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3189,(R Z7633 u89 89),Z3189,Z3189⟩⟩,⟨⟨Z548,Z4536,Z548,Z548⟩,⟨(R u32 Z1419 32),(R Z6991 u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 (R u110 Z2375 110) 112),Z7357,(R u112 (R u110 Z2375 110) 112),(R u112 (R u110 Z2375 110) 112)⟩,⟨Z3454,(R Z7730 u89 89),Z3454,Z3454⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4953,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u32 Z1575 32),Z7114,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2754,Z7448,Z2754,Z2754⟩,Z3724⟩⟩,⟨⟨⟨Z178,Z4094,Z178,Z178⟩,⟨Z1129,Z6557,Z1129,Z1129⟩,⟨Z1934,(R Z7225 u74 74),Z1934,Z1934⟩,⟨Z3035,Z7561,Z3035,Z3035⟩⟩,⟨⟨(R Z347 u67 67),Z4354,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1247 96),(R Z6909 u74 74),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2203,Z7303,Z2203,Z2203⟩,⟨Z3235,Z7651,Z3235,Z3235⟩⟩,⟨⟨Z618,Z4602,Z618,Z618⟩,⟨Z1466,(R Z7039 u74 74),Z1466,Z1466⟩,⟨(R u48 Z2409 48),Z7388,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3512,Z7751,Z3512,Z3512⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5192,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1607 96),Z7134,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R (R Z2813 u51 51) u53 53),Z7473,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4152,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1148,(R (R Z6753 u74 74) u89 89),Z1148,Z1148⟩,⟨Z1989,(R (R Z7243 u74 74) u89 89),Z1989,Z1989⟩,⟨(R u116 Z3093 116),(R Z7586 u89 89),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R Z400 u80 80),Z4426,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R (R Z1354 u74 74) u89 89),Z6946,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2241 u111 111),Z7320,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3322,(R Z7688 u89 89),Z3322,Z3322⟩⟩,⟨⟨Z676,Z4664,Z676,Z676⟩,⟨Z1512,Z7056,Z1512,Z1512⟩,⟨(R u50 (R u49 Z2530 49) 50),Z7408,(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3595,Z7780,Z3595,Z3595⟩⟩,⟨⟨Z1018,Z5437,Z1018,Z1018⟩,⟨Z1712,(R Z7173 u74 74),Z1712,Z1712⟩,⟨(R Z2861 u52 52),Z7497,(R Z2861 u52 52),(R Z2861 u52 52)⟩,Z3868⟩⟩,⟨⟨⟨Z276,Z4212,Z276,Z276⟩,⟨Z1186,Z6803,Z1186,Z1186⟩,⟨(R u48 Z2035 48),(R Z7261 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3138,Z7605,Z3138,Z3138⟩⟩,⟨⟨(R u9 Z462 9),Z4478,(R u9 Z462 9),(R u9 Z462 9)⟩,⟨Z1383,Z6970,Z1383,Z1383⟩,⟨Z2313,Z7339,Z2313,Z2313⟩,⟨Z3385,(R Z7707 u89 89),Z3385,Z3385⟩⟩,⟨⟨Z749,Z4743,Z749,Z749⟩,⟨(R u32 Z1534 32),Z7079,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u113 Z2718 113),Z7427,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3651,Z7826,Z3651,Z3651⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5536,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7190 u74 74),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2946,(R Z7518 u89 89),Z2946,Z2946⟩,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4038,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1104,Z6409,Z1104,Z1104⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z7212 u74 74),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2999,Z7542,Z2999,Z2999⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4314,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1218 32),(R Z6884 u74 74),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2136,(R Z7288 u74 74),Z2136,Z2136⟩,⟨Z3193,(R Z7638 u89 89),Z3193,Z3193⟩⟩,⟨⟨(R Z561 u73 73),Z4548,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1430 32),Z6997,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 (R u110 Z2385 110) 112),Z7361,(R u112 (R u110 Z2385 110) 112),(R u112 (R u110 Z2385 110) 112)⟩,⟨Z3460,Z7736,Z3460,Z3460⟩⟩,⟨⟨(R u50 Z898 50),Z4992,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u32 Z1579 32),(R Z7120 u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2775,Z7452,Z2775,Z2775⟩,Z3756⟩⟩,⟨⟨⟨Z182,Z4110,Z182,Z182⟩,⟨Z1134,(R Z6720 u89 89),Z1134,Z1134⟩,⟨(R u110 Z1955 110),(R Z7229 u74 74),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R Z3046 u115 115),Z7566,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z352 u67 67),Z4370,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u9 Z1266 9),(R Z6914 u74 74),(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨Z2209,Z7307,Z2209,Z2209⟩,⟨Z3252,Z7662,Z3252,Z3252⟩⟩,⟨⟨(R u9 Z630 9),Z4616,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨Z1481,(R Z7043 u74 74),Z1481,Z1481⟩,⟨(R u48 Z2465 48),Z7392,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3524,Z7760,Z3524,Z3524⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z5248,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R u32 Z1642 32),Z7140,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2821,Z7482,Z2821,Z2821⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4164,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1161,(R Z6757 u74 74),Z1161,Z1161⟩,⟨Z2001,(R (R Z7247 u74 74) u89 89),Z2001,Z2001⟩,⟨Z3109,Z7590,Z3109,Z3109⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4442,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1360,Z6950,Z1360,Z1360⟩,⟨(R u48 Z2253 48),Z7324,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3335,(R Z7693 u89 89),Z3335,Z3335⟩⟩,⟨⟨(R Z697 u46 46),Z4680,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1516,Z7060,Z1516,Z1516⟩,⟨(R u116 Z2671 116),(R Z7412 u89 89),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3616,Z7798,Z3616,Z3616⟩⟩,⟨⟨Z1023,Z5442,Z1023,Z1023⟩,⟨(R (R Z1734 u2 2) u33 33),(R (R Z7177 u74 74) u89 89),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R Z2866 u52 52),Z7502,(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z3872⟩⟩,⟨⟨⟨Z286,Z4234,Z286,Z286⟩,⟨Z1190,Z6811,Z1190,Z1190⟩,⟨(R u48 Z2045 48),(R Z7265 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3152,Z7613,Z3152,Z3152⟩⟩,⟨⟨Z472,Z4494,Z472,Z472⟩,⟨Z1396,Z6974,Z1396,Z1396⟩,⟨(R Z2319 u46 46),(R Z7343 u89 89),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3393,(R Z7711 u89 89),Z3393,Z3393⟩⟩,⟨⟨Z767,Z4818,Z767,Z767⟩,⟨(R u96 Z1548 96),Z7085,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u113 Z2725 113),(R Z7434 u89 89),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3663⟩,⟨⟨Z1070,Z5737,Z1070,Z1070⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z7194 u74 74),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u50 Z2961 50),Z7522,(R u50 Z2961 50),(R u50 Z2961 50)⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨Z141,Z4058,Z141,Z141⟩,⟨Z1114,(R Z6495 u89 89),Z1114,Z1114⟩,⟨Z1919,(R (R Z7216 u74 74) u89 89),Z1919,Z1919⟩,⟨(R (R Z3021 u51 51) u57 57),Z7547,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z329,Z4330,Z329,Z329⟩,⟨(R u96 Z1232 96),(R Z6901 u74 74),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2156,(R Z7292 u74 74),Z2156,Z2156⟩,⟨(R u110 Z3203 110),(R Z7642 u89 89),(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨Z588,Z4564,Z588,Z588⟩,⟨(R u96 Z1445 96),Z7011,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 (R u110 Z2389 110) 112),Z7372,(R u112 (R u110 Z2389 110) 112),(R u112 (R u110 Z2389 110) 112)⟩,⟨Z3488,Z7741,Z3488,Z3488⟩⟩,⟨⟨(R Z931 u114 114),Z5001,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u96 Z1599 96),(R Z7125 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2782 u114 114),Z7458,(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3762⟩⟩,⟨⟨⟨Z186,Z4130,Z186,Z186⟩,⟨Z1140,Z6736,Z1140,Z1140⟩,⟨(R u110 Z1959 110),(R Z7234 u74 74),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R Z3051 u115 115),Z7577,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z375,Z4394,Z375,Z375⟩,⟨Z1315,(R Z6921 u89 89),Z1315,Z1315⟩,⟨Z2230,Z7311,Z2230,Z2230⟩,⟨(R (R Z3260 u111 111) u128 128),Z7669,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨Z653,Z4632,Z653,Z653⟩,⟨Z1486,(R Z7048 u74 74),Z1486,Z1486⟩,⟨(R u113 Z2516 113),Z7399,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3555,Z7766,Z3555,Z3555⟩⟩,⟨⟨Z991,Z5314,Z991,Z991⟩,⟨(R u96 Z1648 96),Z7147,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2829,Z7488,Z2829,Z2829⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4178,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1173,(R Z6762 u74 74),Z1173,Z1173⟩,⟨Z2019,(R Z7252 u74 74),Z2019,Z2019⟩,⟨(R (R Z3127 u53 53) u57 57),Z7595,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4450,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨Z1371,Z6956,Z1371,Z1371⟩,⟨(R u48 Z2260 48),Z7329,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3352,(R Z7697 u89 89),Z3352,Z3352⟩⟩,⟨⟨(R u110 Z717 110),Z4698,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u32 Z1520 32),Z7066,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),Z7418,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,⟨Z3620,Z7810,Z3620,Z3620⟩⟩,⟨⟨(R u116 Z1028 116),Z5476,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z1759 u114 114),(R Z7181 u74 74),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R (R Z2890 u104 104) u128 128),Z7507,(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩,Z3876⟩⟩,⟨⟨⟨Z293,Z4260,Z293,Z293⟩,⟨Z1194,(R Z6830 u89 89),Z1194,Z1194⟩,⟨Z2083,(R Z7270 u74 74),Z2083,Z2083⟩,⟨Z3156,Z7617,Z3156,Z3156⟩⟩,⟨⟨Z519,Z4518,Z519,Z519⟩,⟨Z1406,(R Z6982 u89 89),Z1406,Z1406⟩,⟨(R u110 Z2329 110),(R Z7348 u89 89),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3432,(R Z7716 u89 89),Z3432,Z3432⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4882,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u96 Z1558 96),Z7090,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u50 Z2746 50),(R Z7439 u89 89),(R u50 Z2746 50),(R u50 Z2746 50)⟩,Z3670⟩,⟨⟨Z1089,(R Z6035 u74 74),Z1089,Z1089⟩,⟨(R Z1843 u52 52),(R Z7199 u74 74),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2973,Z7527,Z2973,Z2973⟩,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4012,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,(R Z6221 u74 74),Z1095,Z1095⟩,⟨(R u116 Z1860 116),(R (R Z7204 u74 74) u89 89),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2985,Z7532,Z2985,Z2985⟩⟩,⟨⟨Z298,Z4284,Z298,Z298⟩,⟨Z1199,(R Z6836 u89 89),Z1199,Z1199⟩,⟨Z2110,(R Z7276 u74 74),Z2110,Z2110⟩,⟨(R Z3181 u46 46),Z7629,(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z531,Z4530,Z531,Z531⟩,⟨(R Z1412 u89 89),(R Z6988 u89 89),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2340,Z7353,Z2340,Z2340⟩,⟨Z3439,(R Z7726 u89 89),Z3439,Z3439⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4929,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1572,(R Z7107 u89 89),Z1572,Z1572⟩,⟨(R u50 Z2751 50),Z7444,(R u50 Z2751 50),(R u50 Z2751 50)⟩,Z3704⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4082,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1126,(R Z6521 u89 89),Z1126,Z1126⟩,⟨Z1928,(R Z7222 u74 74),Z1928,Z1928⟩,⟨Z3029,Z7558,Z3029,Z3029⟩⟩,⟨⟨Z341,Z4346,Z341,Z341⟩,⟨(R u96 Z1242 96),(R (R Z6906 u74 74) u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2186 u74 74) u108 108),Z7297,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z3225,Z7648,Z3225,Z3225⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z4592,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R u96 Z1456 96),Z7031,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2405 48),Z7378,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3505,Z7747,Z3505,Z3505⟩⟩,⟨⟨Z941,Z5126,Z941,Z941⟩,⟨(R u96 Z1604 96),Z7130,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R (R Z2808 u51 51) u53 53),Z7470,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,Z3821⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4146,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1145,(R Z6750 u74 74),Z1145,Z1145⟩,⟨(R u110 Z1970 110),(R (R Z7239 u74 74) u89 89),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R Z3078 u52 52),(R Z7583 u89 89),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z382,Z4414,Z382,Z382⟩,⟨Z1333,Z6939,Z1333,Z1333⟩,⟨(R (R Z2238 u108 108) u111 111),Z7317,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7682,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z667 u73 73),Z4656,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1506,Z7053,Z1506,Z1506⟩,⟨(R u50 (R u49 Z2527 49) 50),Z7404,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3589,Z7777,Z3589,Z3589⟩⟩,⟨⟨(R Z1015 u52 52),Z5434,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7163,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2838 u115 115),Z7493,(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3863⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4194,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1181,Z6788,Z1181,Z1181⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z7257 u74 74),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z3134,Z7601,Z3134,Z3134⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4466,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨Z1378,Z6966,Z1378,Z1378⟩,⟨Z2309,Z7335,Z2309,Z2309⟩,⟨Z3378,(R Z7703 u89 89),Z3378,Z3378⟩⟩,⟨⟨Z739,Z4732,Z739,Z739⟩,⟨(R u32 Z1531 32),Z7075,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u113 Z2712 113),(R Z7423 u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3645,Z7823,Z3645,Z3645⟩⟩,⟨⟨Z1036,Z5513,Z1036,Z1036⟩,⟨Z1770,(R Z7187 u74 74),Z1770,Z1770⟩,⟨(R u113 Z2933 113),(R Z7514 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4024,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1101,Z6347,Z1101,Z1101⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z7208 u74 74),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R Z2996 u114 114),Z7537,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z309,Z4296,Z309,Z309⟩,⟨(R u32 Z1210 32),Z6843,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2133 u73 73),(R Z7285 u74 74),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R u110 Z3190 110),(R Z7634 u89 89),(R u110 Z3190 110),(R u110 Z3190 110)⟩⟩,⟨⟨Z557,Z4538,Z557,Z557⟩,⟨(R u32 Z1424 32),Z6993,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 (R u110 Z2376 110) 112),Z7358,(R u112 (R u110 Z2376 110) 112),(R u112 (R u110 Z2376 110) 112)⟩,⟨Z3455,(R Z7731 u89 89),Z3455,Z3455⟩⟩,⟨⟨Z883,Z4959,Z883,Z883⟩,⟨(R u32 Z1576 32),Z7115,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2762,Z7449,Z2762,Z2762⟩,Z3733⟩⟩,⟨⟨⟨Z179,Z4096,Z179,Z179⟩,⟨Z1130,Z6641,Z1130,Z1130⟩,⟨Z1943,(R Z7226 u74 74),Z1943,Z1943⟩,⟨Z3037,Z7563,Z3037,Z3037⟩⟩,⟨⟨(R Z348 u67 67),Z4358,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1250,(R Z6910 u74 74),Z1250,Z1250⟩,⟨Z2204,Z7304,Z2204,Z2204⟩,⟨Z3236,Z7655,Z3236,Z3236⟩⟩,⟨⟨Z621,Z4606,Z621,Z621⟩,⟨Z1477,(R Z7040 u74 74),Z1477,Z1477⟩,⟨(R u48 Z2410 48),Z7389,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3519,Z7752,Z3519,Z3519⟩⟩,⟨⟨Z967,Z5209,Z967,Z967⟩,⟨(R u96 Z1608 96),Z7135,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2815,Z7479,Z2815,Z2815⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4154,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1151,(R Z6754 u74 74),Z1151,Z1151⟩,⟨Z1990,(R (R Z7244 u74 74) u89 89),Z1990,Z1990⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z7587 u89 89),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4430,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R (R Z1356 u74 74) u89 89),Z6947,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2243 48),(R Z7321 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3328,(R Z7689 u89 89),Z3328,Z3328⟩⟩,⟨⟨Z692,Z4666,Z692,Z692⟩,⟨(R Z1513 u89 89),(R Z7057 u89 89),(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7409,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3613,Z7787,Z3613,Z3613⟩⟩,⟨⟨(R u116 Z1019 116),Z5438,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1723,(R Z7174 u74 74),Z1723,Z1723⟩,⟨(R Z2862 u52 52),Z7498,(R Z2862 u52 52),(R Z2862 u52 52)⟩,Z3869⟩⟩,⟨⟨⟨Z277,Z4218,Z277,Z277⟩,⟨Z1187,Z6804,Z1187,Z1187⟩,⟨(R u48 Z2039 48),(R Z7262 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3139,Z7608,Z3139,Z3139⟩⟩,⟨⟨(R u9 Z465 9),Z4484,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨Z1385,(R Z6971 u89 89),Z1385,Z1385⟩,⟨Z2314,Z7340,Z2314,Z2314⟩,⟨Z3388,(R Z7708 u89 89),Z3388,Z3388⟩⟩,⟨⟨Z761,Z4800,Z761,Z761⟩,⟨(R u32 Z1535 32),Z7081,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u113 Z2719 113),Z7429,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3654,Z7843,Z3654,Z3654⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5563,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1796,(R (R Z7191 u74 74) u89 89),Z1796,Z1796⟩,⟨(R u50 Z2957 50),(R Z7519 u89 89),(R u50 Z2957 50),(R u50 Z2957 50)⟩,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4042,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,Z6411,Z1105,Z1105⟩,⟨Z1899,(R Z7213 u74 74),Z1899,Z1899⟩,⟨Z3006,Z7543,Z3006,Z3006⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4318,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1219 32),Z6887,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2144,(R Z7289 u74 74),Z2144,Z2144⟩,⟨(R u110 Z3194 110),(R Z7639 u89 89),(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4550,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1432 32),Z6998,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 (R u110 Z2386 110) 112),Z7362,(R u112 (R u110 Z2386 110) 112),(R u112 (R u110 Z2386 110) 112)⟩,⟨Z3462,Z7737,Z3462,Z3462⟩⟩,⟨⟨(R u50 Z901 50),Z4993,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u32 Z1580 32),(R Z7121 u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2776,Z7454,Z2776,Z2776⟩,Z3758⟩⟩,⟨⟨⟨Z183,Z4114,Z183,Z183⟩,⟨Z1137,Z6724,Z1137,Z1137⟩,⟨Z1956,(R Z7230 u74 74),Z1956,Z1956⟩,⟨(R Z3047 u115 115),(R Z7567 u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z353,Z4378,Z353,Z353⟩,⟨(R (R Z1276 u17 17) u57 57),(R Z6915 u74 74),(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨Z2212,Z7308,Z2212,Z2212⟩,⟨Z3255,Z7664,Z3255,Z3255⟩⟩,⟨⟨(R u9 Z631 9),Z4618,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1483,(R Z7044 u74 74),Z1483,Z1483⟩,⟨(R u48 Z2466 48),Z7395,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3525,Z7761,Z3525,Z3525⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z5250,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u96 Z1643 96),Z7141,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2822,Z7483,Z2822,Z2822⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4168,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1162,(R Z6759 u74 74),Z1162,Z1162⟩,⟨Z2002,(R Z7248 u74 74),Z2002,Z2002⟩,⟨Z3115,Z7592,Z3115,Z3115⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z4444,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨Z1362,Z6951,Z1362,Z1362⟩,⟨(R u48 Z2254 48),Z7325,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3337,(R Z7694 u89 89),Z3337,Z3337⟩⟩,⟨⟨Z705,Z4686,Z705,Z705⟩,⟨(R Z1517 u89 89),Z7063,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R u116 Z2672 116),Z7413,(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3617,Z7799,Z3617,Z3617⟩⟩,⟨⟨(R u116 Z1024 116),Z5455,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1749,(R Z7178 u74 74),Z1749,Z1749⟩,⟨(R u116 Z2867 116),Z7503,(R u116 Z2867 116),(R u116 Z2867 116)⟩,Z3873⟩⟩,⟨⟨⟨Z287,Z4236,Z287,Z287⟩,⟨Z1191,Z6816,Z1191,Z1191⟩,⟨(R u48 Z2047 48),(R Z7267 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3153,Z7614,Z3153,Z3153⟩⟩,⟨⟨Z478,Z4506,Z478,Z478⟩,⟨Z1403,Z6975,Z1403,Z1403⟩,⟨(R u110 Z2326 110),(R Z7344 u89 89),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3395,(R Z7713 u89 89),Z3395,Z3395⟩⟩,⟨⟨(R Z771 u80 80),Z4825,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u96 Z1549 96),Z7086,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u113 Z2726 113),(R Z7435 u89 89),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3665⟩,⟨⟨Z1071,Z5745,Z1071,Z1071⟩,⟨Z1818,(R Z7195 u74 74),Z1818,Z1818⟩,⟨Z2962,Z7523,Z2962,Z2962⟩,Z3986⟩⟩⟩,⟨⟨⟨⟨Z158,Z4062,Z158,Z158⟩,⟨Z1119,(R Z6505 u89 89),Z1119,Z1119⟩,⟨Z1920,(R Z7217 u74 74),Z1920,Z1920⟩,⟨(R (R Z3023 u51 51) u57 57),Z7548,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z330,Z4334,Z330,Z330⟩,⟨(R u96 Z1235 96),(R Z6902 u74 74),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u110 Z2167 110),Z7293,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u110 Z3204 110),Z7643,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨Z590,Z4568,Z590,Z590⟩,⟨(R u96 Z1446 96),Z7013,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 (R u110 Z2390 110) 112),Z7373,(R u112 (R u110 Z2390 110) 112),(R u112 (R u110 Z2390 110) 112)⟩,⟨Z3498,Z7743,Z3498,Z3498⟩⟩,⟨⟨(R Z932 u114 114),Z5061,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨(R u96 Z1600 96),(R Z7126 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2783 u114 114),Z7460,(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3763⟩⟩,⟨⟨⟨Z187,Z4134,Z187,Z187⟩,⟨Z1141,(R Z6737 u89 89),Z1141,Z1141⟩,⟨Z1960,(R Z7235 u74 74),Z1960,Z1960⟩,⟨Z3052,(R Z7578 u89 89),Z3052,Z3052⟩⟩,⟨⟨Z377,Z4400,Z377,Z377⟩,⟨Z1316,Z6932,Z1316,Z1316⟩,⟨Z2231,Z7312,Z2231,Z2231⟩,⟨(R (R Z3261 u111 111) u128 128),Z7670,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨Z658,Z4642,Z658,Z658⟩,⟨Z1489,(R Z7049 u74 74),Z1489,Z1489⟩,⟨(R u113 Z2517 113),(R Z7400 u89 89),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3559,Z7767,Z3559,Z3559⟩⟩,⟨⟨Z992,Z5418,Z992,Z992⟩,⟨(R u96 Z1649 96),Z7149,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2833,Z7489,Z2833,Z2833⟩,Z3855⟩⟩,⟨⟨⟨Z247,Z4182,Z247,Z247⟩,⟨Z1175,(R Z6763 u74 74),Z1175,Z1175⟩,⟨Z2022,(R Z7253 u74 74),Z2022,Z2022⟩,⟨(R (R Z3130 u53 53) u57 57),Z7596,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z4452,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨Z1373,Z6957,Z1373,Z1373⟩,⟨(R u48 Z2261 48),Z7330,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3357,(R Z7698 u89 89),Z3357,Z3357⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4702,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R u32 Z1521 32),Z7067,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),Z7419,(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,⟨Z3632,Z7811,Z3632,Z3632⟩⟩,⟨⟨Z1029,Z5480,Z1029,Z1029⟩,⟨(R Z1761 u114 114),(R Z7183 u74 74),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u113 Z2921 113),Z7509,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3877⟩⟩,⟨⟨⟨Z294,Z4262,Z294,Z294⟩,⟨Z1195,(R Z6831 u89 89),Z1195,Z1195⟩,⟨Z2084,(R Z7271 u74 74),Z2084,Z2084⟩,⟨Z3157,Z7624,Z3157,Z3157⟩⟩,⟨⟨Z522,Z4520,Z522,Z522⟩,⟨(R Z1407 u89 89),(R Z6983 u89 89),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u110 Z2330 110),(R Z7349 u89 89),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3433,(R Z7717 u89 89),Z3433,Z3433⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4904,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u96 Z1559 96),Z7092,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u50 Z2747 50),(R Z7440 u89 89),(R u50 Z2747 50),(R u50 Z2747 50)⟩,Z3672⟩,⟨⟨Z1090,(R (R Z6189 u74 74) u89 89),Z1090,Z1090⟩,⟨(R Z1844 u52 52),(R Z7200 u74 74),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2975,Z7528,Z2975,Z2975⟩,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4014,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1096,(R Z6223 u74 74),Z1096,Z1096⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z7205 u74 74),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2988,Z7534,Z2988,Z2988⟩⟩,⟨⟨Z299,Z4286,Z299,Z299⟩,⟨Z1200,(R Z6837 u89 89),Z1200,Z1200⟩,⟨Z2112,(R Z7277 u74 74),Z2112,Z2112⟩,⟨(R Z3182 u46 46),Z7630,(R Z3182 u46 46),(R Z3182 u46 46)⟩⟩,⟨⟨Z544,Z4532,Z544,Z544⟩,⟨Z1413,(R Z6989 u89 89),Z1413,Z1413⟩,⟨Z2341,Z7354,Z2341,Z2341⟩,⟨Z3451,(R Z7727 u89 89),Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4935,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u32 Z1573 32),Z7108,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u50 Z2752 50),Z7445,(R u50 Z2752 50),(R u50 Z2752 50)⟩,Z3716⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4084,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1127,(R Z6529 u89 89),Z1127,Z1127⟩,⟨Z1930,(R Z7223 u74 74),Z1930,Z1930⟩,⟨Z3031,Z7559,Z3031,Z3031⟩⟩,⟨⟨Z342,Z4350,Z342,Z342⟩,⟨(R u96 Z1244 96),(R Z6907 u74 74),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2189,Z7300,Z2189,Z2189⟩,⟨Z3226,Z7649,Z3226,Z3226⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4594,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u96 Z1457 96),(R Z7037 u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2406 48),Z7379,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3506,Z7749,Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5146,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1605 96),Z7132,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R (R Z2809 u51 51) u53 53),Z7471,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z3822⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4148,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1146,(R Z6751 u74 74),Z1146,Z1146⟩,⟨(R Z1973 u104 104),(R (R Z7240 u74 74) u89 89),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u116 Z3080 116),(R Z7584 u89 89),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z385,Z4416,Z385,Z385⟩,⟨Z1348,Z6941,Z1348,Z1348⟩,⟨(R Z2239 u108 108),Z7318,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7685,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z669 u73 73),Z4658,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1507,Z7054,Z1507,Z1507⟩,⟨(R u50 (R u49 Z2528 49) 50),Z7406,(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,⟨Z3591,Z7778,Z3591,Z3591⟩⟩,⟨⟨Z1016,Z5435,Z1016,Z1016⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7164,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2839 u115 115),Z7494,(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4202,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1184,Z6793,Z1184,Z1184⟩,⟨(R Z2029 u111 111),(R Z7258 u74 74),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3135,Z7603,Z3135,Z3135⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z4470,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨Z1380,Z6967,Z1380,Z1380⟩,⟨Z2310,Z7336,Z2310,Z2310⟩,⟨Z3380,(R Z7704 u89 89),Z3380,Z3380⟩⟩,⟨⟨Z747,Z4734,Z747,Z747⟩,⟨(R u32 Z1532 32),Z7077,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u113 Z2713 113),Z7424,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3647,Z7824,Z3647,Z3647⟩⟩,⟨⟨Z1042,Z5521,Z1042,Z1042⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7188 u74 74),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2936 113),(R Z7515 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4028,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1102,(R Z6405 u89 89),Z1102,Z1102⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z7210 u74 74),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R Z2997 u114 114),Z7539,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z310,Z4306,Z310,Z310⟩,⟨(R u32 Z1212 32),Z6845,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2134 u73 73),(R Z7286 u74 74),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3191,(R Z7635 u89 89),Z3191,Z3191⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4542,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1425 32),Z6994,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 (R u110 Z2377 110) 112),Z7359,(R u112 (R u110 Z2377 110) 112),(R u112 (R u110 Z2377 110) 112)⟩,⟨Z3456,Z7733,Z3456,Z3456⟩⟩,⟨⟨Z894,Z4971,Z894,Z894⟩,⟨(R u32 Z1577 32),(R Z7118 u89 89),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2763,Z7450,Z2763,Z2763⟩,Z3735⟩⟩,⟨⟨⟨Z180,Z4100,Z180,Z180⟩,⟨Z1131,(R Z6714 u74 74),Z1131,Z1131⟩,⟨(R Z1948 u46 46),(R (R Z7227 u74 74) u89 89),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z3038,Z7564,Z3038,Z3038⟩⟩,⟨⟨(R Z349 u67 67),Z4362,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1255,(R Z6912 u74 74),Z1255,Z1255⟩,⟨Z2205,Z7305,Z2205,Z2205⟩,⟨Z3248,Z7657,Z3248,Z3248⟩⟩,⟨⟨Z622,Z4610,Z622,Z622⟩,⟨Z1479,(R Z7041 u74 74),Z1479,Z1479⟩,⟨(R u48 Z2411 48),Z7390,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3521,Z7753,Z3521,Z3521⟩⟩,⟨⟨(R Z984 u115 115),Z5211,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R u32 Z1633 32),Z7136,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2816,Z7480,Z2816,Z2816⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4158,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1159,(R Z6755 u74 74),Z1159,Z1159⟩,⟨Z1993,(R (R Z7245 u74 74) u89 89),Z1993,Z1993⟩,⟨Z3105,Z7588,Z3105,Z3105⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4434,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R (R Z1357 u74 74) u89 89),(R Z6948 u89 89),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u48 Z2247 48),Z7322,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3331,(R Z7690 u89 89),Z3331,Z3331⟩⟩,⟨⟨(R Z694 u46 46),Z4668,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R Z1514 u89 89),Z7058,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u50 (R u49 Z2532 49) 50),Z7410,(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,⟨Z3614,Z7788,Z3614,Z3614⟩⟩,⟨⟨Z1021,Z5439,Z1021,Z1021⟩,⟨(R u50 Z1724 50),(R Z7175 u74 74),(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨Z2864,Z7500,Z2864,Z2864⟩,Z3870⟩⟩,⟨⟨⟨Z284,Z4224,Z284,Z284⟩,⟨Z1188,Z6805,Z1188,Z1188⟩,⟨(R u48 Z2041 48),(R Z7263 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3141,Z7609,Z3141,Z3141⟩⟩,⟨⟨(R u9 Z466 9),Z4490,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨Z1394,Z6972,Z1394,Z1394⟩,⟨Z2315,Z7341,Z2315,Z2315⟩,⟨Z3390,(R Z7709 u89 89),Z3390,Z3390⟩⟩,⟨⟨Z762,Z4802,Z762,Z762⟩,⟨(R u96 Z1546 96),Z7082,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u113 Z2720 113),Z7431,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3658,Z7846,Z3658,Z3658⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5662,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7192 u74 74),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z2958,(R Z7520 u89 89),Z2958,Z2958⟩,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4044,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1107,Z6489,Z1107,Z1107⟩,⟨Z1901,(R Z7214 u74 74),Z1901,Z1901⟩,⟨Z3018,Z7544,Z3018,Z3018⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4320,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1221 32),(R Z6890 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2145,(R Z7290 u74 74),Z2145,Z2145⟩,⟨(R u110 Z3201 110),(R Z7640 u89 89),(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4554,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1440 96),Z7002,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 (R u110 Z2387 110) 112),Z7367,(R u112 (R u110 Z2387 110) 112),(R u112 (R u110 Z2387 110) 112)⟩,⟨Z3465,Z7738,Z3465,Z3465⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4994,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u32 Z1581 32),(R Z7123 u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2780,Z7456,Z2780,Z2780⟩,Z3759⟩⟩,⟨⟨⟨Z184,Z4116,Z184,Z184⟩,⟨Z1138,(R Z6731 u74 74),Z1138,Z1138⟩,⟨Z1957,(R Z7231 u74 74),Z1957,Z1957⟩,⟨(R Z3049 u115 115),Z7568,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z354,Z4386,Z354,Z354⟩,⟨Z1307,(R Z6916 u74 74),Z1307,Z1307⟩,⟨Z2215,(R Z7309 u89 89),Z2215,Z2215⟩,⟨(R (R Z3258 u111 111) u128 128),Z7666,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R u9 Z637 9),Z4624,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1484,(R Z7045 u74 74),Z1484,Z1484⟩,⟨(R u48 (R Z2471 u46 46) 48),Z7396,(R u48 (R Z2471 u46 46) 48),(R u48 (R Z2471 u46 46) 48)⟩,⟨Z3531,Z7762,Z3531,Z3531⟩⟩,⟨⟨Z989,Z5256,Z989,Z989⟩,⟨(R u96 Z1644 96),Z7142,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2823,Z7486,Z2823,Z2823⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4170,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1164,(R Z6760 u74 74),Z1164,Z1164⟩,⟨Z2015,(R Z7249 u74 74),Z2015,Z2015⟩,⟨Z3121,Z7593,Z3121,Z3121⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4446,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1364,Z6952,Z1364,Z1364⟩,⟨(R u48 Z2255 48),Z7327,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3339,(R Z7695 u89 89),Z3339,Z3339⟩⟩,⟨⟨(R u110 Z706 110),Z4688,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R Z1518 u89 89),Z7064,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨(R u116 Z2673 116),Z7415,(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3618,Z7800,Z3618,Z3618⟩⟩,⟨⟨(R u116 Z1025 116),Z5460,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1751,(R Z7179 u74 74),Z1751,Z1751⟩,⟨(R u116 Z2873 116),Z7504,(R u116 Z2873 116),(R u116 Z2873 116)⟩,Z3874⟩⟩,⟨⟨⟨Z288,Z4246,Z288,Z288⟩,⟨Z1192,(R Z6818 u89 89),Z1192,Z1192⟩,⟨(R u48 Z2048 48),(R Z7268 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3154,Z7615,Z3154,Z3154⟩⟩,⟨⟨Z512,Z4508,Z512,Z512⟩,⟨Z1404,Z6977,Z1404,Z1404⟩,⟨(R u110 Z2327 110),(R Z7345 u89 89),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨Z3397,(R Z7714 u89 89),Z3397,Z3397⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4830,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u96 Z1556 96),Z7087,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2731,(R Z7436 u89 89),Z2731,Z2731⟩,Z3666⟩,⟨⟨Z1072,Z5746,Z1072,Z1072⟩,⟨Z1822,(R Z7197 u74 74),Z1822,Z1822⟩,⟨(R u50 Z2964 50),Z7524,(R u50 Z2964 50),(R u50 Z2964 50)⟩,Z3988⟩⟩⟩,⟨⟨⟨⟨Z159,Z4070,Z159,Z159⟩,⟨Z1122,(R Z6507 u89 89),Z1122,Z1122⟩,⟨Z1922,(R Z7218 u74 74),Z1922,Z1922⟩,⟨(R (R Z3025 u51 51) u57 57),Z7549,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z334,Z4338,Z334,Z334⟩,⟨(R u96 Z1236 96),(R Z6903 u74 74),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u110 Z2168 110),Z7294,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R Z3206 u128 128),Z7644,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z591,Z4578,Z591,Z591⟩,⟨(R u96 Z1450 96),Z7017,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u110 Z2399 110),Z7374,(R u110 Z2399 110),(R u110 Z2399 110)⟩,⟨Z3500,Z7744,Z3500,Z3500⟩⟩,⟨⟨(R Z933 u114 114),Z5089,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨(R u96 Z1601 96),(R Z7127 u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2785 u114 114),Z7463,(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3764⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4136,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1142,Z6738,Z1142,Z1142⟩,⟨(R u110 Z1967 110),(R Z7236 u74 74),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R Z3074 u52 52),(R Z7579 u89 89),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z378,Z4402,Z378,Z378⟩,⟨Z1317,Z6934,Z1317,Z1317⟩,⟨Z2235,Z7313,Z2235,Z2235⟩,⟨(R (R Z3262 u111 111) u128 128),Z7672,(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩,⟨⟨Z660,Z4648,Z660,Z660⟩,⟨Z1500,(R Z7050 u74 74),Z1500,Z1500⟩,⟨(R u113 Z2518 113),Z7401,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3564,Z7772,Z3564,Z3564⟩⟩,⟨⟨Z997,Z5423,Z997,Z997⟩,⟨(R u96 Z1652 96),Z7153,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2834 u115 115),(R Z7490 u89 89),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3859⟩⟩,⟨⟨⟨Z261,Z4184,Z261,Z261⟩,⟨Z1177,(R Z6768 u89 89),Z1177,Z1177⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z7254 u74 74),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7597,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z4454,(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,⟨Z1374,Z6958,Z1374,Z1374⟩,⟨Z2295,Z7331,Z2295,Z2295⟩,⟨Z3359,(R Z7700 u89 89),Z3359,Z3359⟩⟩,⟨⟨Z724,Z4706,Z724,Z724⟩,⟨(R u32 Z1522 32),Z7068,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),Z7420,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,⟨Z3639,Z7812,Z3639,Z3639⟩⟩,⟨⟨(R u116 Z1030 116),Z5499,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1762 u114 114),(R Z7184 u74 74),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u113 Z2924 113),Z7511,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3878⟩⟩,⟨⟨⟨Z295,Z4270,Z295,Z295⟩,⟨Z1196,(R Z6832 u89 89),Z1196,Z1196⟩,⟨(R u9 Z2090 9),(R Z7273 u74 74),(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z3158,Z7626,Z3158,Z3158⟩⟩,⟨⟨(R u9 Z524 9),Z4522,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R Z1408 u89 89),(R Z6984 u89 89),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u110 Z2331 110),(R Z7350 u89 89),(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨Z3434,(R Z7723 u89 89),Z3434,Z3434⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4909,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1560 96),Z7094,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2748,(R Z7441 u89 89),Z2748,Z2748⟩,Z3675⟩,⟨⟨Z1091,(R (R Z6191 u74 74) u89 89),Z1091,Z1091⟩,⟨(R u116 Z1847 116),(R Z7201 u74 74),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2976,Z7529,Z2976,Z2976⟩,Z4004⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39556 ok39556)
