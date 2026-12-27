import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit344456
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 17 z).toNat + (adjacent 33 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 17) +
      (l.filter w.contains).countP (adjacent 33) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 17 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 33 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 17, 33, 62], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 17, 33, 62]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 17 (by decide)
  have h2 := bound 33 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit344456
namespace Q7.Orbit344456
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit344456
namespace Cert344456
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
end Cert344456
namespace Cert344456
open Q7.Orbit344456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 17, 33, 62]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 17 33 62 = [3, 4, 4, 4, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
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
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit344456

namespace Q7.Orbit344456
open Cert344456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit344456


open Q7.Orbit344456 Cert344456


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

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2568399 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 62126769446929) (lf 995415378645057692) (lf 113262583201856)) (node (lf 96217938911367) (lf 33539064504349) (lf 64329148555315) (lf 96217938911367)) (node (lf 50031738707979) (lf 14027432139) (lf 3522847) (lf 50031738707979)) (node (lf 12416524455) (lf 16443416787) (lf 3391851) (lf 12416524455))) (node (node (lf 13355901063) (lf 8855234388183685070992) (lf 1982691) (lf 13355901063)) (node (lf 7674638256168252850312) (lf 1745101) (lf 1675403390463148084) (lf 7674638256168252850312)) (node (lf 10738720918) (lf 114912858300615) (lf 3391797) (lf 10738720918)) (node (lf 102816082649227) (lf 14430134471) (lf 3375481) (lf 102816082649227))) (node (node (lf 13624270987) (lf 7852236853) (lf 1630362445917274154) (lf 13624270987)) (node (lf 954862087519248530) (lf 5973352521) (lf 1999068) (lf 954862087519248530)) (node (lf 4362346521) (lf 7583965201) (lf 3293509) (lf 4362346521)) (node (lf 11879686315) (lf 119311441666201) (lf 1179664) (lf 11879686315))) (node (node (lf 43432789794823) (lf 101716906541208) (lf 16175177933) (lf 43432789794823)) (node (lf 963853893275631750) (lf 58829979607051) (lf 3211529) (lf 963853893275631750)) (node (lf 1417385) (lf 63227757748243) (lf 3408215) (lf 1417385)) (node (lf 96768768688294) (lf 14765744330) (lf 131951865233436) (lf 96768768688294)))) (node (node (node (lf 9799024774) (lf 106114751783081) (lf 778271) (lf 117661569302606)) (node (lf 6420178585566483398790) (lf 35738222010417) (lf 1666395641519816754) (lf 6420178585566483398790)) (node (lf 120957017759892) (lf 14832771277) (lf 3260709) (lf 120957017759892)) (node (lf 12416524425) (lf 16443416725) (lf 3342701) (lf 12416524425))) (node (node (lf 92919001391241) (lf 63225475784723) (lf 196819561267238) (lf 92919001391241)) (node (lf 5570224147) (lf 5839118407) (lf 134706416484532) (lf 5570224147)) (node (lf 1318945) (lf 936862535504150670) (lf 3277117) (lf 1318945)) (node (lf 837765199746654346) (lf 1777753) (lf 3219847) (lf 837765199746654346))) (node (node (lf 95118293082253) (lf 16443154611) (lf 129758144512170) (lf 95118293082253)) (node (lf 47830836387863) (lf 14027399367) (lf 3162371) (lf 47830836387863)) (node (lf 106113677910173) (lf 132505178595529) (lf 3195211) (lf 106113677910173)) (node (lf 15906218125) (lf 119311240331416) (lf 85772107743256) (lf 15906218125))) (node (node (lf 81605370723237347941498886) (lf 32439015923739) (lf 62129722695729) (lf 81605370723237347941498886)) (node (lf 7969714099905612644488) (lf 129206509478091) (lf 3244303) (lf 7969714099905612644488)) (node (lf 1368103) (lf 133605361377491) (lf 3490139) (lf 1368103)) (node (lf 1450033) (lf 6241869901) (lf 131951999451166) (lf 1450033)))) (node (node (node (lf 4764852231) (lf 132503030849681) (lf 6376054863) (lf 4764852231)) (node (lf 82209907429036952849072136) (lf 12953518256) (lf 16443662515) (lf 82209907429036952849072136)) (node (lf 18144022454295) (lf 1695823) (lf 3359023) (lf 18144022454295)) (node (lf 58827831877675) (lf 47834326425623) (lf 3482023) (lf 58827831877675))) (node (node (lf 1812045835) (lf 102816485367955) (lf 7584161833) (lf 1812045835)) (node (lf 14161191059) (lf 118211393167559) (lf 7852597305) (lf 14161191059)) (node (lf 2214846489) (lf 1712209) (lf 3440961) (lf 2214846489)) (node (lf 1417261) (lf 5973401625) (lf 3408255) (lf 1417261))) (node (node (lf 17043571204107) (lf 1515577) (lf 62129722712141) (lf 17043571204107)) (node (lf 10256777027746147745798) (lf 14564335817) (lf 3260675) (lf 10256777027746147745798)) (node (lf 88521223381137) (lf 132505178546321) (lf 3457359) (lf 88521223381137)) (node (lf 26941189316623) (lf 51133398212635) (lf 113259898847256) (lf 26941189316623))) (node (node (lf 96216999387271) (lf 1414162721943142426) (lf 1657386792527724592) (lf 96216999387271)) (node (lf 32437673631771) (lf 1053955576194228362) (lf 3522833) (lf 32437673631771)) (node (lf 96218610196615) (lf 1744981) (lf 3375457) (lf 96218610196615)) (node (lf 35737416622097) (lf 12839352759550854397980) (lf 1687630) (lf 35737416622097)))) (node (node (node (lf 10134610055) (lf 132504104607913) (lf 1585318752055656480) (lf 10134610055)) (node (lf 114910844690577) (lf 106115221553312) (lf 2007157) (lf 114910844690577)) (node (lf 10551960966121102950414) (lf 12322848423588720623686) (lf 3522863) (lf 10551960966121102950414)) (node (lf 58827831861259) (lf 12617996332616565440534) (lf 3424627) (lf 58827831861259))) (node (node (lf 2885902347) (lf 1482805) (lf 15638003880) (lf 2885902347)) (node (lf 46732801122323) (lf 1646665) (lf 206715971371064) (lf 46732801122323)) (node (lf 35736342732817) (lf 5436465169) (lf 3178821) (lf 35736342732817)) (node (lf 7315234859) (lf 729161) (lf 3539327) (lf 7315234859))) (node (node (lf 25840603750411) (lf 4362543129) (lf 16175177963) (lf 25840603750411)) (node (lf 118208171548823) (lf 50033081294923) (lf 3482023) (lf 118208171548823)) (node (lf 864779649745649816) (lf 63227757764691) (lf 3162451) (lf 864779649745649816)) (node (lf 1360113478899384334) (lf 12765570287405265141786) (lf 1277980) (lf 1360113478899384334))) (node (node (lf 113811198713999) (lf 12550815914) (lf 132506990739632) (lf 113811198713999)) (node (lf 32437673615371) (lf 7315497035) (lf 3408159) (lf 32437673615371)) (node (lf 3825541159) (lf 6241853525) (lf 3539297) (lf 3825541159)) (node (lf 62126769446957) (lf 121510733389981) (lf 1966192) (lf 62126769446957))))) (node (node (node (node (lf 1138823) (lf 91882494582086001678942224) (lf 778331) (lf 117660629778496)) (node (lf 113810124955783) (lf 11658617006051033448476) (lf 64329148424243) (lf 113810124955783)) (node (lf 1286173) (lf 14832738507) (lf 3178789) (lf 1286173)) (node (lf 15637749927) (lf 14832836821) (lf 3457387) (lf 15637749927))) (node (node (lf 13356032135) (lf 1466419) (lf 7047241767) (lf 13356032135)) (node (lf 1204243) (lf 14228750536) (lf 16443662549) (lf 1204243)) (node (lf 10738720910) (lf 114912858300559) (lf 3391803) (lf 10738720910)) (node (lf 129205167055019) (lf 14430134423) (lf 3424633) (lf 129205167055019))) (node (node (lf 13624500363) (lf 93091568025198314593337364) (lf 1630361895557480490) (lf 13624500363)) (node (lf 1237015) (lf 7047094345) (lf 1933532) (lf 1237015)) (node (lf 4362346513) (lf 101553901283135817486237712) (lf 3342661) (lf 4362346513)) (node (lf 15906218155) (lf 119311374647496) (lf 102264245534736) (lf 15906218155))) (node (node (lf 43433863536647) (lf 1531963) (lf 16175177901) (lf 43433863536647)) (node (lf 963857191810515078) (lf 12175256455500821782538) (lf 3293449) (lf 963857191810515078)) (node (lf 1482921) (lf 12470404365078758055954) (lf 3424599) (lf 1482921)) (node (lf 96768768688270) (lf 14698561738) (lf 1294366) (lf 96768768688270)))) (node (node (node (lf 2617319431) (lf 132503030849705) (lf 6376087639) (lf 128656685744206)) (node (lf 7600842263877932630150) (lf 1441187618913452064) (lf 1666395641519685682) (lf 7600842263877932630150)) (node (lf 120957017759884) (lf 15906513101) (lf 3309861) (lf 120957017759884)) (node (lf 15637881001) (lf 1761367) (lf 3285391) (lf 15637881001))) (node (node (lf 110511187435657) (lf 63225878437907) (lf 196819158614054) (lf 110511187435657)) (node (lf 3422773267) (lf 47834057990151) (lf 1990871) (lf 3422773267)) (node (lf 35736342749213) (lf 114363102478478) (lf 3309885) (lf 35736342749213)) (node (lf 1053944579064430763) (lf 5973401685) (lf 3416479) (lf 1053944579064430763))) (node (node (lf 112710479126669) (lf 12416622741) (lf 129758144315562) (lf 112710479126669)) (node (lf 47830836371475) (lf 14564270279) (lf 3187075) (lf 47830836371475)) (node (lf 88521357598865) (lf 114912858284177) (lf 3244363) (lf 88521357598865)) (node (lf 1433647) (lf 1794139) (lf 86871619387416) (lf 1433647))) (node (node (lf 87420906365067) (lf 1414163272303001642) (lf 62129454063665) (lf 87420906365067)) (node (lf 7969822190145161576596) (lf 129207314800843) (lf 3293455) (lf 7969822190145161576596)) (node (lf 3154452519) (lf 120410953375891) (lf 3244381) (lf 3154452519)) (node (lf 35737416622125) (lf 6241869853) (lf 1425454) (lf 35737416622125)))) (node (node (node (lf 2617434119) (lf 106114751766673) (lf 6376054815) (lf 2617434119)) (node (lf 114908697059469) (lf 12953518240) (lf 134706483585203) (lf 114908697059469)) (node (lf 17044242358287) (lf 44535523139655) (lf 3408175) (lf 17044242358287)) (node (lf 32438747488267) (lf 12617996333166656897094) (lf 3506545) (lf 32438747488267))) (node (node (lf 1812062219) (lf 133603213615283) (lf 860233) (lf 1812062219)) (node (lf 12013723795) (lf 113812943986823) (lf 7047159865) (lf 12013723795)) (node (lf 2214846481) (lf 5436465229) (lf 3506497) (lf 2214846481)) (node (lf 3288703019) (lf 5973401625) (lf 3441023) (lf 3288703019))) (node (node (lf 25840603766799) (lf 35737953542169) (lf 62129722712109) (lf 25840603766799)) (node (lf 87421443301523) (lf 15638077641) (lf 3293443) (lf 87421443301523)) (node (lf 106113677893785) (lf 1080978823225868432) (lf 3490127) (lf 106113677893785)) (node (lf 25841409253391) (lf 50033349713947) (lf 117657945423896) (lf 25841409253391))) (node (node (lf 113809185431687) (lf 12550815914) (lf 1657386792259289136) (lf 113809185431687)) (node (lf 50031738724379) (lf 1053962173263995018) (lf 3162391) (lf 50031738724379)) (node (lf 11275657350) (lf 5973385299) (lf 3440993) (lf 11275657350)) (node (lf 62126769446959) (lf 14832853205) (lf 1753174) (lf 62126769446959)))) (node (node (node (lf 11208351879) (lf 132503030800529) (lf 1585318752055590944) (lf 11208351879)) (node (lf 7674566190327676371080) (lf 178126521466952) (lf 7852679253) (lf 7674566190327676371080)) (node (lf 10551960965571011592206) (lf 12322848423588720623630) (lf 3211569) (lf 10551960965571011592206)) (node (lf 102816082665643) (lf 14564384979) (lf 3309941) (lf 102816082665643))) (node (node (lf 5033385995) (lf 4094074931) (lf 1925227) (lf 5033385995)) (node (lf 86321931657363) (lf 5436416071) (lf 206715166064696) (lf 86321931657363)) (node (lf 2214830097) (lf 7583965261) (lf 3195205) (lf 2214830097)) (node (lf 4094042157) (lf 5973286937) (lf 83572547584016) (lf 4094042157))) (node (node (lf 43432789794827) (lf 106115288703129) (lf 132507057873069) (lf 43432789794827)) (node (lf 118207768879239) (lf 58829979639883) (lf 3514795) (lf 118207768879239)) (node (lf 864779649745649808) (lf 63227623530515) (lf 3277139) (lf 864779649745649808)) (node (lf 1360112928808026126) (lf 120960977617098) (lf 113260167282716) (lf 1360112928808026126))) (node (node (lf 96217938911371) (lf 35738222026805) (lf 132506990543024) (lf 96217938911371)) (node (lf 50029859659787) (lf 6241787981) (lf 3440927) (lf 50029859659787)) (node (lf 2751782921) (lf 7852499029) (lf 3359079) (lf 2751782921)) (node (lf 62125695672337) (lf 14832853149) (lf 1982578) (lf 62125695672337))))) (node (node (node (node (lf 1204359) (lf 106114751783085) (lf 778327) (lf 119859653066816)) (node (lf 113811198697607) (lf 11658630518499183001628) (lf 63228563054643) (lf 113811198697607)) (node (lf 51129237069837) (lf 15906480331) (lf 3195173) (lf 51129237069837)) (node (lf 12416589993) (lf 16443449557) (lf 3178861) (lf 12416589993))) (node (node (lf 9740205152083657170950) (lf 32439150206995) (lf 196819561496646) (lf 9740205152083657170950)) (node (lf 1812127763) (lf 1630279) (lf 16443662517) (lf 1812127763)) (node (lf 87971601760398) (lf 113813078204559) (lf 3506491) (lf 87971601760398)) (node (lf 129204361715851) (lf 14430036119) (lf 3449251) (lf 129204361715851))) (node (node (lf 9887797121271134789642) (lf 12416622771) (lf 130307900137643) (lf 9887797121271134789642)) (node (lf 17044108140563) (lf 7047159881) (lf 16376496348) (lf 17044108140563)) (node (lf 88521357631641) (lf 132505178595533) (lf 3211591) (lf 88521357631641)) (node (lf 11879686285) (lf 119311374647448) (lf 105562780467216) (lf 11879686285))) (node (node (lf 43433863667727) (lf 33539064487979) (lf 1080994218401956012) (lf 43433863667727)) (node (lf 1253401) (lf 12175328513094859710474) (lf 3326221) (lf 1253401)) (node (lf 1482925) (lf 12470512453668838203410) (lf 3490135) (lf 1482925)) (node (lf 96768768655502) (lf 1810525) (lf 105563719991326) (lf 96768768655502)))) (node (node (node (lf 1543626759) (lf 106114751783057) (lf 6376087631) (lf 119861129461846)) (node (lf 7600842271574514024582) (lf 1441187618913386528) (lf 1666395090623021106) (lf 7600842271574514024582)) (node (lf 990879889489035404) (lf 15906611405) (lf 3326245) (lf 990879889489035404)) (node (lf 1400875) (lf 48934106587159) (lf 3375473) (lf 1400875))) (node (node (lf 900812294115631238) (lf 1378133375302656018) (lf 1908841) (lf 900812294115631238)) (node (lf 5570256915) (lf 5302181895) (lf 1982678) (lf 5570256915)) (node (lf 2214846493) (lf 114363102445710) (lf 3350935) (lf 2214846493)) (node (lf 1053937981860438154) (lf 5973401673) (lf 3359103) (lf 1053937981860438154))) (node (node (lf 918828892453707914) (lf 16443187381) (lf 129207784521898) (lf 918828892453707914)) (node (lf 47830836371463) (lf 15638012103) (lf 3195139) (lf 47830836371463)) (node (lf 106113677910169) (lf 132505178595473) (lf 3342667) (lf 106113677910169)) (node (lf 26941189349415) (lf 51133398278219) (lf 1245208) (lf 26941189349415))) (node (node (lf 113809185431691) (lf 1414163272303001626) (lf 1657386792527921232) (lf 113809185431691)) (node (lf 7969822186296669536392) (lf 120410416439435) (lf 3375377) (lf 7969822186296669536392)) (node (lf 3154436103) (lf 133605361344659) (lf 3277149) (lf 3154436103)) (node (lf 62125695688749) (lf 6241820701) (lf 1523770) (lf 62125695688749)))) (node (node (node (lf 4764917767) (lf 132504104607917) (lf 6375989279) (lf 4764917767)) (node (lf 97317584773263) (lf 12953452704) (lf 16309313747) (lf 97317584773263)) (node (lf 10551960966121102983190) (lf 44535523139599) (lf 3457327) (lf 10551960966121102983190)) (node (lf 58827831894059) (lf 12617996333166656897046) (lf 3539313) (lf 58827831894059))) (node (node (lf 2885804043) (lf 133603213598867) (lf 860201) (lf 2885804043)) (node (lf 14161207443) (lf 118211393151111) (lf 206715971502168) (lf 14161207443)) (node (lf 4362346527) (lf 5436465225) (lf 3522881) (lf 4362346527)) (node (lf 4094009387) (lf 729173) (lf 3473791) (lf 4094009387))) (node (node (lf 43432789811215) (lf 4362543157) (lf 1639370194860736556) (lf 43432789811215)) (node (lf 118207768879251) (lf 15638143177) (lf 3326211) (lf 118207768879251)) (node (lf 106113677893777) (lf 1728595) (lf 3178833) (lf 106113677893777)) (node (lf 1360113478899417126) (lf 12765570287955625000986) (lf 119856968712216) (lf 1360113478899417126))) (node (node (lf 96217938927759) (lf 1532082) (lf 132507057660081) (lf 96217938927759)) (node (lf 32437673615379) (lf 5436448843) (lf 3211543) (lf 32437673615379)) (node (lf 1384489) (lf 6241820755) (lf 3490145) (lf 1384489)) (node (lf 62125695688721) (lf 121510733455517) (lf 1785946) (lf 62125695688721)))) (node (node (node (lf 13355835527) (lf 132504104607889) (lf 1585318751787155488) (lf 13355835527)) (node (lf 7674638247921714299016) (lf 1679561) (lf 7852679221) (lf 7674638247921714299016)) (node (lf 88521357582479) (lf 12322848423588720590862) (lf 3277107) (lf 88521357582479)) (node (lf 96218878664843) (lf 119311441748119) (lf 3342709) (lf 96218878664843))) (node (node (lf 9597722763) (lf 4094107701) (lf 1630362445917470794) (lf 9597722763)) (node (lf 99516339658901) (lf 5973286983) (lf 16376496348) (lf 99516339658901)) (node (lf 4362346525) (lf 7583965257) (lf 3227973) (lf 4362346525)) (node (lf 7315267629) (lf 729113) (lf 85771570872336) (lf 7315267629))) (node (node (lf 43433863536651) (lf 106115288604825) (lf 15906726093) (lf 43433863536651)) (node (lf 118208171532435) (lf 50033081278475) (lf 3547567) (lf 118208171532435)) (node (lf 864779649611399312) (lf 63228026216531) (lf 3342675) (lf 864779649611399312)) (node (lf 97318524510351) (lf 120960977617098) (lf 117658213859356) (lf 97318524510351))) (node (node (lf 113810124955787) (lf 35738222026797) (lf 132506722107568) (lf 113810124955787)) (node (lf 50031738740763) (lf 7315529805) (lf 3473695) (lf 50031738740763)) (node (lf 7046832169) (lf 14564368595) (lf 3424615) (lf 7046832169)) (node (lf 35737416572945) (lf 14832803997) (lf 113262180548666) (lf 35737416572945))))) (node (node (node (node (lf 1204363) (lf 132503030849709) (lf 778319) (lf 128655746220096)) (node (lf 113811198828687) (lf 1581121) (lf 1666395641519816786) (lf 113811198828687)) (node (lf 990879889489035404) (lf 13758980237) (lf 3227941) (lf 990879889489035404)) (node (lf 15637815465) (lf 16443482325) (lf 3244397) (lf 15637815465))) (node (node (lf 110511187370119) (lf 63225878454323) (lf 196819561496614) (lf 110511187370119)) (node (lf 3422740499) (lf 5839069255) (lf 16443416757) (lf 3422740499)) (node (lf 10671538318) (lf 114363102478534) (lf 3522875) (lf 10671538318)) (node (lf 129205167022219) (lf 972895731106496662) (lf 3187075) (lf 129205167022219))) (node (node (lf 86321394720907) (lf 12148170901) (lf 129758144512202) (lf 86321394720907)) (node (lf 17044108140551) (lf 5973286921) (lf 3129438) (lf 17044108140551)) (node (lf 88521357631633) (lf 114912858316945) (lf 3162443) (lf 88521357631633)) (node (lf 15906250925) (lf 119311374549144) (lf 128652524994576) (lf 15906250925))) (node (node (lf 81605370651179753903570950) (lf 33539064422427) (lf 1974385) (lf 81605370651179753903570950)) (node (lf 48929945346057) (lf 120410416455883) (lf 3211535) (lf 48929945346057)) (node (lf 12081004712) (lf 120410953392339) (lf 3391835) (lf 12081004712)) (node (lf 96218677297294) (lf 6241869909) (lf 113260301500446) (lf 96218677297294)))) (node (node (node (lf 2617368583) (lf 132504104607919) (lf 6376087583) (lf 131957099724906)) (node (lf 82209907429036952849072140) (lf 1441187618644951072) (lf 16443662563) (lf 82209907429036952849072140)) (node (lf 1302559) (lf 15906480269) (lf 3211559) (lf 1302559)) (node (lf 58827026571307) (lf 48934106488855) (lf 3457393) (lf 58827026571307))) (node (node (lf 1138699) (lf 1378164161628233746) (lf 925801) (lf 1138699)) (node (lf 5570453523) (lf 12027664488512367419398) (lf 7852597337) (lf 5570453523)) (node (lf 18144022437905) (lf 113813011087502) (lf 3375425) (lf 18144022437905)) (node (lf 1053944578930204810) (lf 729175) (lf 3383707) (lf 1053944578930204810))) (node (node (lf 1171471) (lf 16443154581) (lf 1941613) (lf 1171471)) (node (lf 10256524826167014998022) (lf 13490512009) (lf 3227907) (lf 10256524826167014998022)) (node (lf 106113677910161) (lf 132505178579089) (lf 3359055) (lf 106113677910161)) (node (lf 26941189349391) (lf 51133398278171) (lf 105563317338136) (lf 26941189349391))) (node (node (lf 87420906365063) (lf 1414163272302936090) (lf 1657386792527921200) (lf 87420906365063)) (node (lf 7969822190145161576584) (lf 981897982156300426) (lf 3490065) (lf 7969822190145161576584)) (node (lf 1324083581899038726) (lf 1089988771796639890) (lf 3318163) (lf 1324083581899038726)) (node (lf 35737416622121) (lf 6241755165) (lf 1572928) (lf 35737416622121)))) (node (node (node (lf 4765048839) (lf 106114751733905) (lf 1585318752055656528) (lf 4765048839)) (node (lf 114909770817679) (lf 106115221553312) (lf 16309182643) (lf 114909770817679)) (node (lf 10551960966121102983182) (lf 43435743043599) (lf 3506479) (lf 10551960966121102983182)) (node (lf 58827026554891) (lf 12617996333166656798742) (lf 3391859) (lf 58827026554891))) (node (node (lf 5033287691) (lf 133052988022930) (lf 132506789159081) (lf 5033287691)) (node (lf 14161436819) (lf 117661167575174) (lf 206715971502136) (lf 14161436819)) (node (lf 2214830105) (lf 7583965263) (lf 3547567) (lf 2214830105)) (node (lf 3020251149) (lf 5973385241) (lf 3506559) (lf 3020251149))) (node (node (lf 43433863553039) (lf 4362543145) (lf 1639371844329504812) (lf 43433863553039)) (node (lf 87421443301511) (lf 1663051) (lf 3350935) (lf 87421443301511)) (node (lf 106113677861009) (lf 50033618231379) (lf 3211601) (lf 106113677861009)) (node (lf 1360113478899417102) (lf 12765570287955624935450) (lf 86871887822876) (lf 1360113478899417102))) (node (node (lf 113810124972175) (lf 1532074) (lf 132506990739664) (lf 113810124972175)) (node (lf 50029859659795) (lf 6241755211) (lf 3359007) (lf 50029859659795)) (node (lf 3288670247) (lf 7852433491) (lf 3514795) (lf 3288670247)) (node (lf 35737416605713) (lf 14832853197) (lf 1917034) (lf 35737416605713)))) (node (node (node (lf 11208417415) (lf 7084346957107568115856) (lf 7718396003) (lf 11208417415)) (node (lf 7674638256168252850316) (lf 1745097) (lf 7852433461) (lf 7674638256168252850316)) (node (lf 87971601760398) (lf 12322848423038629232654) (lf 3309875) (lf 87971601760398)) (node (lf 129205167038635) (lf 14564384967) (lf 3252619) (lf 129205167038635))) (node (node (lf 11476787339) (lf 7852204085) (lf 1630362445917470762) (lf 11476787339)) (node (lf 954862087250813074) (lf 7047028807) (lf 1999084) (lf 954862087250813074)) (node (lf 2214797329) (lf 5436416017) (lf 3260741) (lf 2214797329)) (node (lf 7315365933) (lf 119311441764505) (lf 86871082516496) (lf 7315365933))) (node (node (lf 25840603750407) (lf 105565532881048) (lf 15906726061) (lf 25840603750407)) (node (lf 118208171532423) (lf 58829174300683) (lf 3383707) (lf 118208171532423)) (node (lf 160532187676712) (lf 50033618214931) (lf 3359063) (lf 160532187676712)) (node (lf 96218744414351) (lf 14765744338) (lf 128653330300956) (lf 96218744414351))) (node (node (lf 113811198697611) (lf 35738222026781) (lf 1990771) (lf 113811198697611)) (node (lf 50031738707987) (lf 7315628109) (lf 3490079) (lf 50031738707987)) (node (lf 11879653543) (lf 14832804051) (lf 3457383) (lf 11879653543)) (node (lf 62126769446953) (lf 14832738461) (lf 131953878499386) (lf 62126769446953))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcaa308c2d10545 0x14c0eb46138662 0x15ee2d7857a8c2b 0x14ba27bc5af09ed) (w 0x3f408a46178b5e 0x22601f80888c33 0x14d230dc3470655 0x16942d1453589ba)) (q (w 0xa8a298c5310c3b 0x16bc288461f8782 0x168c2d285728c43 0x1072311c41d0b47) (w 0x12d2312c1350812 0x16b42634627885e 0x16bc2d6462989be 0x18b626385710c57))) (q (q (w 0xd042df462f883a 0x15bc28546318bd2 0x18ce14d815f0a82 0x10ac2bfc4d90afd) (w 0x18ae31585a08c6b 0x189e3138637898e 0x163231cc2eb07b5 0x18f62d6863b8b5e)) (q (w 0xd1e1a3834b0545 0x140231fc5a30971 0x167c2c3464189ba 0x57c22a85070c87) (w 0x1154321853c8c8b 0x15dc27744558536 0x79a321c59309df 0x7cc14746478346)))) (q (q (q (w 0x192e2db84c68c93 0x140426384dd0b71 0x14542c884fc8a03 0x193606b812489fb) (w 0x193e1a0813f0839 0x194620184050c19 0x75a329c0fd022d 0x5142ee4655832a)) (q (w 0xef430685d307d6 0x4a420e841b075e 0x12ce25984728ba7 0x15c42c6828f083a) (w 0x8d400445dd8a5e 0x18361668438846b 0x12fa27ec4fd022d 0x116423b46578386))) (q (q (w 0x196e22c84468cb3 0x49232ec25b02cd 0x3642f9465f81b2 0x48a331c1210cc3) (w 0x1ec0044665810e 0x17ac04385f080f7 0x1ee03d85ea8ccf 0x14cc334c5770ae9)) (q (w 0x15462c885508cd7 0x14922a9c5770aa5 0x16ac291452589b6 0x149629285688a47) (w 0x131a336c36b0011 0x71c14a45b38b66 0x97432e466f8986 0x19c617383e08cbb))))) (q (q (q (q (w 0xefc30f467387ee 0x187e335828c877f 0x2228ac4d90a29 0x101c202860900fa) (w 0x48c09080d301b2 0x19b41f14609829a 0x158e2d285628cdb 0x19de1cb867589f6)) (q (w 0x14622afc5af0abd 0xfdc151451989ba 0x19ee1d785f28cf3 0x48a26dc4db09fd) (w 0x14e414d44ff80fa 0x57c26b850c8cfb 0x1436069812089af 0x49a225c1a30895))) (q (q (w 0x83c148467f810e 0x16be2d7854e8d03 0x16ac2b346838ae2 0xcb2343c5610d0b) (w 0x85414a46898562 0x19de33b81188d17 0x131c14686170b59 0x11e416984388b5b)) (q (w 0x15dc2db461788f6 0x1a3628081188b6f 0x1a3e16882d508f9 0xa5226cc4d90b1d) (w 0x93412f8261030a 0x5840b2826084bf 0x1a460f8828e8b1f 0x1662349c355074d)))) (q (q (q (w 0x113c23c45998b4a 0xf8c18182f08d2b 0xe84197469787be 0x20c00443a187c6) (w 0xc941df83a68d33 0xdac06a83e305ce 0x1a6e0a185be85cf 0xbb406f80dd0011)) (q (w 0x9d234ec3e3024e 0x53432f469f848a 0x49c1d1869c8cbf 0x1a862d384c88d3b) (w 0x1a8e0af80010a06 0x12e2352c18f032e 0x16ac2cb46a78936 0x1aa60ca81da8b2f))) (q (q (w 0x17cc355c4ab0bf5 0x132c26480008d5b 0x132e16482b68993 0x1abe001800701c1) (w 0x49a358c1490245 0x8419646b38d5e 0xcbc265832a8d6b 0x1ade0e081ae8997)) (q (w 0x792289c5ab0a25 0x17c235bc1e70d6e 0xd2415146b9880e 0x137626e85268d77) (w 0x149e17580830cd9 0xcba336c0830249 0x10422646bd85d6 0x7d423946bf807e)))))) (q (q (q (q (q (w 0x116422446c18682 0x153e31d854e8d87 0x1302201c4030be9 0x116425e463b8932) (w 0x1a7403e85268d8b 0x101c20285f30be2 0x102620485e28a4f 0xd4a293c4030a4e)) (q (w 0xd4e197832b0562 0x19e2363c4af090d 0xf6e1ed867987e6 0x12a2364c36b07c5) (w 0xfec1ef46cb870a 0x1b3e23284c28d9b 0x18ea368c2490981 0x36c00446d387ca))) (q (q (w 0x160e2c8858281b7 0x13020bfc17f03c5 0x1a742014591870a 0x160234ec4090d72) (w 0xe8c1f146d58b56 0xd2419646d7824e 0x11d623a84648db3 0x1b6e06b80d30011)) (q (w 0x1a76202869d0be5 0x9aa36ec44f0985 0x144c2c046df89ba 0x1b02289c44303ae) (w 0x144426f842f0b1a 0x17b226fc1f503ae 0x1f434c451184ee 0xb9c0ae45818d72)))) (q (q (q (w 0xf7c18182f100ee 0x1c34e852707c6 0x10242f980dd0242 0x6340ca851085cf) (w 0x17da288c5270bee 0x7a423e46998a4e 0xb5428985f90d73 0x17041e4841f09be)) (q (w 0x13c17386090d5a 0xb5c00286cd0a22 0xe9c191807707e6 0xf7c18182f1064a) (w 0xf8c34e80070a4e 0x17cc1b5840901ba 0x130a173c4030d32 0xb9c2c04403870e))) (q (q (w 0x1562173c69d0812 0x101c33344df8b4e 0xb9e34e840905ce 0xb9a204c5a70a8d) (w 0xbac1f142e7880a 0x144e041864c8a23 0x149e041801f024d 0xc9a2a3c5a50af9)) (q (w 0x61c21c45598562 0x181a21cc47708f6 0x1a8429c457d883e 0x98229cc29b0002) (w 0x160614a8293030a 0x12f22d2c06b0245 0x187c20c4607870a 0x187e1a0841c8c13))))) (q (q (q (q (w 0xc9a2c9c5770b25 0x14c2e0464d85d6 0x13e234ec5eb0d33 0x18ac25c44f98b56) (w 0x18b420c462b898e 0x1b8634285b08d43 0x14e2371c4ab0841 0x12a216cc2d905ba)) (q (w 0x123216ec2490926 0xa4a249c44304d2 0x13e42b346e582a6 0xd7c1ab853889f3) (w 0x7a4216847c8acf 0x1b9e12c828f0976 0x12ea374c24904e5 0x188e21783bd0c46))) (q (q (w 0x15320bfc17f03cd 0x417284d50a5a 0x15d62c985748dd7 0x107208ac5010229) (w 0x16dc2b24593866a 0x140430c45b7898e 0x16c62d884c68ddb 0x4822a1c5430535)) (q (w 0x15dc2b246ef8252 0x9c426e85b88acb 0x7419346f1898e 0x62c14b401d8656) (w 0xada0c5c21908fa 0x131a379c327003a 0x10bc212463d8c7a 0x15cc2b183948deb)))) (q (q (q (w 0x14f629e829a8ae7 0xf5a37bc0fd04e1 0x150414d46f981fa 0x1bee0de84548a83) (w 0x12f22b4c5770ad1 0x10c17744bd87e6 0x106a2bbc449088e 0x1b841ea462d8c5a)) (q (w 0x15408b46e1898e 0x186620786188dfb 0x22e9c6510ba5 0x135400044d389a6) (w 0x1336266800089ab 0x2267c4cf0001 0x140c0af400189a2 0x140e282815e89a3))) (q (q (w 0x57a282c50702bd 0x142c0af45078a12 0x90e290824282bf 0xa6a284c53b0535) (w 0x16e4263429b8a7e 0x131e2da84c68a17 0x13c2121c5ab0485 0x169c27944f18a6e)) (q (w 0x14862d4854889e7 0x140a266c5a90999 0x16a428445038b52 0x133e2cf84ce8a13) (w 0x14f2282c59f0a09 0x162c00045378b3e 0x141e2c585068003 0x138a14dc58b0535))))))) (q (q (q (q (q (q (w 0x15bc27544e38ade 0x134e2b784d289d7 0x139229dc56f0a81 0x14b426a44e58a5a) (w 0x14b60c1860c89ab 0x11d216ec38105b9 0x44c18f430b8616 0x158c2a883d90732)) (q (w 0x16c42d984c70d0a 0x11d613f828a8227 0x14f621984350c65 0x10e229fc6290a5d) (w 0x104179454188c2 0x6b22a4c32d064e 0x5f426b456f807e 0xa3c29884ba8b17))) (q (q (w 0x11ec23b81e9085a 0x167e10a81668a63 0xa522d3c35507bd 0xadc19645a983d2) (w 0x13022d5c0410006 0x11642bb45b58702 0x16e603781248aef 0x111a306c2d707c1)) (q (w 0xf9426143038606 0xff41ff82a28c67 0x162626b85888ca3 0xa2a303c3830c0d) (w 0x87414a46ff8282 0xb3416484768e03 0x11ec169847888ef 0xe5c006831e8e07)))) (q (q (q (w 0x8fc25042ab8556 0xa6211fc4b50976 0xbdc18c4299843a 0x2a41b2431985f6) (w 0xbc21b2c393072e 0x15ac1f84705860a 0x2bc1b1456b8a6e 0x1bea057c489090e)) (q (w 0x10bc236847305fe 0x1c1e22c84c28df7 0x1c2617f82f70879 0x12fa385c2a90725) (w 0x1974372470d88c6 0x15ce2b984188e1f 0xb5616882d50cb1 0x9da388c0b704e9))) (q (q (w 0xbc41f04713833e 0x1c5631d862a85e3 0xfd61fc83f50545 0x184238bc04f0245) (w 0x462308c3830612 0x121a073c09101ce 0x1c2a38cc5b30b32 0xa8a2dbc5b706ba)) (q (w 0x51c09143098612 0x1dc091470b80ee 0x1c761be86388e37 0x146a38fc1c30351) (w 0x22101c2030a06 0xb9228dc07300da 0x12fa390c67d0812 0xe0431c445f88be))))) (q (q (q (q (w 0x2cc13a4381870e 0x1c4638883e28c73 0xcaa1fac3f507c1 0x181c1e14723807e) (w 0x1c721e1c45905aa 0x19e4362471d8706 0xb7426243818702 0x131617583e085bb)) (q (w 0x15122d1c5a30831 0xa7c20045458a12 0x7e40ff84d68e4b 0xa54109865c8e4f) (w 0xdb41f147298526 0xba6174861a8e57 0x15621a2c3450d75 0x181c15145598692))) (q (q (w 0xa5216ac45905aa 0x18dc25d46078292 0x18de25184c08c37 0x9dc24886570359) (w 0x14ec2cd46bb84ea 0x1cbe2ba841c8e5b 0x110a398c3e50989 0x116431947338332)) (q (w 0x1cd61dc86fa8c67 0x169a39bc4610985 0x1504151473987ca 0x1cf612a84d68e77) (w 0x11ca39fc2a108c9 0x15d61a0861f0aea 0xe4a3a0c35d0729 0x8d413a474386ba)))) (q (q (q (w 0x1496292826e8e8b 0x9ba3a3c4a50981 0x2dc1b7474989ba 0x16462c882a28e97) (w 0x4923a6c1c7097d 0x3cc1ea474f80ee 0x1d4e06c85cc8ea3 0x1d4a13cc1a304f1)) (q (w 0x17623a9c67b077a 0x1d562e083eb028e 0x1d5e2e683b10be5 0x13523acc0d301ba) (w 0x57a3adc0f501f2 0x17023aec1eb03de 0x5cc0f3475f8672 0xdc375476182fe))) (q (q (w 0x1d8e0d781e08dd7 0x79233bc0c90ced 0xc0417947658422 0xf6434383928ecf) (w 0x9ce11982728d0f 0x1134224830505dd 0xf1414f83c68ed3 0xf1e396823e878b)) (q (w 0xa5a396c1310bc5 0xa4a12ec21704ba 0x84c14a429784b6 0x841d280e08ed7) (w 0x1db60c1817281c3 0x17ac33380750ebd 0x170403b85f08ccf 0x79a3afc341066e)))))) (q (q (q (q (q (w 0x4ec2eb41e782d2 0xad4039832c8baf 0x1dbe33c83de856b 0x152a3b8c249046d) (w 0x6400445058a0a 0x14640eb454b8166 0x1dd605980088ee7 0xf8c1f0837f0611)) (q (w 0x1d9c19642c98592 0x1dde06e81208ecf 0x9da0dac1b50d45 0x37c09247798342) (w 0x9fc09c828c8ef7 0x113438f84468273 0xcbc164832a8e3f 0x5b40b586a28593))) (q (q (w 0x1dfe0fa85c28efb 0x122a157c545055d 0x14640ea448b8b2e 0x85610a829083ab) (w 0xf822a2c3fb07c1 0x1e061f1836f06fe 0x1dba36cc2b30db1 0x16d614f83f30b6a)) (q (w 0xada3c1c2cd056d 0xaa418e42b78596 0x1e1e032868c8f0b 0x1e262f281330b89) (w 0x17f42f380f10bb5 0x1e2e19b831a8bcf 0x59a36fc6df0a15 0x4923c6c209040a)))) (q (q (q (w 0x9da3c7c0d70102 0xe1c25447918336 0x12e23c9c4c3097e 0x100c25444b98b46) (w 0x168e32b81c30807 0x17522e4c3bd0b91 0xd0431145d5877a 0xfac2ec4623827e)) (q (w 0x11e622c84788f2b 0x9d23cbc2db0635 0x9da3ccc69f046e 0x9d23cdc123007e) (w 0x17c22a5c1230a96 0x1e6c2a5479d8552 0x119618684648a97 0x1e6e26084bf0346))) (q (q (w 0x13023b4c1a30ed1 0x792232c4bf08ca 0xc223cfc019003e 0x2c0124309870e) (w 0x138c0af400b858e 0x23c04881b70016 0x6de19b841a804b 0x7cc1c3c42f08dd)) (q (w 0x1e8601580e889c7 0xc2625f83090985 0x12fa3d1c2e70a7d 0x1b5421f47a588b2) (w 0xd461a882a28f4f 0xcaa3d4c195087d 0x18d426347ab85d6 0xecc2e64635883e))))) (q (q (q (q (w 0x79401f81e08f5b 0x167e10c859e8f5f 0x9d413b81a10ee9 0x1a6e09a869a8f63) (w 0x1b761f286dd08e1 0x1ece2fc83370be1 0x1ed6109821702cd 0xa8a3dbc0650be1)) (q (w 0x71c18544a7894e 0x1a6e34d87888617 0x97214bc153052d 0x8c0b9425d82ae) (w 0x2e0bd800a8f13 0x1be20bdc4a30979 0x102c3a044bd881e 0x1bf620a86fc8df3))) (q (q (w 0x16da207c40f0ca5 0x1044155440d881a 0x16de20586868557 0x19da329c3f30c6d) (w 0x105408944138826 0x19de20587428227 0x6da343c4070f15 0x9fc2d641b7880e)) (q (w 0xce402b831c8e83 0x1a218ec4050552 0xa42202c4cf09d2 0x83414a44cf8b1e) (w 0x13a620f8426841b 0x163e0a783410b81 0x11ea214c57b0851 0x10b4214457b88b2)))) (q (q (q (w 0x132e02184ca8853 0xcac15282d70b6d 0x1d0e03c832c8b6f 0x112422380430351) (w 0x11260a482928353 0x1ad23c5c0830db1 0xb6c22146b5810a 0xc3e187804c8f73)) (q (w 0x14b60f2852d0659 0x1c323ddc4630985 0x242201c4630806 0x141c29446438c86) (w 0x31e06384d48a53 0x150a386c21103c5 0xecc37c47278e4e 0x1e4c39f84a88767))) (q (q (w 0xacc194473f88ca 0x1ef60fa85be8567 0x11ea3dfc2d707c5 0x38419747c18612) (w 0x17b40ca85f68f87 0x173406485f28f8b 0x17dc3cb85f08f8f 0x113c16b84408f2f)) (q (w 0x7560ea850a8f93 0xa523e5c34d08f9 0x6409047cd829e 0x1f460f9828c8f9f) (w 0x192a06ac0d501b5 0x19542fb40db85ce 0x149629283d68fa7 0x1bfa0b8c17103c9)))))))) (q (q (q (q (q (q (q (w 0xb9c31446ff84b2 0x152e2a581208c53 0x1eaa2c9c3b90b25 0xdb41ef47d580f2) (w 0x1f6603a81228faf 0x132217fc2ff08a9 0x1d24285445581f2 0x1a5621686948e93)) (q (w 0xa52189c3130849 0xa5c3c647db82a6 0x1d5c35042978fb6 0x914340478d85ce) (w 0x1c9e19d87268d03 0x18aa3b6c01b0ed9 0x1f6e17384990eae 0x13043c6c3e50f19))) (q (q (w 0xb9c2d847db8fb6 0x142e173850a8fbb 0xa3a3efc7a30515 0x93426047e18f46) (w 0x118c38187c0849b 0x140628086fc8f83 0xa8a3f1c3eb0c59 0xc3623d868f061a)) (q (w 0x1b7a22ac0f508a9 0x164269468f832a 0xed425046df80be 0x1f9624e84d68943) (w 0xb22186c3830619 0xd3c1a846bf8d7e 0xd460ca826a869f 0x19123b1c7af0ec5)))) (q (q (q (w 0x128425d47af84ae 0x162422b44a1896e 0x10bc31e84728b13 0x16c436a84428c7b) (w 0x12408647e7883e 0x276198809c821b 0xa3a3f4c08503c9 0x14a414147eb83fa)) (q (w 0x14a63db85e28507 0x16b23dbc2590b99 0xe341ea45ad83e6 0x1cdc151438d8ad2) (w 0xa9433b47ed8ca2 0x192c1c681148fdf 0xf3c1ca438d8d42 0x192c35081150aca))) (q (q (w 0xa340f885c0879f 0x10c22287048c97 0x1fc626485848e0b 0x1fce1f783ed0a85) (w 0xf5a1c6c0fd0719 0x16c4316868505ea 0x12408545b187d2 0x1fd605d81088093)) (q (w 0x4223fbc0fd0bd9 0x90414140bd817a 0x34627a80d08ff3 0x86e10d84370f95) (w 0x16e221bc23304e9 0xb4c18444f581ae 0xb4e23c857b08b2 0x130a23cc13d0e81))))) (q (q (q (q (w 0x40426945b987f6 0xd6429c410181fe 0x1bde0ca86f68e83 0xd7437c811107a9) (w 0xf560e081668223 0x1fee09681330b79 0x17a23fec16508c9 0x65430747bd8f7a)) (q (w 0x594110460f8bfe 0x55c14c47ff82c6 0x1fec2eb85be8533 0x1dfe3bf85fe8baf) (w 0x173e09a81310b9d 0x172e09a81410b95 0xf3e1d880c9079d 0x18ba2e8c3bd0ba1))) (q (q (w 0xef42dd47fb866e 0x106420d85d10672 0x190427880e68b77 0x174610987cc81cf) (w 0xf1a400c2eb0e3d 0xcf417d861d06f6 0x1a842d9842f0c4e 0x59420143c78c5e)) (q (w 0x6a622c81a88807 0x186637c86750c31 0xf7c13a85b50e95 0xa841e445b587f6) (w 0x1d2e3a684648793 0x8823a6c42f0c35 0x10bc3604803838e 0x13f627e81d68d83)))) (q (q (q (w 0x16f62de83410bc1 0xc3a2f0c07d024d 0x10443c241c98392 0x10460a385a4861f) (w 0x1e1a203c4070b25 0x10542804593882a 0x39e09780e6882b 0xc6a088c40b0221)) (q (w 0xcc423e412f8672 0xdfc15082f08817 0x59a150c69706de 0x1cdc25342f18386) (w 0x1952253c6790982 0x7040d645018e2e 0x11cc2a7830e8b4b 0x183c0fa85c6861f))) (q (q (w 0x1041ee454f832a 0x109c00b82ae87bb 0x183e078826c8b8f 0x179238bc1330c3d) (w 0xa8a2e5c5cf0b96 0x15ca2e7c2b10ce6 0xf8c1f0835507ca 0x179639784728ae7)) (q (w 0x1a42339c27d09ad 0x10c391453f8a7e 0x1cbe12b87ea8e47 0x10e23c2c4030351) (w 0x1524193829d060a 0x1e1e1a283268a93 0x1ee2177c32305dd 0xd341964323883e)))))) (q (q (q (q (q (w 0xd861b087408f73 0xf7a3a0c0070f01 0x714026436b86d6 0x1e22050c09b0142) (w 0x71635b81af02c2 0x37c3c4c083024d 0x3bc12580c08fd7 0x37c3ba40c181d2)) (q (w 0x201e2088008900b 0x1c92381c4590e05 0x9542684725853a 0x8360aa820c9013) (w 0x59a405c7b7051d 0x1d12406c2330336 0x203413a480f8ef2 0x5242a5480d84ee))) (q (q (w 0x204e0d080089023 0x178a2d9c2e70b65 0x18a42b84815826a 0x1b8617386e0902f) (w 0x116440cc3090871 0x12e617384b89037 0xe4a08cc2e70231 0xb9c20e439385ce)) (q (w 0x10661738418883b 0x46a08bc2e7022d 0xb9c327411b85ce 0xf5e17383d68c9f) (w 0x105a20dc2e70835 0xb9c1cb441785ce 0xe661738398872f 0xf621cac2e70729)))) (q (q (q (w 0xb9c2ee43d985ce 0xc6e173831a8bbb 0x1a3218fc2e7063d 0xb9c350468d85ce) (w 0x182617386088d43 0x18aa30fc2e70c3d 0xb9c263462b85ce 0x1bc617386f0898f)) (q (w 0x4521b2c2e706c9 0xb9c18c411585ce 0x18be173862e8633 0x18d23a8c2e70ea1) (w 0xb9c38c463585ce 0x188e17386228e33 0x189a316c2e70c59 0xb9c3cb462785ce))) (q (q (w 0x15d617385748f2f 0x1a3a292c2e70a49 0xb9c3f1468f85ce 0x1f9e17387e68fc7) (w 0xe320eac2e703a9 0xb9c2d8438d85ce 0x1d2617387488b63 0x11e22ddc2e70b75)) (q (w 0xb9c073447985ce 0xf3e17383ce81cf 0xf1a2d6c2e70b59 0xb9c27e43c785ce) (w 0x1d36173874c89fb 0x186a097c2e7025d 0xb9c2f2461b85ce 0x14fe173853e8bcb))))) (q (q (q (q (w 0x18f23fdc2e70ff5 0xb9c376463d85ce 0x15ce17385728ddb 0x1c5238bc2e70e2d) (w 0x15941cb42e785ce 0x1f1e3e385e28e2b 0x5ca292c0f30a49 0x78a00dc1e30036)) (q (w 0x150a3b6c1e10eda 0x10721dbc3b70776 0xfa420d43bb8cd6 0x3c408b466b8666) (w 0x207e06284d4903b 0x13de27b85710839 0x2b61ba80ad0a71 0xe400981790369))) (q (q (w 0x45c0ec81d7014a 0x8f432085190232 0x6d61dd869082f3 0xa3211ec1470241) (w 0x5e629a828f02f2 0xa3e037806b0011 0x34e06980d7100d 0xeee224824d0b01)) (q (w 0x142a147c28f0245 0x65437846918c82 0x20860a68120900f 0x1932177c30105dd) (w 0x1852168c2d10596 0x1be4302430183ea 0x18563b3832e8c0b 0x1b823b3c0b50d2d)))) (q (q (q (w 0xd741ec46e186ba 0x209610585ea9047 0x115a27cc4f907b1 0x1fc26547f18fe2) (w 0x6ae0d581af0006 0x1fc200dc01b03c1 0x1d020f0c1990322 0x9ba265c1ad0086)) (q (w 0x17ba0dcc1bf0372 0x13e420747418f6e 0x14c08b44f981fa 0x1f4e3e985ec8fe3) (w 0x131a184c4590611 0xa9c212482789b2 0x1f8426c84b29053 0x7cc3f044b3898e))) (q (q (w 0x122e24587dc89b3 0xf6408d83170731 0xc5e1a6847a8237 0x1a82083c0bb020d) (w 0x1aca1ccc3e50752 0x131a2b7c1ad0ade 0xd0420d46b38b06 0x168e2d182769057)) (q (w 0xf5a416c69f0b01 0x1b74415482f87d6 0x92439f46dd8682 0x12fa232c19b08ca) (w 0x92413a46e98dd2 0x20ce2a385b29063 0x1b4e35086d30c55 0x4821cfc39f0a91))))))) (q (q (q (q (q (q (w 0x145426345498db6 0x76c2a7877e906b 0xdc29c454f83b2 0x1d4425e80a906e6) (w 0x45c00685690b62 0x3c408a80db09b6 0xb0631686a10582 0x1a8a1b9c2f505c5)) (q (w 0x9bc01a800d0322 0x36c26d8115022e 0x150a137c7dd0a46 0x1b9a3a8c3ab075a) (w 0x1a82373c52f0b42 0x7c3ba477f87ca 0xf5200fc64704f2 0x9e614a8293030a))) (q (q (w 0x111435d830b0f3d 0xaa42f8832d065e 0x10642b8855f072e 0x124425f84c107ca) (w 0x30c11982790252 0x641d8802104ee 0x9d440285f30eea 0x1d2a00cc6db0b9a)) (q (w 0xc2e0b2856f0d02 0xc2c00f84590ffd 0x8dc3b88291097e 0x9dc00c88050f32) (w 0x1a8200cc2750166 0x1b5c2fa80b387d6 0x9dc00c80430d5e 0x17640a7811d0252)))) (q (q (q (w 0x5342e683bd0292 0x4761de84188033 0x1734185c3bd0d41 0xcb21d8c129029a) (w 0xac4381834903ba 0x3743bc800883bb 0x1ec433f43d581be 0x5762da815c8abf)) (q (w 0x17e22b7c20b1019 0x5743a0856f0c46 0x19fc00f80190c2a 0x48c04c85c10b9a) (w 0x19a42e94019810e 0xcc4094880b0a66 0xec20aec1e90bde 0x17d40ae81490f2a))) (q (q (w 0x1ad400c86b70d7a 0x37c06b80210f3e 0x21c33f81230a4e 0xef431740198006) (w 0x21c3b040218b9a 0x6741d281aa82bb 0x21c0ae81c50bc2 0x5ca0cec0190abe)) (q (w 0x5ce0d786b702c2 0x21c0ce832f0086 0x21c3b080190abe 0x640ae419d8032) (w 0x6be094862e82bb 0xcc433f81230eb2 0x5740d28009010e 0x20ba0e2c019033a))))) (q (q (q (q (w 0x1e0c32c40f381e6 0x1c2c2e083410bf2 0x158434280f30bb2 0x1d642f98397035e) (w 0x242f680c301ba 0x19fc09185f5054a 0xcb400c81a50abe 0x71419582d70f56)) (q (w 0x660ce815d010e 0xaa4043c71501b5 0x6762b280da82bb 0x107420c83390ea9) (w 0x1f8a0d2c129102e 0x52c2ec85c10672 0x6941de85cd028a 0x69609480190be2))) (q (q (w 0x4a40d7c3af0c5d 0x71600c85f10672 0xe962ec87a308e9 0x1de400f87670541) (w 0x1d041d2401f824e 0x51c00f85ed0bde 0x17040a5814f00ea 0x4a40d285f5038a)) (q (w 0x7e1c5847f0032 0x18ba0d2c7fb0bf1 0x1f642e081c58672 0xe9600c85f1003e) (w 0x14343c7807b0245 0x72c09f83b18b9a 0xe941de83b08a4f 0x72c3ec85c10a4e)))) (q (q (q (w 0x37403d401f803e 0x17cc0e581230242 0x2043bd407b803e 0x1ee00f85f300f6) (w 0x17bc1d2c27f0dfd 0xec60a5814f0b9a 0x11d40fb81fd0e79 0x17340a685ef0272)) (q (w 0x18bc20d83bd0fe6 0x101c1d885c10672 0x4a4314852f0ae2 0x17cc06f81268273) (w 0x7121d8c081003e 0x51c2e685c1077a 0x4a400c85f1028a 0xdac2fa41c580f6))) (q (q (w 0x1e5a1b5c3e507d6 0xb5c36485f50ed2 0x106c2b885af025e 0x199c03a85c106d6) (w 0xf540048127009e 0x176409c85ed0ef2 0x1ec09483b1038a 0x72c00f85f30dc6)) (q (w 0x17c200fc0190be2 0x19ec356801902ba 0x1d600f85fb0956 0x11f437381690851) (w 0x8442e685ef03ca 0x17e4094814b029e 0xce419b81250b82 0x19ec0e583310cce)))))) (q (q (q (q (q (w 0x17c42fd82a90956 0x30c00f86ad0032 0x1bbc317401980ea 0x19ec03a80c30032) (w 0x6600f85fb0956 0x202200fc4590895 0xa3414581f703fa 0x1ee2b3839280eb)) (q (w 0x110a092c12b08e9 0x19dc2fa412b8d66 0x4e60d38276825f 0x57a0e2c47f0805) (w 0xe041a241f784f6 0xbac35f41fd8692 0xe0601380ec86d7 0x19621d8c1510f41))) (q (q (w 0x9e20c3c57b030e 0xbba1eac293048a 0x184418640418082 0xc36103816685df) (w 0x158c35087390729 0x181430144298b66 0x1f7420f87a68897 0x14ce348840e8a4f)) (q (w 0x6060c0869f02cd 0xe4a2afc14f0e9d 0xfdc39b456186aa 0x15be1d784188acf) (w 0x1dba2d7c3af0839 0x158214fc29f06ce 0x1cc36c45618552 0x16d631c812680e7)))) (q (q (q (w 0x1bca2e9c1450a19 0x4c41e745ab8b56 0x47609f811c879f 0x168a232c1a308c9) (w 0x2140b845a382ca 0x12e61d784b882e3 0x59a301c1c30c2d 0x55c01646058da2)) (q (w 0xb02016c0ed01d6 0x1a4408b40eb87d6 0xb0627b811681db 0xe4a105c20b0619) (w 0x4fc317430d8552 0x185e3ce839289ef 0xc7a187c42f061d 0x3a2311c4c70aa2))) (q (q (w 0x1802074c0ef0496 0x1d22077c5db04fe 0x1fdc2fa424b832a 0x191e0f984708bb7) (w 0x9e22e3c5c70849 0x8ce13a82770466 0x9e617a82fd0879 0xb14163864308e5)) (q (w 0xb1e1fe8636858b 0xa8a17ac41f0bed 0x87a168c71d05a2 0x15da1fec57b030e) (w 0x12b2181c4590606 0xce427b457788fe 0x18de3e7812289ef 0xf62321c3310c5d))))) (q (q (q (q (w 0x11ca333c35d01fa 0x1414171467f904e 0x5e2282c2f9037e 0x72029c1f100a6) (w 0x14c28546858662 0x17960f985e48d23 0x18ba05ac0b50a21 0x47a359c1f30966)) (q (w 0x36441046b580d6 0x1aee0a487768d6f 0x75a301c6030ed9 0x143414746bf906a) (w 0x138626684e0851f 0x2002286c3bd09ed 0xcc40d746c986d6 0x9641de81b48da3))) (q (q (w 0x183434341b58282 0x2a41ec468787ca 0x2ec00446ef822a 0x15a407b86ee8177) (w 0x100c1fe46ef81b6 0xa3e0a5828e87fb 0x100e31783af0d59 0x1d8a17ec2fd0c89)) (q (w 0x46a0c1c1610306 0xeda08dc35f0196 0x14b423e4645903e 0x150614e85408a5b) (w 0x124a379c4b10fbd 0xfec1aa83e105ae 0xd6c24647038d9a 0x161c26485370452)))) (q (q (q (w 0x11a422b85890b0a 0xdc00881bd02fa 0x13a40ed81d5057e 0x131c2bf850b0a32) (w 0x4ac17c87dd0b2e 0xfa433e41db883e 0x1ddc004422987ce 0x11a61fd810a86b7)) (q (w 0x1b7229bc82d0525 0x18a42c3c58d0ae2 0x20604087448b2f 0x17343d682a90825) (w 0xa5409484ab0be6 0x8d43f485f10bc6 0x68402781df04ea 0x6040f2808104ee))) (q (q (w 0xa443c882770342 0x170402a85f08103 0x1e4432e808080ab 0x12943cd40818522) (w 0x824102816704e6 0x2062568081041e 0x133a0c0c1650b01 0x77e0b084c31006)) (q (w 0x8162d1814d0465 0x105a104c1330b81 0x82431883af0c7e 0xf9425f84990972) (w 0x1dac3378251038e 0x17cc14982950d16 0xf9425c41c7840a 0x17cc13b81c30986))))))))) (q (q (q (q (q (q (q (q (w 0x71e12881c70252 0x71c24c865704ed 0xa440e08276838f 0x1e340ef41c7838e) (w 0x20414882150426 0x9840e381810252 0x6060b28161038e 0x12b4248877f0981)) (q (w 0x9d429b81290eae 0x77e39284c2838f 0x6b400480b70a21 0x9d413b85e10f12) (w 0xc043108586840b 0x16fc2cb85e88413 0x17ac10485c08427 0x84c2fc8277031a))) (q (q (w 0xe0c016420983d2 0xc200872501c6 0x1e9423085a50996 0x9241188247097e) (w 0x8642cf8605086e 0x53413b82750412 0xa44149812902ae 0x6040e3870f0cba)) (q (w 0xb5c197402d8102 0x60625285fa8103 0x9b20e3c47f0f25 0xc5a104c281044e) (w 0x123c2fd4213843a 0x3b603280ec842b 0x17c207bc0f70235 0x14a208dc5c100ae)))) (q (q (q (w 0x17ea10cc11b029e 0x11fc254423386d2 0x8d611a85fa84c3 0x8da139c4950bf5) (w 0x128c2fd423788fe 0xda623f836e8503 0x17ea1b6c36d0bf5 0x11fc210436f892e)) (q (w 0x100623f86ca8707 0x17ea0bdc17b0bf5 0x194c2fd44138e56 0x10de23f87988843) (w 0x17ea230c47f0e7d 0x11fc3c2448f8fae 0x125640685fa8923 0xa8224bc7450bf5))) (q (q (w 0x11fc3b842a188fe 0x119623f84648947 0x17ea252c47f0f01 0x1d1c2fd44a9901e) (w 0xb1e16385fa8957 0x1f821fec47f07f9 0x904245447f8f6e 0x142c26e822706a2)) (q (w 0x12b621784e886a3 0x197225cc33d0e4d 0x198c2e6410d821a 0x1a8409681370bc6) (w 0x17641c583a907ca 0x17bc39485c08997 0x4dc09e813b0b9a 0x17641cc84cf8252))))) (q (q (q (q (w 0x130441884008a23 0x17e2288c5110a6f 0xfb42fa84b90ace 0x1a84317825507d6) (w 0x9fc1d487df08f2 0x14442ec813d0bda 0x1d0409e87de8b03 0x176413f8287077e)) (q (w 0x16062c085110bda 0xc4a14ec29d0791 0x64424e83730a7a 0x149c057843d0332) (w 0x16cc2cc854705ea 0xa6c2ad84c70b06 0x2be21d867d0812 0x2ba0d2c1a50be1))) (q (q (w 0xae41d4862f0716 0xb5432681a4815f 0xcc416580af0bee 0x16442fa83a90c5e) (w 0xfb4261844f053a 0x1a841f283eb07de 0x39428885ed0752 0x1062057c5d9026e)) (q (w 0xea41f284cb0252 0x17e2072c6290ae2 0x197c32e875f0532 0x4ec2f185c10ba2) (w 0x4ee20c8417025a 0x17d4261830507c1 0x15c4072813b07d6 0x2bc2e683bf0c52)))) (q (q (q (w 0x17641d485810bde 0x1b3c0b28260815f 0x19c416884c1070a 0xf9423387fb0be2) (w 0xea42ec83eb0bea 0xb5c17a843c81cb 0x160c1f0844f0bee 0x17e41e184c3098e)) (q (w 0x17d41f280af01ca 0x176426785d907d6 0xea426786a0815f 0x17ba057c0af0bb2) (w 0x67437c40e5805a 0x2fc12382748277 0xdf405781090162 0x1734098877f07be))) (q (q (w 0xc1c08540b18752 0xefc1e083f907ea 0xda205fc0b1015e 0xf941ef837d0fea) (w 0xa6605783a90d42 0xa64072c13501c9 0x208a058c0bf0162 0x132407d8117006e)) (q (w 0x18bc35082bb0452 0x136c09d80cb019a 0x39405fc0db0ad2 0x17cc06d8565025e) (w 0x3962fa85e30752 0x170414cc76b0e1d 0x2bc09a81330bde 0x1704025810a8537)))))) (q (q (q (q (q (w 0xf9439b85f90e2e 0x36c334829b0d42 0x2bc1d480e5077e 0x93c084404b8bc6) (w 0x2bc1cc84c10802 0x2c402585cd0262 0x4442f9404b8bc6 0xfec32885f50782)) (q (w 0x15942b481310b9a 0xea41f280db0d42 0xb9a058c5e3015e 0x3961d4829304a2) (w 0x189c2fc41098bde 0xa32085c4b10752 0xcf425c85430ce6 0x120438185f48223))) (q (q (w 0x9f43a4826b01fa 0x15041df424f8322 0xaec1e5812f0be6 0x135c2b6854307e2) (w 0x1b142fb824f0a0e 0x126424d81110bf2 0x12d43a0825504ae 0x17b405781030976)) (q (w 0x36c2b285a10a5e 0x142c26e85b30b32 0xcc414384c70b06 0xea431286a105f6) (w 0x178c09a86290ae2 0x9f42c587e0849f 0x127437984b10a86 0x196417a426b8936)))) (q (q (q (w 0x135c2a183750e32 0x9f435c828c8537 0x95412b810b0536 0x10b4161826b0c56) (w 0x1a8419882fb049e 0x15c408481350c4a 0x178c1d486290a5e 0x12e058804b0bda)) (q (w 0x96c086838904c1 0x170435582930982 0x4cc2f785d90b9a 0x178c40a812d0262) (w 0x4dc2ec40b18252 0x17e41de874c8213 0x1764224870104a2 0x4dc2f185ef0b82))) (q (q (w 0x4a40988141027e 0x1974149410b8b9a 0xd0431e410d8ba2 0x181c34581e90bf2) (w 0x178c2f784490cba 0x42c09481330286 0xec2098c4cf0bb2 0x194406986b50176)) (q (w 0x11c36d40bb89ea 0x1522023c11f0136 0x1844023809b80d6 0xae328802b0176) (w 0xac40a82990bdd 0x133c2ec81310b82 0x18aa015c1290216 0x130405884990cf6))))) (q (q (q (q (w 0x20542f7829304a2 0x22058c02b0252 0x24c035806f020e 0x11e04d80470246) (w 0xa402480bd02cd 0x4a40588029808e 0x4342f140478056 0x176409e812d0bde)) (q (w 0x1732023c129008e 0x1ed2024c0470212 0x24e22487cd049a 0xac04981410bdd) (w 0x1cb402480470b9a 0x1702015c0470b9a 0x18b2015c02b0262 0x66c00d40478662))) (q (q (w 0x83c169401b82c2 0x17d429985e28093 0x19d408b40938bda 0x135426f805b06ca) (w 0x3342a1867d0eb6 0x6bc20383330196 0x17cc1e5802b0cf6 0x26e06d86690d56)) (q (w 0x26c2b783750619 0x1aac2f9802b0cf6 0x17b406d86690aca 0x26e35585f30552) (w 0x2c61d4802b0c85 0x2ee1ac837b0e31 0x2ec2b582c31051 0xbec057810305ea)))) (q (q (q (w 0xea4015862f0d42 0x14da05dc5b30a8e 0x3fc13840bd87ca 0x57c06781910456) (w 0x17dc114853b09e6 0x19dc16a80150576 0x4442f985f90276 0x96412b8255077e)) (q (w 0xfa41f3862f0e82 0x1f7429185b30ac6 0x17b408786290a5e 0xac1d486a1017a) (w 0x9aa067c5ef0bea 0x33c30d862b0586 0x17b41f4862f0bde 0xac1d486a1017a))) (q (q (w 0x52407240bd8bea 0x1a841f280af017a 0xe7a05ec02b0752 0xce42fc85f105aa) (w 0x5541e285c10682 0x18bc05780e502a6 0xea435083e50162 0x2fc09740b18056)) (q (w 0xb0c13587f8817f 0x186c315817d0376 0x17343a0880b0dfe 0x17bc05f85f3077e) (w 0x14bc05e85e30162 0x18a431783e90ac6 0xea42fa86a10b66 0x2c605781030056))))))) (q (q (q (q (q (q (w 0x1a9c30d82c30ad5 0x187405781030e82 0x1a8431782fb0b66 0x1c6205ec02b0752) (w 0xbd42b5837b06ea 0xce419f85f105a2 0x12c05e81550b82 0xf2c0578103077e)) (q (w 0x1a8431782fb0162 0x2ea05fc02b0752 0xce42f880bb85a2 0xf1402581510b82) (w 0xf2c05780bf0be6 0xea4015862f0162 0x2c41e580ba817f 0x17c42b083de8177))) (q (q (w 0xf941df85f30176 0x158c01583a90d42 0x2205dc0b10b66 0x48431b839d07ba) (w 0x2f435d86b10292 0xf9405f80bb078a 0x2bc01583a90d42 0x12a058c0b10796)) (q (w 0x2bc1ff81510052 0x17e2014c0b1053a 0xa42e083410e6e 0xffc01583a90c5e) (w 0x692014c0b1015e 0xf942dd404b8056 0x2c60d785f2815f 0x17d42ec83eb1055)))) (q (q (q (w 0x172205dc5f90b82 0xc0205ec5d507d6 0x1dca05fc5f9039a 0xa52067c50b0236) (w 0x41402240d3841e 0x13bc26d808f022e 0x11442a184e501b6 0xb141bc847108a6)) (q (w 0x1384005404583ea 0x45c0488013014a 0x13c407381d90232 0x1142ca85190c82) (w 0x205c0fa861f0836 0x145c277808e8017 0x65c27e83010062 0x2e027800b03ea))) (q (q (w 0x45a009c27f0c1d 0x31a018c05b01f6 0xd3c23d4045818a 0x12341528692811f) (w 0x1bc0934091884a 0xbac1d0406f81be 0xa8c1b383da814b 0x31e26c85f8818b)) (q (w 0x6f40f981ef0b11 0x14bc3e885f881cb 0x1940bc40e78c52 0xcdc31e40fb8a16) (w 0x132207fc5f103e6 0x17e202ec06300ba 0xaf425a406381fe 0xb2082c433084a))))) (q (q (q (q (w 0xc0c38341078d56 0x42e0a5874e8213 0x201a075c12d01d5 0x99c0eb410d8456) (w 0x14d428c8117051a 0x44606d850b09b6 0x153a08dc0f10e91 0xb22096c04f00da)) (q (w 0x1fe03f812f85da 0x4c62fc882b0b81 0xf403684690bad 0xf6094812f00fa) (w 0xf841f28047064d 0xd9c2e7803d05da 0x1ef405f85c0808f 0x2fe03e806d025a))) (q (q (w 0x11e176804707c5 0x17e42fb83410015 0x1e0c23e400b8b82 0x7a405f83450f0e) (w 0xc28585190fa6 0x4bc027807f0bd6 0xf8c1f0837f008e 0xebc2b940bf85da)) (q (w 0xadc16780c10f8e 0xc07185f3007a 0x11c003812f00fa 0xfec33c83e306fe) (w 0x178a060c2ed07c2 0x56c06087870016 0x1fc2f583fb005a 0xf4097807d00da)))) (q (q (q (w 0xf8c1f0837f008e 0xdaa005c0bf05da 0x12941f1800b04e6 0x2e1768047000e) (w 0x36c26d869d022d 0x11e11983de807b 0x1b60f8805703ad 0x2b203fc83309d1)) (q (w 0x1cca056c2bb05f6 0x89412140bf85be 0x9ec12a849f0172 0x143c26685090a06) (w 0x108c25040b982de 0x3942ce8527087e 0x160c13d828909ae 0x115c3d440c1898e))) (q (q (w 0x95424f84b70846 0x13243be85850cfa 0x160c347824b0156 0x16c1a140ab898e) (w 0x1424264855700a2 0x38e1f383e90452 0xb62096c1db0a4d 0x3dc08983ad0756)) (q (w 0x136c154840d06ba 0x3de06d85690aca 0x18b2089c2a90c45 0x154c199831b05ee) (w 0x8ec145412f81b6 0x342099c22d04a6 0x5e428540d1899a 0x4de22d8316826b)))))) (q (q (q (q (q (w 0x17aa09dc3830351 0x51c1ad413d8422 0x37e208823d01be 0x6aa09ac1f30269) (w 0x4fe3b681830c06 0x3e00780110c69 0xe601c803b0255 0x18ba0a0c1990991)) (q (w 0xcc00886a1015a 0x15941ca81150d1a 0x19f2008c08701b6 0x44a019c36509be) (w 0xd8402d81170076 0x154418c8335061a 0x18bc06686410ac6 0x142c2d984c70d42))) (q (q (w 0x45a01dc2a902ba 0x136c2d888230dd6 0x6a043c0db0ad2 0xcf4317401b840e) (w 0x149c34a807e815b 0x12a0a1c18d02d2 0xebc1e341518cf6 0x5760c087a482a7)) (q (w 0x420b0c09b0be1 0xebc3694011875e 0x176407585f482df 0xc541eb40eb8bda) (w 0x1bbc264417d8c5a 0xc42fb867d05b6 0x101c018c0db09b6 0x19a4335817d07ce)))) (q (q (q (w 0x36c26d811700c2 0x158c3f7832682fb 0xb0427d82d70662 0xd7407e840f09f2) (w 0x66e2db832c8307 0x1d4397827d03ed 0x14d40d2c4c909a6 0x16bc2e0857900a2)) (q (w 0x13c0cd8331069a 0x186406580cd0306 0x60e1ae80fd075e 0x66e11786df0a3d) (w 0x6ae10083410bb9 0x32c2a1867304dd 0x1bb42d883e7067a 0x95c2fb838d035e))) (q (q (w 0x184a0ddc0fd04aa 0x19e426241db809e 0x7de1fd870683eb 0x17f42ff83370c59) (w 0x80e12b82028403 0x1304231818102cd 0xa043f641818986 0x81e13f84c10bb2)) (q (w 0x3be07680ef0495 0x17d42f885db02f9 0xe0c08480db0ad2 0x46e13f811a8213) (w 0x17b408d81f70bb1 0x4241c186c3031a 0x3040b680aa82fb 0x7bc0ca86a9080e))))) (q (q (q (q (w 0x4bc08885df03d6 0x3b403280f101f2 0x146431485a10ae2 0x179c07740658a16) (w 0x196032810f0c16 0x46c0d986fd0405 0x11e407881250412 0x18a429785d900ca)) (q (w 0x142c26e80db09b6 0x18ec24340658be2 0x1941fd83df06aa 0x16cc2cc85ed05ea) (w 0x196233810902fa 0x2ae1f5827f0a49 0x1b0c38381dd0ca1 0x60c2f940c18706))) (q (q (w 0x17d405585d90182 0xb5c361818d0922 0x17b41c1865b05d6 0x156406240ab80ca) (w 0x782062c2d70183 0x34095843d0dde 0x1b1a077c6ed0a66 0x18b43178425079a)) (q (w 0xcac1978331054a 0x166436a80ef05ae 0x16cc3ee85b10a8e 0x17dc17a8093009e) (w 0x119c08785f50bb6 0x3be2f680ab00ca 0xbd41d383550925 0x13c08c80c30052)))) (q (q (q (w 0xa7c1a285cf065a 0x16cc2cc80db09b6 0x44611580d08213 0x1762009c013074a) (w 0x113c00981258b72 0xbd4095843d0332 0x42408a8117001a 0x136c314852f0716)) (q (w 0x4e28584dd01b6 0x115426881910fcd 0x13440a084408213 0x424137827d0b12) (w 0x95412b80cd0196 0x15bc17d86d30852 0x4c2f981af075e 0x17dc314857108ce))) (q (q (w 0x15bc1f283e08027 0x4c16b80c10be6 0x1b5431485710ace 0x2ac2f680ef0fba) (w 0xcdc37d401380ca 0x17e40db8407076a 0x4c032c5f10096 0x2ae314858d0ae2)) (q (w 0x171a060c0cb010d 0xf9c2428483020a 0xd425e83d90de2 0x15a431485a1006e) (w 0xd62d9854701b6 0x1bbc273852105c9 0x1eba034c40500d2 0x1364271827b04fa)))))))) (q (q (q (q (q (q (q (w 0x30401a806901ce 0x1bb42d881ab001a 0x176c2fc842f0a66 0xc44314858d0bea) (w 0x32c17b86ea8183 0x3be00686e10cce 0x10ec00980c10155 0xed439a40c18bda)) (q (w 0x8043fd81058b1a 0x17fc2fe83370c52 0x1f52084c0130876 0x6ac23685c30662) (w 0x111c22786290b1a 0x10bc08486c905d6 0x4c06083830bfe 0x101c1da86fa8213))) (q (q (w 0x17c419b87fb036e 0x4c21d80648283 0x196314858d0ae2 0x131403c83fb0b79) (w 0x10bc23683310f56 0x113c0c6811b0bf2 0x1b241758447089a 0x424314858d00ca)) (q (w 0x19600980c10706 0x2e2060c0130bf1 0x2fc2128709055a 0x10bc20f81f903fe) (w 0x1fec0db84ad0966 0x17b405580c1066e 0x15c403185f1080e 0x1b542d985470c52)))) (q (q (q (w 0x1012055c0130fba 0xcbc01782d70dde 0x13c18881cb0c2a 0x6ec12c8110805f) (w 0x17ac26c86f700b2 0x1bd400782a5005e 0x17d417a80930dda 0x16cc2a3810f0bee)) (q (w 0x17e40d5850b09ba 0x19431480ab0bda 0x1c24157400f8026 0x6bc31683710772) (w 0xc4419883470c5e 0x9ec02c8504805f 0x4d4271816b0256 0x1d0c2f587c501ce))) (q (q (w 0x1bd41528017005e 0x17dc2e082f5095a 0xc443ee86d50b1a 0x16cc2a386290356) (w 0x19405585ed0bf2 0x3e00783cb0026 0x4e0c881bd087d 0xe1c23981bf05f9)) (q (w 0x10bc12a82570512 0x9e4228846c805f 0x3e00785ee80cb 0x9f415380750685) (w 0x1554268830d0726 0x95c1ef845506aa 0xf9417d80cd04aa 0x6bc2b784290da6))))) (q (q (q (q (w 0x14bc35585f3075e 0x36c2b286290ae2 0x176c2f6800f08ce 0xebc1e385f880eb) (w 0x2e635580ab8be6 0x1d603a80c1801e 0x3361a386890545 0x1ea084c2cd0871)) (q (w 0x16c33d85b1080e 0x17cc2fa85f10552 0x159431485710d56 0x36c26d8117001a) (w 0x69203dc00f022a 0x42432c411180a2 0xae4071410988b2 0xbcc2b785af0b56))) (q (q (w 0xcac19681090a82 0x32c08885c1069a 0x1ec35585f30bea 0x136c08b804f001a) (w 0x36c08a852f0ae2 0x30400784670c52 0x14e203dc0750bda 0x185c02d840706ea)) (q (w 0x60202dc56f0be2 0x17dc13782070436 0x95412b805b0f56 0x1b4c19883e505f6) (w 0x170433d81af0ade 0x1aac2f980cb0222 0x3402785650ae2 0x17b406d84db022e)))) (q (q (q (w 0x1d408a86290a5e 0x3c05c800f00f6 0x16e398856e801f 0x17ba038c0710bd5) (w 0x54c356400f801e 0x1fec082862c80eb 0xebc186407b8c52 0x1b3402383550be6)) (q (w 0xb6c089404787f6 0x3e015800e8183 0x1d6c02280610231 0x704169406181f2) (w 0xea071c6c30352 0x8342f5403b8ea2 0x3ac29980ed00aa 0x17b42ed85f10bea))) (q (q (w 0x176c1d78428820b 0x3aa084c5f3022a 0xb3c19441118dca 0xfdc02783470142) (w 0xf8440e83f30cf2 0xb5c2e085b90bb2 0x149c2218301089e 0x136c0ca82f50bf2)) (q (w 0x1b54285851901b6 0xc2a050c00b0fba 0x55c1f085cd07ca 0x110c18082d70b82) (w 0x14640ca82f50bf2 0x2843ee86d50a16 0x113c09240a18bee 0x43c2948527103a)))))) (q (q (q (q (q (w 0x36c26d80a1032a 0x134c29540a18bee 0x1640538227050a 0x1bdc12581b900be) (w 0x24c29381030dda 0xa1c07585f50bb6 0x142c26e8195021e 0x17dc01580a10056)) (q (w 0x2428d82b28143 0xf8c1fa836d0696 0x28405c41198016 0x1f241f040a18bd6) (w 0x28208dc3fb0b72 0x19ec38b40a18056 0x12642e0848b0d56 0x1304106835504d2))) (q (q (w 0x17641fd86cd0236 0x1b54314857101e2 0x1d4435041258fba 0xdc26184d507ca) (w 0x149c3f3844f05f2 0x12341c886f4826b 0x1d442ba840482fb 0x1fc03281770076)) (q (w 0x5f411384d10862 0x6640c884c909aa 0x18a42c680cb026a 0x1b542d985990a8e) (w 0x136c08b800d0fba 0x1a8201dc11501b6 0x130c06883e50c8a 0x113c17c80a7006e)))) (q (q (q (w 0x1b5429386f10886 0x136c08b800d0fba 0x1a8a032c11501b6 0x24405482410862) (w 0x151c136848d0912 0x142c26e85b30b32 0x79c03f41358186 0x89c132826f0862)) (q (w 0x6640c88135014e 0xec2f98065031a 0x13c0e582f50052 0x36c26d8117001a) (w 0x17dc0928075022a 0x173201dc5f90142 0x1c5c0288645052e 0x15c4006820d0b82))) (q (q (w 0x3ac04986ed0b62 0x17e4050810f0c52 0xee01d85db0bea 0x1234244837706c5) (w 0x19617c82e280a3 0xc6a01dc02b0075 0xbac1a085f100aa 0x8341f085c105ae)) (q (w 0x3c42fc85d907f6 0x17d401d80db0aa6 0x2940a0407581fa 0x15da03fc43b0be6) (w 0x13c2fc807f0716 0x15c42c684db022e 0x1d401d862901b6 0x17cc02d816080ff))))) (q (q (q (q (w 0x18a408a85710d56 0x1fe01d807500fe 0xf9c1dc81fb05fd 0x20ac38b847308da) (w 0xc4401a80690682 0x16342b88105085e 0x17d42d8800d0c52 0x45406d84db022e)) (q (w 0x21a01ac43b0396 0x17d401a80cb01ee 0x136c08b800d0bf2 0xec21d80db022a) (w 0xd605c807f00ea 0x17c42948687036d 0x17ac08785db0d92 0x1d61dc80ac80d3))) (q (q (w 0x150c39086ef09a9 0x17cc066837100ea 0x1b242fa85b101de 0x13c02f805905d2) (w 0x45408b85f10b82 0x15a403480ed0fe2 0x36c2b884db0aa6 0x17ac21d83830c52)) (q (w 0xf9409840598bf2 0x17e175811907c2 0x17c2f881610b25 0x176c2ec86290ae2) (w 0x15c402d405f81e2 0x17cc2f8862900b7 0x332034c6ab0136 0x13c34e82e9058e)))) (q (q (q (w 0x3b407585330be2 0x17c03485f50bd6 0xec01a80590bd6 0xec01a80590156) (w 0xec02c805f022a 0xd601580350bd6 0x4bc27b8061076d 0x136c2e085f100aa)) (q (w 0x194095403b81b6 0x157402882690a4e 0x166406480450a9a 0x3d407c80fd0b66) (w 0x8c040812a808b 0x78c0f28173031a 0x2c022868d009e 0xa5c2e6803b0622))) (q (q (w 0x83c07885db0bb2 0xe3c157402385ea 0x18bc1b882f9057e 0x149c095863509d2) (w 0x6340b48331068a 0x1540f181e50a5a 0x45c37e804f001a 0x136c2a38023022a)) (q (w 0xbd42e080db0b66 0x3601a820f0bee 0x1aac14b87c70211 0x8e08780f10bb2) (w 0x17cc09f840b035d 0x10542f8820f0d56 0xd400685c10046 0x1d940a1870c801b))))))) (q (q (q (q (q (q (w 0x8342ec881d009e 0xee10780db09b6 0x1161a680790a59 0x1aac3e381570529) (w 0x8c08a820f021e 0x17dc01a800d0076 0x176c08d85d8801b 0x1f7436a819501e2)) (q (w 0xf410985f08047 0x149c227802301da 0x17aa01dc5eb032a 0x66c08b40238046) (w 0x45426d80a70476 0x8c06d88070496 0x17dc00685eb0076 0x12401a400d806a))) (q (q (w 0xe0c0714023801a 0x4600885f28077 0x44314805b02c1 0xec2ed86ab0be6) (w 0x4600680350046 0xd4011803b0d55 0x87409b403d801a 0x1fc408885c10cba)) (q (w 0x136c2f887c700d2 0xf406d80ed022a 0x8c2f5803b0022 0xac01a810f001a) (w 0x2d4090400d8bda 0x20c07086bc8023 0x4400485130cda 0x16a43e940118016)))) (q (q (q (w 0x142c28c8123009e 0x4600886650bd6 0x38c22c8215097d 0x6542d481d48047) (w 0x116423b864c806b 0x110a01ec1fd03ea 0xbd42b38577018a 0x3400885e280a3)) (q (w 0x61422f82208023 0x174c14a825f0e36 0xb5c07985d90892 0x642f6871f0012) (w 0xeca02ac00d0bc6 0x19b42f985cd0186 0x13fc02a87eb0a26 0x342f185f50706))) (q (q (w 0x36c2b485650172 0xd441e9827080ab 0x16628584dd044e 0x57c3be81010219) (w 0x114c170805900b7 0x1b5417a85270886 0x17e0b6816b0fba 0x1d4c360855f0b81)) (q (w 0x17e400685e3078e 0x17ac3e2803500be 0x163402a85f70cca 0x342f185ed0c52) (w 0x15ba02ac5f90bea 0x1ab406d86690c66 0x342f186650076 0x4c280403b80aa))))) (q (q (q (q (w 0x1b54170805900b6 0x4ac0b5816d0a32 0xbd401a850b0fba 0x12ac0c58166806b) (w 0x15bc2d783e50662 0x19a434586ab0be6 0x1f1401a805501b6 0xec2fb86650bd6)) (q (w 0x342f185ed0bea 0x34c2f540118022 0xf942d38718806b 0xee317862d095e) (w 0x33a011c0490045 0x19741dd404983d2 0x1ea02ac3fb0892 0x1ecc2f885f90876))) (q (q (w 0x6409d40598022 0x342f1868b0046 0x4c0af402380b2 0x19fc29d822702ee) (w 0x10bc03a84ad0122 0x17e401481510ea6 0xde42d985990a8e 0x1f7436a87090096)) (q (w 0x17dc17a87b30c5a 0x4e00685e30bda 0x24400b822b0991 0x1d4c21384250cfa) (w 0xec1bc87090cf6 0x151c014862d0c5e 0x19a420385b30b32 0x1b5417a80bf01b6)))) (q (q (q (w 0x170200bc5f10fba 0x17c400b83390e02 0x14342e040178bee 0x112432e87010b9a) (w 0x17d416d80f30bb2 0x1a2c06d8569002e 0x178c2f885ed0026 0x4401185f7001a)) (q (w 0x5e3d984028027 0x15bc1f683ef0065 0x17cc33d85d90552 0x1a2c1e586ab00aa) (w 0x36c33484070aca 0x17c400b800d0bc6 0x1c0405783ba8053 0x3cc2ec84490cba))) (q (q (w 0x19a401485f505b6 0x17b434580db0ad2 0x17dc00685e30be2 0x440118013002e) (w 0xd543df812a8023 0x107c2d98599091a 0x5e0d185ea8027 0x22a011c0850bd5)) (q (w 0x72c04440298396 0xee0e581ac8067 0x17aa025c1cb043d 0x72c04640558342) (w 0x16e0bf85ea80b3 0x1ffa02fc6810bd5 0x72c24840618396 0x1a60e586c880cb)))))) (q (q (q (q (q (w 0x17aa03cc4950bd5 0x7c2f540198032 0x1ee23285ea803f 0x17aa03fc1710bd5) (w 0x72c1fe40818416 0x21629685ea8107 0x812043c4a90bd5 0x204c2f540898396)) (q (w 0x6e00d85ea8117 0x2c2022c0450bd5 0x1a42fc86e30b1e 0x640158011007a) (w 0x82034c00d0bc6 0x1a42f88339029a 0xac008814f0b82 0x862fb800d0bc6))) (q (q (w 0x17d41f5802b0615 0x5242ec802100d3 0xac008814d0b9a 0x11f2010c00d0bc6) (w 0x8fc255842d0b3e 0x17e429d859b00a2 0xfbc1f68331067e 0x1f1420e864f07ca)) (q (w 0x176400c83bd023a 0x17340a785c10292 0x178c0158011029a 0x18a42d08571001a) (w 0x8421d87dd0daa 0x17340a485d900d2 0x178c0158011029a 0x14342e64021801a)))) (q (q (q (w 0x170401085f1029a 0x178c0158011029e 0x4f4022400d801a 0x860a586ae8023) (w 0x178a022c1f308dd 0x64028c00d001e 0x18a42c6802e80d3 0x17e4046c0e709b2)) (q (w 0x1a400685ef0056 0x1f9c1e340918876 0x150c03383b5006e 0x114427580750356) (w 0x11426b815f0caa 0x9ec13e858d0a32 0x142c217816d02d6 0x39c0f981d50c52))) (q (q (w 0xac2fc87c50bee 0x3c18885ef0bda 0x3e0488069001a 0xb5c220844f0871) (w 0x1d0429f401d803a 0x47c0a381450b82 0x173201bc00d0bde 0x9fc1d2864b0216)) (q (w 0x342f780370bb2 0x1a4314852f0bda 0x17341cb8660806f 0xcc419686e7054a) (w 0x159431487530c5e 0x3c01b80c301b6 0xde00685ef00a2 0x75c0ec81930ef9))))) (q (q (q (q (w 0x7c413d827d0146 0x1f42e0864b0012 0x146401b804f00ee 0x144314850b0a5e) (w 0x1a42f6800d0bde 0x1163c5881a806f 0xcc40d787eb0be5 0x1143e285f7003a)) (q (w 0x1f7401b86d50f16 0xac028800f00d2 0x1a43d986b2801f 0x17e400685ef001e) (w 0x135c3f9401d8056 0x11e412a80e4806f 0x17d42a285d908ea 0x110c19182f905ae))) (q (q (w 0xbd42fb87c50f52 0x131c297858300ca 0x17bc2f685f10c52 0x3c1c1801d001a) (w 0x11a00ec02b00d2 0x7400785f1033a 0x6d4012862e808f 0xce4036827b03b2)) (q (w 0x192c02b81f10e5e 0x18a4276852f0b82 0xc7a012c50b0a32 0x8a41af83cd00ba) (w 0x19ec154856f0726 0x101c01280df0be6 0x36c2b885510aca 0x17bc2fa8629098e)))) (q (q (w 0x3c2f885ed001a 0x960348051008e 0x7bc0f58255006d 0x9fc23c87df0d42) (w 0x1aac33d862f066a 0x1764034800f0be2 0x17b400685ef004a 0x98c006c02b003a)) (w 0x1f 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(5,14698537099),(6,186),(7,59),(8,132505043869742),(9,986351547493793834),(11,129205167022126),(12,1302574),(13,132503701921838),(15,1085496716370075694),(16,7895931630509003776139),(17,113809051148334),(20,7600707155339020124207),(21,33),(22,14362878139),(23,13577312603286601703481),(24,4746309177731997958197703466016774),(25,6309498121124226056239),(26,132504104468526),(28,58830448975883),(29,1053936882281431087),(30,132506923524303),(32,119860794843279),(34,1085496716705390727),(36,927838839681441834),(37,7084346956007787855919),(41,15975173127648921772049),(42,102815813951534),(44,7600770205733803311151),(45,93469830922286),(47,1085473625216540718),(48,1080963428250681391),(49,131955220291631),(55,118208171483271),(56,79724190687278),(57,1085481323139833991),(60,102815612420142),(61,8855279426928670302254),(63,932341891231440942),(64,132503232192558),(65,72846451538350336539254831),(66,8892267506061762740270),(67,102813330718766),(68,66196326418215162059341871),(69,842267148361449518),(70,8854946120416956375072),(71,1085497266796888209),(78,6493907013966452818001),(89,50033684906013),(92,16107061280),(93,12987588811659330846752),(94,981870490875043929),(96,481935193746825230),(99,1080899648455303200),(103,927820691297132586),(104,3172948079714691530758),(106,118207768879242),(109,428),(116,7969808679346279465096),(118,355810211233259546),(125,2914878324013321682975),(127,113257281495087),(131,12953542770),(137,47834058014734),(139,1288047087694594062),(150,4243233061149142761510),(153,792374110366181861467627921426),(156,15772115083),(158,132503030603822),(169,62679746797600),(174,132506923212914),(183,5838929952),(188,130868618266211813188427790),(189,129757070663794),(195,132506923434153),(215,5839126560),(226,16174653555),(227,15839166579),(228,130302598029450),(237,113813010128911),(239,129757003456668),(268,927847636915314703),(269,1085481323140030609),(282,842271545871089778),(283,98968060182643),(302,106114214731921),(321,2250764014361208225820),(327,10671562897),(336,70730241085243671257890931),(341,103375480398456633684475911),(346,968388282986668167),(355,14295474290),(361,16175161520),(366,129757137756339),(375,132505983983792),(376,130304208887976),(378,15704416355),(384,11142342353119804121105),(388,132506923442376),(391,4169356017811707002894),(395,1085497266461343889),(398,1504250109599539217),(401,13355960682152842616874),(418,132505379938511),(425,72543482209186732198461582),(439,14161436786),(448,65289410679054060817121415),(483,62679746805792),(487,50033617788953),(490,106114885968032),(515,193519348686880),(521,120410080436338),(528,14698586226),(532,986336702744494102),(539,102816753533043),(549,846816881224440323224990384150),(560,1080992565510373491),(575,83567246180384),(583,120960977100914),(587,102813599318130),(593,134702188085363),(594,986405979695497331),(595,132505849626805),(597,14765432946),(611,424),(617,222652312666118),(621,3514655),(639,113810192195723),(645,432),(650,3481903),(659,63229167231018),(660,113260301246479),(664,72846488431781304051630112),(666,3547457),(673,224306009833544),(674,14698496157),(677,12550668447),(681,3514703),(684,1085485721589465289),(687,932351236409311377),(690,3514711),(691,16175030477),(695,193520221216800),(699,1753203),(701,132506923434160),(702,1053947873639292992),(703,3481959),(705,3481963),(716,3449203),(719,132504104632497),(726,508942496047685664),(727,193519885615136),(729,420),(730,102815008710798),(733,12987435652987310800928),(741,105563720712225),(752,113810125013131),(754,34155991723241357808361504),(770,120958292951208),(772,3394597262067920928800),(774,14765744203),(779,1540344328164663378),(788,413),(790,6174670880),(791,5906235424),(794,63229099819046),(796,12550594707),(803,13577312604387119996975),(804,11806425149669892284448),(805,11806564761258609205280),(820,3514721),(821,1585317101915709472),(829,1753177),(833,2892111),(834,113813010571345),(838,17594266599438),(840,292759816450072593),(843,1053962723422486666),(844,79167991570447),(845,105563720646689),(847,12550873269),(848,6174736416),(850,32340684347767820887670790),(853,1761394),(855,117657945956491),(859,118210453299353),(863,26391433527310),(870,14698561693),(872,14026465312),(875,986406529451417742),(876,1085481323139809415),(884,129754922918058),(898,130305953980587),(904,120410080764051),(905,15772115117),(913,114363102224523),(925,132505379930312),(928,12886147129),(939,14362542169),(942,1819489987075645487),(954,98416425255046),(955,118208238706835),(958,1918673077040152985610),(964,113810125013127),(978,16376537323),(985,16107814993),(988,1085481322938507406),(989,16175038637),(990,8855148803289835233310),(992,16174678189),(993,7637861857213501554830),(995,117658348617751),(997,1085495067438088337),(1005,117657945178144),(1010,1842036576742637608),(1013,118211392823431),(1014,132505379864733),(1022,134156526633141),(1032,106115422740637),(1036,16175169736),(1037,16175161544),(1042,132503030800430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568399,get4 s2568399 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568399 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x3200ec2770019 0x1ec13a4025820e 0xde0068277001a 0xfec366870505b9) (w 0x11e006854504ea 0x32028c2310019 0x69c0064057833e 0x5e00b800c80bb)) (q (w 0x32032c2350019 0x154006406784ea 0x1a6389800c80ab 0x32036c54b0019) (w 0x1a7c0064075886e 0x24631c800c80f7 0xa0a049c7110019 0x1e4006409b801e))) (q (q (w 0x286408800c80f3 0x32051c4970019 0x7c00640a58dd2 0x2ae09c800c803f) (w 0x32056c5b50019 0x21c006402d805a 0x226044800c810f 0x32045c08b0019)) (q (w 0x3c099400d8036 0x6e02d8166801f 0x29c05482f50919 0xac01b80b880b7) (w 0x1fe412807e806f 0x29e2f983af0c2d 0x35401383c101d1 0x7a409e847f02b6)))) (q (q (q (w 0xc84042402780aa 0x15dc17783a7064a 0x24c1ef86970102 0x22c3ba80b700a2) (w 0x5c0338055006e 0x8dc36c84a68103 0x19c0408023000a 0x1c404f4085806e)) (q (w 0x18b40ac85bb0662 0x1341f280270702 0x159c253839b0746 0x58c03a80470c0a) (w 0x1a5c11b824700be 0x15c402a80050542 0x12342be80170c52 0x1a5c1aa85b30b32))) (q (q (w 0x1411b805f010a 0x5c01b800d0102 0x9e033822300aa 0x1e403f836f0d2d) (w 0x154033802700ca 0xac00e8037002e 0x17d419185f0804f 0x6c0208186808f)) (q (w 0x116400f80a502ce 0x9c01b800d002e 0x113c2ac8818801b 0x160c21f844305ae) (w 0x63400e4017898e 0x17dc17a80170037 0xdc0068577002f 0x8c36c87ec803f))))) (q (q (q (q (w 0x2ca011c087058e 0x1062ec85f50cf6 0x9c00f86ab0046 0xd434d401f806e) (w 0xdc008801f0252 0x17dc00d80468023 0x9c00fc4c70b06 0xc2011c00d0022)) (q (w 0x101c16d866b0556 0x17cc2fb85f10cf6 0x15942a986290ae2 0x29c2fa835701b6) (w 0x1aac2f980db0aca 0x4401380230bc6 0x3600c802b001a 0x4611b82450521))) (q (q (w 0x6631680bd0c5d 0x11ac2a187e5096d 0xdc419d833d03da 0xac40eb82a30bf2) (w 0xcc41958327009e 0x85c14882510032 0xb4015825d02aa 0x145431485a102ea)) (q (w 0xd4a011c00d098e 0x63400680230066 0x8e0498005005a 0xa4400c81890139) (w 0x9740aa82170392 0xc042e040198056 0x145406787bd0bf2 0x8c02c8019098e)))) (q (q (q (w 0xec222845d0126 0x340e382f10386 0x8dc0038005031a 0x6600e806707aa) (w 0x18c32381db02f1 0x113c22285ef03e6 0x18a42c6850b038e 0x17e400c800d0bc6)) (q (w 0x70c23040198056 0x6600e8019038e 0x8dc16980070075 0x7403381c50b3e) (w 0x9e22c81c68047 0x113c0e340318032 0x7340bc40338a4e 0x3c244403583a6))) (q (q (w 0x4068849d0a3a 0x16c00a82a90d4a 0x73c3e5868d0be2 0x1664314852f03d2) (w 0x65c02985c10b66 0x10d4216842b0bee 0xbd42858035084e 0x1ee2000c4c70afe)) (q (w 0x3ec0bc85f1009e 0xd421582a50002 0x17dc02985c10066 0x131c2bf850b05ea) (w 0xc42f785e3001a 0xac00680190046 0x26415a82188003 0x7a4030829303ae)))))) (q (q (q (q (q (w 0x240c6802d0522 0x1ec033805d00a2 0x3e2638515003a 0x17bc2d6802f0c91) (w 0x421d85f9001e 0x34314858d0a5e 0x19c12487fc801f 0x1e92007c001001e)) (q (w 0x3c00080670492 0x87434c81d68033 0x7403d818d0522 0xc603d8290805f) (w 0x65c0c7805b0ef9 0x145435f81d90d1a 0xce2d98599098e 0xa9422180350c69))) (q (q (w 0xd34195832d05ae 0x13c29486990bde 0x142c11c8033005e 0x178c26385830a2a) (w 0x10aa017c5f705ea 0xe4269877d002a 0x136c346811700b6 0x1664263857f01b6)) (q (w 0x4b421540158b66 0x1d7400a81d1039e 0x7a401885ef03d6 0x178c17a85f7005e) (w 0x3c00c84c70afe 0xac0008239001a 0x63402786be8003 0x3e0f9801d015a)))) (q (q (q (w 0x1ac09380210245 0x8dc0b2803a802b 0x1b200cc067003a 0x3fc2f740218252) (w 0x31a017c00d0bf2 0xc62f080d90e82 0x3e004800f0bf1 0xbc000800d0062)) (q (w 0x2c00740318bde 0x2ea019c001001a 0x13fc00a86af028a 0x3c06d86690bc2) (w 0x342f780310066 0x112a007c02f0002 0x31c06d85650852 0x35c2f983af0e82))) (q (q (w 0x3c3c487eb0186 0xac000800d005e 0xfc36b84a4801f 0x400e80090086) (w 0xbe3ba8066802b 0x7c018c0ab0011 0xec00e4015802a 0x2542bd87c1003f)) (q (w 0x1c0148777012e 0x3c2bb80dd024e 0x560068001002a 0xb4c01381630095) (w 0x7402b806f001a 0x3c00a85770002 0x14001800d0032 0xd241844015802a))))) (q (q (q (q (w 0x24409380770106 0x3c00a8031001a 0x5400080450002 0x5c00a4027801e) (w 0x1c8a00bc027001e 0x54017801d0da2 0x7a00bc0170be6 0x3400b85e1038a)) (q (w 0x9c00780150002 0xc0028018801f 0xac0068027001e 0x6340a78048801f) (w 0x19c00e806d0022 0x460078001001a 0x1ddc093814f0051 0x34008800701ba))) (q (q (w 0x3c016800f0002 0xa440308236800f 0x14037806700ea 0x3c0008007001a) (w 0x19c25184be8023 0x3400c801108b2 0xb400380050006 0x19a405d4003801e)) (q (w 0x224028802301b6 0x28406e855f00ce 0x3c006803100d2 0x1600080030fd6) (w 0x88c00e818d0025 0x10c3e1400780ce 0x7400485e100fa 0x14401180ba8023)))) (q (q (q (w 0x1b40a780070022 0xc00080a100ce 0x342fb80db0cd2 0x1adc3f58005001e) (w 0xb4001800f0002 0x1aac000c02b001e 0x1f1c21485f28007 0x17d2002c0030eae)) (q (w 0x142f185cd079e 0x162e580030be6 0x43a086ab0fb5 0x4a40368004800f) (w 0x40124005800e 0x17ca002c005000f 0x14a40f987b3061e 0x17bc35585f90be2))) (q (q (w 0x1792007c001001a 0x17e4004842f0d0a 0x104c00185ef0cf6 0x3400782eb0016) (w 0x23c2e0400f8002 0x3ec00681e903e2 0x4006845902f6 0x3c2f185ef0be2)) (q (w 0x17ba007c00f007a 0x17e4006843b011a 0x3b41e881128023 0x17c4294867b0d42) (w 0x3400185f30bea 0x59c0d8809a8027 0x61c304825704aa 0x130c1a283e50a62))))))) (q (q (q (q (w 0x42ec815d058e 0x77c40d401588b2 0x19ec22c80150206 0xc5c2e040158006) (w 0x4c00a81e903e2 0x3c22c800d0bde 0x3e01585e30022 0x4629480c10be1)) (q (w 0x1a8408983e50c19 0x17cc00685290be2 0x4e00086ab0cf6 0x108439d80730011) (w 0xcc42fc83e5091e 0x6bc1e386a10b82 0x19ec009800b0d22 0x42f786ab0be6))) (q (q (w 0x86c0b34009801a 0x1eec25582c70e76 0x442fc83e50662 0x1040a9856f035e) (w 0x17042b880030be6 0x17dc2fa86910c52 0x3c00680010bde 0x2601585e30012)) (q (w 0x2c05180d70f11 0x1b2005c0050002 0x12007c005028a 0x16ba002c009051e) (w 0x180419c831d0d06 0xa240b740118b8a 0x142c29a864b019e 0x17cc008801b001a)))) (w 0xe00680050006 0x2c00086ab0081 0x840018009001e 0x70012)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  intro h27 h31 h48 h51 h55 h59 h60 h61 h77 h91 h94 h95 h97 h112 h123 h124 h125 h126 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u115 := (R u51 Z2594 51)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u60 (R u48 Z3270 48) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have good : Claims4 f s2568399 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1202,(R Z2377 u112 112),Z4067⟩,⟨Z343,Z1506,Z2921,Z343⟩,⟨Z638,(R u98 Z1932 98),Z3467,Z638⟩,⟨(R u82 Z998 82),(R u98 Z2151 98),Z3803,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1231,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115),(R u65 Z129 65)⟩,⟨Z404,(R u98 Z1739 98),(R (R Z2990 u50 50) u62 62),Z404⟩,⟨(R (R (R Z773 u77 77) u95 95) u111 111),Z1985,Z3564,(R (R (R Z773 u77 77) u95 95) u111 111)⟩,⟨Z1063,(R u123 Z2210 123),Z3858,Z1063⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1306 18),(R (R Z2724 u55 55) u61 61),(R u65 Z233 65)⟩,⟨(R Z510 u66 66),(R u34 Z1810 34),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),(R Z510 u66 66)⟩,⟨(R u48 Z796 48),(R u48 Z2031 48),Z3639,(R u48 Z796 48)⟩,⟨(R u82 Z1103 82),Z2258,(R (R Z3901 u27 27) u91 91),(R u82 Z1103 82)⟩⟩,⟨⟨Z318,(R (R Z1444 u91 91) u124 124),(R u126 Z2793 126),Z318⟩,⟨(R Z562 u91 91),Z1872,Z3352,(R Z562 u91 91)⟩,⟨(R u82 Z906 82),Z2080,Z3718,(R u82 Z906 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R (R Z2326 u77 77) u111 111) u125 125),Z3957,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1213,(R u63 (R u48 Z2392 48) 63),Z4103⟩,⟨Z347,Z1617,(R (R Z2934 u59 59) u61 61),Z347⟩,⟨(R (R Z720 u77 77) u94 94),(R u98 Z1942 98),Z3493,(R (R Z720 u77 77) u94 94)⟩,⟨(R u82 Z1010 82),(R u98 Z2163 98),Z3817,(R u82 Z1010 82)⟩⟩,⟨⟨Z184,Z1245,(R (R (R u51 Z2619 51) u55 55) u59 59),Z184⟩,⟨(R u1 Z421 1),(R u51 Z1763 51),(R (R Z3015 u114 114) u124 124),(R u1 Z421 1)⟩,⟨Z777,(R Z2006 u111 111),Z3602,Z777⟩,⟨(R Z1070 u81 81),Z2223,Z3868,(R Z1070 u81 81)⟩⟩,⟨⟨Z287,(R u82 Z1323 82),(R (R Z2748 u119 119) u125 125),Z287⟩,⟨Z519,(R u98 Z1826 98),Z3317,Z519⟩,⟨Z806,Z2043,Z3663,Z806⟩,⟨(R u82 Z1121 82),(R (R Z2275 u112 112) u124 124),Z3918,(R u82 Z1121 82)⟩⟩,⟨⟨Z323,Z1464,Z2872,Z323⟩,⟨Z613,Z1881,Z3385,Z613⟩,⟨Z917,Z2102,Z3739,Z917⟩,⟨Z1182,(R u48 Z2331 48),Z3977,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1218,(R u63 Z2399 63),(R u1 Z101 1)⟩,⟨Z378,(R (R (R Z1654 u94 94) u95 95) u128 128),(R u123 Z2942 123),Z378⟩,⟨Z725,Z1958,Z3536,Z725⟩,⟨Z1032,Z2185,Z3830,Z1032⟩⟩,⟨⟨(R u1 Z199 1),Z1267,(R u51 Z2654 51),(R u1 Z199 1)⟩,⟨(R u65 Z441 65),Z1777,(R u60 Z3086 60),(R u65 Z441 65)⟩,⟨(R u48 Z784 48),Z2011,Z3616,(R u48 Z784 48)⟩,⟨Z1076,(R u48 Z2230 48),Z3882,Z1076⟩⟩,⟨⟨Z302,Z1394,Z2756,Z302⟩,⟨(R Z536 u27 27),(R u98 Z1836 98),Z3323,(R Z536 u27 27)⟩,⟨Z814,Z2056,Z3684,Z814⟩,⟨Z1135,Z2285,Z3928,Z1135⟩⟩,⟨⟨Z332,(R (R Z1473 u31 31) u61 61),(R (R Z2883 u55 55) u64 64),Z332⟩,⟨Z621,(R Z1901 u97 97),Z3399,Z621⟩,⟨Z949,Z2117,Z3758,Z949⟩,⟨Z1190,(R Z2354 u62 62),(R (R Z4038 u27 27) u91 91),Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1226,(R (R u48 Z2458 48) u64 64),(R u65 Z125 65)⟩,⟨Z399,(R (R Z1658 u94 94) u128 128),Z2965,Z399⟩,⟨(R Z749 u31 31),(R Z1979 u55 55),Z3543,(R Z749 u31 31)⟩,⟨Z1043,(R Z2196 u59 59),Z3837,Z1043⟩⟩,⟨⟨(R u1 Z211 1),Z1288,(R (R (R Z2697 u114 114) u115 115) u124 124),(R u1 Z211 1)⟩,⟨Z469,Z1799,(R (R u60 (R Z3094 u59 59) 60) u64 64),Z469⟩,⟨Z791,(R u48 Z2020 48),Z3632,Z791⟩,⟨(R u18 Z1083 18),(R u60 (R u48 Z2240 48) 60),Z3886,(R u18 Z1083 18)⟩⟩,⟨⟨Z314,(R u60 Z1413 60),(R u126 Z2781 126),Z314⟩,⟨Z545,Z1854,Z3335,Z545⟩,⟨(R Z826 u112 112),Z2067,Z3697,(R Z826 u112 112)⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2302 u61 61),(R (R Z3944 u27 27) u91 91),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z336,(R (R (R Z1499 u77 77) u95 95) u125 125),(R (R Z2907 u119 119) u128 128),Z336⟩,⟨Z632,(R u34 Z1911 34),Z3462,Z632⟩,⟨(R u18 Z972 18),(R u34 Z2128 34),Z3764,(R u18 Z972 18)⟩,⟨Z1197,Z2364,(R (R Z4046 u27 27) u91 91),Z1197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1205,(R u63 (R u48 Z2385 48) 63),Z4068⟩,⟨Z344,(R Z1525 u62 62),Z2922,Z344⟩,⟨Z671,(R u98 Z1936 98),Z3488,Z671⟩,⟨(R u82 Z1000 82),(R u98 Z2154 98),Z3806,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1235,(R u51 Z2598 51),(R u65 Z130 65)⟩,⟨Z406,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u126 Z2997 126),Z406⟩,⟨(R (R (R Z774 u77 77) u95 95) u111 111),Z1988,Z3591,(R (R (R Z774 u77 77) u95 95) u111 111)⟩,⟨Z1064,(R u123 Z2212 123),Z3860,Z1064⟩⟩,⟨⟨(R u65 Z239 65),Z1311,(R (R Z2726 u55 55) u61 61),(R u65 Z239 65)⟩,⟨Z512,(R u34 Z1811 34),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),Z512⟩,⟨(R u48 Z797 48),Z2034,Z3641,(R u48 Z797 48)⟩,⟨(R u82 Z1109 82),(R (R Z2270 u112 112) u124 124),Z3902,(R u82 Z1109 82)⟩⟩,⟨⟨Z319,Z1447,(R u126 Z2794 126),Z319⟩,⟨(R Z564 u91 91),(R Z1874 u33 33),Z3357,(R Z564 u91 91)⟩,⟨(R u82 Z907 82),(R Z2086 u33 33),Z3719,(R u82 Z907 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R (R Z2328 u77 77) u111 111) u125 125),(R (R Z3964 u27 27) u91 91),(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1215,(R u63 Z2394 63),Z4109⟩,⟨Z349,(R (R Z1629 u31 31) u64 64),(R (R Z2935 u59 59) u61 61),Z349⟩,⟨(R (R Z721 u77 77) u94 94),(R u98 Z1943 98),Z3495,(R (R Z721 u77 77) u94 94)⟩,⟨(R u82 Z1011 82),Z2170,Z3823,(R u82 Z1011 82)⟩⟩,⟨⟨Z185,Z1254,(R (R (R u51 Z2620 51) u55 55) u59 59),Z185⟩,⟨(R u1 Z423 1),Z1764,(R u127 (R u123 Z3056 123) 127),(R u1 Z423 1)⟩,⟨Z780,(R (R Z2008 u111 111) u119 119),Z3603,Z780⟩,⟨(R Z1071 u81 81),(R u48 Z2224 48),Z3875,(R Z1071 u81 81)⟩⟩,⟨⟨Z288,(R u82 Z1328 82),(R (R Z2750 u119 119) u125 125),Z288⟩,⟨Z525,(R u98 Z1827 98),Z3318,Z525⟩,⟨Z808,Z2044,Z3665,Z808⟩,⟨Z1129,Z2276,Z3919,Z1129⟩⟩,⟨⟨Z328,(R (R Z1469 u31 31) u61 61),Z2878,Z328⟩,⟨Z614,Z1892,Z3388,Z614⟩,⟨(R u51 Z924 51),Z2103,Z3745,(R u51 Z924 51)⟩,⟨Z1184,(R u48 Z2333 48),(R (R Z4017 u27 27) u91 91),Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1222,(R u63 Z2401 63),(R u1 Z102 1)⟩,⟨Z383,(R (R (R Z1655 u94 94) u95 95) u128 128),Z2948,Z383⟩,⟨Z735,Z1959,Z3538,Z735⟩,⟨Z1037,(R Z2191 u59 59),Z3831,Z1037⟩⟩,⟨⟨(R u1 Z205 1),Z1268,(R u60 (R u51 Z2655 51) 60),(R u1 Z205 1)⟩,⟨(R u65 Z446 65),Z1779,(R u60 Z3091 60),(R u65 Z446 65)⟩,⟨(R u48 Z786 48),(R u48 Z2013 48),Z3618,(R u48 Z786 48)⟩,⟨(R u18 Z1077 18),(R u60 Z2233 60),Z3883,(R u18 Z1077 18)⟩⟩,⟨⟨Z308,Z1406,Z2757,Z308⟩,⟨Z539,(R u98 Z1837 98),Z3325,Z539⟩,⟨Z815,(R Z2063 u112 112),Z3686,Z815⟩,⟨Z1141,Z2294,Z3929,Z1141⟩⟩,⟨⟨Z333,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z2884 u55 55) u64 64),Z333⟩,⟨Z628,(R Z1903 u97 97),Z3422,Z628⟩,⟨(R (R (R Z967 u81 81) u91 91) u115 115),(R u34 Z2119 34),Z3760,(R (R (R Z967 u81 81) u91 91) u115 115)⟩,⟨Z1191,(R u126 Z2361 126),(R (R Z4039 u27 27) u91 91),Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1227,(R (R u48 Z2459 48) u64 64),(R u65 Z126 65)⟩,⟨Z401,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u60 Z2968 60),Z401⟩,⟨(R Z750 u31 31),(R Z1982 u55 55),Z3546,(R Z750 u31 31)⟩,⟨Z1051,(R u123 Z2199 123),Z3848,Z1051⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1293 18),Z2700,(R u1 Z212 1)⟩,⟨Z486,(R u34 Z1800 34),(R (R u60 (R Z3096 u59 59) 60) u64 64),Z486⟩,⟨(R u48 Z792 48),(R u48 Z2025 48),Z3633,(R u48 Z792 48)⟩,⟨(R u18 Z1087 18),(R u48 Z2241 48),Z3895,(R u18 Z1087 18)⟩⟩,⟨⟨Z315,Z1432,Z2783,Z315⟩,⟨Z547,Z1866,Z3337,Z547⟩,⟨(R Z827 u112 112),Z2074,Z3703,(R Z827 u112 112)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2323 u111 111) u125 125),Z3949,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z340,Z1501,(R (R Z2909 u119 119) u128 128),Z340⟩,⟨Z633,(R u34 Z1916 34),Z3463,Z633⟩,⟨(R u18 Z973 18),(R u34 Z2134 34),Z3784,(R u18 Z973 18)⟩,⟨Z1198,(R u126 Z2365 126),(R (R Z4047 u27 27) u91 91),Z1198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1210,(R u63 (R u48 Z2388 48) 63),Z4069⟩,⟨Z345,(R Z1526 u62 62),Z2932,Z345⟩,⟨Z680,(R u98 Z1937 98),Z3489,Z680⟩,⟨(R u82 Z1007 82),(R u98 Z2157 98),Z3810,(R u82 Z1007 82)⟩⟩,⟨⟨(R Z165 u2 2),Z1241,(R (R (R u51 Z2615 51) u55 55) u59 59),(R Z165 u2 2)⟩,⟨(R u1 Z417 1),Z1746,(R u126 Z2998 126),(R u1 Z417 1)⟩,⟨(R (R Z775 u95 95) u111 111),Z1997,Z3595,(R (R Z775 u95 95) u111 111)⟩,⟨Z1065,(R u123 Z2216 123),Z3861,Z1065⟩⟩,⟨⟨(R Z272 u2 2),(R u82 Z1316 82),Z2736,(R Z272 u2 2)⟩,⟨Z513,(R u34 Z1813 34),(R u126 (R (R Z3228 u94 94) u125 125) 126),Z513⟩,⟨Z804,Z2040,Z3644,Z804⟩,⟨(R u82 Z1114 82),(R (R Z2272 u112 112) u124 124),Z3903,(R u82 Z1114 82)⟩⟩,⟨⟨Z320,Z1452,(R Z2802 u114 114),Z320⟩,⟨Z565,(R Z1875 u33 33),Z3380,Z565⟩,⟨(R u82 Z910 82),(R Z2089 u33 33),Z3722,(R u82 Z910 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2329,Z3966,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1216,(R u63 Z2396 63),Z4114⟩,⟨Z352,(R (R Z1630 u31 31) u64 64),(R (R Z2938 u59 59) u61 61),Z352⟩,⟨(R Z723 u94 94),(R u98 Z1948 98),Z3496,(R Z723 u94 94)⟩,⟨Z1023,Z2174,Z3826,Z1023⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1256 u17 17) u27 27),Z2647,(R Z190 u66 66)⟩,⟨(R u1 Z424 1),(R u51 Z1765 51),(R (R u123 (R (R Z3068 u91 91) u115 115) 123) u124 124),(R u1 Z424 1)⟩,⟨(R u48 Z781 48),(R (R Z2009 u111 111) u119 119),Z3613,(R u48 Z781 48)⟩,⟨(R Z1072 u81 81),(R u48 Z2228 48),Z3880,(R Z1072 u81 81)⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1329 82),(R (R Z2752 u119 119) u125 125),(R Z298 u66 66)⟩,⟨Z530,(R u98 Z1828 98),Z3319,Z530⟩,⟨Z809,Z2047,Z3670,Z809⟩,⟨Z1130,Z2281,(R (R Z3923 u27 27) u91 91),Z1130⟩⟩,⟨⟨Z330,(R (R Z1470 u31 31) u61 61),(R (R Z2880 u55 55) u64 64),Z330⟩,⟨Z615,Z1893,Z3392,Z615⟩,⟨(R u51 Z936 51),Z2109,Z3746,(R u51 Z936 51)⟩,⟨Z1186,(R u48 Z2342 48),(R (R Z4034 u27 27) u91 91),Z1186⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1223,(R u63 Z2402 63),(R u1 Z103 1)⟩,⟨Z387,(R (R (R Z1656 u94 94) u95 95) u128 128),(R u123 Z2952 123),Z387⟩,⟨(R Z747 u31 31),Z1962,Z3540,(R Z747 u31 31)⟩,⟨Z1038,(R Z2193 u59 59),Z3832,Z1038⟩⟩,⟨⟨(R u1 Z206 1),Z1280,(R u60 (R u51 Z2656 51) 60),(R u1 Z206 1)⟩,⟨(R u65 Z447 65),Z1790,(R (R u60 (R Z3092 u59 59) 60) u64 64),(R u65 Z447 65)⟩,⟨(R u48 Z787 48),(R u48 Z2016 48),Z3619,(R u48 Z787 48)⟩,⟨(R u18 Z1081 18),(R u60 (R u48 Z2235 48) 60),Z3884,(R u18 Z1081 18)⟩⟩,⟨⟨Z309,(R u60 Z1407 60),(R (R Z2778 u50 50) u62 62),Z309⟩,⟨Z542,(R u98 Z1839 98),Z3327,Z542⟩,⟨Z817,Z2064,Z3689,Z817⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2299 u61 61),Z3930,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z334,(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125),Z2901,Z334⟩,⟨Z630,(R u34 Z1906 34),Z3424,Z630⟩,⟨Z970,(R u34 Z2122 34),Z3762,Z970⟩,⟨Z1192,Z2362,(R (R Z4040 u27 27) u91 91),Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1228,(R (R u48 Z2460 48) u64 64),(R u65 Z127 65)⟩,⟨Z402,(R u98 Z1735 98),(R u60 Z2969 60),Z402⟩,⟨Z755,(R Z1983 u55 55),Z3559,Z755⟩,⟨Z1052,Z2200,Z3849,Z1052⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1299 18),(R (R Z2721 u55 55) u61 61),(R u65 Z221 65)⟩,⟨Z497,(R u34 Z1801 34),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z497⟩,⟨(R u48 Z793 48),(R u48 Z2028 48),Z3635,(R u48 Z793 48)⟩,⟨(R u18 Z1089 18),(R u60 (R u48 Z2242 48) 60),Z3896,(R u18 Z1089 18)⟩⟩,⟨⟨Z316,Z1437,(R u126 Z2787 126),Z316⟩,⟨Z551,Z1867,Z3339,Z551⟩,⟨(R Z829 u112 112),Z2076,Z3706,(R Z829 u112 112)⟩,⟨Z1158,(R (R Z2324 u77 77) u111 111),Z3950,Z1158⟩⟩,⟨⟨Z341,Z1502,(R (R Z2910 u119 119) u128 128),Z341⟩,⟨Z634,(R u34 Z1917 34),Z3464,Z634⟩,⟨(R u18 Z983 18),(R u98 Z2145 98),Z3787,(R u18 Z983 18)⟩,⟨Z1199,(R u126 Z2374 126),Z4053,Z1199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1212,(R u63 (R u48 Z2390 48) 63),Z4074⟩,⟨Z346,Z1606,(R (R Z2933 u59 59) u61 61),Z346⟩,⟨(R Z719 u77 77),(R u98 Z1938 98),Z3491,(R Z719 u77 77)⟩,⟨(R u82 Z1009 82),(R u98 Z2160 98),Z3813,(R u82 Z1009 82)⟩⟩,⟨⟨Z176,Z1242,(R (R (R u51 Z2616 51) u55 55) u59 59),Z176⟩,⟨(R u1 Z420 1),(R u51 Z1754 51),(R u126 Z3010 126),(R u1 Z420 1)⟩,⟨(R (R (R Z776 u77 77) u95 95) u111 111),(R (R Z2005 u111 111) u119 119),Z3596,(R (R (R Z776 u77 77) u95 95) u111 111)⟩,⟨Z1069,(R Z2218 u111 111),Z3866,Z1069⟩⟩,⟨⟨Z275,(R u82 Z1322 82),(R (R Z2747 u119 119) u125 125),Z275⟩,⟨Z517,(R u34 Z1814 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z517⟩,⟨Z805,Z2041,Z3661,Z805⟩,⟨(R u82 Z1115 82),(R (R Z2274 u112 112) u124 124),Z3913,(R u82 Z1115 82)⟩⟩,⟨⟨Z322,Z1455,Z2859,Z322⟩,⟨Z574,Z1880,Z3384,Z574⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2091,Z3735,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u48 Z2330 48),Z3969,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1217,(R u63 Z2398 63),Z4158⟩,⟨Z377,(R (R Z1631 u31 31) u64 64),(R u123 Z2940 123),Z377⟩,⟨Z724,(R u98 Z1950 98),Z3500,Z724⟩,⟨Z1027,Z2179,Z3829,Z1027⟩⟩,⟨⟨Z194,(R (R Z1259 u17 17) u27 27),(R u60 (R u51 Z2652 51) 60),Z194⟩,⟨(R u1 Z426 1),(R Z1768 u33 33),(R u60 Z3085 60),(R u1 Z426 1)⟩,⟨Z782,(R (R Z2010 u111 111) u119 119),Z3614,Z782⟩,⟨(R Z1074 u81 81),(R u60 (R u48 Z2229 48) 60),Z3881,(R Z1074 u81 81)⟩⟩,⟨⟨Z300,(R u82 Z1334 82),Z2753,Z300⟩,⟨(R Z533 u27 27),(R u98 Z1829 98),Z3321,(R Z533 u27 27)⟩,⟨Z811,Z2053,Z3680,Z811⟩,⟨Z1132,Z2283,Z3925,Z1132⟩⟩,⟨⟨Z331,(R (R Z1471 u31 31) u61 61),(R (R Z2881 u55 55) u64 64),Z331⟩,⟨Z616,(R Z1900 u97 97),Z3397,Z616⟩,⟨(R (R Z938 u17 17) u27 27),(R Z2114 u97 97),Z3756,(R (R Z938 u17 17) u27 27)⟩,⟨Z1187,(R u48 Z2344 48),(R (R Z4035 u27 27) u91 91),Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1225,(R (R u48 Z2456 48) u64 64),(R u1 Z104 1)⟩,⟨Z388,(R (R Z1657 u95 95) u128 128),(R u123 Z2954 123),Z388⟩,⟨(R Z748 u31 31),Z1971,Z3542,(R Z748 u31 31)⟩,⟨Z1039,(R Z2195 u59 59),Z3835,Z1039⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1285 u81 81) u91 91),Z2692,(R u1 Z207 1)⟩,⟨(R u65 Z452 65),(R (R Z1796 u97 97) u115 115),(R (R u60 (R Z3093 u59 59) 60) u64 64),(R u65 Z452 65)⟩,⟨(R u48 Z790 48),(R u48 Z2019 48),Z3620,(R u48 Z790 48)⟩,⟨(R u18 Z1082 18),(R u48 Z2236 48),Z3885,(R u18 Z1082 18)⟩⟩,⟨⟨Z310,(R u60 Z1412 60),(R (R Z2779 u50 50) u62 62),Z310⟩,⟨Z543,Z1852,Z3328,Z543⟩,⟨Z820,Z2065,Z3690,Z820⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2300 u61 61),Z3940,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z335,(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125),(R (R Z2906 u119 119) u128 128),Z335⟩,⟨Z631,(R u34 Z1910 34),Z3460,Z631⟩,⟨(R u18 Z971 18),(R u34 Z2125 34),Z3763,(R u18 Z971 18)⟩,⟨Z1196,(R u126 Z2363 126),(R (R Z4045 u27 27) u91 91),Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1229,(R u51 Z2499 51),(R u65 Z128 65)⟩,⟨Z403,(R u98 Z1736 98),(R u60 Z2981 60),Z403⟩,⟨(R (R Z772 u77 77) u111 111),(R Z1984 u55 55),Z3560,(R (R Z772 u77 77) u111 111)⟩,⟨Z1058,(R u123 Z2204 123),Z3854,Z1058⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1303 18),(R (R Z2722 u55 55) u61 61),(R u65 Z232 65)⟩,⟨(R Z509 u66 66),(R u34 Z1802 34),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),(R Z509 u66 66)⟩,⟨(R u48 Z795 48),(R u48 Z2029 48),Z3637,(R u48 Z795 48)⟩,⟨(R u18 Z1094 18),Z2253,Z3897,(R u18 Z1094 18)⟩⟩,⟨⟨Z317,(R (R Z1443 u91 91) u124 124),(R u126 Z2788 126),Z317⟩,⟨Z556,Z1868,Z3341,Z556⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2077,Z3716,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1167,(R (R (R Z2325 u77 77) u111 111) u125 125),Z3956,Z1167⟩⟩,⟨⟨Z342,Z1503,Z2912,Z342⟩,⟨Z637,(R u34 Z1922 34),Z3465,Z637⟩,⟨(R u82 Z997 82),(R u98 Z2148 98),Z3789,(R u82 Z997 82)⟩,⟨Z1200,(R u126 Z2375 126),Z4061,Z1200⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
