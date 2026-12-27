import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2568399 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16241279077) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827831894059) (lf 132505178595533) (lf 3227941)) (node (lf 1812127763) (lf 132503030849681) (lf 1794139) (lf 3162467)) (node (lf 87421711769747) (lf 172627285393434) (lf 136905372803303) (lf 133051108442136)) (node (lf 4362346521) (lf 14564335817) (lf 13724904574675183108148) (lf 15369355310))) (node (node (lf 11208417415) (lf 1417261) (lf 102158438020455122562727954) (lf 3424567)) (node (lf 954862087519248530) (lf 63225610002451) (lf 1810525) (lf 3424627)) (node (lf 6862900449933387776138) (lf 1581237) (lf 129207851638955) (lf 136349911810076)) (node (lf 417827) (lf 129207314800843) (lf 13872528070710125068344) (lf 16241279030))) (node (node (lf 2885902347) (lf 26941189349391) (lf 14832804051) (lf 3195205)) (node (lf 87421443301511) (lf 1482901) (lf 6241787937) (lf 3506559)) (node (lf 1302559) (lf 106115221553312) (lf 16175177901) (lf 136350046027806)) (node (lf 1026919682631073954) (lf 15906480331) (lf 8658034753) (lf 12885729344))) (node (node (lf 43433863553039) (lf 35737416622097) (lf 1777753) (lf 3490135)) (node (lf 1269787) (lf 66524279136281) (lf 958565) (lf 133050571571216)) (node (lf 1318945) (lf 5302181895) (lf 1085497268139327664) (lf 1884323)) (node (lf 7046832169) (lf 114912858300615) (lf 3547567) (lf 131955220676686)))) (node (node (node (node (lf 1204363) (lf 15705358442) (lf 1204363) (lf 1204363)) (lf 102816082665643) (lf 132505178595473) (lf 3211559)) (node (lf 10403094675) (lf 106114751733905) (lf 1558296054712647754) (lf 3211625)) (node (lf 102814874558611) (lf 12550758555) (lf 136905372803241) (lf 95667980976156)) (node (lf 106113677910173) (lf 8560262142083443769480) (lf 16712114357) (lf 133052584837166))) (node (node (lf 92919001325703) (lf 7315267629) (lf 119860996235410) (lf 3391803)) (node (lf 2080579607) (lf 102816485367955) (lf 6241820701) (lf 3252619)) (node (lf 8043618171440365453450) (lf 1482909) (lf 129207784521898) (lf 10603642910)) (node (lf 1466531) (lf 981897982156300426) (lf 16712114361) (lf 113262180548666))) (node (node (lf 11476885643) (lf 1360113478899417102) (lf 16443449557) (lf 3162439)) (node (lf 86871553228934) (lf 31339772796951) (lf 1585337443753263136) (lf 86871082516496)) (node (lf 17044242358287) (lf 811075) (lf 13577380161132188991568) (lf 1335350)) (node (lf 10846892702916925472774) (lf 14027432077) (lf 3162371) (lf 131954281152576))) (node (node (lf 43432789794823) (lf 62126769446957) (lf 991321) (lf 3440987)) (node (lf 50029859676187) (lf 66524816023577) (lf 2007269) (lf 10939990040)) (node (lf 35736342749209) (lf 127007083520135) (lf 64329148424243) (lf 16107462768)) (node (lf 15637749927) (lf 13960339654) (lf 3162391) (lf 15369715802)))) (node (node (node (node (lf 1105927) (lf 131957099724906) (lf 1105927) (lf 1105927)) (lf 129205167038635) (lf 1080978823225868432) (lf 3440943)) (node (lf 14161207443) (lf 7084346957107568115856) (lf 121510733439179) (lf 3244397)) (node (lf 120409073885339) (lf 12953542813) (lf 9150666052578913616040) (lf 113260167282716)) (node (lf 88521223381137) (lf 50033081278475) (lf 1990887) (lf 548918))) (node (node (lf 110512261177481) (lf 15906218155) (lf 5973385299) (lf 3522875)) (node (lf 2080563219) (lf 1089970077883973778) (lf 121510733455517) (lf 3187075)) (node (lf 51129237069837) (lf 35737953509409) (lf 62129722466349) (lf 113260301500446)) (node (lf 1417379) (lf 5436448843) (lf 1121530463204868280) (lf 15436562490))) (node (node (lf 95118293082253) (lf 11812593834) (lf 16443416725) (lf 3342667)) (node (lf 101715631349911) (lf 1396146124410372118) (lf 13060808269526108487714) (lf 102264245534736)) (node (lf 1288046537603203086) (lf 1745097) (lf 132507057856721) (lf 12886237248)) (node (lf 127004935774343) (lf 44535523139655) (lf 3260675) (lf 1884227))) (node (node (lf 44533509398537) (lf 91882494582086001678942224) (lf 5973385241) (lf 3277149)) (node (lf 32437673615379) (lf 106115288604825) (lf 128108608413863) (lf 105563317338136)) (node (lf 18143888220177) (lf 5436416071) (lf 1666395090623021106) (lf 16644333688)) (node (lf 15637881001) (lf 62127843434573) (lf 3490077) (lf 133055537627226)))) (node (node (node (node (lf 2617434119) (lf 136355548954736) (lf 2617434119) (lf 2617434119)) (lf 129205167022219) (lf 63228026200147) (lf 3162419)) (node (lf 86321931657363) (lf 63225610018867) (lf 120960977617050) (lf 3457393)) (node (lf 120407194820747) (lf 12550774941) (lf 1630362445917274154) (lf 15436316700)) (node (lf 725166411895472272) (lf 99740291233316286277107722) (lf 66528305946681) (lf 1876022))) (node (node (lf 900812294115631238) (lf 1941677) (lf 7852466261) (lf 3506497)) (node (lf 3691241495) (lf 3825639445) (lf 14832803997) (lf 3383707)) (node (lf 14832345243) (lf 11806492703664302850080) (lf 132507057873101) (lf 15436333086)) (node (lf 1876137) (lf 5436448781) (lf 1941725) (lf 136351925076026))) (node (node (lf 17043571204107) (lf 35737416622125) (lf 188022394601542) (lf 3342675)) (node (lf 7969822190145161576596) (lf 35737953558569) (lf 1089999767986790562) (lf 15369109520)) (node (lf 87971601793174) (lf 1876181) (lf 132506990739664) (lf 14631067738)) (node (lf 1384489) (lf 1504246261309063238) (lf 3416479) (lf 13825253454))) (node (node (lf 936845489248239752) (lf 97318524493969) (lf 136903762026649) (lf 3440993)) (node (lf 50031738740763) (lf 1116994424494424216) (lf 1908841) (lf 15369175064)) (node (lf 2214830097) (lf 7047028745) (lf 1099011914909499570) (lf 11677491246)) (node (lf 32438747504683) (lf 7583965261) (lf 3490079) (lf 15704342629))))) (node (node (node (node (node (lf 1138823) (lf 16242221170) (lf 1138823) (lf 1138823)) (lf 58827026554891) (lf 114912858316945) (lf 3260709)) (node (lf 5570224147) (lf 106114751766673) (lf 51133398278171) (lf 3309923)) (node (lf 87421711769739) (lf 172627285327898) (lf 132506789404873) (lf 136349643374616)) (node (lf 4362346513) (lf 15638077641) (lf 13724918087123332661300) (lf 15436464174))) (node (node (lf 13355901063) (lf 3288703019) (lf 133605361361107) (lf 3506487)) (node (lf 1237015) (lf 63225878437907) (lf 6241869909) (lf 3506547)) (node (lf 8043492070650799079562) (lf 12953428125) (lf 129758144512202) (lf 10603487262)) (node (lf 811043) (lf 120410416439435) (lf 13872528070709319761976) (lf 16643981366))) (node (node (lf 5033385995) (lf 26941189316623) (lf 16443416787) (lf 3227973)) (node (lf 86871620378770) (lf 2007221) (lf 1585337443753328720) (lf 3539327)) (node (lf 18144022454295) (lf 581699) (lf 8855504637150434525356) (lf 11677319203)) (node (lf 1368103) (lf 13758980237) (lf 1056881) (lf 15369502784))) (node (node (lf 25840603750411) (lf 62126769446959) (lf 729173) (lf 3539287)) (node (lf 17044376608787) (lf 35737953542169) (lf 1876195) (lf 136349106503696)) (node (lf 18144022470681) (lf 12027628456416746422278) (lf 1990771) (lf 15704342563)) (node (lf 7046897705) (lf 114363102478534) (lf 3383707) (lf 133054732320846)))) (node (node (node (node (lf 1335435) (lf 16108011632) (lf 1335435) (lf 1335435)) (lf 96218878664843) (lf 132505178579089) (lf 3309863)) (node (lf 14161191059) (lf 132504104607913) (lf 1558296054712647706) (lf 3342697)) (node (lf 120407060603027) (lf 102816283967642) (lf 132506789159081) (lf 10469425180)) (node (lf 88521357598865) (lf 1663051) (lf 9150688575524852891828) (lf 136351119769646))) (node (node (lf 110511187370119) (lf 11879686315) (lf 133055135768722) (lf 3440955)) (node (lf 30238247673863) (lf 133603213615283) (lf 6241755165) (lf 3375481)) (node (lf 1286173) (lf 1417373) (lf 1941613) (lf 102265185058846)) (node (lf 1859747) (lf 1053955576194228362) (lf 16712016089) (lf 119859250413626))) (node (node (lf 13624369291) (lf 1360113478899384334) (lf 14564368533) (lf 3342663)) (node (lf 1253401) (lf 1396146674501828646) (lf 1585337443484827680) (lf 10939924496)) (node (lf 1288047087694594070) (lf 630857) (lf 13577380161132188991536) (lf 12482723875)) (node (lf 10846928731713944436742) (lf 15906611405) (lf 3187075) (lf 133053792796736))) (node (node (lf 43433863667727) (lf 35737416572945) (lf 729113) (lf 3490139)) (node (lf 32437539397651) (lf 106115288703129) (lf 15638257891) (lf 95667712540696)) (node (lf 2214846489) (lf 127007486173319) (lf 1666395641519816786) (lf 16241279011)) (node (lf 12416589993) (lf 13893189830) (lf 3424537) (lf 15436824666)))) (node (node (node (node (lf 1543626759) (lf 133056611369066) (lf 1543626759) (lf 1543626759)) (lf 102816082649227) (lf 1728595) (lf 3457327)) (node (lf 14161240211) (lf 8855301943827363070096) (lf 121510733373595) (lf 3342701)) (node (lf 102815008776339) (lf 1581243) (lf 1925227) (lf 119857237147676)) (node (lf 106113677893785) (lf 58829979607051) (lf 16644980966) (lf 13825065014))) (node (node (lf 110512261243017) (lf 1450157) (lf 6241820755) (lf 3350935)) (node (lf 3691175955) (lf 1482805) (lf 14832853197) (lf 3219847)) (node (lf 10478164982626875818004) (lf 1441222253865271344) (lf 13429720636300764741676) (lf 119857371365406)) (node (lf 1482915) (lf 6241755211) (lf 16443613405) (lf 128655343566906))) (node (node (lf 112710479126669) (lf 11812593830) (lf 9003002018649834406036) (lf 3457359)) (node (lf 119307817394327) (lf 1515577) (lf 133606435250403) (lf 105562780467216)) (node (lf 88521357615255) (lf 1876169) (lf 132507057856689) (lf 13825064995)) (node (lf 127005338427527) (lf 44535523139599) (lf 3293443) (lf 16241279043))) (node (node (lf 82209907429036952849072140) (lf 106114751783085) (lf 8120901705) (lf 3342685)) (node (lf 50029859659795) (lf 136902151184553) (lf 15504007367) (lf 113259898847256)) (node (lf 35736342732825) (lf 5973286983) (lf 16443662563) (lf 11677384750)) (node (lf 15637749897) (lf 5436465225) (lf 3359007) (lf 136354072559706)))) (node (node (node (node (lf 4764917767) (lf 136355683172466) (lf 4764917767) (lf 4764917767)) (lf 6862972516324592599178) (lf 7718264915) (lf 3309875)) (node (lf 117108257235091) (lf 63225878454323) (lf 120960977551514) (lf 3482023)) (node (lf 120409073901723) (lf 1532077) (lf 1630361895557480490) (lf 128653330300956)) (node (lf 864779649611399312) (lf 120410416455883) (lf 66527500640313) (lf 1884214))) (node (node (lf 1812062219) (lf 15906218125) (lf 5973385237) (lf 3522881)) (node (lf 3691175943) (lf 7852204085) (lf 14832738461) (lf 3408255)) (node (lf 10805813397) (lf 11806492703664302850080) (lf 15906726093) (lf 128653464518686)) (node (lf 1482925) (lf 7315628109) (lf 16376496348) (lf 12885450816))) (node (node (lf 25839664226315) (lf 62125695688749) (lf 188022394601494) (lf 3359063)) (node (lf 7969822186296669536392) (lf 35737953558553) (lf 827491) (lf 15436218384)) (node (lf 10738720922) (lf 125358554317000) (lf 132506990739632) (lf 1876003)) (node (lf 3288670247) (lf 1504246261309063182) (lf 3449251) (lf 15369617486))) (node (node (lf 936845490254913676) (lf 132503030849705) (lf 136903761928345) (lf 3490145)) (node (lf 50031738707987) (lf 1531963) (lf 66528037642313) (lf 15436283928)) (node (lf 4362346525) (lf 14027399367) (lf 2007157) (lf 113261375242286)) (node (lf 58827026571307) (lf 7583965257) (lf 3522847) (lf 15705350250))))) (node (node (node (node (node (lf 1204359) (lf 16643981413) (lf 1204359) (lf 1204359)) (lf 58827831861259) (lf 132505178595529) (lf 3309861)) (node (lf 3422773267) (lf 132504104607917) (lf 51133398212635) (lf 3342691)) (node (lf 102815008792731) (lf 1414162721943142426) (lf 132506789404841) (lf 86871887822876)) (node (lf 88521357631641) (lf 15638143177) (lf 16443662549) (lf 128654538260526))) (node (node (lf 13356032135) (lf 7315234859) (lf 120410819158163) (lf 3522871)) (node (lf 30238247673875) (lf 92487031301390908245950482) (lf 6241869901) (lf 3309941)) (node (lf 8043618172539944263826) (lf 1581229) (lf 129758144512170) (lf 10940039198)) (node (lf 1368227) (lf 129206509461643) (lf 16712114409) (lf 105565599039546))) (node (node (lf 10403029131) (lf 25841409253391) (lf 14295916693) (lf 3293509)) (node (lf 83573018345606) (lf 16443154581) (lf 1585317652275527712) (lf 83572547584016)) (node (lf 18144022454287) (lf 614467) (lf 1974385) (lf 11678277678)) (node (lf 30239724216359) (lf 14832771277) (lf 8657969217) (lf 15436611648))) (node (node (lf 43432789794827) (lf 62125695688721) (lf 8120901717) (lf 3359067)) (node (lf 17044376608779) (lf 66524816023605) (lf 1908965) (lf 85772107743256)) (node (lf 35736342749213) (lf 127007486189767) (lf 64329148555347) (lf 15704809578)) (node (lf 11879653543) (lf 114363102478534) (lf 3244303) (lf 136353267253326)))) (node (node (node (node (lf 1335443) (lf 16242229362) (lf 1335443) (lf 1335443)) (lf 129204361732267) (lf 132505178546321) (lf 3244331)) (node (lf 10403111059) (lf 132503030800529) (lf 1558296054712582170) (lf 3391851)) (node (lf 102814874558603) (lf 12953542837) (lf 136904835670185) (lf 102265050841116)) (node (lf 106113677910169) (lf 50033081294923) (lf 2040051) (lf 12482723894))) (node (node (lf 92919001391241) (lf 1417387) (lf 133055538421906) (lf 3473723)) (node (lf 3691192343) (lf 133603213598867) (lf 12839352759550854397980) (lf 3424633)) (node (lf 51129505521691) (lf 864793395117523100) (lf 62129722712141) (lf 105563719991326)) (node (lf 10773348927599370633250) (lf 1053962173263995018) (lf 16712016057) (lf 12483076154))) (node (node (lf 13624500363) (lf 1360112928808026126) (lf 16443482325) (lf 3244363)) (node (lf 84628054252200188107210772) (lf 1396146674501828630) (lf 1859683) (lf 95667175669776)) (node (lf 1288047087694594062) (lf 11953940565911115726914) (lf 13577380161132188794928) (lf 12483584058)) (node (lf 96218610196615) (lf 15906480269) (lf 3195139) (lf 136352327729216))) (node (node (lf 81605370723237347941498886) (lf 62126769446953) (lf 8120901657) (lf 3539291)) (node (lf 32437539397643) (lf 136902151184565) (lf 15638257863) (lf 10200989720)) (node (lf 2214846481) (lf 126457260597382) (lf 1666395641519816754) (lf 16241680498)) (node (lf 15637815465) (lf 1712209) (lf 3490073) (lf 128657491050586)))) (node (node (node (node (lf 2617368583) (lf 136355146301546) (lf 2617368583) (lf 2617368583)) (lf 129205167055019) (lf 6107603027) (lf 3522863)) (node (lf 14161436819) (lf 1466419) (lf 120410684874907) (lf 3285391)) (node (lf 120407194820755) (lf 12550840477) (lf 1630362445917470794) (lf 10469810204)) (node (lf 106113677893777) (lf 99739700883462732043010058) (lf 2039929) (lf 14630469686))) (node (node (lf 756688309946753158) (lf 15906250925) (lf 7852433491) (lf 3375425)) (node (lf 30238650327047) (lf 3825639475) (lf 121510733389981) (lf 3416479)) (node (lf 10478164982626875817996) (lf 1441222253865271328) (lf 13429734148748914294828) (lf 10604027934)) (node (lf 1417385) (lf 7315497035) (lf 2007277) (lf 131953878499386))) (node (node (lf 918828891648401546) (lf 11745444006) (lf 5973270551) (lf 3490127)) (node (lf 6789122479188201341064) (lf 35737953558581) (lf 1053968771944571042) (lf 113259361976336)) (node (lf 87971601793174) (lf 1745101) (lf 132507057660081) (lf 13825761358)) (node (lf 1035920284480454790) (lf 44535523106831) (lf 3326211) (lf 16643981379))) (node (node (lf 114910844690577) (lf 132503030849709) (lf 5973286937) (lf 3318163)) (node (lf 32437673615371) (lf 136902151184537) (lf 15503777959) (lf 119856968712216)) (node (lf 2214830105) (lf 5973352521) (lf 16443662547) (lf 102266258800686)) (node (lf 8560118009301034123400) (lf 7583965263) (lf 3408159) (lf 1884261)))) (node (node (node (lf 10134560903) (lf 8633859947400709554314) (lf 6107586579) (lf 3359031)) (node (lf 99516339658901) (lf 32439284424723) (lf 990912328639266970) (lf 3359091)) (node (lf 120409073868947) (lf 1532061) (lf 130307900334283) (lf 131951865233436)) (node (lf 319523) (lf 129206509478091) (lf 13872528070710125199448) (lf 15704342582))) (node (node (lf 2885804043) (lf 1433647) (lf 7852499029) (lf 3547567)) (node (lf 84022336846697872777953286) (lf 1482931) (lf 995415378645057692) (lf 3441023)) (node (lf 14832378013) (lf 12953526449) (lf 15906726061) (lf 131951999451166)) (node (lf 1876141) (lf 14027432139) (lf 3129472) (lf 113262583201856))) (node (node (lf 25840603766799) (lf 35737416622121) (lf 188022394503190) (lf 3408215)) (node (lf 7969822190145161576584) (lf 66524816023607) (lf 860261) (lf 128652524994576)) (node (lf 10738720918) (lf 1630279) (lf 132506990543024) (lf 1876131)) (node (lf 3825541159) (lf 1504246261309030414) (lf 3482023) (lf 15436726350))) (node (node (lf 936845490254913672) (lf 106114751783057) (lf 136354006204616) (lf 3514795)) (node (lf 50031738707979) (lf 32439015923739) (lf 66528037642281) (lf 128653061865496)) (node (lf 35736342700049) (lf 14564270279) (lf 66528306159701) (lf 119858445107246)) (node (lf 58827831877675) (lf 5436416017) (lf 3178789) (lf 16107044965))))) (node (node (node (node (node (lf 1335431) (lf 16644874360) (lf 1335431) (lf 1335431)) (lf 90068884478223274941366282) (lf 114912858284177) (lf 3326245)) (node (lf 5570256915) (lf 132503030833297) (lf 50033349713947) (lf 3178857)) (node (lf 120407194837147) (lf 12550824107) (lf 136905372803273) (lf 10940022812)) (node (lf 88521357631633) (lf 14564270217) (lf 16712114389) (lf 131953073193006))) (node (node (lf 84122371432583) (lf 3288702989) (lf 133605361344659) (lf 3359035)) (node (lf 30238650343447) (lf 92487031319405306755432466) (lf 6241869853) (lf 3342709)) (node (lf 8043618172539944263818) (lf 1581213) (lf 129758144315562) (lf 95668115193886)) (node (lf 1400995) (lf 129207314768011) (lf 16712114393) (lf 12482797626))) (node (node (lf 13624254603) (lf 1360113478899417126) (lf 14832836821) (lf 3342661)) (node (lf 86871620378758) (lf 31339772796967) (lf 1585337443753328672) (lf 85771570872336)) (node (lf 18144022421519) (lf 680003) (lf 62129454063665) (lf 442403)) (node (lf 30239724199943) (lf 15906513101) (lf 1056833) (lf 128655746220096))) (node (node (lf 25840603750407) (lf 35737416605713) (lf 729161) (lf 3391835)) (node (lf 32437673631771) (lf 66524816023593) (lf 1941733) (lf 86871619387416)) (node (lf 2214846493) (lf 113812943986823) (lf 64329148555315) (lf 16107044899)) (node (lf 12416524455) (lf 13960339658) (lf 3490065) (lf 14630559834)))) (node (node (node (node (lf 89070240874630) (lf 16644882552) (lf 89070240874630) (lf 89070240874630)) (lf 102815948431499) (lf 941365585509941392) (lf 3408175)) (node (lf 12013723795) (lf 132504104607889) (lf 1558295504352788506) (lf 3457387)) (node (lf 120407060603019) (lf 12953542829) (lf 9150634525732254580904) (lf 105563585773596)) (node (lf 106113677910161) (lf 58829979639883) (lf 2040039) (lf 12885426230))) (node (node (lf 110511187435657) (lf 11611234445) (lf 1744981) (lf 3506491)) (node (lf 30238650327059) (lf 1089973376486105250) (lf 14832853205) (lf 3449251)) (node (lf 51129237069845) (lf 1581121) (lf 62129722712109) (lf 10603749406)) (node (lf 1384611) (lf 1679437) (lf 136905641238745) (lf 15369453626))) (node (node (lf 86321394720907) (lf 96768768688294) (lf 14832803989) (lf 3293515)) (node (lf 84628054252200188107210760) (lf 1396146674501730326) (lf 13060772240729089523746) (lf 9664118800)) (node (lf 1288047087694561294) (lf 1679561) (lf 13577380161131920359472) (lf 12885426211)) (node (lf 127005338443943) (lf 1695823) (lf 3227907) (lf 1876035))) (node (node (lf 44533509398543) (lf 62126769446929) (lf 8120901717) (lf 3244381)) (node (lf 50031738724379) (lf 136901614280857) (lf 15638257831) (lf 102264782405656)) (node (lf 4362346527) (lf 1646665) (lf 1666395641519685682) (lf 16643981347)) (node (lf 12416524425) (lf 5436465229) (lf 3244315) (lf 131956025983066)))) (node (node (node (node (lf 4764852231) (lf 133057014022256) (lf 4764852231) (lf 4764852231)) (lf 129204361715851) (lf 7718215763) (lf 3211569)) (node (lf 7748434236364146507923) (lf 32439284441139) (lf 120960977617098) (lf 3375473)) (node (lf 102815008776331) (lf 1532085) (lf 1630362445917470762) (lf 15369207836)) (node (lf 106113677861009) (lf 99740291179273090748661770) (lf 66528306077753) (lf 827446))) (node (node (lf 900803498022609030) (lf 1417357) (lf 6241853525) (lf 3440961)) (node (lf 2080563207) (lf 7852171315) (lf 14832853149) (lf 3359103)) (node (lf 10805813403) (lf 1441222253865205792) (lf 16175177963) (lf 15369224222)) (node (lf 1482921) (lf 6241787981) (lf 2007261) (lf 133053390143546))) (node (node (lf 918828892453707914) (lf 1450033) (lf 5570617367) (lf 3277139)) (node (lf 7969714099905612644488) (lf 66524279136309) (lf 1089997568963535010) (lf 119856431841296)) (node (lf 87971601793174) (lf 1876173) (lf 132506789224625) (lf 14630469667)) (node (lf 1035923583015338118) (lf 43435743043599) (lf 3350935) (lf 119860592590926))) (node (node (lf 792721505079361672) (lf 106114751783081) (lf 8120901657) (lf 3375457)) (node (lf 50029859659787) (lf 136901614182553) (lf 1044962122311188646) (lf 10201374744)) (node (lf 35736342732817) (lf 7047094345) (lf 134706483716307) (lf 105564793733166)) (node (lf 1400875) (lf 5436465169) (lf 3440927) (lf 1884389)))) (node (node (node (lf 13355786375) (lf 8633913990596238000266) (lf 7718199315) (lf 3408183)) (node (lf 117108525703317) (lf 63225878470707) (lf 120410617757850) (lf 3391859)) (node (lf 120409073868939) (lf 12953493661) (lf 130307900137643) (lf 133051376877596)) (node (lf 352291) (lf 129207314784459) (lf 13872528070710125199416) (lf 16107044918))) (node (node (lf 5033287691) (lf 26941189349415) (lf 14564368595) (lf 3178821)) (node (lf 87421443301523) (lf 1515701) (lf 6241853473) (lf 3473791)) (node (lf 8117288054694580748428) (lf 12953460897) (lf 16175177933) (lf 133051511095326)) (node (lf 1876149) (lf 14832738507) (lf 1056889) (lf 119859653066816))) (node (node (lf 43432789811215) (lf 62125695688745) (lf 188021991850006) (lf 3424599)) (node (lf 7969822190145161560200) (lf 66524279136297) (lf 893029) (lf 131951059927056)) (node (lf 10671571094) (lf 5302198343) (lf 132506722107568) (lf 1884195)) (node (lf 3825606697) (lf 1504245711217672206) (lf 3514795) (lf 128656685744206))) (node (node (lf 7674638256168252833928) (lf 132504104607919) (lf 119311240331416) (lf 3539297)) (node (lf 85232590831888008332066826) (lf 172627285393450) (lf 13282160193960214593576) (lf 131951596797976)) (node (lf 2214797329) (lf 15638012103) (lf 66528306159669) (lf 11677769774)) (node (lf 32438747488267) (lf 7583965201) (lf 3195173) (lf 16108003440))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x996132826f0eed 0x99436682630da5 0x20761fa83d884cb 0xf9a40fc38106b5) (w 0x17ca410c3eb06f6 0x1abc30845f38d72 0x208e35c86348c23 0x18ea412c0f90295)) (q (w 0x1abc356463b8bc2 0x19e2414c637104f 0x1ab6356882b8d5e 0x1ec2416c16f0995) (w 0x19da417c7eb01f2 0x1adc2de48318be6 0x1ae433b45e38bc6 0x20d635c86b69067))) (q (q (w 0x132c41bc5bd0cee 0x189e35c86269073 0x20ee40583ff0db5 0x20f639e83ff0d91) (w 0x6b432286750c09 0x1aaa420c34d107f 0x210e2de8835906a 0xd6a422c3a1092d)) (q (w 0x17ea423c403080e 0x1aa434848498bc2 0x14ce1a685330c86 0x9522f3c67d0bcd) (w 0x98c19c484b842a 0x1fbc253871c909b 0x214636085bc909f 0x214e2de85e10d85)))) (q (q (q (w 0x3040ae45fb8bf6 0xffc0bf84ca90ab 0x216607c814c90af 0x804124485b82de) (w 0x217e234883890bb 0x584430c4690995 0x153e2cd854e90c7 0x19dc34b83390996)) (q (w 0xab400748658c6a 0x1ac430c48678352 0xa960d682a50bfa 0x143a30cc2dd0595) (w 0x18d2434c37f09e2 0x14dc2ac486b8c4e 0xc9c18e87a490db 0x19ee33e867a90df))) (q (q (w 0x21ce26488718c72 0x1952329c69b0ca5 0x176c31046558cfa 0x42c087800e8bb7) (w 0x199635c866490eb 0x177c31748778cee 0x21ee35a862890f3 0x21e433545f58bea)) (q (w 0x1d3443a87aa90f3 0x1d663ac800e90eb 0x21d40888109021a 0x21ce439833690eb) (w 0x3a3a8c751001d 0x404081874d8e9a 0x1af635e85bc90fb 0x126a429c8530c49))))) (q (q (q (q (w 0x184a43fc4b30736 0x2409246138bba 0x1d740074125824e 0x187635c861c824f) (w 0x16ea3aec5df0c45 0x197a440c4e709d2 0x22162fb88838d5e 0x1ae432d488788ba)) (q (w 0x17de2ed85f68cb7 0x18523a4c749001d 0x82c12846158bc2 0x222e259835a9113) (w 0x19da446c4690f45 0x177c2fc488f8cb6 0x17e608b815a8bbf 0x181a448c63f0699))) (q (q (w 0x20fa2ebc1ad0bae 0x126215cc34d0572 0x2fc0ac46078122 0x57a449c113107f) (w 0x44c3ac48958236 0x199a44bc11b022e 0x226632e86678d6a 0x1f3244dc5bf0e81)) (q (w 0x1e8a44ec5c70b7e 0x1844310489f8b7e 0x18861d184968c23 0x1ada450c41b0fd5) (w 0x208e2de83371046 0x228e3df841b0f95 0x3a3a2c745001d 0x16fc40747558eaa)))) (q (q (q (w 0x156c1c1850e914b 0x39c38c48a78aba 0x1b02454c7b10e72 0x17ec0a746c18cfa) (w 0x170c2df88189157 0xe041c2855e915b 0x17762ee8698915f 0xe2234cc4690f15)) (q (w 0xfa21c4c4050a06 0x80418148b186d6 0x22d613083389167 0x18ac350c6af0d41) (w 0x1a7635c869c8c57 0x6140ac46b98c6a 0x127c1df83aa916f 0x60c36448b98932))) (q (q (w 0x22f61f683e89177 0x872308c6110499 0x1ac42e448bf845a 0x6b400085fd1183) (w 0x7ee0fd82031187 0x1a7a101c57d0b41 0x804126469f8d6a 0x231e22580a0918b)) (q (w 0x232640a82dd0f8d 0x17262e585c90001 0x3122e5c37b06d9 0x56a465c0030012) (w 0x57a466c1070312 0x8c1f448cf9196 0x454303815e91a3 0xfac2e583e68c0f)))))) (q (q (q (q (q (w 0x234e115821e8b97 0x183e31486b50c1d 0x234e12a88d304a5 0x23560d281a704a9) (w 0xb7438148d391a6 0x21ac18148d785b6 0x1ee4100878a91b3 0x1dcc16e877691b7)) (q (w 0x237e08d849891bb 0x18c2470c40506b5 0x138c26b45e18bc2 0x12c29446318356) (w 0xe841f548e38092 0x15741c1840e91cb 0xb7419c48e78ab6 0x23ae29b852491d3))) (q (q (w 0x16ea476c57b0b75 0xb7439648ef8a6e 0x23ce14f857091e3 0x135a47ac04902b5) (w 0x222a26bc58f0b1a 0x23de24b888b895e 0x126247cc09102b1 0x1a6c34748fb823a)) (q (w 0x16ea34dc62d0d1f 0x8cc12848fd8586 0x79412848ff845a 0x79401081d49203) (w 0x952481c25104aa 0x241e46989058092 0x1d12484c29f0601 0x1462485c00f11aa)))) (q (q (q (w 0x1a6c181490d8402 0x1a3234dc2010a32 0x110c215468d8d6a 0x243e20283e88d6b) (w 0x94a488c5550a85 0x18a4181491384f2 0x178417f45d98bb2 0x245628185588c53)) (q (w 0xc2a48bc1c309ed 0x95c2af49198236 0x24761d0849e9237 0x247e3c382610dbd) (w 0x247a490c23d04c6 0xb843e6491f84ca 0x2496010815e9247 0xd6a493c49502bd))) (q (q (w 0x7b42874929888e 0x1f32495c5590aba 0x11b42d0492d8b1e 0x24c610b8254925f) (w 0x3a499c68f0a31 0xafc1a046e98dd2 0x4460863e926b 0xa74461463f869a)) (q (w 0x6bc00748c1852e 0x24de22485ba835f 0x135249cc43f092d 0xc41ad44d589c6) (w 0xffc26540318372 0x12cc1cf849a9277 0x24fe1d083e2927b 0x131a4a0c05d0d9d))))) (q (q (q (q (w 0xefc24c49439062 0x2a40a54945893e 0x16f441a85a0928f 0x252641b84c6906b) (w 0x12244a5c6670d75 0xe4431f494d8b7a 0x17d4181438d871a 0x125c02583aa8beb)) (q (w 0x17dc0a7494f8932 0xbf42b84951859a 0x148418549538a36 0x255e145855a92ab) (w 0x157a4acc5010abd 0x168c12b895b89f2 0x132a4aec2e90672 0x39c0a5495f9062))) (q (q (w 0x2406480825492c3 0x131a4b1c04b07cd 0x19424b2c48b10ee 0x41cb85d50c66) (w 0x14ee29d8522872f 0x62c0ae4651873a 0x25a6083815a92cf 0x552429c8530599)) (q (w 0x1d74330496b8316 0x25b62fd814a8ebb 0x1dda2fbc5f70599 0x20ac263496f851e) (w 0x257c0a5465f8cbe 0x257e1fa85489057 0x221e05c88870295 0xd024b8c3f30995)))) (q (q (q (w 0x1b0433049738512 0x25d622e86c18b7a 0x16f24bbc5fb1049 0xc7438446bb8d76) (w 0x28c06c4979894e 0x191c1a6497b8dd6 0x25f60b081588c8f 0x1ade35b88330985)) (q (w 0x25d2330c67d0cc1 0x178436148338172 0x26062de830512ff 0x18924c1c1590e4d) (w 0xb8442946258c7a 0xfb41f1463d815a 0x15c03d498586ba 0x26260f88340930f))) (q (q (w 0xb424c5c28b0abe 0x2e40a5498d8c4a 0x19e4441845a931f 0x190e321834c9323) (w 0x12324c9c5910f05 0x223c261499581f2 0x19141a6499788ba 0x266625085ba8c8b)) (q (w 0x1dda35bc6b70b79 0x19f4335499b866e 0x25fe4bf85bc8cd7 0x16ea4cec0b90599) (w 0x1341d4499f895e 0xc024d0c5250a46 0x2e43b9497f92fe 0x269641b84c89347))))))) (q (q (q (q (q (q (w 0x252e2de894b0915 0x13524d3c2db0671 0x6940eb44d58356 0x162e274858a83af) (w 0xac226cc1ab09b1 0x69c10d42b18352 0x87e0d3821e8437 0x75210ec1a70439)) (q (w 0x139443441d5834a 0xabe0d482ae90d3 0x14422a1c4e70a85 0x1394287451189ca) (w 0x247e197891e8a1f 0x81a26bc1ab09ad 0x137427f4207833e 0x1606270858089ff))) (q (q (w 0xe62416c5c71059 0xd141ca4399868a 0x160e2708582872b 0x14d2153c1a1054d) (w 0xd1c210453589be 0x72e0ce81ca8843 0xd8a0e4c19d0391 0x68c26843638686)) (q (w 0x133e0d184ce89a3 0x24421c4c3650711 0x170c42b491189ce 0x235646a890290af) (w 0xa92481c5c31275 0xd141cb42a58342 0x7ee0cf81fa872f 0x22fa1a2c3450719)))) (q (q (q (w 0x1704432438d834e 0x174e2e9800090cb 0x22eac5d50001 0x173c00045cd8b9a) (w 0x62e880008b9f 0x6b22e8c5fd0359 0x18040d645fd8bfe 0x180630181ac8bff)) (q (w 0xd320d6c6050359 0x1b0c2de434d8c82 0x16f635f85bc8c07 0x17b22f5c6af0bd5) (w 0x19f42f845ed8cfa 0x181635886808be3 0x17a2320c6b10c91 0x1acc2e645e98d62))) (q (q (w 0x17f635985fc8b9b 0x173a1a6c6b30699 0x1aa42ff45cf8d52 0x190e35486428bff) (w 0x1802000c6950001 0x19d432746018d2a 0x174e33a85d28c93 0x1752322c6750c89)) (q (w 0x69400745d58c66 0x6ce0d9800e834b 0x3a0d5c1ab001d 0x6a400741a7834e) (w 0x6c60d8800e8353 0x3a319c725001d 0x1db4007464f8ec2 0x19f63b4800e8ceb))))) (q (q (q (q (w 0x3a340c707001d 0x1d9400746958ee2 0x3e365800e8d53 0x702003c0070381) (w 0x340e0400b8016 0x7061a484d0801b 0x702267c349099d 0x136c26741c189b6)) (q (w 0x134627184d8899f 0x244226cc1e910d1 0x16fc43146af878e 0x1ace01281a48d63) (w 0x1afe00580070351 0xc2a361c3cb0ab9 0x24049838d871a 0x1c1e2f186348d97))) (q (q (w 0xf9a30dc5d30c35 0x3a44c747258736 0x1d9611c85428ec3 0x53c05b80b10ba9) (w 0x1db6011815c8ed3 0x1dc61b0835f0c7d 0xce2431c5d50d09 0x20a42d148698e0e)) (q (w 0x156412b84f90672 0x1c3a248bf8aba 0x20d2488c00b001a 0x14094493b85c2) (w 0x251e07489469353 0x26ae07084130931 0xfa24d6c7070669 0x26c600189af86da)))) (q (q (q (w 0x116a4d9c3e7075a 0xec24749b5815a 0x175434549b787b6 0x26ee29b89a09373) (w 0x17f62fe868909fd 0x572431c863099d 0x4543a249bd8146 0x192c1b149bf8232)) (q (w 0x1d942dd49c18baa 0x126a4e1c5870ecb 0x161c2dd49c581c2 0x16ec161858a938f) (w 0x27261df85228b17 0x146c28a82250a69 0x24463c08910844b 0x17524e5c9930f11))) (q (q (w 0x123c02089cd8102 0x17524e7c38f0a32 0x191a1a2c345136e 0xd7c1b084a5139e) (w 0x1a3422c845b0912 0x1af435d88830cce 0xd6c3c2842f071e 0x1e04295853f0a6e)) (q (w 0x1e063a187790efe 0xb4c174897b08b5 0x1ddc35e88351106 0x23b43848451064e) (w 0x128425389990b16 0x1e2c20d87810ac6 0xe3c4a648ed8ef6 0x25ee1fa86b6929b)))))) (q (q (q (q (q (w 0x20d42ce81e309fd 0x1af4413856503c7 0x1a243488225136f 0x253420c834d0c86) (w 0x89635d868d071e 0x191c3b980b30689 0x116422d835f06c2 0x1de43bf83f50836)) (q (w 0x220c25184a50e86 0x195435d86670d7a 0x23b43c3434590a2 0x168a1a2c77b068a) (w 0x156414784f911ba 0x1b343c285370aba 0xfcc1f783f7044a 0x209c33d84c307da))) (q (q (w 0x1de43bf86bd10a2 0x10663c5897b0f0e 0x1df43bd89cb068a 0x237419a8776868b) (w 0x129c384878b064e 0x1a4625f86030c76 0x23b625c84bb06b5 0x1c244e8c3270eed)) (q (w 0xd04178891093a7 0x1a641a249d58642 0x1e1c230897a868b 0x1a4e2eb869293af) (w 0x1dcc26788f30ee9 0x191c4e7868312f2 0x116c27d83610c8a 0x1dfc2a4841b08b2)))) (q (q (q (w 0xfd423087430ef2 0x19ac33084a3094a 0x1a3435e86a110a2 0x1e2c2de85dd0d76) (w 0x162a479c77b0f0e 0x23cc29589990892 0x11f2479c4a10ac6 0x23cc4e5497986aa)) (q (w 0x1062479c77b13ae 0xca4384441988c2 0xa3c488877702f6 0x1b342ae828d050e) (w 0x19ec26183ed07ee 0x24da4ccc8511292 0xa1c4884937888e 0x24dc23e49d7851a))) (q (q (w 0x1dec20c89ca88fb 0x1e0220cc77d068a 0x24dc2c547818836 0x11842b1878113b3) (w 0x23cc20c84a11396 0xd163be877b068a 0x130c1f983ef0449 0x10660c08334844b)) (q (w 0x15fc3c0c41b0ad5 0x191434181ad099e 0x153427e84fb04d2 0x1af435083f50a92) (w 0x128c25285bd0bba 0x1d1608087448a93 0x23ce24083cf0689 0x6443bb826510c9))))) (q (q (q (q (w 0x11dc38486eb0326 0x58426484cb094e 0x277634c897a93b7 0x15244e849df8d22) (w 0xd442b1858b0a56 0x214433d89db11e6 0x1c2425083f50bc6 0x1d0c3c589dd094e)) (q (w 0x27322a4c77f0ef2 0x106c22d848f0076 0xe3c40e83db002e 0x128c32389df0a92) (w 0x23cc1b789dd094a 0x1984335867b13b6 0xfd442885e30caa 0x1e2c3a187790efe))) (q (q (w 0x207629b89988a93 0x1a6440e82250f09 0x1de43bf88510cf6 0x8962a487870f16) (w 0x20760c0817513a5 0x162a348c6910449 0x25744b748f386a2 0x273c3c2496f8aba)) (q (w 0x1d0c3bc852b0a6e 0x6444b786ea9333 0x132c1f683f70d9a 0x2664479834502c2) (w 0x11641b0835f0c8e 0x209c346841b08b6 0x1984335867b0c76 0x214430186bd0d76)))) (q (q (q (w 0x12041e787790efe 0x1294250878b0ac6 0x89425387090946 0x89634885490f0e) (w 0xd1617882eb1221 0x15262ae83830ab5 0xf7a348c28f0abd 0x23ce1b0845d0026)) (q (w 0x1602112c2251395 0x25be2ce85a30576 0x1e124ccc5910f11 0x273629585370a32) (w 0x273e29b853f129d 0x15642ad89d7081d 0x13e42c5835106aa 0x16ec2bd82c30b3a))) (q (q (w 0x4c2ea49d38f16 0x275e1ee83d9007e 0x266a4edc56313a5 0x145a4cdc257051e) (w 0x9c411182ff0ace 0x1dd43bb833705ce 0x168c48883170642 0x157c27c85050b3a)) (q (w 0x1dfc1a686171336 0x9c636685450ef2 0x116c164c2c90ee5 0x15f421982030ade) (w 0x1e144e582710c2f 0x18ec3c185410a6e 0x1a8444186030bc2 0x1aec34686bd104e)))))))) (q (q (q (q (q (q (q (w 0xfdc26083ed0a56 0x1a643c583f307de 0x1306059877284e3 0x1ddc366828f13a9) (w 0x1bac0b0817b02f2 0x107c4eb499b903a 0x190c1af845908ba 0x19ce256866f0ce6)) (q (w 0x1de43bf89cb0c2e 0x209c35088830e86 0x15044cd86550d7a 0x185e428867b0996) (w 0x26de20f89b9136d 0x51c393810702ad 0x26dc22d80a3028f 0x273428a803d1396))) (q (q (w 0xd2c1d983db11e6 0x1e144cd87090c2e 0x1d0c3bc85410a6e 0x1af444185450efa) (w 0x14ac32a86bb0d1a 0x214433d84cb02c2 0x1a64112878b04e2 0x55e1e083aa807b)) (q (w 0x51e0518161028d 0x12841e789db1395 0xf435e88270d32 0xc841448910807b) (w 0x1b34138c3250682 0x5840bd81790eee 0x153419889d08c2f 0x185c38486730776)))) (q (q (q (w 0x1d0c3bc877f05a6 0x8841a2433187ea 0x185c0d687770dd6 0x19cc322817b02ea) (w 0x19ce3a187790efe 0x116c2b482cd0ee5 0xecc38483db028e 0x13ec33941478956)) (q (w 0x168c2bf84fd028e 0x18943be8331106a 0x1af441388830c06 0x132c2de85dd0caa) (w 0x26641fa88510cf6 0x1e2c34c803d0f0e 0x19bc256403d844a 0xf43c141478c86))) (q (q (w 0xb26164856e807b 0x116c3c188351332 0x1a8401e8433087a 0x1e2c34c86bd1106) (w 0x1ddc1a286ea807b 0xcc60bd81750c2e 0x1754102831d0ee9 0x1d0c3bc877f0c8e)) (q (w 0x15f41648202840b 0xf4428c84c1040a 0x104c22c845b06c2 0x1e144cd894f0e12) (w 0x14ac29b85410a7e 0x130c1f983ef13a6 0x1a84413868d0cf6 0x1aec42889491106))))) (q (q (q (q (w 0x1df43c583cf0d7a 0xf44bd8787044a 0xc943bb42058ac6 0x1c244cd82c982f6) (w 0x1df41028949096e 0xf44bd8787044a 0x126a01ec6991396 0x26442634205874e)) (q (w 0x13061f68558844b 0xc2c30bc2bd0561 0xe041c2886c8c87 0x126c049842a870b) (w 0x19ce04a86ca8cdf 0x126a365c38b0935 0x2404987758756 0xd6a3c2c94f0856))) (q (q (w 0x81a25ac4b50962 0xf2103c5ff0c1a 0x56a01ec7830b1e 0x183608385ff830e) (w 0xcc24c8c53f0b75 0x2c422f42c98592 0x14e42914331883e 0x11ec23c835a9333)) (q (w 0x266e17a834088f3 0x207e22383c5103d 0x1e0a337c66f092d 0xe7c29d49b78b1e) (w 0x1af4350856a8a77 0x158614385609373 0x11624e5c3c506b5 0x25a438446c18d82)))) (q (q (q (w 0x5840b581750e4e 0x274621f8844939b 0x28c07081431305 0x19ac0b0845b0916) (w 0x106c42889490cc2 0x274e1cd866e9307 0xe5c325834b06c5 0x6c02180810baa)) (q (w 0x116c22c84890916 0xe5e118821a8697 0x275622684431089 0xd6a4dac46b1369) (w 0xd544e949c39386 0x222c4e3835a93a7 0x5340728768938f 0x8c00f80da93af))) (q (q (w 0xe841f349db86da 0x1c9c466877693bb 0xd8a466c16d0306 0x277e22d84590036) (w 0x11f21a5c41b0695 0x274223ec537070a 0x222c47749d1888e 0xe744cc49d593aa)) (q (w 0x1ab635684c69333 0x244619283211221 0x65c138498b9316 0x9c4178891084e3) (w 0x9a413685d69223 0x278e2b482cc93c3 0x23724f2c0b9029d 0x9c246ec2d304e2)))))) (q (q (q (q (q (w 0xccc3bb4271868a 0x15fc0d6822104e2 0x168432284fd0a8e 0x1b3446e82030b46) (w 0x1bac1ff83f907f6 0x1aac3be89cd0986 0x260c4a486350cee 0x1de43bf87870bc6)) (q (w 0x12c3a242038e86 0x1c9c1f3815b10aa 0x1ddc0bd816f0e12 0x20741f686eb1316) (w 0x20dc26384c302c2 0x1e2401e877b0406 0x80e4db86990f16 0xf9a110c2b50549))) (q (q (w 0xd7436042718716 0x5744d18726854b 0x23821a2c1610146 0x24dc1ad46c18802) (w 0x25e23a1c537070a 0x12c0ad4745869e 0x14144ab477987d6 0xab6156830a8eff)) (q (w 0x80a3c3c8430b45 0x19941a542039326 0xd2e26386770cb6 0xfaa40ec35d1179) (w 0x109424c483786d6 0x132c40e84589087 0x178c42886770cc2 0x1e2420d803d0ef6)))) (q (q (q (w 0x14fc2c548dd8efa 0x26dc34c48e186aa 0x163c34c48dd91ba 0x24de1f688388d33) (w 0x1c9c4df836b07d2 0x3843b985fb131e 0x80c25084130932 0x237646e803d0ef6)) (q (w 0xa9401e83e90ef5 0x1e0c34c893711ba 0x151c19c403d9326 0x209c31a84cb0b46) (w 0x214435e85e30cf6 0x1a6620d845a854b 0x106c22c4345868a 0xf425f83448ef7))) (q (q (w 0x1e2410188510cc2 0x1dda101c9930efa 0x1834393816f1222 0xb2438489cd0dd6) (w 0x1b321a2c03d0406 0xb243848345119a 0x117a01ec03d0406 0xc0a101c4891132)) (q (w 0xdf41f442c990f2 0x16fc4db878a868b 0x1b362f083028c1b 0x156201ec60d0079) (w 0x15621e5c35b0796 0x16be29f85bb0b5e 0x1c2a306c0ef0915 0xae2375c4a7063a))))) (q (q (q (q (w 0x77c11383b90876 0x1d22099c1350266 0xba43d141358202 0xae610a830a844f) (w 0x94a1dcc049034d 0x100c1d6443b84fa 0x7dc128440387d6 0x4d608181348e13)) (q (w 0x1bb210cc2190615 0x1752393c0bf08d6 0x17423bbc0f101ea 0xcd23bec25904ba) (w 0x9740d642e385c6 0xaf4185478384b2 0x3400587488f17 0x129c4b248cd8f32))) (q (q (w 0x233600388cc91bb 0x57a277c4ef049d 0x24de08a8911817e 0x9524b2c43f0851) (w 0x20b24bcc90103aa 0x24c24b4983911e 0xa0412940938936 0x111c21f84989317)) (q (w 0x127c10a83aa9327 0x164a1d5c30b128a 0xeb24a2c4d50af2 0x268e1f483eb077a) (w 0x26de08b81130e91 0x14a429283c10751 0x23363cc88cc8753 0xa244dfc2f10681)))) (q (q (q (w 0x279e18f88cc939b 0x21424f4c58f1119 0xc8c4f349eb8b8e 0x27b627a81d493cf) (w 0x7524f7c0230189 0x63c1a049f183d2 0x27d60e7824e93e7 0x1524fbc2330ab9)) (q (w 0x233202ac13f046e 0xd6a4fcc2eb05e2 0x27f643f89fb86ca 0x12624ffc1790e09) (w 0x9d44534a019116 0x18541244a03836a 0x281e1de840e940b 0x272a047c08f0351))) (q (q (w 0x272e24f849b0882 0x6d410f4a0986f6 0x282e469897903aa 0x952506c2130c85) (w 0xcda507c1a7034a 0x183c17f417782ee 0x14a41cb85228c1f 0xfac50483e6872f)) (q (w 0x284608c815a9413 0x15ba509c4130ae1 0xa7c2b7462b8c56 0x285e34f856e942b) (w 0xb2a50cc615048d 0x98c4d34a1b853e 0xd2426d88c2934f 0x183e307824c9187))))))) (q (q (q (q (q (q (w 0x57a50ec3ff102d 0x10aa50fc1150122 0xd9c4874a218882 0xd6c2118a0086cf) (w 0x256e1f6895a921f 0xdb2511c37f06d9 0x141c2ac4a2586fa 0x14941e08528944f)) (q (w 0x28ae03588aa9453 0x1b4a516c0b908b5 0x1c42517c72d02da 0x28c63d4873101ce) (w 0x1ed439e80e70e39 0x254605c89509467 0x257a51ac3f507b5 0x18a4301495f8b86))) (q (q (w 0x1ef4035872c8c53 0x1b8413e87ca946f 0x2c00386749473 0x9cc0034a3b9006) (w 0x1c3a64a3d84ee 0x20fa51fc7af0016 0x6941274a41822a 0x290e0058007034e)) (q (w 0x290a51fc00d147d 0x2c3194a43801a 0x1cdc0068737000e 0x291e0068750948b) (w 0x1f0c1048213000e 0x1c0058a469493 0x44c0af4a478f86 0x1ab42d04a4b817e)))) (q (q (q (w 0x44c08b87508d5b 0x7ac0f3824e949b 0x29462208428949f 0x234a529c2390b75) (w 0x280a52ac255041a 0x14f42924a038a82 0xffc3f0453d841a 0x11dc3724a5787ee)) (q (w 0x11dc37a4a598e42 0x129c3864a5b8fe6 0x297e253870a94bb 0x702530c5370ab5) (w 0xe3c1ec41c18d0a 0x2996024821e94c7 0x57a527c15b149e 0x197c34c4a67811e))) (q (q (w 0x29a62c8879a8cbf 0x1dc03e83c900ad 0x37446380d480ef 0x94a014c0c10052) (w 0x8541d440dd83ce 0x231e010815c8793 0x22e24a2c5911289 0xd0247cc00911f2)) (q (w 0x74c1294a6b85e6 0x29be010825294db 0x29c613d82751489 0x29ce1d3810f0935) (w 0x132253ac1eb0ab5 0x7ac06e4a7787ea 0xa1c1468a4494f3 0xb0e16188ee94f7))))) (q (q (q (q (w 0x1ce2280c5010ab5 0x171c4d64a7d8b1e 0x255a540c2db14ff 0xafc2d849578b6a) (w 0x16ea542c5891507 0x10240cc4a878aa2 0x2a2e1c787329513 0xd6a546c38f0919)) (q (w 0x44424c4a8f881a 0x251c41884c49523 0x21a2262c46b094e 0x251e0c085c705b6) (w 0x1bb2101c41b0405 0x1442549c7a308da 0x11ac3814a958706 0x11dc3734a9788d2))) (q (q (w 0x45408c81a49533 0x2a7623586f29537 0x1c0254fc46b0df9 0x164439f4aa188d6) (w 0x7b40f482529547 0xd3c1d6882083d3 0x22ee0b788ba954b 0x2a9e14582851199)) (q (w 0x2332554c04700ad 0x37a555c2830512 0x1ac3c94aad813a 0x2ac60bd8872955f) (w 0x2ace23c82ef1559 0x2ad605f80c10e91 0xeb41a7835508fd 0x138c26b4ab79196)))) (q (q (q (w 0x8d611a86ae89af 0x2732357c8bb145d 0x944f648bb832e 0x16162c2899e939b) (w 0x289a35fc00d0d7d 0x3044b3499f880a 0x280e0de8a0293db 0x230a517c3810689)) (q (w 0x170c53b48c38346 0x10662e3841894ef 0xa2262c1630989 0x45447c4029836e) (w 0x2ace0df8ab291f3 0x22fa4bdc5c312f5 0x17044ae48bf8b82 0x30c00280c692bb))) (q (q (w 0x31e0048a0c8187 0xa24d3c5c5134d 0x65c0614029800a 0x17940364a0d831e) (w 0x1ebc51f406d8b9e 0xc00281208bcb 0x2ae62508498947f 0x103a534ca690f41)) (q (w 0xf1e2af855b078e 0x28224d4c0031351 0x13c44f84abb8742 0xfdc38844f1804a) (w 0x8c410f4abd8d8e 0x157255fc51f009a 0x139c2ad4ac18a6e 0x2a941b64ac389ca)))))) (q (q (q (q (q (w 0x1342e54ac59346 0x2b260ba870e958f 0x2912565c04904a1 0x13410d4acd8642) (w 0x234a567c5250a46 0xe844104ad18742 0x283a56ac41115a7 0x28f40058ad7801a)) (q (w 0x1a5256cc27304ee 0x201c003800b001a 0xc1d285ca95b7 0x2b7e1d18a0895bb) (w 0x1792570c38f091d 0xf3402b4ae38642 0x2c00681aa879b 0x692572c4e3000e))) (q (q (w 0x38c2ea4ae7801a 0xa0412840e581ca 0x2bae4f0864695d3 0x2ae2576c46d0d31) (w 0x2a242af4ab98826 0x2bbe13b89f49513 0xf7a166c29f0599 0x1ba2578c8510caa)) (q (w 0x1c37c800b001a 0x18ac18246e98df2 0x126c24b80e10826 0x2c00386a88c57) (w 0x69a579c7fb001a 0x1c4a57ac00d000e 0x1fdc0034af781ce 0x2be619283210b1e)))) (q (q (q (w 0x11fc3bc80c901a9 0xa3c19f840f0072 0xdb405085b10ab2 0xd6427284e71586) (w 0x2c1a984e906ae 0xc842c783270c9e 0x321a9caf9064a 0xc942c783530fee)) (q (w 0x282c0eb43538642 0x14530803703ea 0x49404b41d78012 0x10240c78a0d129e) (w 0xd6c225843f03ae 0x16e42d888af08f2 0x157c15785b50a7e 0xc4c2c6858f0ab6))) (q (q (w 0x29840dc8321064e 0xd4c145850914d6 0x16c423d83c6812f 0x1424535819912ae) (w 0x49619383530516 0x156c2da84790b61 0x664092855f0802 0xa2c53581b9064e)) (q (w 0xfaa092c3530a12 0x666094815f13de 0x6640ebc0030b95 0x12c55b815e8333) (w 0x20220ccc199075a 0x94401e87b10d36 0x12641c5821f01c2 0x10fc0cc84970c42))))) (q (q (q (q (w 0x16e42c785b108fe 0x10142ad852b0b6a 0xc94189855f0802 0x63404b8a61064e) (w 0xa2c2848a6b024a 0x22bc1e3409786a6 0xa2c04b89570b62 0x255a04bc3530a12)) (q (w 0x2022092c3530a12 0x13143f541998b1e 0x2bda1e3c7190df6 0x253c1e3444b81f2) (w 0x16e41f6847f087e 0x157c4578a890a7e 0xc9c2c785b10ab6 0x63c53e819714c2))) (q (q (w 0xa2c2848a6b012e 0x193a04bc12506a6 0x496005800d000e 0xbcc17684e70a82) (w 0x156a1a9c58f012e 0x25c2d68353067a 0xd4e03087e2812f 0xf1e3c682010f39)) (q (w 0x1d6223dc5bf1349 0x1c262c681094e 0x3a310c00b001a 0x1c34dc68102f2) (w 0x1b124abc00b001a 0x20e2505c17902ea 0x87c1284a898b7e 0x3e43824ab78006)))) (q (q (q (w 0x2a43764af781de 0x2c00740a98172 0x4963fb812495f3 0x14623fbc00d1475) (w 0x2bee2958a3b8716 0x157a50cca190c05 0x2e41674afd8812 0x2c06131833695ff)) (q (w 0x13840ee82bb0359 0x285620d8a149607 0x99649082650f91 0x1572490c2dd10d1) (w 0x1232582c537051e 0x17ac33c42c98592 0x2c1e0e682528cf3 0x87a584c2e90831))) (q (q (w 0x11cc4b8422f845e 0x2c2e08285fe92e3 0x14ca41fc101107d 0xe8404945338776) (w 0x2c3e081815a961b 0x1722588c3a307cd 0x1b343014b1381ea 0x2c560b789ac8d9b)) (q (w 0x93a58bc02507d5 0x2d42e4424f8386 0x2c6e2828a609633 0x208a58ec3f915d5) (w 0x2c8612b8b1f8b8e 0x93a591c5491115 0x129c306424f83ee 0x160e21a8582964b))))))))) (q (q (q (q (q (q (q (q (w 0x23ba0aac0a302a9 0xa7c4bf4b278af6 0x2cae0c689be9653 0x2bf2596c4a71349) (w 0x7141654b2f851e 0x5241684b3185be 0x3c45894b33849a 0x2c660578b189627)) (q (w 0x7fc0e381c51181 0x8043144b3583f2 0x2cde2c386c08c53 0x133c2b685830ae1) (w 0x175c30285838d4e 0x15fc2b646a78ba2 0x15fe34181ad099e 0x2ce603380630ba5))) (q (q (w 0x28222c1c6850b05 0x2a3a59dc5290092 0x80417f4a8f8816 0xbfc0428220967b) (w 0x103448a42218606 0x8861108334922b 0x157a29ac6930a69 0xf92281c503081a)) (q (w 0x1a3428d43e58716 0xe3c48646938d76 0x2cfe1388518921b 0xa9a5a0c2dd0e15) (w 0x141457e42a78c36 0xd0c1a3845e8c37 0x2d16129803c9687 0xa9e0d08085054d)))) (q (q (q (w 0x9ae16c826b0671 0x2e42fbc5f7131d 0x2d2616a85d0968f 0x8e611c82330a01) (w 0x1b7a280c4690dc5 0x1b5652b86d507ea 0xffc52bc4691031 0x1f5a5a5c4c9098e)) (q (w 0xa342af4b4d87ee 0x1ca25a7c4090a12 0x89c3764aaf955e 0x248c378422791ae) (w 0x2b4373492391ae 0x98c4114b518152 0x2bd60058af496a7 0x250e3b084a71285))) (q (q (w 0x21023fbc8030fed 0x210623384630956 0x2d5637182dd0d9d 0x2d5e19b833504c2) (w 0x157a5acc2dd1359 0x147c0ab450b8a16 0x1843694157809a 0xa3458d4b5b8f7a)) (q (w 0x22422880a096bb 0x12ac25486468113 0x1ca45ac87408143 0x138426e859c88a3) (w 0x2d7e05c879496b3 0x269433383b10919 0x2be21d8c4a50d76 0x1e3257cc007001a))))) (q (q (q (q (w 0xe406f4b6181f2 0x12c404f813e8073 0x12c646d8814827f 0x236e2e082631241) (w 0xb4230dc28d0c35 0x17145a946118c22 0x5ec0c186c696c7 0xb7423485a296cb)) (q (w 0x2d043904b678b8e 0x1e4c16e87e49683 0x233416e8ada96d3 0x2db616a85d696d7) (w 0x2c003800d0d01 0xcac19485e496df 0x2dce081896a96e3 0x19f25bac17b1045))) (q (q (w 0x2dde0058007001a 0x15c25bcc17b0e21 0x2dd25bdc29f0836 0x104c24e4b758b8e) (w 0x2df620b863e893b 0x1c3a5bfc1670e1d 0x50c2454b81894e 0x1d425c1c41b0d32)) (q (w 0x8ac57a4b85821a 0x1c325c3c1ed0457 0x70c50d4b8982ce 0x204404b88149717) (w 0xc941908ae4971b 0x1b1a5c8c28b171f 0x2b6a5c9c16702da 0x20425cac3250642)))) (q (q (q (w 0x1b225cbc7b50402 0x1caa4ffcb9313fe 0x183a5c9c7a900d6 0x59c4b0460f8402) (w 0x250e0b389429733 0x2e6e37f81810f91 0x2e760b7816b0de1 0x2e7e0b781810dcd)) (q (w 0x3400580070eb1 0x5ac0b386e49743 0x1b9c0ba87049747 0x14dc3bf4ba39746) (w 0x2dde3ff8b76974b 0x2e9e37984770fc9 0x1ee25d4c3f51071 0x2e825d5c7f301f2))) (q (q (w 0x11dc3dc4ba18fd2 0x1b8c23b86c4975b 0x131c2648ba707ee 0x2be636c8af8974f) (w 0x282c372817f0d8d 0x1ba40ba8b6e9417 0x2eb65d686ee975f 0x2ec6144819514d5)) (q (w 0x1c725d9c46b0df5 0x1c5a5dac6ff02ea 0x2ebe5d786e902ea 0x2b3a5dbc3a1072d) (w 0xfdc3704acf8a6e 0x1c5734bb98fc6 0x3e43eb4ae78016 0x53c0a5806b1726)))))) (q (q (q (q (q (w 0x2ef652e87aa9777 0x1c4a5dfc25b0359 0x25ca5e0c961104a 0x69c2944973832e) (w 0x2dbe38b8b6e9787 0x1bba5e2c46b0dfd 0x23d410d4bc788d6 0xd4e1a986e08437)) (q (w 0x22211dc23b0799 0x8f41324089858a 0xb160ce8b0284cb 0x2c3a1e6c31d16e1) (w 0x171442648f5830e 0x229e56188a6909b 0x2cd2299c4df0a65 0x137c29a4b038342))) (q (q (w 0x2ac62e38ab08a6b 0x230258ac5c71629 0x6d452748c18342 0x25c62df8970949f) (w 0x1dd2490c5c11241 0x22e4215844106aa 0x1b5c25386c68eeb 0x8c61188af48d8f)) (q (w 0x1bba46ec0ef11b9 0x1c6a59ac6d102fe 0xc3456d4b7181de 0x1a643f54bc9861e) (w 0x1c6407787ea9797 0x2f3e0738300979b 0x2b6a5e8c1f705fd 0x11a43dc4bd388d2)))) (q (q (q (w 0x2f5e13b834097ab 0x1cca5ecc4a70fe5 0x56a5edcaf70896 0x1341284bdd9536) (w 0x2e745cf872c97bf 0x1e940c086ee97c3 0x2f960c5889297c7 0x2e125f3c4a70cbd)) (q (w 0x1cb40b3870f0212 0x4143404b85949a 0x12841124be98226 0x89624f849b0826) (w 0x2a5bfcb7f0e59 0x2e043df4beb805a 0x5ec0b787049703 0x5bc3984b7f96fe))) (q (q (w 0x12dc24c4bed8f7a 0x1ce25f8c41317df 0x1ef25f9c7c502de 0x2fd63e387bf15c2) (w 0x4245fbc16f0c65 0x1d425fccb7f170a 0xad45754bf797ee 0xec44bf83fb0862)) (q (w 0x2cb459283351292 0x18d42538b7501de 0x2bae428866b0bc6 0x2fee08981170d29) (w 0x15c2383c7071169 0x14625fec1a10346 0x1341f34bff8a56 0x2b3c11688ea9803))))) (q (q (q (q (w 0x30160d4838c9807 0x2b0c591c5b91645 0x302636083e2980f 0x1b5a605c2d31629) (w 0x12c2e54b4d969a 0x45c0bd8be8981b 0x4345fc4b85970a 0x5e43694be996fe)) (q (w 0x1f0a5fccb650e1e 0x2df2607c73702de 0x22240054b7d883e 0x454421488995b2) (w 0x139427385589087 0xe8c4b1849a9823 0x1b7c0be86fe9827 0x305e31d8334982b))) (q (q (w 0x2732102c1190409 0x3066469821f036a 0x306e08981170cf9 0x94260ec21312f1) (w 0xd244314c1f845a 0x248e491878e90c7 0x1ccc398894d0e75 0x308e07c848a9843)) (q (w 0x1efa612c16f0f8d 0x60c36e4c2782de 0x309e61387329853 0x1cb2615cc250e75) (w 0x58e38786f102c6 0x1bf20b4c1690dc9 0x1b0a616c7c70302 0x26242ad43c5878a)))) (q (q (q (w 0x30be47a86a88d87 0x5a210dc22d0435 0xb6c20c416582ca 0x10660c186da82d3) (w 0x1fba535c27714d5 0x492618c7d707ea 0x2ec618f8bb10646 0x1e3a5ebc2f117ad)) (q (w 0x1522619c92310a6 0xfd439e45498a6e 0x98c1994c358e62 0x30e62df87e4986f) (w 0x12c261dc5bf15b5 0x16fc3f94c3d8b7e 0x2de65bc87bc987f 0x1f24620c17b0e39))) (q (q (w 0x2de64a48b7912f6 0x2e6a621c2270671 0x5cc3824c4587ea 0x58e0b181650dce) (w 0x596143828d0bc9 0x69a623c67b14ed 0x5bc3a04c498426 0x31360b787289897)) (q (w 0x2142545ca8b0e75 0x25c40b4c4f8cd6 0x94401e4c518b86 0x2a45a8872898a7) (w 0x315607782c88153 0x290a442c88508bd 0x53a62bc2f305da 0x11d43234c5980be))))))) (q (q (q (q (q (q (w 0xeec2a6447188e2 0xfe433b86970992 0xfe603583dc8777 0x11d61f784a50991) (w 0x18fa62dc0e70299 0x27da62ec433010e 0x18ec19b4c5f8a82 0x564080867498c3)) (q (w 0x1b845b989ed18c7 0x1c040bd871f0306 0x5840b7873f0302 0x30447a867496e7) (w 0x1c7c3708b73017e 0x5ec0c1873f0e02 0x1ada5b9c16f0302 0x1f2a35bc5bf08d2))) (q (q (w 0x19d2632cb73064e 0x206a633c0c1017e 0x1ec4cd83ed0d6e 0x31a619087f69337) (w 0x266c1418c6b8512 0x56c3f88045094e 0x1c043708c671422 0x319438f817502f2)) (q (w 0x1165b987cb02c2 0xa0e17882eb0fed 0x59c4cdc3270e3d 0x1f2c022873f18cb) (w 0x31943e5404596e6 0x57439f4b7396e6 0x116022816116e6 0x92a5b9c5fb02a1)))) (q (q (q (w 0x25fc36686151606 0x1f4c40083530c06 0x86608b82188497 0x2602632c2571045) (w 0x6340ac4c6d8402 0x170c0bd8aea98df 0xe041be893e95d7 0x21de43b848c86fb)) (q (w 0x24fe2df8c511035 0x1efa628c0ad0f1d 0x199c2474c718d32 0x31d620d894a98e7) (w 0x31de206840b138d 0x123a63cc6610ef5 0x29f43a04c7b8836 0x31fe13d803c98fb))) (q (q (w 0x2b5e005800715ad 0xf9c03c80470475 0x8ee2e387c4808f 0x87c563c003158d) (w 0x2b1e563821c9903 0xbbe17b82ef15e9 0x8ee44e858f0475 0x7ae28481eb0abd)) (q (w 0x157c29f85071365 0x2276560855d12b2 0x16c24acc29f0f69 0x117a0f5c50903d6) (w 0x95401e49b38152 0x1fb459e8b709907 0x314662886f096e3 0xb42491c2271245))))) (q (q (q (q (w 0x235401e4c85853e 0x245e1ae8916990f 0x1c82644c2670bad 0x3745214c8b81d2) (w 0x323654385b081bb 0x1eaa647c41b0915 0x2f02101c7b70406 0x58c101844b0bea)) (q (w 0x26a40af8a7d0152 0xd74511802313b6 0x7dc57a831707d2 0xeb41ad88eb089e) (w 0xefc25088ed18be 0xf9c2dd838b1362 0x14242d285ad0aa6 0x135c2c68c110a0e))) (q (q (w 0x80e5428163913a 0x2e8405c841b08bd 0x7aa1dfc7f7119a 0x1af444183bf0b6a) (w 0xfa41ae85410b1a 0x1f121dfc23b14fa 0x258c0ad81611046 0x80c1df83e7075a)) (q (w 0x58c43685590a7e 0x163c11d889d04ae 0x181c2d981ea82c7 0x7aa101cc11001a) (w 0xd9c003835b0b0e 0xe8c101864f1822 0x58c2c7872507ce 0xd6c44588428407)))) (q (q (q (w 0xefc2838a82877f 0x58c3928c110366 0x114a29fc2030b12 0xfa41608023124e) (w 0xd9c1f3835b1116 0x304410185890a7e 0x80e0b18b110e4a 0x26ca29fc99f138d)) (q (w 0x220c1f4835d13b6 0xb0422984130d7a 0x304411d8007057e 0x26bc2a0858703d6) (w 0x1c9429f835b1116 0x302c52345539822 0x15042da81eb0b62 0x154c2838a8514fa))) (q (q (w 0x1c9429f85410406 0x58e608858f02c6 0x1abc0f5c3ed1349 0x80e0b1823b0812) (w 0xfb429fc23b1349 0x161e2748b368aa7 0x291c23582f70de1 0xb4c11d8b151072)) (q (w 0x1abc1f68a5314fa 0x161c64682bf0812 0x80e0b182030942 0x12840c1825710e5) (w 0x1f0c44086d91586 0x29d42d845898476 0x255c4d245a58a12 0xe22d6c23b11da)))))) (q (q (q (q (q (w 0x154c0b08a0b10aa 0xca416084050812 0x162420285ad057e 0x16dc2d283ed0812) (w 0x2fe44d240398b72 0x102411d80390656 0x344465403987da 0xc606815f02b6)) (q (w 0x172c3b683ea81a3 0xeb429f81610583 0x1d440c181ea8aa7 0x7ae204823b001e) (w 0x16960b089691415 0x7ac00382f70a7e 0x16242008553077e 0x150464682bf07da))) (q (q (w 0x102420285870b76 0x161c64680d10072 0x34464641eb8072 0x155406e40d18b0e) (w 0xafc2d485bb0a82 0x23ba06ec587191a 0xe601c81eb0b0e 0x6bc2e583bf0759)) (q (w 0x18d419a87c483d7 0x169429fc23b0bc6 0x114c09d819a8aa7 0x154c1d6842d0582) (w 0xb4c17b81eb000a 0x3c0c187068277 0x8ec0068007148e 0x1504360858d0276)))) (q (q (q (w 0x32342dd82d3057e 0x37401e858711de 0x162401c84a101a2 0x1004202840907da) (w 0xe62c781630406 0x34629183bd1341 0x1f7206ec0ef1165 0x1ef201cc58f0072)) (q (w 0x17742a7413b96d2 0x117a0b1c5bd10d2 0x2e44b641eb8cc2 0x54422b83de8583) (w 0x98c43444578caa 0x154e50b86ba8a9f 0x68e0cf81a30a35 0x117a28dc06b02a1))) (q (q (w 0xf5e247815107ae 0x1f22c3c4090ab9 0x24cc2de4589804e 0x16b61308c608b4b) (w 0x157a2d9c23b10a1 0x102c03f45b58a0a 0xe6c4fd405380a6 0x102e42383e707d2)) (q (w 0x13222eec0950561 0x17142a746d987fe 0x1c1e1fa84ca8a9f 0x9523b6c4a70919) (w 0x7842fe487383a6 0x17f60e7825283c3 0x169244ec65510a1 0x8ec4d645a5871e))))) (q (q (q (q (w 0xc6418a8a429167 0x228e4518bf4862b 0x1e74499c41b15c1 0x28524abc7950f26) (w 0x2e451682cd0b32 0x1a84441866d0c4a 0x18fa2ccc41b0cd2 0x26540418431007e)) (q (w 0x4c33583b10c1a 0x25b442885df029a 0x26944a4837501ce 0x24ac28e83e68863) (w 0x147626b84e309aa 0x18fe23184670c8d 0x7dc18486cd0f19 0x1aac4ae466981c2))) (q (q (w 0x163c3d1466d8c6a 0x27a44a4495d8f36 0x124c250815b02c2 0x23a4cfc58f113e) (w 0x268642582b90042 0xe2c3ca80ef0919 0x11741ae83eb11ca 0x26be3c6865b0cca)) (q (w 0x227c4d9c0970f3d 0x11ac263885713b7 0x163c35b87a293f7 0x1e4a50ac3f70f36) (w 0x1c2c0518a15135e 0x19dc189846b0312 0x1b3c0c686ed13f6 0x5324d7c161031e)))) (q (q (q (w 0x17d61a081610bea 0x84c063859111a9 0x2b142db88de91ab 0x28562c8858d128a) (w 0x285e3cc899f1411 0x1c2c50b8be70f29 0x29d60ad8161027a 0x94c31d82570675)) (q (w 0x268c34c84f50cc6 0x248c53a88df0f2a 0x1e843cd858f1526 0x8ec3c78091142a) (w 0x268455a8749011e 0x28c46a81610626 0xcee4db815f02b6 0x23562c884d109ed))) (q (q (w 0xc4c4d0c31d0335 0x1ac250ac15b00ea 0x1e8c62186390cf6 0x1e3c11d83ed02c2) (w 0x132c447869894eb 0x16343d0888f88d6 0x1bb40b0823b14ea 0x29d63ca83ed04ae)) (q (w 0x26be0c48a5f135d 0x234c472879514ea 0x8c53788d1142a 0x56c49280a30182) (w 0x2a5250ac00302be 0x163c27b855703d2 0x285411d866894bf 0x2b42334c02104aa)))))))) (q (q (q (q (q (q (q (w 0xc7c0944a758236 0x268c3348215147a 0x29bc12a83eb14ea 0xc3cc80210046) (w 0x4a2334ca15000a 0x28540028003026e 0x4de425866902ba 0x8ec3c788d902ed)) (q (w 0x1c2c03a86cf067e 0x1e3409b810713ba 0x94c42581f704ae 0x57450a80e104aa) (w 0xc4c09441378cd2 0x236600280030312 0x38425388770991 0x1e541f6838b02c2))) (q (q (w 0x23941f588d90476 0xfa450a81050e16 0x19a40ae8137004a 0x1bb4235883890ef) (w 0x8ec43b8129030a 0xfa447283ed11b2 0x140018137004a 0x19a40ae8161142a)) (q (w 0x2adc11a88fc826f 0x234c0e688ff119a 0xfa44d184930006 0xc469802507d6) (w 0x952334c137142a 0x46c4d180250612 0xc50a81370cd2 0x25e427a8254826f)))) (q (q (q (w 0x19a40268c188cd3 0x265a43bc3e907ce 0x1c2c4f4823b094e 0x32043ca8185031a) (w 0x56c4e580a313de 0x24024815f0416 0xdec33483e11832 0x21dc1f6879906ba)) (q (w 0x752105c1370676 0x6d454d8607142e 0x87c3a488d3075a 0x82c1f583bd009a) (w 0x75609b833b10ee 0x1d241d6899f0c0d 0x1c2c4f488dc86f7 0x5843ca81850836))) (q (q (w 0x1de40af83a31196 0x1e8444f837b0096 0x7544bc85910b1e 0x21dc10583eb077a) (w 0x75609b833b0f1a 0x2ad40b0888f0dd9 0x1e840af815b0146 0xfb42c7889f0b22)) (q (w 0xfa44bc88e50f2a 0x75433483eb074a 0x19dc358420b826e 0x234247815d0cca) (w 0x1d2420d820b01c2 0xe2c1d283ed0f2a 0xfa447287a10f46 0x19a42c8858f07d6))))) (q (q (q (q (w 0x82e0ea813712f2 0x1e8c11d85c31365 0x199433b86b10992 0xdee3ca84a702c2) (w 0xe2c3d085910b95 0xdec245848d0836 0x4540708795094e 0x2340ae81350e16)) (q (w 0x75410582170e92 0x20e21bdc3ed026e 0x5843ca89af0476 0x56c3938abb0917) (w 0x1e641f6837b02be 0x75410582170e92 0x3bc3b6437b826e 0x21b42768a228ccb))) (q (q (w 0x17fc36783ff0f3e 0x197433386650e16 0x54c393845d0916 0xd743a4878d0146) (w 0x129c62a448b8f2a 0x56a276c7950e16 0x13b4080815f0916 0x1d240fb833b0f1a)) (q (w 0x27741f48137042e 0x82c1bd83e70716 0x307c62b413783aa 0x1e6411d889f0682) (w 0x82e21388b883ab 0x1e7a19dcaed12b9 0x8ec2e181d504fe 0x1bb419d866110a2)))) (q (q (q (w 0x8ec2e189da83ab 0xdee4f4879a8677 0xcec1fb81611072 0x26b2245c1370f26) (w 0x1e6a276c78f1246 0x63c276865d8b1e 0x58424586cf0316 0x2ea43cf448b8676)) (q (w 0x5d4537846b0502 0x2ad438587490dda 0x28440ae8969011a 0xcec09b879302b6) (w 0xfdc19d883889db 0x1e4c24584ed0d9e 0x25a43854137826e 0x28443a4472782f2))) (q (q (w 0x1bb452088550edb 0x1b3c393813708d6 0x31d209bc48b09da 0x38409a870b094e) (w 0x1e5419d885502b6 0x75219dc48b026e 0x4dc3ca833b137a 0x2dda09bca690916)) (q (w 0x1aea0eac3170636 0x2d7c399433b8476 0x1e92245c77b08ba 0x2792276c7b905ba) (w 0x1c9e3d0873f008a 0x21de3f780f90f69 0x126210cc6170431 0x15d62ba85b78b6e)))))) (q (q (q (q (q (w 0x229a447c98d0c05 0x260246cc1b50a82 0x98c12348dd853e 0xda61b484f692bb) (w 0xe24c6c27b13e9 0x80c40d49978e86 0xc41c08078933f 0x80450c403186b6)) (q (w 0x88203cc7b71026 0x80442e825904ba 0x178430a85e30c6a 0x886197823b0c06) (w 0x2d221c0c1490601 0xe044b688531626 0x8ec30185e11182 0x27543604381865e))) (q (q (w 0xe8459d485d880a 0x47433988b8935f 0xa2c3fb411d8012 0xac06d4285850a) (w 0x2b040f6886c8057 0x24404580da8ce7 0xcc23c82f70856 0x212a019c351069e)) (q (w 0x36e10a825103ca 0x24a20f2c4610b61 0x35606a80d9070e 0x1fba17bc2571635) (w 0xe1e1f683ff0ce6 0x1fa1efc06b07bd 0x5ac37d4929832e 0x2ae422d49b38e72)))) (q (q (q (w 0x272e35e88831292 0x2aa24eac5d50c7d 0x85429243c38786 0x1ab62df86ac93b7) (w 0x216232fc65f0fdd 0x25c61c49f58bf6 0x285e13e8340942b 0x28f60ad808d02b9)) (q (w 0x100460484f30a39 0xd3c1aa8999073a 0x14760018c0c873b 0x26661f583bd07d1) (w 0x1b8a53ac18f02b9 0x12cc4e94a838b7e 0x2a4e1848250950b 0x131a54dc4b311c1))) (q (q (w 0x3040d74aa988d2 0x8c255ac15f1496 0x12dc5bf423189ce 0x3845f78b7e9587) (w 0x24fe49f823a95a3 0x8ea01cc0970071 0x17145804a15942a 0x2bb60c2883e8b8b)) (q (w 0x1c1a36cc5c30db1 0x170c1dd47078b86 0x82e004820a8777 0x2eea495cc111255) (w 0x67c1034b018282 0x78626e81e0840f 0xca4cbc097132d 0xd5c1ce40338372))))) (q (q (q (q (w 0x2c461a38c5c873b 0xc24fdc17f13f5 0x9ec2fe40318372 0x2cde1a38b7c8bfb) (w 0xa9210cc0090431 0x8ec61942a58b8e 0x2d2611d8b789677 0xcda2e0c5c11359)) (q (w 0x18d419bc32f0476 0x2de62e18ba896d3 0x2df617882eb000d 0x57a2bac5750af1) (w 0x41c45b45798182 0x2ea6051845a916f 0x2b92356c4690d59 0x1ca25ddc31b062e))) (q (q (w 0x9640f048f191e2 0x1b2e36583da9783 0x5845f98bd71365 0x2fd60f48a6097cf) (w 0x3442ae8b870ab1 0x3464dd8a290a72 0x1cc43eb80f90f51 0x156607c8ae08a73)) (q (w 0xa9a106c20d04a1 0x312c3e642a7856a 0x2b8647887409453 0x2062276c4ed0f19) (w 0x2e1e3cf87c905ba 0x532218c4a70861 0x1ac3f04c098bf6 0x288424f4c0b8e7a)))) (q (q (q (w 0xc7c4ff4a218936 0x277c3208686981b 0x148c11885288d0f 0x46408a87508463) (w 0x15e449b87509833 0x1d447f8ab6983f 0x234c0cd802507d2 0x30ce08d81071832)) (q (w 0x249e1f388d1124d 0x29bc46980751341 0x1d44493815f124a 0x2c5c4694925943e) (w 0x1d44492811b092a 0x2fbc0cd4925943e 0x234453780751343 0x2c5e0af815b183e))) (q (q (w 0x2240154c339866 0xe43b284110b52 0x20e423084690f9a 0x124c1f68c3313da) (w 0x941f583e91332 0x46c1e7823b11a6 0x2c5c0a98161020e 0xe8441088f68057)) (q (w 0x234a015c7c30056 0x226010802311ca 0x2c5c08d802b02ba 0x1bc423589ca8057) (w 0x56c60f80a302c2 0x8ec0158c1902be 0x8c47289248057 0x287c3a8815f183e))))))) (q (q (q (q (q (q (w 0x6dc19641538056 0x108c31841b78526 0x6dc2aa86c10a46 0x94c4698a5500ea) (w 0x249c1f5836b004a 0x306408c802b092a 0xae3e1811b020e 0x1f0c0158adf02a5)) (q (w 0x306408c80888057 0xac0ad815d0236 0x1d60bf88388057 0x2263e585910f89) (w 0x54e42581130d65 0x6de3cd80b90e71 0xa4e223881f0795 0xf2e2638c450985))) (q (q (w 0x116c3cd80ad0df5 0x1f241fa87bc8927 0x148e05c89608987 0x208a2aac1b708b5) (w 0x88c10345a9923e 0x81e18082ff0082 0x2dfa099c3750265 0x1ace1898375863a)) (q (w 0x242240fc35d08b1 0xc4d1487990f2 0x1e744748814924b 0x2bdc38648e98f8e) (w 0x112e22587ab01d2 0x228e11d8c4f1145 0x1b3222bc5df08ad 0xa2c2da49278402)))) (q (q (q (w 0x1bd416d87be94ab 0x2bde5b0879495bf 0x31ca58bc27b1635 0xe3c19d85b308ae) (w 0x2264306445780d6 0x2d32306c41b0d32 0x252441c8abd094e 0x18744f1845a9133)) (q (w 0x4c40394abd8cb6 0xffc2f3867b0db2 0x1b940bd86f080e7 0x25e401289248263) (w 0xdf41ad45e784aa 0x2fc1dc437d93a2 0x259c0ad8ae910aa 0x2b0433982908773))) (q (q (w 0x14dc4e489ba924b 0x56408087509377 0x25fc58186cc9393 0x106c2cc8c2293a3) (w 0x1d61fb80748b33 0x35a581c0e11395 0x1e0440040d7887e 0x1e0627084db0fce)) (q (w 0x1cf2430c861101d 0x16b43014b4d82de 0x3066330845a96c3 0x307e36989030f91) (w 0x247206bc44501ad 0x2e32619c091011a 0x30725c6c23b0b7e 0x58c5444c1d8006))))) (q (q (q (q (w 0xc8c0064c3984c6 0x1c242584c45863e 0x312c13b8b949897 0x63c0ad4c4b8962) (w 0x56c0b08822989f 0x1d04070870904ae 0x312c3e6823b0962 0x312e08b86748e13)) (q (w 0x20342c7863d1035 0x163c4064c558f42 0x27b4625815a98af 0x27441674c4b9126) (w 0x180c312834105a6 0x1e8402282c093a3 0x1edc39f893f01f2 0x266a62ec7f10626))) (q (q (w 0x266a639c3ff165a 0x25c40d8aa9094e 0x3206428867b008a 0x28c0708c6b13a1) (w 0x63c192815d02b6 0x320440b8c730dc2 0x1e843c488010fa6 0x24fc3f883130f6e)) (q (w 0xd024e8cc5d008a 0x1cc1254c5d850a 0xa2440b86e106a6 0xc8412b87f7050a) (w 0xa0c19383410e3e 0x11449f87a1064a 0x2a8418987b70f12 0x214402283cf1072)))) (q (q (q (w 0x8dc03d4073927e 0x27cc0f88690846f 0x290433a424b851e 0x92c11b87f6850b) (w 0x2ee440b828f126a 0xf3c03983ed07ea 0x1c04550807480e7 0x1cc0c7818d0dc2)) (q (w 0x5ac4554073927e 0x1ac49f87a1014e 0xecc1b98890846f 0x28d453b83f9086e) (w 0x92e03583f516f2 0xc8c18f828318b9 0x1c7c0c9824b102e 0x2d40a68c5b1626))) (q (q (w 0x22ac2ef86550cf6 0x8dc380804510a2 0x24fc039873f00d6 0x1e8440087d30ed6) (w 0x1ce3c483130f6e 0x239211bc9af176d 0x200c11b863109e6 0x274403987e30626)) (q (w 0x20d421a84208497 0x2a844da86571036 0x16c40680010b1e 0x92414e82c7038e) (w 0x1f4c3b58c5500f2 0x1edc10080cb0f42 0x16f430986bd1106 0x33a02dc813127e)))))) (q (q (q (q (q (w 0x206c54482e100e2 0x20342c78aa1015a 0x24fc35e85eb0196 0x1e646082fe80e3) (w 0x12043d0807100b5 0xc4c3c4824b008a 0x3842ec405b93a2 0x63c49f815b0d76)) (q (w 0x266a038c8130402 0x29c49f896d01ce 0x1143d080710e7e 0x16f43478b3e8507) (w 0x38455d82828513 0xa0e02288030296 0x1edc3c4824b00e1 0x1c602d86e10626))) (q (q (w 0x1cfc05385fb0505 0x16c370893f00e2 0xc4c3db87a10f12 0x16e03987e313a2) (w 0x25b2038c3ed10bd 0x290439f80b91606 0x2aa42508c130cea 0x206c03888b108d2)) (q (w 0x214433d80450b1e 0x1c0449f81970f42 0x274403987e300b6 0x11a440d405b901a) (w 0x29541928c6880e3 0x240c41c881707da 0x163c33d881b08d2 0x1b84022880d10a2)))) (q (q (q (w 0x22ca02dc93f00b6 0x16c3e582e90302 0x315c40d40738e02 0xfcc323407380e6) (w 0x11c44a488390946 0x92e428867b08ea 0x1f2c11d804516a5 0x208a141c78900b6)) (q (w 0x16c3e5823b008a 0xb1e16e87a0853b 0x88438f8a910f6d 0x204c000806313ae) (w 0x10844ee86570cb2 0x20043e9876b0fe2 0x16c3e580450f12 0x2ffc40940018826))) (q (q (w 0x534560855d0482 0x2dc21980010906 0x20cc22e84590162 0x1a3c33085df0f12) (w 0xd741f3838b0b7a 0x131c250825707d2 0x11411d88510cf6 0xa0c40b840900b6)) (q (w 0x11a44cf4001853a 0x504000846100b6 0x1c9a000c283102e 0x177c3c4806b0282) (w 0x8ec42880010fc6 0x8ec5b0400180b6 0x1b8402d87cb008a 0x2492000c7890002))))) (q (q (q (q (w 0xa72110cac10466 0x1f2c3c4828384c2 0x319c631429d80b6 0x1cc4f6818b11ea) (w 0x1c7a1a9c0010e7e 0xa743708353165a 0xfb402d80450476 0x27b45088284853b)) (q (w 0x439f80730316 0xa1414186e0850b 0x16c3e5829d0fe2 0x3743db42838f12) (w 0xd4c2f08c4b0e3e 0x1b8440986030316 0x8ec12b82611582 0xa0c000873f00e6))) (q (q (w 0x1145b188170fe2 0x208c02d87cb0f12 0x16c3e580450476 0xa145b086e08003) (w 0x11411d87890002 0x297a000c05b0f96 0x21cc45883eb0a42 0x16e536836b03a6)) (q (w 0x212a039c46916f1 0x2c8c47740dd8042 0x107405883d68507 0x28e413f8a1c850b) (w 0x268a14ec0010f96 0x2a921a9c3eb009a 0xf5e1b685cb009a 0x20e4406858f00e1)))) (q (q (q (w 0x2032038c93f008a 0x1f8c12983e909ea 0xfe61f6800107ea 0x11440d82c71359) (w 0x31a2022cc57127e 0x1f2c14e855d0a82 0x205c03883ed008a 0x7a403887e307ea)) (q (w 0x1f8c1fa88170abe 0x11414e83ed0002 0xfe440b42c780e2 0x94c1f484d90abe) (w 0x11414e83ed0002 0x6163807118ae 0x157c12984f107d1 0x8ec2cb89ac808b))) (q (q (w 0x3e40a84071865e 0xa76077870e82a3 0x104c24d838b12a5 0xb1e0708bef096e) (w 0x298a1fcc48507b5 0x93c17f4421913a 0x18942f08a1b049f 0x16440004435853e)) (q (w 0x40c08081a6886f 0x128c252889088e3 0x42c886fa8907 0x5840ad44d98836) (w 0x5722cbcb9f09e3 0x252c33084bf1752 0x5845cf85c710a2 0x12fe26c859701c2)))))))))) (q (q (q (q (q (w 0xbfa26cc58d0001 0x8fe14f8a1b047e 0x4c45cf816112d1 0x4c625f86f5065e) (w 0x170c38180970dfd 0x26ac2a944bf8b7e 0x1f922c6c29f11ba 0x1d022cbc6e300be)) (q (w 0x2d2c37145c79512 0x2b43cf45d9915a 0x16fc26545eb8dfe 0x196655e86768caf) (w 0x117422f841b14b5 0x240c36384c688bb 0x17ac427865e8ceb 0x25c2e18b968bd7))) (q (q (w 0x2e3232fc03d187a 0x197c11d46e18b86 0x25c11d465f847a 0x197c189823a8e03) (w 0x12fe25f823a8cbf 0x229238fc5bf0f71 0xc8461d47278b22 0x8ec04b85410e7f)) (q (w 0x23f41198c3a8ed7 0x1dac11d80970aba 0x25c452823b14aa 0x23f461d47898476) (w 0x8ec04b88a48f43 0x25c3bf87a08f6f 0xc9c4ff47a18476 0x1c4a3e9c23b0f97)))) (q (q (q (w 0x39c1a081930936 0xdac01b80e101f2 0x13dc0fa85f507c2 0x18444a881c305a6) (w 0x2e438f829f0fa6 0x8d42a8876b0626 0x426883250f42 0x1edc202889f0cbe)) (q (w 0x226c541805d0f12 0x164450a823b012e 0xc8411d40378f6e 0x8ec193804683eb) (w 0x15040fa8c3b03e6 0xa3c59785870812 0x285411d8097006e 0xe2c31587f2806f))) (q (q (w 0x146422d86990aca 0x18bc34786610a2e 0x1c7c14f82ff0c5a 0x41898a97015a) (w 0x1b843bf85910a56 0x2cac25f8097113e 0x16fc452823b0516 0x8ec01b80970cbe)) (q (w 0x8ec04b8b94806f 0x1cfa01bc5bf006e 0x164a023c23b064a 0x25c02341f38ac6) (w 0x1dfc45241f58476 0x16e41f0c23b012e 0x1c9a01bc03703ea 0xf720fac23b012e))))) (q (q (q (q (w 0x1da202c60f122e 0x27cc0c781ef1422 0x1ac030889b1506 0x14142da83ed080a) (w 0x1a3c4868c3f114a 0xa7c17f862d0ca6 0x227c18983270e3e 0x8ec14581b5012e)) (q (w 0x14ac0fa800109a2 0x1b8401b865f07c2 0xde11d8097008e 0x202a0dac5c316ed) (w 0x7d62c781ef8b86 0xde01b88ad006e 0x7ba0a8c06b02a1 0x11a0f7c58f0e02))) (q (q (w 0x22b401b823b174a 0x7bc452403783de 0x25c0fa4037806e 0x7d62b9800083df) (w 0xf413f82770369 0x8ec1908325006e 0x1c240738720836b 0x94c0e788a487c3)) (q (w 0x6d401b803d008e 0x178412782d0806f 0x7bc01b40478c4a 0x6d62fd80378476) (w 0x1e8a0f7c1670e41 0x4243a081ef0582 0x42601b80e10226 0x1e8c0dac1b5131d)))) (q (q (q (w 0x1a543a0810d03de 0x436070887317f6 0x4443a081ef0581 0xdc07089a30236) (w 0x5041e681228477 0x8ec472890105f6 0x1a5412a80250f46 0x942012c10d183a)) (q (w 0xdc5e487cd18ca 0x48e01b8602821b 0x43211dc2d10c4a 0x57c18c874103de) (w 0xc2c3c5808f15b6 0x240400280090212 0x1e2c47f8ada8213 0x42401241ef9202))) (q (w 0x42613e86e2804b 0x432012c02503dd 0x954010815d02c2 0x7bc012874117f6) (w 0x259202 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1982578),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(18,9150517408498885935224),(20,55616823422433217888854151),(21,8080606254972510920768),(24,65592048052411977927106700),(25,9187568535829147361433),(27,129),(28,136905372663886),(30,1425454),(34,1085481873298555055),(35,130872714015359927998365718),(41,72845344589573134576918664),(42,544755278406032920444406988938),(45,1058472919918043271),(54,1582191371073917348503010435743750),(56,544999883389018144),(57,66528037429280),(58,576509136116850705),(59,53199082463666751790989448),(60,52174227238944232049366363492227039238),(68,12885835840),(71,98416425255046),(73,120960977551507),(75,16712081601),(80,15052993575241854238749),(84,10604445719),(97,10604445847),(99,1089973925906169995),(104,72846451628441025751138484),(106,564567458592767445992035500180),(107,7859263322892843270280),(109,129205167055017),(110,1058448728514551943),(114,123615100178952994481725446),(132,9150454352606544199696),(142,8634062628076712738963),(145,432),(146,126455918198952),(147,125903880405126),(152,83567246057496),(153,3166841946426044148030950625025317933238427674),(154,716158662817660982),(155,11745353782),(157,1117005970171084857),(159,66196547657538609962229900),(163,247616118703174372530829410332),(168,86441553765684210439544854),(169,71031734548770148672823434),(170,87971601793047),(171,130305953980587),(177,316949224232465717916732882976),(178,8892168412026620747834),(180,175926222970905),(187,11806492703663765823505),(204,16712024170),(209,199018785882147),(210,91819019944070),(211,94018043199622),(212,98416089710726),(213,124804368777350),(214,14905419600110310195234),(215,92918531571846),(216,95117554827398),(217,99515601338502),(218,30238717501466),(219,15436333079),(224,27381350499),(228,1324083581899038726),(229,1324087979945549830),(234,131953946067056),(235,126457730384011),(240,33853797089752859659304994),(241,931039717589282765553613340744),(242,1121530463204606041),(244,15637799081),(245,235850747658262),(247,9150427329908933083256),(249,16644882547),(250,16443531378),(253,2170465435547780508135207559380998),(257,9187564034978701901982),(258,1058466873409265803),(259,6368939089060275454118814315561000),(261,8966171582545995710611),(262,129204428857517),(268,1090000314990583947),(269,837765199679455391),(270,1053937981860438154),(271,1053944578930204810),(272,8892389103802531561616),(274,66196141802131443239092246),(275,136349642924089),(277,1026919682966642856),(279,1053944578862850186),(280,1058470170803470504),(282,130307833077937),(283,71032804635591001771557038),(284,136905372786861),(285,30239925518358),(287,777520040665255826518918438959),(293,1010197761372856658194415747097),(306,1080969473349263407),(309,96718788228417418722279441),(312,13960339531),(321,9003096604688376357040),(322,856757880895007682185375465491),(324,7674777850162031976490),(329,8892375604000712237256),(334,7084252335878412132379),(338,4464621020978478514208),(339,282270278373169389826809610246),(342,1094477525197996179),(343,133053390684339),(344,133052988022930),(348,1058448728716075162),(353,132506923532469),(354,1819518574713471015),(355,7505387888134042091692389652979739),(356,3394610777814538207258),(358,11437499272096421175318),(369,11806492703664101392409),(375,9187505471138766872729),(379,1085496718316085297),(394,8412557567510642491549),(408,1540294299177181203),(411,175926222913568),(413,3408064),(418,119310971953353),(421,21269980672134170888615202715745927200),(422,14499591248083033849922),(425,1053962173465280683),(433,1468216364308684806),(435,132505044328583),(436,8560329705973458714759),(442,105565666918433),(445,729142),(446,8670996655769617293516),(448,9135121246392914320891094153031535434934031302662),(450,132506923507913),(451,8670951592277029036049),(452,8892371093803075444872),(454,8633918497494601515146),(458,12175256455500821782538),(459,8670987639222433071242),(460,12175328519691929477130),(462,132506923425997),(468,8670987648019868237962),(469,542281213413427157804422217866),(472,576510785250131994),(476,8892118861434395500689),(477,1855545174051389472),(479,8412701698093558784147),(481,111611974221965),(482,132505983885488),(483,1053944571010342955),(484,71032730812578761746538634),(485,871582330290318933102212874319),(486,11275575354),(491,70730646931628244690362502),(495,12322780866295170981919),(496,614088988508887495093166366747),(498,114363102445643),(508,100948737442090797922213902),(513,70730204169238078947467402),(517,8523422703179605336209),(524,126453501403169),(528,4722848418062922276934),(536,2596396044780768522501843235102749),(538,130872714015390714592428087),(539,1892466),(541,106114617491601),(549,8043618172539943247899),(552,9150296699674168655902),(555,58032387354604974184325146),(558,103372308143979643743551510),(568,770202957992124550),(570,12987084338676909056032),(572,1121521666105114777),(573,66526628151328),(574,136355617005785),(577,14315123812294747291714),(581,12618554818005236908102),(585,1540357526599172178),(590,990912328102002771),(600,9150639005139001606187),(602,1026942225773822109),(608,132506990739537),(609,1080977173152145472),(610,8043483057952845250653),(615,23757406307),(616,16242262243),(618,15705358563),(619,2040035),(620,2039922),(630,1116998273186873401),(631,1049465718582927530),(632,10671570977),(639,1621357445551554600),(640,136349106249744),(641,1085494517279621265),(645,1085481872895901865),(647,1117020816129196200),(648,1117024664621220008),(653,10551893420373029634070),(654,126457729998987),(657,10551803352778595885085),(665,32947139713123221101887532),(666,33853944681719847509622818),(668,8043708259925788049435),(669,129207784661197),(670,129207784300717),(671,126456722554912),(673,1080994218401956012),(676,132506923376816),(679,508942495779250208),(681,576524531696025650),(682,1540357527001825362),(684,104576031409769848825667615),(688,8892393620597372199057),(698,8966135553749245378714),(700,87421510426759),(703,67133518578307852735235195221399896098),(704,1675403390463148084),(705,123324084731801905205248050),(706,133606502260949),(707,1085497266461343889),(708,7674638256168789745799),(709,1117025764334338260),(710,544759810697080185555228483626),(715,9150512881256066441231),(716,36574249208860683188756511),(722,4722852930459380867114),(724,8855220860889174908960),(726,15975456864322057404433),(727,9187564037178396377293),(729,3506368),(730,1085494517749383337),(731,134704872964250),(734,3473536),(736,66524816015392),(738,1441214007527989280),(739,9150296677684942733342),(740,14351864145614343323654),(741,126457730384006),(742,14499438098204019736582),(743,14647012050793696149510),(744,14315123789751604543522),(745,14942159955973048975366),(746,15089733908562725388294),(747,15089887040847405711394),(748,106394622792091010771681312),(749,3449143),(750,133055068405939),(751,3514655),(752,3547451),(753,3383424),(754,837768498281513018),(755,8634112174271025766570),(756,3186967),(757,4868318093887244679240123582971936),(758,3514649),(760,3514653),(761,3383583),(763,16926990841650492131721238),(764,102815075917963),(766,132506654728361),(767,87421711761553),(768,14794739135668052885538),(770,3187043),(771,120960977199251),(774,34760011924706099892297750),(777,3481903),(778,3547439),(779,16241811602),(780,11437526296992653131814),(781,1085494517682217105),(782,3383607),(784,68916815309192502525001821),(786,3547447),(787,3383611),(788,576519580135342127),(792,16242229475),(793,711649014735487006),(797,3547457),(798,576527276448301081),(799,1837523629521862722),(800,3187015),(801,1089973925570625682),(802,14942313105852063088706),(803,15052993570294320398402),(804,3318091),(807,126453636219014),(808,129207784562893),(810,3514703),(811,1585333595194130464),(812,106692020637066612120674326),(813,3383639),(814,2039862),(816,3514711),(818,1558295503815794717),(819,3416411),(820,109413152407686),(821,3514715),(822,1020135437826175646525613670425),(823,1089992070801293514),(825,132506923434153),(826,871575679870109450539054596128),(828,2892057),(829,3514721),(830,1080944184179867760),(832,702641815480746012),(835,13320089500674872164424),(838,3416427),(839,3481963),(840,1085495067505336465),(841,576519582752784426),(842,1116972981198831736),(844,1540294300586934294),(845,5756041755717075517473),(846,3383667),(847,3416435),(848,3449203),(851,61479228978963046581692230521325944866),(852,1053922586415644778),(854,544999332760715296),(855,105563720646689),(856,193524852006992),(857,12550651937),(858,134706416476306),(859,8120926288),(860,3039553),(861,3408000),(862,3440768),(863,1026919683100868776),(864,1085492868750647503),(865,8892393599154747941024),(867,981870490338172944),(869,100953423491586954449510414),(870,70372703944730),(874,131955220938833),(876,1585329197415661585),(884,810742502202212376),(885,102810579066934),(899,1585329197147611168),(900,74962034730069009176444955),(914,120410483581133),(929,1085496718115152076),(930,16644776141),(932,80273610948662),(934,837749804301860922),(936,864771402066083904),(938,927821796849270862),(940,981864992377716826),(942,2810167),(944,10551947467966671740957),(946,1099010266179010764),(948,1012721392766666868564733050890),(950,8080394567646136287286),(952,2028448958170856148560897942634506),(954,73148646149313139567640714),(955,123615100291544634567647238),(956,932353985255563403),(957,1540294300586934342),(958,117269494144196338226946082),(960,203425893269605),(961,122105197422654854925770786),(962,73148646153823889913397452),(963,576527279736946744),(965,102816485294234),(997,106113476460577),(1038,13892198471),(1039,188029843734610),(1040,13893189833),(1042,10551947470165694996502),(1043,3449209),(1044,3088705),(1045,38688873214930670927953942),(1046,1585315452715278367),(1047,1035947773545144347),(1048,2892063),(1049,576509135513116703),(1050,576527280542253112),(1051,127007486197895),(1052,70374650413088),(1053,131956831551569),(1054,1080950781651853342),(1055,720663362091032723),(1056,2028471244113508813980457727442973),(1057,990912328840241299),(1058,1058466873409683663),(1059,1026937277300465809),(1060,3547423),(1061,129205167055014),(1062,11806425149669892284448),(1063,1080983767806247005),(1064,3506304),(1065,576491542320398358),(1066,87971601784967),(1067,1585329197147168785),(1068,10551947470165694996494),(1069,10551947473466041819150),(1070,8892389114799460065487),(1071,70376865005600),(1072,12987624847051540004896),(1073,3911155618682440335366),(1074,124523824041323385426673696),(1075,1094477525801844870),(1076,576496490189815840),(1077,2629947),(1078,132506923630800),(1079,10536615994),(1080,2892097),(1082,707150362641645626),(1083,8855419042361449373723),(1084,1562812296576032794),(1085,3416379),(1086,6862904954082770862138),(1087,120410416455834),(1088,1876188),(1089,3449175),(1090,157785422086166),(1091,3246942239185514520602),(1092,8412584591307429970059),(1093,125359158419656),(1094,16643727414),(1095,576490992228941846),(1096,14315123807345938333762),(1097,842261101920067731),(1098,120409073901718),(1099,842260551895662682),(1100,65894057930196373654405152),(1104,126458467868755),(1105,73148646144809542489735194),(1107,9150670557827942449320),(1108,1035930179481075739),(1109,576478346570022926),(1111,132505715417264),(1112,127007553347719),(1114,96718788228417968880746513),(1115,986375740105891990),(1116,8634062630277010899082),(1117,106114214731921),(1118,13893156945),(1119,596758433233301074223644999712),(1121,29922832695026112912244742),(1122,11142315338119445266446),(1123,91819959640199),(1124,9150639008432972570679),(1125,10201784459),(1126,98967590600758),(1127,87421510418571),(1128,114363102060679),(1129,1053944579131490442),(1130,1053969871657287846),(1131,1116976274834137143),(1132,1117025214175510701),(1133,4464621008333423632416),(1134,4722884429266077171738),(1135,990912328639144095),(1136,1117025764669882573),(1137,129207784136843),(1138,129207314800838),(1139,8892393606303452627088),(1140,792356587177400470944654688288),(1141,132506923581610),(1142,125359158263965),(1143,134156593750236),(1144,864777997994369054),(1145,12619077197076688879623),(1147,1026941125658230984),(1148,8634062628074900676755),(1149,990912328639144083),(1150,15839494325),(1151,1433773),(1152,11745444009),(1153,1585329197147226129),(1154,96218408771723),(1155,1053944579131490459),(1156,1414193508872806426),(1157,80273610948654),(1159,8966144560948097646746),(1160,87421510426771),(1161,96218610188433),(1162,1085497268072161425),(1164,986391134678106271),(1165,132506722107441),(1166,1058466323049865370),(1167,1080959577744744497),(1168,544971292731113504),(1169,136352327991353),(1171,576519580135317530),(1172,62871263855890825760309384),(1173,9150670557827942711496),(1174,127006478893120),(1175,13872528070710124806169),(1176,129204361674891),(1177,12765664871794136965146),(1178,106115020226720),(1179,120407194804371),(1180,990912329109119178),(1181,4722911482202137485337),(1182,129207314784410),(1184,648548036309671951),(1185,4722776358817938792477),(1186,9150684072475383972018),(1187,35737819283481),(1188,70374918914080),(1190,4722848418613416312911),(1191,8634067138824709456076),(1194,8670992143371883397274),(1195,104580717454789895864631322),(1196,8855274888140710928435),(1197,132502963167313),(1198,11142342363015744405542),(1199,1657386792527921231),(1200,10551803340134145040406),(1201,114363102093451),(1202,119861331779730),(1203,87421443293329),(1204,120407261962397),(1205,716157013416132753),(1206,576478346570055702),(1207,931043344366741608341088960596),(1208,1585333594590093344),(1209,869295894494912657),(1210,70374650331158),(1211,4722776342873476685846),(1212,126455582638214),(1213,62128581705807),(1214,87421510402081),(1215,70372704010266),(1216,576493191252230170),(1217,1544783056068943903),(1218,113813010128967),(1219,515044718053547161499015979146),(1220,1049444827861950624),(1221,132502896558225),(1222,1085494515534741673),(1223,1288059732145463322),(1224,134156593627341),(1225,120411087610010),(1226,12765561280205473407007),(1227,9187564045425471750222),(1228,13893214406),(1230,1396146674501828639),(1232,66196437121191554804023440),(1233,1053962173465280650),(1234,70374918848544),(1235,96718234826095207838384153),(1236,981886983818403975),(1239,8670996659618042208395),(1240,1035942277397676171),(1241,126454441639969),(1242,188021991727129),(1243,842260551895662646),(1244,576524531696156754),(1245,8892389113700082729166),(1246,10738720791),(1247,869291496448458905),(1248,193140409413007300944476585990),(1249,75264487762133718606119112),(1250,120960977551387),(1251,9187541523578440220872),(1252,475417337985142373782020735040),(1253,8080367529002048684054),(1254,13356040359),(1255,8892398117600668303566),(1257,1089992070801252557),(1258,247614909260764835951126069254),(1260,1117025764334338265),(1261,1062978719843836079),(1262,129207314809039),(1263,12619041168279871275080),(1264,123616834470152191827386402),(1265,93696068076206599713513494),(1266,1288059732145463310),(1267,106114147655734),(1268,15502876726),(1269,3506241),(1270,87421443252359),(1271,109411608748178),(1272,128108541042822),(1273,869295894964723857),(1274,4722776342873476685838),(1275,132506990543021),(1276,869296444452053046),(1277,12987377073200765804561),(1278,69823878784447326914666650),(1279,86871888756769),(1280,1026941125658214554),(1281,1117025214175502509),(1282,1950085030084952078),(1283,941365585442832528),(1284,1026941125456904346),(1285,85772108693537),(1286,106113677844625),(1287,96217066455174),(1288,120407261962379),(1289,1666447868322136114),(1291,869295894897623185),(1292,576487143736950822),(1293,11437499272096421175334),(1295,120410684514451),(1296,1089991519904153746),(1297,128108541304966),(1298,126458401448070),(1299,1121528814205796553),(1300,1116998271308333089),(1301,4722722293080878473238),(1302,1540279456575709215),(1303,14564319433),(1304,7600896314770914394139),(1305,8855274911783164182555),(1306,1504264403250921486),(1307,7600923336362504347663),(1309,1630414672786972714),(1310,10738720915),(1311,837756402579759239),(1312,986376289995923603),(1313,8412526042313250930856),(1314,810742502202261534),(1315,864790096045736000),(1316,58035339234529919429312576),(1317,102815008759955),(1318,7084391984856363483200),(1319,70729023469513376347193503),(1320,121510666330258),(1321,16376365229),(1322,1085494517749522601),(1323,136355548889177),(1324,1116978479696125980),(1325,1117012564556595289),(1326,837755298839748666),(1328,132506923630768),(1330,1053944578930204827),(1331,806231754809622662),(1332,933942),(1333,1121502421832769696),(1335,96768768532615),(1336,8892141388779454971934),(1337,1058466873409249419),(1338,106113543618705),(1339,1585329197416046624),(1340,12416573609),(1341,8892141388778314014750),(1342,16711401502),(1343,4362534944),(1344,35737819152409),(1346,133055605498061),(1347,1099010815867715793),(1348,66526359715872),(1349,8634058098081557733406),(1350,12765628834750780792858),(1351,1085492868750647441),(1353,102816149790875),(1354,1117024664621293736),(1355,16644243545),(1356,711652312129151006),(1357,1117025764669874381),(1358,113259898937422),(1359,128653061865561),(1361,127004197142558),(1363,1085473625149415478),(1364,1585337445699518496),(1365,869293696008462390),(1366,65288783476248604570755208),(1367,927828388281180175),(1368,414375150545666077),(1369,75263159357832243644145800),(1370,6899843479325908344970),(1371,8633913992795529773191),(1372,120406858768467),(1373,1058471271456170138),(1375,130305752514731),(1376,132506923434160),(1377,995415927058317345),(1378,8634112174271025463430),(1379,8634112168221497196715),(1380,864776894657339417),(1381,96768768565387),(1382,869289297358077982),(1383,8892389113697733558444),(1384,8080619765770251149339),(1385,129207314800841),(1386,72544220132995625224077456),(1387,1026919682832433320),(1388,1026926829993599151),(1389,1116991675178483832),(1390,129208052998283),(1391,8043645190834743615543),(1392,1116998271307816990),(1393,869296994207989818),(1394,124806650757288),(1395,1026919682631073959),(1396,132502896590993),(1397,279804675381591002585202180125),(1398,87421711753363),(1399,1040437628540108969),(1400,576504187979350030),(1401,1053941280395296874),(1402,1026919682631098536),(1403,981886976972283931),(1404,810742502202146832),(1405,1630433370859986986),(1406,1085495067438088337),(1407,1396146674501730335),(1408,708167596529302768272017711126),(1410,1085496716772778129),(1411,96768768680071),(1412,175929981149209),(1413,102815008792721),(1414,1058466873409659027),(1415,87971601817739),(1416,2028471242300489109506482273075206),(1417,117570471193471488694116358),(1418,4362534943),(1419,1085496718316134569),(1420,117570471175457090184601610),(1421,1085496718316142761),(1422,18777373889420711876228171802628988962),(1423,4362469408),(1424,11878801440),(1426,1558295504352665629),(1427,132506923532405),(1428,576523978181894170),(1430,576510785451458589),(1431,1085495067438227601),(1432,11437526291494759424041),(1433,6288294709540321106910483858055195),(1434,837753103238774817),(1435,284756435243629658348332335110),(1436,122406174417886809864421391),(1437,9150449835255571824662),(1438,1414189110826254383),(1440,1116978473857392668),(1441,22951780374),(1442,11812519982),(1443,2066283061724913590298),(1444,8855365002467409100888),(1446,1080950779504238625),(1447,1121528812259319953),(1448,86871619592215),(1450,1116971876787626000),(1451,96723215802819613362085920),(1452,1693423836756484184),(1453,7600923328665922953231),(1454,1085496718316085393),(1455,119852807479319),(1456,576496489585704977),(1457,62126769430560),(1458,85771571175457),(1459,1693419987324641335),(1460,226503757791264),(1461,9150395803062139101241),(1462,1012665177679264895597375979554),(1463,810742502202245148),(1464,6369256037377223101650376545656859),(1465,576477796478664718),(1466,4362469405),(1467,1080962878159519856),(1468,62128313196576),(1469,13651108582384392953911),(1470,8412584594056007590023),(1471,105563720744993),(1472,981890282352779328),(1473,856757874586225719177231212575),(1474,7084391984856363483169),(1475,1117024661869035577),(1476,837755296490463263),(1477,11437733490063571353655),(1479,15235293352),(1480,132506386440369),(1481,7600896314764337471503),(1484,1288061931101593622),(1485,1080969473886650401),(1486,105563317084191),(1488,981883686357368922),(1489,86871888822305),(1490,1085496718316282025),(1491,871584748658467005222938705952),(1493,9150566947541339070491),(1494,1116994972370542650),(1495,6641602578040793268257),(1496,1121522764005744785),(1497,15436283993),(1498,1080949682677350433),(1501,15235244200),(1502,981886983817895994),(1503,1000289707586574404256400736290),(1504,277330305759313974773785419810),(1505,8670987639219748421766),(1506,131951596798041),(1507,102264782659642),(1509,12618608894186114187286),(1510,1035947771532107803),(1511,1414162721943052317),(1512,172634801659954),(1513,1116991675178483801),(1514,136351924822074),(1515,869290946692645017),(1516,1117012562409136157),(1517,981871590654828571),(1518,986380138353778822),(1519,111612242813067),(1520,105563720712225),(1521,864793393237540897),(1522,842260551761551505),(1523,1035924132905336865),(1524,7084391984306607669281),(1525,68915413320603656676008073),(1526,927847086958428193),(1527,120410617389210),(1528,120407060594771),(1529,126456723390497),(1530,1085496714625147049),(1531,7084261373319203307553),(1532,105563586428961),(1533,9150427321111833264248),(1534,203417369329699),(1536,114363102224523),(1537,1085496717980680366),(1538,70729060313450381449445510),(1539,132505984000176),(1540,576478346570055694),(1541,8855364983772758269967),(1542,869294244489199649),(1543,125906967576609),(1544,16175112400),(1545,990912328505090187),(1546,8855121781696299016225),(1547,1950129011758137376),(1548,235851150409750),(1549,8855279415932480438384),(1550,126456387985547),(1551,106394327428013047157358624),(1552,579421832443497163427190292510),(1553,12765561280206010277919),(1554,1053947873034772511),(1555,981890282486972449),(1556,1053921484755968033),(1557,1053947876525031457),(1558,1053947876122378273),(1559,70728027219216661935603818),(1560,1080983771161509969),(1561,1058466322848080019),(1562,1080977170870444062),(1563,11806492730053185962031),(1564,38690090848684714022527008),(1568,1080949679992610849),(1569,96723215838848410381058080),(1570,1026926829188128915),(1571,1932106368723574816),(1572,842269349062525062),(1574,86865781112865),(1575,106113543651473),(1576,105563317338135),(1577,11812552750),(1580,10551893412126692392977),(1581,10551803340134145040398),(1583,16174940333),(1584,1950129011758071840),(1590,4722848400468722704410),(1591,869282149592932502),(1592,103371201222221288081719318),(1594,576523980396781594),(1595,75264524664629065212895377),(1596,1932107468168167494),(1597,1558308699096301594),(1598,10604183582),(1599,132503030800430),(1601,11409866798),(1602,11437499272096353927190),(1603,126455246938158),(1604,1012665177679242374300435759121),(1605,9150287688078612226075),(1607,1558308699163549722)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568399,get4 s2568399 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568399 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37a086c2ad0001 0x1ac604424f83e2 0xc8c5d142ad806e 0x3142160c141173a) (w 0x1bc218cc0ad0262 0xdc61b44058262 0x3dc1c8848e897f 0xa1607982848723)) (q (w 0x77c14f82d5040d 0xa7c122888e83bf 0x1f72103c03711ba 0x1d02282c6db00c2) (w 0xaac00045519532 0x134e26980008557 0x13422b9c8670001 0x15dc00044d18ac6))) (q (q (w 0xce601b83388aef 0xac2199c0370665 0xdc26542b18ac6 0x131e01b84c68997) (w 0x168a2c8c0370b41 0xdc2ce4593806e 0x167e01b859e8b3b 0x10aa211c4230001)) (q (w 0x158c216442b8ac6 0x109e2138000885b 0x152a2a6c0370a99 0xdc264454b806e) (w 0xabe2b182ae8993 0x22aa19ac0370669 0x158c35a45a1806e 0x16fe2b186308b47)))) (q (q (q (w 0x214a2e1c0371291 0xdc31e45f5806e 0x180e01b882a8bf7 0x162a307c0371065) (w 0xdc2f1458b8ac6 0x184601b88348bc7 0x1af20f1c03703c5 0xdc35d462b806e)) (q (w 0x18be01b88508c5b 0x25322dec0370b79 0xdc4b74631806e 0x194e01b89808c7b) (w 0x25b22c2c5850001 0x158c3c2465f806e 0x19be2b1866e8d6b 0x238235dc56313b1))) (q (q (w 0xdc17146bd8ac6 0xd2e01b834a85c7 0x2370c0371071 0x158c0634701921e) (w 0x5de01b8176818f 0x269238fc0371371 0xdc4974727806e 0x1dae01b897e8e7f)) (q (w 0x18a23bfc03715e1 0xdc5964629806e 0x1e2601b8a188f0b 0x250a228c03708a1) (w 0xdc5ac47a1806e 0x1f4e01b88b48f6f 0xec23f1c0371455 0xdc36643b1806e))))) (q (q (q (q (w 0x9ae01b826a8d9b 0x2ca23f8c037174d 0xdc3c347f7806e 0x200601b89768f0f) (w 0x2a6a112c0370449 0xdc62148038ac6 0x185e2b18616901b 0x11d2409c0371841)) (q (w 0xdc6304475806e 0x206e01b8c74902f 0x21a23bac5630ee9 0x25140004823806e) (w 0x20ce01b88dc9057 0x58a41ac03716ad 0x82c0004163806e 0x1a4e01b86928417))) (q (q (w 0x10c22d2c0370b49 0x158c10c4431806e 0x20e62b189d28433 0x2aa2019c5630065) (w 0xdc4e54851806e 0x219e01b8b7290a7 0x305a434c03712e9 0x158c5424873806e)) (q (w 0x190e2b18642911f 0x22a9c0370aa5 0x158c51040018aea 0x226601b88988aeb) (w 0xf2a44dc5631145 0xdc2d443cb806e 0x227601b8c6c8b53 0x27d244fc0371275)))) (q (q (q (w 0xdc47448a3806e 0x22ae01b8b60914b 0x2182456c037124d 0xdc61c4861806e) (w 0x1e062b187809167 0x16b2125c0370495 0x158c2ee45ad806e 0x1d601b80748ac7)) (q (w 0x217a144c0370511 0xdc21045dd806e 0x163601b858c8843 0x17aa33ac0370ce9) (w 0x2d543694037806e 0x217e5ec87208bd7 0x18b245acb811519 0x85c4bc48c18cce))) (q (q (w 0x95c55842178006 0x187416648dd87ee 0x89c41148e18c6a 0x23d623487f291d3) (w 0x24363d485a50f55 0x170a487c3fb1639 0x2ef42e149178942 0x1ed45bc87a8924b)) (q (w 0x24be14f85f4924f 0x24ee38d81670e75 0x184244ec29f1139 0x206a49fc82b0af6) (w 0xc4c3c7494381de 0x5ec53f494582f6 0x1e4c5bc879e9293 0x233455580309297)))))) (q (q (q (q (q (w 0x11242a183c311fa 0x112433783250eca 0x1b3c41c837d0eca 0x15145bc89030f26) (w 0x129c3ca84a10f32 0x157a018c4610e16 0x1e6c01e827f09de 0xe2c55f8519078e)) (q (w 0x19ba1bec52b0f3a 0x16f4347837d1272 0x11f404b86bb0626 0x1284018879f012e) (w 0xfb438584a70f2a 0x1ad2018c4610996 0x11621bec94f087e 0x2842ce83710aca))) (q (q (w 0x88c2af85d709f2 0xcdc28c851504ae 0xd4421f88f70716 0x19842f186ab07da) (w 0xb9c2de868f0c5e 0x88e23085c105ca 0xdf4111834506b5 0x14ac3ce81230c76)) (q (w 0x1e8c3a286bb08fa 0x1e643c887470f2e 0x1c2c25387950942 0x1e3c23084cb07da) (w 0x88e3cf865d0062 0xa94172890f163d 0x1e3c111865d0f46 0x1d1c3cb84cb0062)))) (q (q (q (w 0x1c2c25484610f22 0xc42f186768063 0x27b4520876c8063 0x5e439486ed0d9e) (w 0x88e0b0816702ea 0x1c2c25387950062 0x118411185c28063 0x19ba111c0310e16)) (q (w 0xd161aa839f0966 0x250c2e189450f19 0x118401882230f2a 0x220c31540318e16) (w 0xc21e1c6990447 0xfc63d4449863a 0x172407b814d007f 0x2a242e183710906))) (q (q (w 0x177c1e180b1016e 0x1e5223ec62f0cd6 0x198433584b71706 0x1184250862f0b86) (w 0x1e3a259c7290062 0x150e0188515864e 0x18d43cf8547066d 0x243c19b45478bc6)) (q (w 0x159c16387948acb 0x7f436682ff01f2 0xdc4240848a858f 0x175c3388647095a) (w 0x23bc3ce82c70c02 0x15ec2be85650f3e 0x164c2ce82e505ce 0x4ac3c887470f2e))))) (q (q (q (q (w 0x18d43d1878d0062 0x1a8431786610d56 0x1a3c09185e10c56 0x20b42e183b70b7a) (w 0x5bc2f1867708c2 0x246c19b42c78e52 0xfb416384f90a8e 0x19dc2a1816f105a)) (q (w 0x1ca423085e30c6a 0x244a163c4b30892 0x19dc26544ad839e 0x150e0ba870a8967) (w 0x1e3c2b3c3270e15 0x164e376818102ea 0x27e44f983211555 0x5e43674601864a))) (q (q (w 0x59c39485930c02 0x14522c9c17b0f1e 0x164e2c9870b0306 0x4d228acc4d0a29) (w 0x233209ac15b13da 0x4d428a46718652 0x1804394413582c2 0x1c2c0bd81670f1e)) (q (w 0x150c3764135826a 0x6043c74515826a 0x145409a86ed064e 0x4d42c986ce826b) (w 0x145638482fe826b 0x1ada2a1c4690b85 0x10dc46c459387da 0x1aee26c82330c03)))) (q (q (q (w 0x222c39383ed144d 0x1d162a081bd0942 0x1d12206c40d0ac1 0x222c283840d17f2) (w 0xc9425b8541037a 0x15bc070849c881b 0xef43d8829f0fee 0x18ac350857b18be)) (q (w 0x150411c8507138e 0x294c0de86bb0636 0x1504119855b081a 0x1c342768948877b) (w 0x18a4404440d8f4a 0xf4206849d853e 0xc942df8a031806 0x1aec1de832b0636))) (q (q (w 0xb7411f83328a0f 0x189431d803d0962 0x8fe14f85e105fe 0x1aec09182330869) (w 0x2d040738708886b 0xbfc11f843505ba 0xc6c09187f70bc2 0x1aec14f83bd0656)) (q (w 0x18a4277803c847f 0xc9414f823f0f8e 0x1504283855b045a 0xc9420686bb0466) (w 0x8fe1de832b0636 0x156c11f84eb0a49 0x1504119822d0a0e 0xef62348610847f))))))) (q (q (q (q (q (q (w 0x10363e6817b0e41 0xef6192832b077a 0xfb452984a10d6d 0x2fe420682870aba) (w 0x15ec19285410656 0x2e042c943bd877a 0x150420682dd13ee 0xef4192832b047e)) (q (w 0x1e940bd870c877b 0x300c3148b70886b 0x13642df829f0fee 0xf409185e1086a) (w 0x25c11f8bf915d2 0xc6c116832b0472 0x128439344b1877a 0x15861f687268a0f))) (q (q (w 0x1eac23487a10e55 0x11a4492456f8e1a 0x286c39546bb8f72 0x177442f470995fe) (w 0x82412847458e4e 0x1e8618d87b08edb 0xcac3d08bcd0fed 0x141c2dd47a1847e)) (q (w 0x1a84266856d0af6 0x1efa416c3ed0c56 0x15ec2cf82dd053a 0x23ac1f0850714a6) (w 0x156c1f684f9105a 0x8b462f890905fe 0xbec14f82390466 0x1e8419584b10a82)))) (q (q (q (w 0x18ac41381230bc2 0x132211cc325047e 0x167c2bd85bb0942 0x18dc31c88270cf6) (w 0x1ee427687a5066a 0x1fca14ec55b09f2 0x20a419a40ef81de 0x8e414e43e18b3e)) (q (w 0xc6c1198c5f07da 0x12c42a087a10b1e 0xb741f04239864a 0x3be0778720853b) (w 0x8e426c82390c01 0x2e4456742338466 0x3034357423994c2 0x204c3188c2487c3))) (q (q (w 0x14403f44b197da 0xa34285407f850e 0xbc194807f001a 0x303c5f088ed151e) (w 0xa1e25c81610d5e 0x35417582f10019 0xa1e193828681ab 0x141e39b81670e2d)) (q (w 0x2a3c1ad802f1251 0x14dc453450b851e 0x166441588bb086e 0x23c04883130e1a) (w 0x1c841478009000a 0x26c06a4599812e 0x113425787130b32 0x2425080570a16))))) (q (q (q (q (w 0xf1614783c48b33 0x141c5d181670b31 0xef40b089ff078a 0xa1c5bf8135012e) (w 0x22ec2878a608b33 0x11a4306882b1546 0x28c04783130ade 0x113425780d50e66)) (q (w 0x142c1a8809b0882 0x166463e87051746 0xef428383c500ae 0x27fc04b828f026a) (w 0x14004828716fe 0x37a02bc4a102c2 0x2a06acb7d004e 0x2faa143c2eb05e2))) (q (q (w 0x18cc14380df0642 0xbae223844f01aa 0x2a3c1ad802f00f9 0x141c02b8ba305d6) (w 0x5844ff83c5051e 0x2dfc09a8097077a 0xf16143834085d7 0x1da220c1670d01)) (q (w 0x2e8c1e28441004e 0xa3c09a83bd05d6 0x2dfc4ff8507012e 0x3a02bc05702c2) (w 0xc9c02b407782da 0xbc0b0807c85d7 0x17521dec6af17c2 0x3dc20a864711e6)))) (q (q (q (w 0xfbc32a866101e6 0xe3c2d984570962 0x28bc6128bed0d6e 0x1d3c1b78461070a) (w 0xf160b787bb0f82 0x28a41e282bf01bd 0xf4523809d1566 0x5bc1de8281051a)) (q (w 0x12dc61384bb0942 0x1abc5f0802f00fe 0xd6c547816100ae 0x12ec25c82eb0d5e) (w 0x16040f1407f80ae 0xd3432286890d4a 0x1aac1f7841b082a 0x178c35b8bed1026))) (q (q (w 0x151453d82b3145e 0xdbc399872f0e6a 0x22bc1c284610d5e 0xd6c63e84b70942) (w 0x1fc02b84b90976 0x29ec15f8aac813b 0x2a3c017809d00fa 0xd6c0b086af17c2)) (q (w 0x15c25c84bb00fe 0x303a017c057064e 0xbe02b802f064e 0x219a02bc3270a0d) (w 0x16c507407f840e 0x10140c08ac880b7 0x1be40b98716813b 0xbae070876a840f)))))) (q (q (q (q (q (w 0xe160ac834d853e 0xef657c817916dd 0xf1638681790da1 0x110626782c50ad9) (w 0x1a0c17f862903f2 0x3d407881c70ba6 0xa7c03f85f505a2 0x1a8409185e10c4a)) (q (w 0x50c3fb44478c56 0x2f5c5664143888e 0x16e447d4447864a 0x113e20d89de889b) (w 0x170c25085af1005 0x2de43cf86e107da 0xdf422bc461026a 0x170c2508795079e))) (q (q (w 0x78a1bec461026a 0x78e21e84330d0e 0x2244219c641089d 0x220c1db81e3028e) (w 0x170c31586e1104e 0x4d43c8879708c2 0x1e8c2a280310256 0x10f42a3859c83c7)) (q (w 0x4ac3c88797028e 0xfec1db862b104e 0xc437083270f1e 0x4d43cf87a30b86) (w 0x10cc241443d88c2 0x170c3c88797087a 0x1b841fd862b1106 0x19743cf8461026a)))) (q (q (q (w 0x1b3c30d86708867 0x10cc0f183fd0656 0x11843c986e10cba 0xdf40f1c031026a) (w 0xdf63cc84810e86 0x7f415180fb0609 0x19142f481ad017a 0x6c1b8879d0906)) (q (w 0x1e7c1e1877b0e86 0xba417382e50aca 0x1e643c887470f2e 0x220c25284a30dc2) (w 0x18d4316887b0c56 0x1e340a087a30bc6 0x11842e1865d0dd6 0xb9e3c78795026a))) (q (q (w 0xb9c3c380710c21 0x118432e87a30f1e 0x1c60188327026a 0x1c4394847d0915) (w 0x18ac32e88830f46 0x1d1c3cb84610f2a 0xb1a038c1350f22 0x78c3cd42c78cba)) (q (w 0xdf43cd41e3879e 0x78c3c98b790f3e 0x1c6038813508c2 0x3ee15180fb0ed5) (w 0x2f42e4806310b1 0xdc444885e901f6 0xf0c3bd84a30036 0x18ac44186e10b86))))) (q (q (q (q (w 0x1e4a07dc62f0bbe 0x3ec3ca888f08ae 0x11fc06584490f1a 0x1e443a3879708c2) (w 0xebc1aa834f026a 0xb1a038c0710ee6 0x20ca038c071026e 0x7a456b40cb81fa)) (q (w 0x3f615e82ae81f7 0x250a0f1c1351295 0x2dbc5d085e50c42 0xabe25389428547) (w 0xaf637286f50dde 0x31a173c6a10c55 0x106c4da42e9822e 0x81c53f430595be))) (q (q (w 0x291c5b58ae71496 0xbec0d28317079a 0x163c0e781d305d2 0x1d52103c84b034b) (w 0x225c63d86a9071e 0xdf646080e10226 0xebe3de813b14fd 0x207a1e6c2dd0669)) (q (w 0x2354236873f0ad2 0x3ec49186f11676 0x220c3e18a49156a 0x18ac49080a3104e) (w 0xba418b830902be 0x95410381370b1e 0xc4c0d2825304ae 0xdf4060809c81f7)))) (q (q (q (w 0x5840ad815d020a 0x24cc3f9437d85d2 0x1a542bc80e10236 0x18b447486671496) (w 0x3ec3f287cd102a 0x94c12b82e906fa 0xc4c0d2858f040e 0x2fec1b589a281f7)) (q (w 0x18ec406437d8236 0x312422f8a4b0cc6 0x1fcc1ae836b0836 0xdf40af80a31346) (w 0x12bc205819a8867 0x10f60ad8a4b0c0e 0x13dc2ab81ed1529 0x10f20f6c8b106d6))) (q (q (w 0x56c0b08433063a 0xba440387cd06fa 0xaa1becc490b1e 0x58412982571242) (w 0x88c22e4433947a 0x28c21989a306ba 0x292c1be811302be 0x95c07d81ed1892)) (q (w 0x81c268825504a6 0xba42c78137034a 0xcca07dc313007a 0x1d320d2c1230c76) (w 0x1cda0f6c1150232 0x27b4093420782b6 0x15c1de8a411422 0x6e40df8161175e)))))))) (q (q (q (q (q (q (q (w 0x220419384bd037a 0x170a02bc35706b2 0x6e40df84d917a6 0x313c57c4127837a) (w 0x1cdc60887ff0db2 0x19dc07080e707da 0x6fc2f187f70e4e 0x220425081bd0372)) (q (w 0x1e6402b83270e2e 0x22042508057024e 0x3e410340578f5e 0xe2c0fb82c9024f) (w 0x138c0df82310a4a 0x220425084e70372 0x1b2118c7e90f5e 0x4c041839300de))) (q (q (w 0x2094611899510b6 0x303c5228b1f0e4e 0x1f3c3ad83cf02b6 0x48c42481b9148e) (w 0x8c43fd862d0cce 0x1ebc09c813d0fd2 0x15c19684b70942 0x8f444081bd037e)) (q (w 0xe3c4ca82068027 0x18b433380130fb6 0x4f43f482310ff6 0x12dc25087af0272) (w 0x6f40df8057065a 0x49c45640139102 0x8c43fd8013007a 0x4e409e84b70fd2)))) (q (q (q (w 0x6fc3d78057065a 0x792009c881037a 0x139453f85c305a6 0x1c5c0bd88810942) (w 0xc4c52384e9063a 0x6f40df81b90026 0x5ec5b58a7e80af 0xc4c523831d0e2e)) (q (w 0x6f40df81b90026 0x11a4152401380ae 0x9bc2a6405785ba 0x88c22d406f87fe) (w 0x1d04093c4690107 0x4f61f6854c8273 0xcda0dcc1eb0c5d 0xe420841bd923e))) (q (q (w 0x30c23c88d1079e 0xd4406480231332 0x6fe00980910856 0xd440df84091385) (w 0x124446888e50856 0x324011899907d6 0x6fe26c80130122 0x2c7a0f2c5dd0f99)) (q (w 0x11a437181eb84de 0x198422d8a5703ca 0x108c36086af0c5e 0x23441f684130146) (w 0x4c0df80910192 0x79431a8834840f 0x8d4129803d0bc6 0x81c2d183ed0b76))))) (q (q (q (q (w 0x124446888e50042 0x244064802307d6 0xf2103c6af037e 0x168402e823191a6) (w 0x1d0437183130006 0x8420980a3024e 0x244064802311ca 0x81c3e58207037e)) (q (w 0x4c18780d4824f 0xb4c1668bd506ea 0x2184446816101be 0x19dc330862508b6) (w 0x108c2f1862f0246 0x49c423843f088a 0x30c20980a3037e 0x32446883ed003a))) (q (q (w 0x1d9200ec0130122 0x2a1c20841278812 0x27fa093c383024e 0x168c093405580aa) (w 0x124400e88d5086e 0x8446883eb1332 0x244064802311ca 0x32420888d0803b)) (q (w 0x74214835506a2 0x58402a41278122 0x6fe1d683ea80ab 0x49c47780230006) (w 0x110c1aa8a510192 0x49e048801d0852 0x4e605184d90271 0x81e234898308b5)))) (q (q (q (w 0x3cc3b7880513a9 0x123c23484a501ee 0x19ac22d8b430912 0x44051862f0cc2) (w 0x8c1f5838b0272 0x10b426c84130192 0x35211ac091003a 0x9560098a0d064a)) (q (w 0x8d43f982070f7d 0x111405184d904aa 0x23441f684290272 0x259421680c3024e) (w 0x104c04880c9003a 0x30e0b686d6803b 0x1bba03bc0770c65 0x12ca093c72b02d6))) (q (q (w 0xd740dc41398cb6 0x10fc01c8764840f 0x10ac44784910742 0x13642d183cf085a) (w 0x116c1f68138846b 0x28c0628a9711a2 0x24411a80910826 0xd541cd84288273)) (q (w 0x13645e98082846b 0x10b40d881af0366 0x104c05183a1074a 0x7409c80c10122) (w 0x6c61f68744835f 0x10b421b84d91362 0x8d41d6842906a2 0x4e40c281af0122)))))) (q (q (q (q (q (w 0xeb4025815b003a 0x6bc048801d046a 0x1d44455800e835f 0xf40ad818d0316) (w 0x6bc1d18a0f092a 0x7409c80910182 0x28c1ae845e801f 0x3c1f541398826)) (q (w 0x3e20980a3040e 0x1d620d7c185161d 0xfac1c58495091e 0x56c048841301c2) (w 0x18bc330866b0272 0x4e600e800f02c2 0x7406084d9152d 0x10b420980a30106))) (q (q (w 0x12540ad40838122 0x4e401183eb0106 0x20e0078161003a 0xdb209cc1610ef1) (w 0x10a41a88139086e 0x20c0018091085a 0x284209cc00f003a 0x4e400e800f02c2)) (q (w 0x1144396400f8106 0x48c2828a04803b 0xd541cf866e8107 0x6ce009835a8273) (w 0x32103c0131115 0x4c005400d8026 0x1e00980068017 0x270a11ac013138d)))) (q (q (q (w 0x4c3a142558026 0xc3e00984b48593 0x2822196c01308f1 0x4c35f43338026) (w 0xd66009870086af 0x28021adc01311ed 0x4c4fe43758026 0xe4e00986c086fb)) (q (w 0x2b621d2c0131485 0x4c57a43ad8026 0x108e0098888877b 0xbba214c01318ed) (w 0x4c54742ef8026 0x10ce0098ad6885b 0xc521dfc013077d 0x4c11543158026))) (q (q (w 0x10f6009885c8457 0x265a224c013135d 0x4c57344578026 0xa4e009829288bb) (w 0x2aea205c0130815 0x4c06844798026 0x11fe0098c4481a3 0xa0a11bc013046d)) (q (w 0x4c06a42838026 0xa1e009828681ab 0x18a2009c0130545 0x38445642a3853e) (w 0xd0453c83a48913 0x23fc10f448f926a 0x27fc428449584a2 0xb0c5388ac0894b))))) (q (q (q (q (w 0x131c1f6883d0942 0x1d02258c4690996 0xc4c39544b389b2 0x19842348458896b) (w 0xa7c3ea85710d46 0xd241a184370b1e 0xd2618987a7068e 0x11642c784690fa9)) (q (w 0xd1c1a185b30cc2 0xc841d243438692 0xd1e13f8bf504fe 0x15c21a4cad306b5) (w 0xd0c3e842e785ce 0x12be25782548687 0x5321a1c3430f21 0x157225cc06501ee))) (q (q (w 0x24c09044bb885a 0x1e2c21941218936 0x12f610a80db11fe 0xef2271c4770b85) (w 0x2c4422d44e5845a 0x2bfc01d82a689cf 0x18944c789e505a2 0x183a153c3431092)) (q (w 0x97429a44e986ba 0xcd2114c22904c6 0x5f43e9417382e6 0x1b842538c3082fb) (w 0x2e1c53f45058b86 0x141e2f186350b8a 0x90c153450b865e 0x1684091882300ce)))) (q (q (q (w 0xfb41f242a78172 0x5c4e043e5891a 0x6e4233803b01e6 0x106c1e185a10cbe) (w 0x26ec161450f8686 0x151e23486568a6b 0x120a2a6c46b0995 0x177c1f984b91632)) (q (w 0xd0c31786e10b86 0x34629a80d087e7 0x1f2229ac3430ee1 0x21420dec313037a) (w 0x59c39e45658942 0x29fc3e4456f8e3a 0x167e2c788188b33 0x45439e80e10369))) (q (q (w 0x42c08a856f0f3e 0x16be2138bef0b47 0x15bc4b0883110a1 0x126425085af0e3a) (w 0x20643da84270b46 0x150a2d7c73d0172 0x109c2d184990942 0x2ed22dcc4d91032)) (q (w 0x109c2d18a4117de 0x13642dc81610b5e 0x295c2e145af8f3e 0x255400045b989b2) (w 0x127c2d780050ae6 0x127e00485a3084e 0x424f843709a9 0x2400285af0ae6))))))) (q (q (q (q (q (q (w 0x1b8224fc4270b46 0xf2a2d7c86907aa 0x3f424f43cb978a 0x2dda300c31301fb) (w 0x3f415483071202 0x2c7a154c0fd0636 0x2794168860d8486 0x188631585db0172)) (q (w 0x1f2431088950e79 0x2d32310c5b30bbe 0xf4310816102b2 0xa5430087c90552) (w 0x1e7c0028009011e 0x168207ec5a301fa 0x1cf460582a98172 0x5bc18887c88c03))) (q (q (w 0x202a310c73d0ade 0x163c52b46318b1e 0x18de2098a2d0c67 0x168c248c4910665) (w 0xa7c31488108caf 0x197601e849f0f6a 0x197458686571239 0x295c26546578b46)) (q (w 0x196c1f6867700aa 0x163c1b2863707d2 0x6cc3cf880b0816 0x22c21280090736) (w 0x1244048815f0e7a 0x168c248849b0b46 0x22e32b879e80ab 0x12462d1805517dd)))) (q (q (q (w 0x8ee46981c30475 0x2474004815f0146 0xa7c04585a300aa 0x25e231bc49f0f6a) (w 0x2062329c65303ee 0x19dc2c784990aca 0xa7c329898f0be6 0x12442b78a330f6a)) (q (w 0x15400286370e7a 0x1e7c045849f0b46 0x28f45f7856e8117 0x15602a85a302c2) (w 0x29fa045c3130115 0x15604587c900aa 0x22c02a8631170d 0x1f8c05c879e80ab))) (q (q (w 0x22e02a87e10e7a 0x6f40ad8a0d0795 0x18d4250823d0fc2 0x225405f85e30cee) (w 0x168c02a808b11be 0x2e6c1888bb48117 0x6f44498620837b 0xf2045c08b02c2)) (q (w 0x154004808b0756 0x12b436f408b8b46 0x1f843008c59007a 0x1cf405c862f0bbe) (w 0x1e7c40581d50c42 0x3f40458a1f00aa 0x174c30581c88117 0x197c2d080f500d2))))) (q (q (q (q (w 0x116a07ec3430fc6 0x18cc317866117e2 0x177c5cc871d1016 0x22c3da85a30c5e) (w 0x6ca0dec73d0172 0xc3c24c8139084a 0x6f60de879e83ab 0x6f405f8c6f0b31)) (q (w 0x210426443118b46 0x1b545ba82670dc2 0xd0c36f87fd0ece 0x5640c2818b0e3a) (w 0x31bc3e482d505b2 0x19dc02a897d0622 0x168c0de80bf0bc6 0x167c40540558f3e))) (q (q (w 0xa7c02a86ff0bf6 0x127c04587b50f3e 0x22e470833480ab 0x24440808055109d) (w 0x1f2453a86de8623 0xeae38e8c4102f2 0x1fbc1d5881b0b71 0x40402a80e1017e)) (q (w 0x131a188c3111222 0x5f21d5c84f176a 0x2f1401b417d85b6 0x1bfc36f817100aa) (w 0x1c7201bc71d0622 0x172c080838b0cca 0x18bc335800502be 0x5ca0b8c0550fde)))) (q (q (q (w 0xdc21b417385b6 0x5cc3e4817114ea 0x1e7c2f186350e3a 0x57a01bc3110dfe) (w 0x94a01bc0370202 0xce40b8c03d04ae 0x17fc36f8c1502fa 0x5cc167871d0386)) (q (w 0x1f220b9c6ff05b6 0x48c3128173064e 0x2343cf85e30c6a 0xde18880370146) (w 0xdc0b9cbc50755 0x1542f186770622 0x5f6080815a806f 0x9ac1718c890495))) (q (q (w 0x62436f87c9128e 0x18d40be8161030e 0x1bfc3fe87670bc6 0x1f8402a87ef0622) (w 0x5f63cf8343006e 0x1c745da8bc50a09 0xc4402a803702fa 0xc4c0b487c8806f)) (q (w 0xc740b9867f0c76 0xc4437f80550f3e 0x17da01bc0370f6a 0x5a63da8877053e) (w 0x173a0bec34303f5 0xd0c2e941878686 0x92e1a185d483f7 0x51a135c3430ed1)))))) (q (q (q (q (q (w 0xd0c32241478686 0xc461a1889085c7 0x17221e5c3430c8d 0xd0c2e644918686) (w 0xd2e1a1834a893f 0x3922cfc3430eed 0xd0c59c40e58686 0x16e61a18b188b47)) (q (w 0x14ca2e4c3431625 0xd0c05045338686 0x17361a18aea8143 0x18fa1c0c3430701) (w 0xd0c21845cf8686 0x1b61a1806c8863 0x4ca2e9c343121d 0xd0c03c41338686))) (q (q (w 0x120e1a1848280f3 0x50a23ec34308f9 0x50422541438686 0x112e5c28be88687) (w 0x10c20a9c1530979 0x2414199443182ce 0xc2e583eb09ea 0x22144c744f58746)) (q (w 0xe8c19945d58172 0x75e1d181d68667 0x2e22300c8ad0e55 0xa84168462180fe) (w 0x47c07086208c63 0x2e427a803d021e 0x75a087c333026a 0x284c1ad4621886e)))) (q (q (q (w 0x1cec3508449099a 0x18ce44e829f0c56 0x4d4310810f0e56 0x47c07084f5007a) (w 0xccc1d188210232 0x13d4319803c821f 0xe8c394882101c2 0xccc08f81190e56)) (q (w 0x1e32310c1d7086e 0x104c2ea83c70d9a 0x38427a803d06b6 0x43c1f5835d1042) (w 0xccc08f83a30c42 0x43c2798448821f 0x43e1d181d707d6 0x6ac0878b0d1785))) (q (q (w 0x51a0ebc093021e 0x1244188433388c6 0x18bc2b48c1886b7 0xb84056889f0bea) (w 0xdc41db8b108747 0xb744f185908893 0xbfc020830089eb 0xc0612585828083)) (q (w 0x19ec22d8ab9098d 0x15a631a86390cb6 0x5fe36d817f0df5 0x24d42af81f105f1) (w 0x283a0f8c27f0682 0xa2c4df42f9918e 0x104c18788448b07 0x215451e8a0e8bab))))) (q (q (q (q (w 0x21544e44621961e 0x1e940b7872a8c67 0x16e51e805a8c6f 0x1ec2c4804f17ed) (w 0x1abc5bf8be102c2 0xb241278a60809f 0x2dfc029809f00f7 0x5845f086af005a)) (q (w 0x10b4027409f84f6 0x26403d404f8d5e 0xb4029809f009e 0x9ec3578be116fe) (w 0x121c0dc402d82c2 0x14e4ac879e809f 0xa7c17080a70bed 0x242443583cc80f7))) (q (q (w 0x29e16188cc813f 0x2c5458f85f10265 0x3a44f585c30e4e 0xf6c1d987268267) (w 0x93e317865507de 0x9ee3df80f90f49 0x120a164c3f908f5 0xf6c00b83730922)) (q (w 0x12e4079848507b2 0xc4423785c287b3 0xfcc237831087df 0x18bc2ef84b90b72) (w 0xfe65c4872a8623 0xf21c2c0a30709 0x50c09a442d942e 0x124427085d08287)))) (q (q (q (w 0xa7c0fc81ff0ada 0x2e4c4334485833e 0x2e942df407f80fe 0x2c03b4487959e) (w 0xc9c0144077800e 0x1626193869a8053 0xea220cc4190f89 0xf22f8c1ab034e)) (q (w 0x38441945f795d2 0x1916140803c8c7f 0x191e0ac80bf185d 0x191c08181010d51) (w 0xdac201410193da 0x1c6a081c0031162 0x30b4614817b0202 0x4060b087c71856))) (q (q (w 0x25cc579417b864e 0xa1e1908325050e 0x5e436e81750dfa 0x100e0bd871b0202) (w 0x100c35480bf14e9 0x1b740ba86fd13da 0x1c6c49d810102f2 0x2fc0ae410182f6)) (q (w 0x6344f682870d52 0xc841198af282f7 0xa1e0c685830f3a 0x4042ee81991029) (w 0x1b74143881107fe 0x3c0ae417b82f6 0x100e18987b2850f 0x19dc40084750621))))))))) (q (q (q (q (q (q (q (q (w 0x40432f46478bc6 0x1e740bd873b0172 0x195e193871a8ca7 0x5ec39d865301ce) (w 0x214a0bdc3130f66 0x5ec54f465381c2 0x2b2c5ef85748cb7 0x2044404827f086e)) (q (w 0x2432d810116f2 0x1b8232ec10f0fbe 0x1e1a338c869103a 0x1cea340c6e112b6) (w 0x38408a87b300f6 0x1eca03dc49911f6 0x198c1898625059a 0x1bf405682e1136a))) (q (q (w 0x241a331c79d02f6 0x1ec35481d30626 0x40433184130932 0x66440a84370cba) (w 0x1ee3ce817b0dfa 0x128426386590d59 0x196c080843700f6 0x2b40cc881505c2)) (q (w 0x20243ce817b0dfa 0x170c253865680f7 0x2a7c03d87ed0202 0x7fc181407b82f6) (w 0x92c18987b301da 0x18b41bb80a110f6 0x1d8c54487870b86 0x1ec01e81010ff2)))) (q (q (q (w 0x66440a847705c2 0x1e7405280ab0cae 0x17d203dc17b0dfa 0xb8c3528581056e) (w 0x132c33c80ce814b 0x1e1c052837706f2 0x205403d847705c2 0x1e740bd86fd0332)) (q (w 0x12ac25487f90202 0x205423b889f0cae 0x1e740bd86fd0332 0x66440a84770b86) (w 0x2ae080817b0dfa 0x1bf40cc84e31029 0x2422067c10102f6 0x17b443d80cd025e))) (q (q (w 0x100c16686230c3e 0x195c03d80ab019e 0x66440a82e108ee 0x4043ce817b0dfa) (w 0x2ae079865e80f7 0xf2066c2090079 0x36c01e40cf91fe 0x4be34c87f281b7)) (q (w 0x22fa0bdc5af0b41 0x129c2e1419987da 0xade25e803c8413 0x176c44184f508b5) (w 0x2f042ce4303904e 0x27ac23e8c7886f3 0xec1db84e68807 0x170c3308371002e))))) (q (q (q (q (w 0x18bc434865f0b42 0xf0c3ab87e70dc2 0x1f643a9844888fb 0x5c0bd85c30dc2) (w 0x116c32f85a10076 0x5ee434862f0cc2 0xdc422786410905 0x170c37086610ef6)) (q (w 0x220c5e543718c5e 0x11263cd862b015a 0x182a106c2730419 0x219a227c1c903f6) (w 0x182424f806501ea 0xb3416882df0392 0xb7e0918625053e 0x31c44418303025d))) (q (q (w 0xb0c522412f9106 0x131e05c8c84897b 0x1d0457082a50e79 0x120c36c44e38e5a) (w 0x92a273c49100da 0xec42e780b1016e 0x7ba058c3710a1e 0x47e34a8213023e)) (q (w 0x143a13ac2750ed9 0x1ce43af87eb036e 0x1f745bc880a8763 0xb1617182c489eb) (w 0x16060cf819d0499 0x2bdc058803f1145 0x2ff4317866b0f1a 0xfe20d862d0d3e)))) (q (q (q (w 0x2ff401f80b90a1d 0x106c316869f0f02 0x2c644681e2807f 0xe92287cbd5124d) (w 0x1da2d7c935064a 0x9f42d74077801a 0x263c4ab45af97ae 0x8b611683a48bdb)) (q (w 0x12ea305c5e30c69 0x3164371461f8502 0x17742ef87410fca 0x165c1ee46238c5e) (w 0x195422a87410fca 0x18bc31186e10bba 0x1156234880e87bb 0x1d042cbcae10b81))) (q (q (w 0x19063db88048c47 0x1e3438584310f29 0x1232218c7970e8e 0x6d21e9c72707a6) (w 0x10c41a1814116fe 0x1fcc31d83cc8caf 0x2b6a32cc1230f7e 0xca4195833705ee)) (q (w 0x11bc034835a85ef 0x95c18886810b42 0x13b43dc882312e2 0x2bdc23a87ad0e96) (w 0x19ec13d80f901e6 0xd6e31785df0972 0x196e19588fd15c9 0x2c5c32d84a11035)))))) (q (q (q (q (q (w 0xc4232ec53701a2 0x1eb43dc878d12e2 0xc46317867b08ea 0xf3c1ad865d0bd9) (w 0x18bc2ef833b0cce 0x2d7c497435b8cae 0x1efc3f9879505ba 0x30aa1adc35b0f56)) (q (w 0x106c07c85590cba 0xf3c1ad8c270c6e 0x50419d86670cae 0x5f400d877e86b7) (w 0x1794486838f0566 0x16d429585410f66 0x1eb41e7855d1582 0xb2412b825d07da))) (q (q (w 0x9ec07987b9102e 0xf3c1568b0110b2 0x1ac31786550bbe 0x9ee091835b007a) (w 0x1a142678b270e3d 0x2dc2508c2b0496 0x54461185590722 0x9ec31b841b050a)) (q (w 0x177c0a0833b0cce 0x1ac2c0862f0cc2 0x48c30a835b007a 0x15f414e81ca82a3) (w 0x1a2c1e5860909fe 0x97400c824b093e 0xe6400d83de8033 0xbf42bf864903f6)))) (q (q (q (w 0x96400c88c5049a 0xcdc07a80f104ba 0x25c412782ad1602 0x309c3d587bf0fe6) (w 0x1ac2c081510fce 0x18ec30a835b007a 0x1a7c2ef86550cf6 0x50419d862f0246)) (q (w 0x6621b83cf0a8a 0x36401380910191 0x6401f401b81be 0x18d41e640c9886e) (w 0x1fcc16e899d0c3a 0x1eac3ca829f0f7e 0x2fb2064c4370192 0x196c60140df8282))) (q (q (w 0xcac52341518a6e 0x3220e5c61b0652 0x37c5bf81cb02de 0x50400c80c90d5e) (w 0x3262768a7e8033 0x37e07c87f70f45 0x72e323847307e5 0x1d9c3fe8b8702d2)) (q (w 0x1cc00c80df0f3e 0x15c3c940df81be 0x37c0b4c7e10fca 0x1e5206fc0190192) (w 0x9363f987ef00ae 0x219206fc01901be 0xa9213dc26f07fe 0xfa142c7b909da))))) (q (q (q (q (w 0x37e06f829d879e 0x932142cbd50509 0x660b7801901be 0x1ef440081cb0f1d) (w 0x1e943df87c10e9e 0x37c14e87be81bf 0x2e423483c281bf 0x1efc3e680df026a)) (q (w 0x152a00cc4370032 0xa9206fc4dd09be 0xa143da41cb911a 0xa0c2218374849b) (w 0xa1640185490366 0x239a14ec2070585 0x6440185371642 0x59458d85e4854b))) (q (q (w 0x8fc48a82070586 0xa9400c878d0a6e 0xf458b8ada82cb 0x1f943d182ad047e) (w 0x2334275853c847f 0xf41408b1714c2 0x8fc04f8793055a 0xb0c221849901c2)) (q (w 0x245410381b311de 0xa940b288030a6e 0x77c53f409f8032 0x2c7c09182630bc2) (w 0x59640287a31032 0x167c34284cf05cd 0x29cc209867d0022 0x3845198bef096e)))) (q (q (q (w 0x1543b385130282 0x14c3cf8b87168e 0x166c53f40118032 0x1a5c134853312be) (w 0x178c239846f02c6 0x441fa8b790e4e 0x32404f851302ca 0x4621b809f02d2)) (q (w 0x9b403280690701 0x14e58f85a104d2 0xc0a02ac43d13b9 0x2b4c10340658172) (w 0x27c41b81d6813f 0x6400880c98742 0x11a405c817a8023 0x58e00887cd0f1e))) (q (q (w 0x221a0b2c4c303c9 0x8940708603130a 0x1f343c784690172 0x640b183a10022) (w 0x116c23285348023 0x3c424c84130372 0x177c28d80e101ea 0x1b2a0b1c62f0cc2)) (q (w 0x146c0b180e107e2 0x58e31786550bbe 0xf8a0b4c16f0021 0x35a0bdc365080e) (w 0x19bc00780d7804e 0x5ec187884503ae 0x2d74523417b8742 0x12dc35782c30656))))))) (q (q (q (q (q (q (w 0x440b4814116fe 0x35c5fb41d78032 0xe2c3378093092e 0x28dc0b183db0146) (w 0x2f843e0874f02c2 0x18bc32a81410d5e 0x107c16f40d78f7a 0x2e43078a2d06c2)) (q (w 0x18bc33080d7026a 0x29cc0eb87c90986 0x1d3c00c87bd096e 0x1f342348b7f0f4a) (w 0x5ec008814102d2 0x2f845bf81610032 0x10dc0a080110d5e 0x12845ea85c28023))) (q (q (w 0x2234291872081af 0x19dc2ef85c310a2 0x128406b85e30c5e 0x5045618019096e) (w 0xa7c5e740d78032 0x58e3dc87a30e42 0x13b45a083d518b5 0x11a42e084590276)) (q (w 0x200c4a784130bba 0x177c06b801902c6 0x48c2f0862f0cc2 0x64400d41698022) (w 0x2dac12b85b5081e 0x29fc58f82d3044e 0xd44222843f0652 0x200c195894f0d6a)))) (q (q (q (w 0x4400c814102d2 0x2e402940d781ae 0x1f943dc87a31032 0x1e7a029c8050ede) (w 0x5a62f18635079a 0x5ee26e84df12bd 0x2c52039c07302d1 0x35c02980730276)) (q (w 0x11a4516405382de 0x1ce401894f0826 0x18bc33080190aca 0x1f342f186770f1e) (w 0x35e02981650022 0xd8416f8ad11139 0x28b43078413083e 0x18bc33081410172))) (q (q (w 0x1ef406b8469026a 0x1d3c3d287cd0f8e 0x14e008801900a6 0xb641c081fd05fd) (w 0x27944ce80f5002a 0x176c2f084c7131e 0x18ac091829f0bbe 0x1ee440a87a30c5e)) (q (w 0x35e00888050ede 0x157c2a0821f09dd 0x43c58f82570aba 0xe2c114851882d3) (w 0x22c43a48093163e 0xb940b4803d078e 0x12841db810f0b82 0xfb42f1867710a2))))) (q (q (q (q (w 0x1943ce87470bba 0xcec346862b08d2 0x14c008801901ae 0xd7420b845881af) (w 0xfec32083e9028e 0x214423483bb07da 0x178c35586770bba 0x117a0a3c62f0cc2)) (q (w 0x192c209846706c6 0x3842cf8bef10a6 0x131c4c789e5002a 0x1dbc3d181630172) (w 0x176c31786610bbe 0x58e09185e10c56 0x10bc2e98b75028d 0x11a432084810816))) (q (q (w 0x1b3c2ee85e30d56 0x1e7c0e5827b05ca 0x18ac23480650e8e 0x35c12681630bc6) (w 0x19602983cf0032 0x10941c9837d07d1 0x234a06bc10b17de 0x5bc032410b83a6)) (q (w 0xfb427483e880cb 0x1f3402981e508d2 0x2fda0a3c0650f1e 0x1abc20488b101ae) (w 0x43c0a0814716fe 0x1d9206bc01900a6 0x16742bd888f096e 0x2dfc0e184f709f2)))) (q (q (q (w 0x1e3c0a384e9098e 0x178c23486250d56 0x1e943e680d70246 0x504268805300ca) (w 0x6621b80110032 0x197a029c0b5029d 0x25743b340658ca6 0x2d8c40c40b5833a)) (q (w 0x51e00c879a81af 0x1ee40a7c60b0799 0x5a61e6880e82c7 0x640a385e30c6a) (w 0x17243f385d0828f 0xfb44ee419181f2 0x18d41e6879a8397 0xf2a0ebc80f0bc6))) (q (q (w 0x51c3e241fd86e6 0x643e241478032 0xfd41ec8a76844b 0x24f42a48358844f) (w 0x23bc2bb8c02847f 0x19ac25383d284d3 0xdfc495427b8c5e 0x1e6a140c53710da)) (q (w 0x9a424b42a5931e 0x2b0425d8207140e 0x9a629b85850a92 0xab623487071015) (w 0x51a164c1cb0a8d 0xf9435b414782de 0x51e0a3822482df 0x51a112c40907d1)))))) (q (q (q (q (q (w 0x2e423e42e78b1e 0xb64136833885fb 0x14e034805284db 0xcae29b84291581) (w 0xce629b853b11cd 0x267407881dd01f9 0xa7c05c898f098e 0x18ac2ed862f0bbe)) (q (w 0x1ec43ee875f0f36 0x67422740fd85ce 0x5416f41dd83ba 0x2eac29c80f10eae) (w 0x197c4008b0105a2 0x18bc2ef81410b42 0xb9e14f862b0bb6 0xb9a1adc1970b5d))) (q (q (w 0xb9e2c784370172 0x2ac248848307dd 0x11d402984b90622 0x1ee43d587a912e2) (w 0x163c17387ad0e96 0x178c31786770bbe 0x14c193843080a7 0x94c16f810880a7)) (q (w 0xf416881c3033a 0x176c02f806901e2 0x18ac2d0865f0fc6 0xd6c37740ab853e) (w 0x94c0e182cf05c2 0x17c01e86d104fa 0x18ac2d087e30bb6 0x17e05c80ab0f72)))) (q (q (q (w 0x2e432f83271461 0x17e21b814100be 0xb42055c46900c9 0xa7c16680f103ba) (w 0x17e2c7805e8213 0x253c4fc84450035 0xc9458281970d6a 0xfdc25086cf0d7a)) (q (w 0x2a42ee885107da 0x1c402981410162 0x1e8c3c985e30cee 0x25842b3401b80be) (w 0x1e3431785df0036 0x6e21b858f00be 0x197c5d5846908f9 0x22f437040538172))) (q (q (w 0x2f540eec4e900bf 0x38423c823b053e 0x14c00d810f0cbe 0xa8c5ea423b8172) (w 0x38423c807b03ba 0x2e4029801b0cbe 0x14e2c7823b007a 0x1b3a01fc03f0f29)) (q (w 0x36459b819700b2 0x16442ce82d306ee 0x109404d84530af6 0xd741b281b308b2) (w 0xf9c1f487490736 0x1c43a387971162 0x279a02cc3ed021e 0x1d2404c80d905e2))))) (q (q (q (q (w 0x1c2c0c9810f1162 0x12841db805918b6 0x22342ee885107da 0x28c05b80a9007e) (w 0x1aac33b83cf0282 0x19842ef878d0bc6 0x1e8c00d80710c5e 0x2234338403f80a6)) (q (w 0x14c00d803f00b3 0x70200dc4370b1e 0x8040d186930496 0x24ea01fc62d0d1a) (w 0x50414f8327167a 0x14e09a81230bc2 0xcbc029886f07f1 0xf0a029c01b0282))) (q (q (w 0xf204cc7ab17aa 0x121431f405380a6 0x104c20f82bb123a 0x15c42b681c7038a) (w 0x17d42ed86a1098e 0x26e05c829f0c56 0x4d45ea84e911c9 0x133409a809b0153)) (q (w 0x14c01e801b046e 0x131c0ce814280a7 0x4d431585db0137 0x2e404c80d98036) (w 0xf4029801b026a 0xf8403b40538b1e 0xd0413b827d04e6 0x706169814382c2)))) (q (q (q (w 0x2e40a0829f0bea 0x14c00d81dd826a 0x4fc11782508477 0x1b4443a840b04fa) (w 0x49c1fc816d0216 0x5840a0823b0152 0x43c24080530036 0x70416640a98b1e)) (q (w 0x50431585db0132 0x42e00d81350172 0x2f5c03b827d0749 0x1de0b08323063e) (w 0x2a6054810b00a5 0xbb4160833d0749 0x2a40a182f505e6 0x14e029801b0282))) (q (q (w 0xd8451683b31621 0x1984307897b06be 0x2f52021c0430c5e 0x28d402180a98b1e) (w 0x2e4c03f862f0caa 0x1eb43a587a90f6a 0x4d405c814101b2 0x1b42029c0530036)) (q (w 0x7740b6812706b6 0x14c01e801b0282 0x1fe1d186ee80a7 0x7e40fd86850881) (w 0x10417f80f10b3e 0x1a8414f87f7167a 0x67409185e10c56 0x131c0a1803d038e)))))))) (q (q (q (q (q (q (w 0x18ac2fa85db05a6 0x4d414f80b90282 0x1d32085c01b01b3 0x102430d88b108fe) (w 0x1cc3dc41c1821e 0x140c18786610b1e 0x5b436881c1051e 0x42c1fc81350c5e)) (q (w 0x1ce0a0801b00a6 0x111409f805101a9 0x12640d9874d087e 0x1cc539813903aa) (w 0x7043d4851b01c2 0xf405c8161061e 0xa3c281812700ee 0x177c029816d0da2))) (q (q (w 0x50408583f90c5e 0x1eaa028c01b026a 0x4d405c80510786 0x6e00d810b0152) (w 0x76c12d81c700f1 0x3d412488c50e2a 0x178430a814501ce 0x10da028c2010246)) (q (w 0x3e4061401b8036 0x12dc028856e80a7 0x71c01f838b0936 0x51407a80f1118a) (w 0x48c30a814101c2 0x1461938342807f 0x1e6a023c0470245 0xc9c38c40738036)))) (q (q (q (w 0x1cc44e80e700ef 0x4d203cc07b0036 0x258403b409b8136 0x18bc2ef80730172) (w 0xfc45640c38036 0x1e403d80c3026a 0x144456403f807a 0xfe03d803d007e)) (q (w 0x6c0a083271151 0x1e65eb812480a3 0x1c6418f83230326 0x177c028898e81ab) (w 0x26ca039c0730c5e 0x1ba206ac14101aa 0xbd417982ed0582 0x352073c1410286))) (q (q (w 0xfc06ac07302ce 0xc841d6403f8036 0x2b4c20889dc81f3 0x6c3fb879a8217) (w 0x1f8c3ee412780a2 0x11a40218a348273 0x1d7c405880f0fba 0x17540dc40438fea)) (q (w 0x23942e5835d147e 0x4fe1d0847915a6 0x10a06ac01b01a9 0x18bc32a813509b2) (w 0x38423c81450036 0x10e039803f01b2 0x18bc2ef851b0fb9 0x10c09f80d98172))))) (q (q (q (q (w 0xfc0a080d5007a 0x1cc09a80b90036 0x11c13e8052807f 0xa7c04d803d0fee) (w 0x176c01f81350172 0x20ba021c0730c56 0x1b32023c01b007e 0x14e07c825103ee)) (q (w 0x1a9424184fb0c79 0x10540b785a30922 0x183c22d835d083a 0x1fac26c880f08d2) (w 0x1aac3fa875f1016 0x18bc33586610bc6 0x2e4433806300ce 0x14c01e80d9026a))) (q (q (w 0x4d400d8043008e 0x11201fc073007e 0x2e409c40438812 0x29e41168250808f) (w 0x50413f8143126a 0x144456405382c2 0xfc03d8053007a 0x2f9c1d240518186)) (q (w 0x50413f820d126a 0xa3c11f405382c2 0x6c0b6882f0db6 0x38401f812700a2) (w 0x9c1b640738186 0x2cbc1f4807d06fe 0x26cc36d828f0812 0x219c03587dd02c2)))) (q (q (q (w 0x1cc09a80b90282 0x5b40288053007a 0x9e061803f0036 0x187c14181f50671) (w 0xfe29b858504fe 0x19c150829902f9 0x18ac2ed85a105a2 0x9c00d87b080a3)) (q (w 0x9e1938bda8037 0x14e00d815b0e55 0x56c0298479004d 0x218c5bd407381c2) (w 0x9f424a409b8176 0x35600d87388187 0x2cf206cc0e102b6 0xa7c21b40f98bc2))) (q (q (w 0x43c061803d01f2 0x6c39d80530246 0x36401380e102b6 0x3840ad805300e6) (w 0x23940f389cc804f 0x8f413e8253085a 0x8dc279873880a7 0x14e47280530036)) (q (w 0x14c53a800f0691 0x1fdc55140538742 0x9c00d872b01aa 0x10dc2c7809880e7) (w 0x28c02987b10133 0x4a206cc07314ea 0x10dc56e80f9864e 0x14c01380d90fee)))))) (q (q (q (q (q (w 0x1cc0ad8a75011a 0x1ce00d860080a7 0x30c01e807b004e 0x17a06cc053021e) (w 0x7b40608023178e 0x30c01e807b115a 0x3640ad8a75021e 0x108a02fc053004e)) (q (w 0x10b40618a79057e 0x1cc03d40c3807a 0x29742b040738186 0x40c3a6887d12c6) (w 0x56c04687ab0f62 0x30c03988ad14ea 0x14c03d802700be 0x1c9c29b883c804f))) (q (q (w 0x15c420988450942 0x7dc2948527099a 0x18ac350829f1066 0x12ca029c3a10e56) (w 0x14c317867b0592 0x17e00d847901c2 0x87c39c8aef1599 0x6c087803d064a)) (q (w 0xa7c09185e1167a 0x1ce03d801b0e56 0x3b407580bb0495 0x11a438280a110a6) (w 0x13643a0832710a2 0x1c8c39a862f0cf6 0x286070801b0e56 0x282061c43701a9)))) (q (q (q (w 0x38443f835906de 0x17e013805f00e6 0x1cac02f87f70185 0xa1c1a4405f8036) (w 0x30450740738742 0x57451e83eb13de 0x30cc0ac40a1807a 0x27bc47240d9822a)) (q (w 0x3640d5885502ba 0xe84050823d046e 0xbe448340a1821e 0x153206cc15b147a) (w 0x57401186ef117a 0x19ec45681ed10aa 0x28406c803d0c5e 0x1ec0ad80e1021e))) (q (q (w 0x2cf202fc05f0142 0xc9c38240ed853e 0x49e41e87850207 0x40a094c487171d) (w 0x25c3a08543094e 0x9c00d8733024e 0x85c07c410380be 0xfaa04cc0a30132)) (q (w 0xc024804b0cd2 0x5743fb809901b2 0x1260ad8a3d01c2 0x1ec42c78bd506e1) (w 0x56a025c7ad0f56 0x1fac63d809981c2 0x16fc56e83970716 0x2e8206cc62f0cd6))))) (q (q (q (q (w 0x12841c387ef0586 0x23d42a185dd1206 0x18bc33d87f30dae 0x181424185d8824f) (w 0x133c23384691806 0x49c5bd8371099a 0x3642c78781064a 0x18bc33d83cf0096)) (q (w 0x144c024862b0d42 0xa7c1c282d08097 0x40c013804a81b3 0x3b43d8402780be) (w 0x12e09185e1007a 0x1eac3d683cf06e1 0x1ec076804b0152 0x48c2f08049007a))) (q (q (w 0x9e081805f004e 0x1474024c08d01f1 0x40c02f815b02ba 0x56a013c027086e) (w 0x85c507404b8912 0x9fc247405f947a 0x572054cc03011b 0x3e602f827f14de)) (q (w 0xfb445886070e91 0x27a42e186e10942 0x43c00d87290f36 0x19942b34103804e) (w 0x4e6471815a824f 0xdc209fc04b0079 0xf3c21b879713d2 0x9c081879b0f2a)))) (q (q (q (w 0x193c0148124804f 0x2ecc520832105ea 0x1284102832510c2 0x202c5bc83f514ee) (w 0x354317867b0fba 0x8cc0544029804e 0xa62df80290153 0xc841938a6b0025)) (q (w 0xea2009c32503e6 0x3542df80130436 0xa406a85bf0272 0x30d42ee4013804e) (w 0x1fda014c01b0e82 0xa428780998132 0x9c009858f0053 0x2e945c780a88207))) (q (w 0x4641d385748153 0x2a408141198012 0xd343ba40138026 0x1ec2054ca1111f2) (w 0x40e00d87390132 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8338914725095779025010),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,14161666199),(8,9150643533478849101855),(9,71031513183329415240015904),(12,1117019714067316767),(13,12953534495),(14,1116998271307612190),(18,9150517408498885935224),(19,932351238221332512),(20,5030631855191272238794223621955616),(21,8080606254972510920768),(22,72846451466283398330564641),(23,132505983500321),(24,119307481538614),(25,9187428918740993122419),(27,131952066846832),(28,136905372663886),(30,1425454),(31,72846451587897632310550642),(32,172627285393419),(33,1085481321462358161),(34,1085481873298555055),(35,8486430045669356208159),(36,8043649713130431504522),(37,720663358734819375),(39,409868802474598422),(40,156547669236452464418905822690118446866454),(41,319901816720986117135985866938757400477722),(42,132506923524303),(43,544997681681326112),(44,1117006510665498646),(45,71032915230462858698678410),(47,8671005638775790624902),(50,986336699053498390),(54,193132550029904561722414415878),(55,1657386792527601681),(56,14563565622),(57,1058466322848153759),(58,48383813427217),(59,15436619804),(60,69520355881797781170684057),(61,15705055338),(63,56220658967277447064010807),(65,8486430094597690875946),(68,12885835840),(69,34759015656393339046199318),(70,1085473624813830304),(71,98416425255046),(73,120960977551507),(75,16712081601),(76,720663359271690295),(77,61479127544627572631760198934676520970),(78,105563586494497),(79,129207449116879),(80,8670956116773820432543),(82,2373324204182447391987775830417430),(83,8892389110398259101750),(84,579422134674961091327712256055),(85,986354840995356694),(88,136355549659190),(90,11142914320168420458531),(97,106115355623538),(99,842269347921617011),(100,129208120205519),(101,4243160996958571937803),(102,102815948431406),(103,1417262),(104,1085496717980942542),(106,126456790728862),(107,9150665990445566648352),(108,93697654694372914726625318),(109,129205167005742),(110,1058448728514551943),(111,202317723639856),(114,15089589791726120427526),(115,9187347839644921487384),(118,11585073251074577981487),(119,9150566931048664883227),(124,72846451637430080177963167),(125,8523238029752802369582),(126,7600923351759089565727),(128,15704342561),(129,8486371570899795992631),(132,51509917459863459080055932323620798470),(133,8855495621703433289872),(134,842266599142613106),(135,14698537099),(140,1058466319626756211),(142,8634062628076712738963),(143,74961481332280641000095864),(144,66499000662538279307149450),(145,432),(146,126455918198952),(147,12766016143767837827126),(148,596758131703146758423870537843),(151,1042420474522751468967538647062),(152,83567246057496),(153,247615816508527365535605973021),(154,442401),(155,11745353782),(157,1117005970171084857),(158,1657439569421631536),(159,783714306763874363),(161,869295894897606689),(163,136352328269855),(167,66524816007200),(168,72846451592390235546517661),(169,8670866033785418539146),(170,87971601793047),(171,130305953980587),(177,9150422765828649181216),(178,9150666037733089607712),(180,11807033226329900638240),(184,11140472878),(185,12987588811659330912368),(187,1441187618107924497),(189,202317723639887),(190,264949393471234821048244518918),(191,126454038921249),(195,1787947744971800582),(200,4421711386238358975924283461820422),(204,596758430023418982762189094944),(209,199018785882147),(210,4362534960),(211,94018043199622),(212,98416089710726),(213,124804368777350),(214,14905419600110310195234),(215,87421711753355),(216,1117012568382341152),(217,14228750536),(218,30238717501466),(219,15436333079),(220,5503500310),(222,1080984317696565360),(223,8634058125027982229642),(228,1324083581899038726),(229,129207314800721),(235,136354877415456),(239,52174531574135881825906638357912756270),(240,33853797089752859659304994),(241,131955220480054),(242,1116998266073382944),(244,15637799081),(245,62126769307665),(247,9150427329908933083256),(248,74962293083605373946167448),(249,16644882547),(250,16443531378),(253,1823976541990764550),(254,15052993573043636371527),(257,9187564034978701901982),(259,14832853192),(260,50033684906013),(261,8634062628074497925234),(267,129208052736139),(268,1058448727440711795),(270,1053937981860438154),(271,1053944578930204810),(272,8892389103802531561616),(273,343),(274,132505044304017),(275,3925385819705789055908942782879184890057973787),(276,32946032782360415232712738),(277,98967926169768),(280,1053944578527281198),(281,16174653495),(282,1121526064285843656),(284,72846451646437280171016364),(293,1841990940500246534),(294,74962256118055776815628320),(295,43435876941838),(298,9187559541275551695048),(306,1080969473349263407),(308,596758131408057400039807762546),(309,123623216746345976574361610),(310,11806425149669825126432),(312,13960339531),(314,132503701938349),(317,3357663223379833077775),(320,9150670557278186897607),(321,1099010816001925296),(322,74962293205216857603391603),(324,936862529195171882),(329,1085495068377948360),(334,1085496717511033013),(337,517972784979566639),(338,1288155939412893722),(339,282269976141709984770254176287),(340,30238717501454),(341,102816485367922),(342,12987588818254051270688),(343,63228025987101),(344,98968060182643),(347,129205166882862),(348,1058448728716075162),(350,8043618171440163872792),(353,132506923532469),(354,289708195437664667596891717671),(355,119307615756342),(356,12987566294214372171808),(358,11437499272096421175318),(369,1824012830304206920),(372,842269348257161331),(373,10402357298),(375,1121498023584948377),(379,6490985164274471726193355281408032),(382,8043298378476714983455),(384,61479228978963044810795783448116150278),(385,127243907144467898371072022),(386,846816880412603439994594844697),(394,842269899086954653),(396,864774695030104087),(405,9187564045424867541137),(406,136903761952921),(408,1540294299177181203),(409,30226576990136339175899164),(410,175926222979104),(411,175926222913568),(413,3408064),(418,129207314784371),(419,1085496715765997740),(421,284758248964468036412322889760),(422,85219869155383),(425,1053962173465280683),(427,98968060395688),(428,986400482003206258),(435,132505044328583),(436,8560329705973458714759),(440,4243201546949619204128),(442,120410617741466),(444,511804786775564535092911429449647072337954),(445,729142),(452,8892371093803075444872),(454,8633918497494601515146),(457,132505379938511),(458,12175256455500821782538),(462,132506923425997),(465,544998782736457753),(468,8670987648019868237962),(469,106394327545113238834118744),(471,1117005970171084832),(472,8486484145494297264160),(476,8892118861434395500689),(478,98967590625448),(479,986400482003247251),(481,63228026224662),(482,837755302262030369),(483,1053944571010342955),(484,71032730812578761746538634),(486,1441218405574565920),(491,70730646931628244690362502),(494,9150512888954258849824),(513,2454456318477390952900492328697887),(514,105563317084184),(518,1116998271174115361),(524,126456723275809),(528,481935193277063238),(531,120410684416114),(532,9187564045974623625361),(533,116562393710707),(534,869295893890867246),(537,98967791960232),(538,864793393505976353),(539,1892466),(541,106114617491601),(547,7121231430358211436574),(548,1035947768780881945),(549,864793943195303969),(550,1067473522304442515),(552,1116979573368815646),(554,16644882521),(555,1121528814138654798),(558,98967590600871),(568,770202957992124550),(570,1585317101915709472),(572,129207314800794),(573,66526628151328),(574,8043298378475171471382),(577,1747451637243011144),(581,12618554818005236908102),(584,1751918947952836614),(585,1540357526599172178),(590,8634112117636243841071),(591,1769933346462318598),(594,12987219482404220510300),(598,127005338443921),(599,75264487762128770334032072),(600,871580818505882146705422680094),(602,106113475756062),(606,72846451592382538562387998),(607,1441214007528063023),(608,132506990739537),(610,8043483057952845250653),(611,11437499272096353927199),(612,193520221159456),(613,193519952724000),(615,23757406307),(616,15705333875),(617,129208120270962),(618,15705358563),(619,2040035),(620,2039922),(625,74962256118040385196130334),(626,12080996520),(627,32154296149511649499722228245633590960677097390086),(628,109407312994335),(630,1116998273186873401),(632,10671570977),(634,1080990368231260192),(640,136349106249744),(642,8855419053354955046941),(643,9150666030027985248288),(645,1117024653345677344),(647,9150666037732686905376),(648,1117024664621220008),(650,6369290704535133238451407776104475),(671,126456722554912),(673,8120926240),(675,193522167316512),(678,193519415459865),(679,508942495779250208),(680,1116979579207753758),(681,63779392602162),(682,1540357527001825362),(688,14026506272),(689,116010557792371),(692,11843796068308227457046),(697,842271545871089778),(698,986399379404505203),(700,87421510426759),(703,67133518578307852735235195221399896098),(705,1085473624411078809),(707,1085497266461343889),(708,7121100817171582337057),(709,1117022464725647475),(710,66499000275189672045895722),(713,14026743900),(715,74960485077466579239960606),(716,1080969471201837088),(719,15089702383366206349318),(720,17594266599438),(721,14942074387581001416719),(722,486447589735653418),(724,1080959577744744480),(726,1950094375933706257),(729,3506368),(731,134704872964250),(732,14351814606019314769930),(734,424),(735,15436898419),(736,66524816015392),(737,6174736416),(738,1441214007527989280),(739,9150296677684942733342),(741,126457730384006),(742,34155844162791320274092061),(743,224307083681868),(744,14315123789751604543522),(747,15089887040847405711394),(749,3449143),(750,8120827936),(751,3514655),(752,3547451),(753,413),(754,837768498281513018),(755,8634112174271025766570),(756,3186967),(757,1116998270368292880),(758,7018421895296153359879682633490458),(760,8670951612621752713350),(761,3383583),(762,30790016974870),(763,132502560841774),(764,102815075917963),(765,66524144877593),(766,132506654728361),(767,87421711761553),(770,3187043),(774,292759816919842831),(776,66528238829624),(777,3481903),(778,3547439),(779,12013682803),(780,11437526296992653131814),(781,1085494517682217105),(784,788217906391654553),(785,9150449838554173669406),(786,3547447),(787,3383611),(788,58827831918639),(789,420),(790,416),(791,428),(792,11437499269896189689875),(793,475417337985142375432093515840),(795,864793393640194081),(797,3547457),(798,113652751966364216383438932),(800,206724829847640),(801,842266599142604915),(802,132503030603822),(807,126453636219014),(808,129207784562893),(810,3514703),(812,9150566950837860884512),(815,17594266632214),(816,3514711),(818,1558295503815794717),(819,3416411),(821,3514715),(822,1020135437826175646525613670425),(823,990912328773484659),(825,132506923434153),(826,106393515609144219029667872),(829,3514721),(832,8892123343588780605472),(838,3416427),(839,3481963),(840,1085495067505336465),(841,58830449360938),(845,5756041755717075517473),(846,3383667),(847,3416435),(848,3449203),(851,61479228978963046581692230521325944866),(852,1053922586415644778),(855,105563720646689),(856,193524852006992),(857,12550651937),(858,70730278001253119375802483),(859,8120926288),(860,3039553),(861,9150566947543755210784),(865,8892393599154747941024),(867,981870490338172944),(874,131955220938833),(876,1585329197415661585),(880,5906235424),(885,102810579066934),(900,93698613920561147794612262),(914,120410483581133),(915,6174670880),(930,1117012564824948768),(932,80273610948662),(934,837749804301860922),(936,864771402066083904),(938,927821796849270862),(942,2810167),(944,10551947467966671740957),(946,1099010266179010764),(949,3959832602),(954,70730241049186286936604787),(957,1540294300586934342),(958,117269494144196338226946082),(960,203424281813093),(961,122105197422654854925770786),(962,50033148035101),(963,66527433523256),(964,26391433527334),(965,102816485294234),(997,106113476460577),(1016,106394622638973023098208288),(1019,63225878470682),(1025,1117025213437550707),(1035,238048629882912),(1037,63228093358106),(1040,13893189833),(1041,35737886392352),(1049,517946396431958042),(1050,11807033179050900578336),(1051,127007486197895),(1053,131956831551569),(1054,1080950781651853342),(1055,720663362091032723),(1057,990912328840241299),(1060,3547423),(1062,11806425149669892284448),(1063,1080983767806247005),(1064,193522167414816),(1065,986372986695319574),(1066,87971601784967),(1067,1585329197147168785),(1071,1117012564825276509),(1078,132506923630800),(1080,2892097),(1081,238048629948448),(1083,8855419042361449373723),(1084,1562812296576032794),(1085,3416379),(1086,6862904954082770862138),(1087,120410416455834),(1089,3449175),(1094,16643727414),(1095,120410416455795),(1098,120409073901718),(1099,842260551895662682),(1100,8043708243432174190624),(1101,70730204155719028157448218),(1102,4243233054552609906714),(1103,544999332492271641),(1104,126458467868755),(1106,96723216208178766948991008),(1109,35737282281489),(1110,58827831894042),(1112,127007553347719),(1113,4464621016580431929376),(1114,7018253522754801600073995938955290),(1115,986375740105891990),(1116,8634062630277010899082),(1117,106114214731921),(1121,29922832695026112912244742),(1124,9150639008432972570679),(1125,10201784459),(1126,98967590600758),(1127,87421510418571),(1128,114363102060679),(1131,1116976274834137143),(1133,4464621008333423632416),(1134,6530561776693970968593),(1135,990912328639144095),(1137,129207784136843),(1139,8892393606303452627088),(1140,1116976274834063392),(1141,132506923581610),(1143,134156593750236),(1144,864777997994369054),(1146,136354072313945),(1149,990912328639144083),(1152,11745444009),(1153,1585329197147226129),(1155,1053944579131490459),(1156,1414193508872806426),(1157,80273610948654),(1162,1085497268072161425),(1163,14831779872),(1164,986391134678106271),(1168,544971292731113504),(1169,136352327991353),(1170,8043618171435868438560),(1173,9150670557827942711496),(1174,127006478893120),(1176,129204361674891),(1178,106115020226720),(1179,120407194804371),(1182,129207314784410),(1183,614088989394430290376474165304),(1184,648548036309671951),(1185,517964540789874717),(1191,8634067138824709456076),(1195,104580717454789895864631322),(1203,87421443293329),(1204,120407261962397),(1205,716157013416132753),(1208,1585333594590093344),(1212,126455582638214),(1213,62128581705807),(1214,87421510402081),(1219,515044718053547161499015979146),(1220,1049444827861950624),(1221,132502896558225),(1222,1085494515534741673),(1223,1288059732145463322),(1224,134156593627341),(1225,120411087610010),(1232,66196437121191554804023440),(1233,1053962173465280650),(1235,96718234826095207838384153),(1236,981886983818403975),(1242,188021991727129),(1243,842260551895662646),(1246,10738720791),(1250,120960977551387),(1255,8892398117600668303566),(1261,1062978719843836079),(1264,123616834470152191827386402),(1266,1288059732145463310),(1270,87421443252359),(1272,128108541042822),(1277,12987377073200765804561),(1285,85772108693537),(1287,96217066455174),(1288,120407261962379),(1293,11437499272096421175334),(1295,120410684514451),(1297,128108541304966),(1298,126458401448070),(1300,1116998271308333089),(1307,7600923336362504347663),(1309,1630414672786972714),(1312,986376289995923603),(1314,810742502202261534),(1315,864790096045736000),(1317,102815008759955),(1318,7084391984856363483200),(1319,70729023469513376347193503),(1322,1085494517749522601),(1324,1116978479696125980),(1325,1117012564556595289),(1330,1053944578930204827),(1331,806231754809622662),(1332,933942),(1335,96768768532615),(1338,106113543618705),(1339,1585329197416046624),(1341,8892141388778314014750),(1342,16711401502),(1343,4362534944),(1344,35737819152409),(1348,66526359715872),(1349,8634058098081557733406),(1350,12765628834750780792858),(1353,102816149790875),(1355,16644243545),(1358,113259898937422),(1359,128653061865561),(1361,127004197142558),(1363,1085473625149415478),(1367,927828388281180175),(1371,8633913992795529773191),(1376,132506923434160),(1378,8634112174271025463430),(1379,8634112168221497196715),(1382,869289297358077982),(1386,72544220132995625224077456),(1389,1116991675178483832),(1390,129208052998283),(1391,8043645190834743615543),(1392,1116998271307816990),(1393,869296994207989818),(1398,87421711753363),(1405,1630433370859986986),(1406,1085495067438088337),(1407,1396146674501730335),(1410,1085496716772778129),(1411,96768768680071),(1412,175929981149209),(1413,102815008792721),(1415,87971601817739),(1419,1085496718316134569),(1421,1085496718316142761),(1423,4362469408),(1426,1558295504352665629),(1432,11437526291494759424041),(1433,6288294709540321106910483858055195),(1434,837753103238774817),(1437,9150449835255571824662),(1438,1414189110826254383),(1440,1116978473857392668),(1442,11812519982),(1444,8855365002467409100888),(1447,1121528812259319953),(1448,86871619592215),(1453,7600923328665922953231),(1457,62126769430560),(1458,85771571175457),(1459,1693419987324641335),(1460,226503757791264),(1462,1012665177679264895597375979554),(1466,4362469405),(1468,62128313196576),(1469,13651108582384392953911),(1471,105563720744993),(1472,981890282352779328),(1475,1117024661869035577),(1477,11437733490063571353655),(1479,15235293352),(1480,132506386440369),(1490,1085496718316282025),(1494,1116994972370542650),(1496,1121522764005744785),(1497,15436283993),(1501,15235244200),(1502,981886983817895994),(1503,1000289707586574404256400736290),(1506,131951596798041),(1510,1035947771532107803),(1512,172634801659954),(1514,136351924822074),(1515,869290946692645017),(1516,1117012562409136157),(1518,986380138353778822),(1521,864793393237540897),(1522,842260551761551505),(1526,927847086958428193),(1529,126456723390497),(1532,105563586428961),(1533,9150427321111833264248),(1534,203417369329699),(1536,114363102224523),(1537,1085496717980680366),(1538,70729060313450381449445510),(1539,132505984000176),(1545,990912328505090187),(1549,8855279415932480438384),(1550,126456387985547),(1551,106394327428013047157358624),(1571,1932106368723574816),(1572,842269349062525062),(1577,11812552750),(1592,103371201222221288081719318),(1597,1558308699096301594),(1598,10604183582),(1599,132503030800430),(1601,11409866798),(1603,126455246938158),(1605,9150287688078612226075),(1607,1558308699163549722)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568399 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x40c2c780270051 0x40e13f82508053 0xf40e1827f04a5 0x1ec409cc0ed01b2) (w 0x1784312807b01aa 0x24d427241458246 0xf20b3c27f0206 0x8cc2f0808d167a)) (q (w 0x6c395829f0246 0x2954571408d80f6 0x163c3dc85dd07da 0x178409c81450466) (w 0x23403d81230c4a 0x1f72009c0290026 0x19ec1564029804e 0xa640780290c5e))) (q (q (w 0xa203cc32100f1 0x4c21b801309b2 0x9a45c88c028053 0xa2c361403f807e) (w 0x14dc01f80d1171e 0x4c0138029007f 0x59c09f85e4811b 0x4e611985830642)) (q (w 0x273c4a7834f1255 0x104c1f684a1027f 0x2a5c24986e10b86 0x35431786610272) (w 0x51621b809700f6 0x1aea0b3cbad1249 0x7c4193803d0096 0x4e454b86e107da)))) (q (q (q (w 0x25c03d81450186 0x4c013808d0052 0xa61bd81e28027 0x300a046c013004e) (w 0xc9401f81370252 0x9c046801b0e52 0x2234370403f8026 0x28441938986811b)) (q (w 0xfb41fb86cf051e 0x1e4c401808d064a 0xe3c093408d812e 0x18bc335808d0f2a) (w 0x1ca43c9878d0052 0x4c01f807b0036 0x4e0098a69004e 0x484070819500a5))) (q (q (w 0xe84087801b0936 0x1c12013c013013e 0x6c3958327055e 0x9e013801b0e66) (w 0xe841a28ad507cd 0x4c013818f0053 0x14e33a83aa807f 0x14e029846b0579)) (q (w 0x63c0c6862f0cf6 0x9c01f80130312 0x65c41e8546804f 0xfe00d862f0cf6) (w 0x1d0401f85fb0dcd 0xfe00d872b053e 0x4c01f801b14f9 0x19941f68270807f))))) (q (q (q (q (w 0x2eb4481408d8f0a 0x1b8204fc7b50da2 0x22c450740c39076 0x126441d803d022a) (w 0x154c2c684130402 0xfb425087650af6 0x223c54b86e10b86 0x63403d809f053e)) (q (w 0x19ec009803f031e 0x9e08780270c5e 0x27e2c78bb30185 0xfc0c7818d004e) (w 0x23452c40278026 0x18bc335816714b6 0x2ef436c86d0811b 0x9c02941218f6a))) (q (q (w 0x63c0c6862f0cf6 0x9e009803f0312 0x27c36a8a970dc1 0xfc009818d031e) (w 0x2a5c0614027804e 0x4c06a818f031a 0x9c26c8027086e 0xfb42a886e0804f)) (q (w 0xfe04b8b05032e 0xa7c2df8bd10a49 0x7d447740538a6e 0x129425884a11806) (w 0x19ec2f08053064e 0x1cac3178123007e 0x9c009801b18fa 0x11a448b82c2807f)))) (q (q (q (w 0xfc5d28a4500a7 0x6c013823318fa 0x27e1a38c02807f 0xcfc56082830361) (w 0x25c04f85bf03ea 0xfc0c480270466 0x2e3c04f403f8026 0x9c01f8233174a)) (q (w 0xb8419f8680807f 0x4c37787b9175a 0xf204fc027012e 0x87c08180c38c52) (w 0x40e14f8233021e 0x2272022c27f0089 0xfb4022803d179a 0x27c081808d0996))) (q (q (w 0x63403d862f0cf6 0x25c00980d50312 0x292046c03f004e 0xff444f80ad05c2) (w 0x1b6c37d880f0952 0x1aac1db86410e32 0x2a5c2f185c30dc2 0x6340138097011a)) (q (w 0x4c06a8189031e 0x1b241fb83dc811b 0x2343988013032e 0x296013801b012e) (w 0xfb436484f90d21 0xb842e380750f0e 0x31f405286e70aa2 0x6c3988027012e)))))) (q (q (q (q (q (w 0x104c09f40a5811a 0x1b8444c83ed0926 0x19ec3f884a1152e 0xfc046862f0cc2) (w 0x2940c4818f031a 0x23601380970026 0x171c1f68a551599 0x6c63e809708d2)) (q (w 0x2960138233011a 0x1b841f680450185 0xa7c01f807b152e 0x4c0c68097013e) (w 0x9c04680a5086e 0x1bcc1fb86c4808b 0x200c4a78413136a 0x128454b88990dc2))) (q (q (w 0x198433d80450fe2 0x63404b803f0c5e 0x10dc0098189031e 0x9e013808d014a) (w 0x56a01fc46d0745 0x1e2022c05f1352 0x9f401e4079864a 0x2eb403f87b8811b)) (q (w 0x27e10a803c80ff 0xf2052c1d30079 0x9fc01e40c3839a 0x49e11e821c8207) (w 0xf2094c23d0521 0x9dc01e41398426 0x5160e7803c827f 0xf20b3c2790079)))) (q (q (q (w 0x24c401e416d920e 0x64e480803c82df 0xf20cac9790079 0x8f41c640c7818e) (w 0x706527803c832f 0xf20e6c3c90079 0x7a401e41cf94de 0x75655b803c83a7)) (q (w 0x30120edc23d1805 0x8f456341dd847a 0x79e219803c83c7 0xf20f4c2b90079) (w 0x2f5c01e41ed862a 0x4de09b803c83e3 0xf20fac9db0079 0x8f408e42058bfa))) (q (q (w 0x8364c6803c823b 0xf2109ca930079 0xac01e4215960e 0x86e11e85a88057) (w 0x8820a9c1530079 0x179c01e421d847a 0x8861dc803c843f 0xf2116cc1d0079)) (q (w 0x7bc01e40dd81ba 0x96012803c83df 0xf2117cc490079 0x8f411c4237888e) (w 0x8ee256803c8473 0xf211fc2750079 0xba401e4217842e 0x94e4c5803c84a3))))) (q (q (q (q (w 0xf208fc11f0079 0xb401e405b80b6 0x96e310803c805b 0x542134cb170079) (w 0x10c01e4151847a 0x8f621d803c8087 0xf202fc05f0079 0x50c01e40e781ce)) (q (w 0x3e607c803c8287 0xf2022c0450079 0x7c511403d80f2 0x1314246401f80fa) (w 0x2fc3f583270716 0x29d456e85cb01c2 0x1a6a03cc85502b6 0xc9c56e815d017e))) (q (q (w 0x199c0b0885500f2 0x2b7402440798c5a 0x126050815b14ea 0x1e403ec3271415) (w 0x58406a80a10092 0x5e438c4049804e 0x5fa03cc6db064e 0x27b4327403d807a)) (q (w 0x1da050ca111482 0x1e20bcc6fb02ea 0x9c0b081790142 0x129c03b417981aa) (w 0x1fac3ee846912f6 0x1240bc880f1016 0x2e3c14589888093 0x8cc07c81db0472)))) (q (q (q (w 0x12406a802702c2 0x1c640ba86fa8093 0x9c0b08bb10142 0x9c03c804901aa) (w 0x2e190800a80f3 0x22843d88b2500ed 0x199c03c84d90fd6 0x314a024c0490c5a)) (q (w 0xc840e083bd011a 0x58401e8325085a 0xf606a8049004e 0x58401e804b00f5) (w 0x1ec4013804901aa 0x290442a8588807b 0xc9c1e2404980fa 0x17d411b8b508097))) (q (q (w 0x50c169829f02c2 0x10dc013801b0e56 0x33c22e4077807a 0x8ec046823d126a) (w 0x2bb4587874c80f3 0x58459a83c510aa 0x1260b08048811b 0x2154190800d0be1)) (q (w 0x1f4192805b03e2 0x5bc0b080790092 0x48c31280d90386 0x1dc03c808d086e) (w 0x1260138161007a 0x2d1409f800b0461 0x10dc19280d90386 0x2340b081230c4a))))))) (q (q (q (q (q (q (w 0x12403b816100f2 0x1f2a005c027007a 0x1b9c1908a451176 0xa7c01383250bf6) (w 0x1d0401e8aa30e56 0x12601e858f0036 0xf202dc12d0ed5 0x3043a640778b1e)) (q (w 0x46403f8a4102ba 0x12401e84370132 0x1d3203cc02702c2 0x22ec025407d93da) (w 0x9c03f83210bca 0x107c234845a8097 0x7e4051857f03f6 0x3bc17f804102b2))) (q (q (w 0x71419387f701c2 0xa7c06c819d038e 0x58400583250096 0x48c2f086250a26) (w 0x18ac35087811106 0x1e4024803d086e 0x12e01e858f004e 0x25a41e28a1100f9)) (q (w 0xf0a03cc1611482 0x1e40b087ab137a 0x17840768bd500fe 0x12c03d80490246) (w 0xf421b80270016 0x2dec269400b80ee 0x2a9c2af4027899a 0x7cc31e832109f2)))) (q (q (q (w 0xb8c04b86a50f46 0x12a41f683fd0f3e 0x27ec26588570956 0x624385879708d6) (w 0x634376818f0d9e 0x6c39481350026 0x2c2f186ab0cee 0x1e7c04b87a2807b)) (q (w 0x1e142e183ff08ee 0xefa024c4a7026a 0x29543a480350712 0x215c1f6879f1162) (w 0x11ac2a6810f111e 0x178c02486770f2a 0x1c2c01e84370062 0x1bb40c786cf0312))) (q (q (w 0x1ca409a8013031a 0x1d2018c00b0036 0x1e4c0c686ed08d6 0x4c0c786cf0062) (w 0x2c00d8729026a 0x2c0a387388017 0x208c0e181708027 0x6e09186251436)) (q (w 0x235c018c18504b5 0x77c58f40358036 0x12600587c4807b 0xb7400580570b31) (w 0x604098404b8092 0x12c0b0805f10aa 0x1662025c0490026 0x1d616e800b11b6))))) (q (q (q (q (w 0x202a025c04b101d 0xb742f18635097e 0x12e407804b0092 0x151a03bc28107d1) (w 0x242a03cc4690332 0x88442a8b65107e 0x1ee0b081810262 0x12203ec3ed0a8d)) (q (w 0x164a03fc80f029e 0x13e4477886d0942 0x11a430887870af6 0x12402582dd011b) (w 0x2fc3a8404b901e 0x11206ac8550c66 0x70c5a2404580e6 0x189441182570e12))) (q (q (w 0x5c27340738246 0x119c079841b0372 0xec23c847d0f56 0x263c4f280b901c2) (w 0x1d2c3d6872b0f6a 0x48c42485e30cee 0x14c40374017879e 0x11f40c888770b9e)) (q (w 0x11e42cf806d0f02 0xec078819d002a 0x279405c84c701c2 0xf201dc3cf131e) (w 0xb5400b803b0e6a 0x124289807305b2 0x2c19d869f10f6 0x189442485e30d2e)))) (q (q (q (w 0x5e02584d90246 0x5c39c800b01f9 0x2c5f9804b09b2 0x2b44b386ee802f) (w 0x1b440e182cf0146 0x208c12b826f168a 0x48201dc1230c4a 0xc4022818b0216)) (q (w 0x19dc01d82db0dde 0x135c32880490bc6 0xf2036c04b002e 0x1140c5810b0f02) (w 0x1a8409185e10062 0x6c26b86510c56 0x5c26c804900da 0xf2022c5130096))) (q (q (w 0x6c16d80450dee 0x12409185e100da 0x116289804b09b2 0x1bfc5ba80310e39) (w 0x1ed400d82db03be 0x48c2f080450ffa 0x144c02584d90092 0x11c41d44045802e)) (q (w 0x1b60c288b702b2 0x215403680bf1215 0x1f6401e406d830a 0x2da201ec1230bc2) (w 0xf40bd806f83be 0x17842f186970a26 0x202c26c801b0246 0x124022804b0f62)))))) (q (q (q (q (q (w 0x27b401489a8807b 0xa626c80310af2 0xa407087f717c5 0x1364005805f02b6) (w 0xf40b0804b002e 0x1b44b38bf88053 0x58442a890b017e 0xb344b483048063)) (q (w 0x101418c809d17c6 0x189433080290062 0x85c00581230c5e 0x12c00b84d909ae) (w 0x15b200bc03d02c2 0x1a9a014c4e109b6 0xb5417f803183f2 0x1fd414f84bf05b2))) (q (q (w 0x165428987b10ebe 0x18d4024880b0096 0x1a8409185e10bc6 0x12c26c80170c56) (w 0xbfc0cf8030802f 0xa425f82d905aa 0x3844b54031853e 0x1b4443e85fe807b)) (q (w 0x2f8c21a818310aa 0x1160b0800b0f4a 0x32a02fc0a312f9 0xe7422b406d83fe) (w 0x10e322804280e7 0x48c2f08bd111d5 0x882065c29f0b7e 0x32c3d840d98316)))) (q (q (q (w 0x20fc3274017802e 0x1362065c18510aa 0x1e9200bc04b002e 0x1cb2025c00b049a) (w 0x11a4271402b8056 0x45423c40ed8e82 0xe8441b80ed1216 0x11a41b840f1821e)) (q (w 0x2d0207cc7cd0f7e 0xd400d81df16ea 0x1784350878101f2 0x2c28981230c56) (w 0x12c07880ed079e 0xd600580170022 0x12e0d7818501a9 0x594289806f0035))) (q (q (w 0xa409185e10bc6 0x143c14f862b0d42 0x1c0a01ac00b006a 0x10424f406f815a) (w 0x13f438481c90c12 0x21ec31280bb0166 0xcec09185f50f0e 0x2b6234829f0016)) (q (w 0x1cac39e874111e2 0x2c00b80110e46 0x2660b0809881ab 0xd406a80f1808a) (w 0xf344388078806b 0x1d0447880798a6e 0xbc25e40d58e5a 0x4406a802d0466))))) (q (q (q (q (w 0xb601a800b002e 0x1ee43d284ed00f1 0x291a06ac0350016 0x2c119826900a6) (w 0xd400587cd002e 0xd416e807880a7 0xca456d407980a6 0xc02085c23304d2)) (q (w 0x2cc313869d0082 0xcd404586350176 0x2374473408b853e 0x14dc02a88030fca) (w 0x21e464741158dc6 0x36408a87f301de 0xb0c250808b11ae 0x8cc1348adb0566))) (q (q (w 0x42c390876f0a26 0x5c06a805300f2 0x2cea029c02d006a 0x2c3c03d804b0632) (w 0x36404e407982c2 0x11414f807917f2 0xb401a800b00a6 0xd613181a4805b)) (q (w 0x1d04478873d0e5a 0xb2407c40538016 0x1f04234816516f2 0x178c33b87c90f9a) (w 0xb403a80798016 0x1d6016807901ae 0x1264209815508b5 0x26a03cc107096e)))) (q (q (q (w 0x1efc63880b300da 0x72c5a4406d8e9e 0x11a4387805b0d6e 0x144c234806d00f2) (w 0x1a843178661053e 0x1e943e681610c56 0x5c008802d00a6 0x1ed2036c0750016)) (q (w 0x1b416e802d006a 0x28c175897c806b 0xd403cc29f0bea 0x5c008802d00a6) (w 0x1b416e80750016 0x7ec20f8570806b 0xb4430281c7099e 0x7e402f81ad0ba2))) (q (q (w 0x1dac17f804101c2 0xb5431285e10d42 0x1e4091862b05b2 0x1ee43b78805053e) (w 0x14c03a806d006a 0x2c00b80110a26 0xb0c5234035805a 0xfb425082330ce6)) (q (w 0x178c33b81e510a2 0x14e00587cd006a 0xb6416a82590d4d 0xbdc390833516ea) (w 0xa42f186350a26 0x1dbc14f862b0d42 0xb400b8163029e 0x232029c053006a)))))))) (q (q (q (q (q (q (q (w 0x17e00587b909da 0x1b605d81c705a1 0x4ac2068b310afd 0x61c0fd85ef01fe) (w 0x1040cf81f900da 0x9c20f876b05fe 0x178435080290ae2 0x144c091862b0c4a)) (q (w 0xb40ed84cd053e 0x4401a805300be 0x232a008c0170016 0x10dc00b40278316) (w 0x4600b858f0022 0x5e00580450c6d 0x422016c351095d 0x212405c898f01ea))) (q (q (w 0x131c00a81230c4a 0x48c312884913ca 0x2fcc3d88739006b 0xd340af40458016) (w 0x8c40e182d10146 0x440918625021e 0x8c1eb4053853e 0xd4c41980e102be)) (q (w 0x44029821f03ee 0x17e0eb87c480a7 0x1bec36d818b0141 0x29fc5b482db04de) (w 0x2c3e285e31016 0x20fc354406d808a 0x1c6c0d7818510aa 0x1fb454085cd0dfa)))) (q (q (q (w 0xa7c01487631022 0x7f203ac62b0d42 0x278423a84210946 0x1fac16a83f514ee) (w 0x29fc27a87dd16d2 0xa42f186770ebe 0x1d431586a1053e 0x14c03687c51016)) (q (w 0x1ec402280110016 0x1b60b080a880a7 0x11602280f100a5 0x18d41e685150fed) (w 0x4409185e10bc6 0xb7425f4053853e 0x18d4408803100eb 0x1a8409185e10bc6))) (q (q (w 0x12402280110c56 0x1143d882a30f62 0xf3c01580f88063 0xc400c81650f82) (w 0x116018858f0016 0x250c3df802b00d9 0x1bc4025870f00b6 0x643e6872d0bf6)) (q (w 0x2c3d2829f0022 0x11601880450b1e 0x64276803b0e55 0x1ed402280310016) (w 0x16e2c780308077 0x1b6447820704a9 0x14a01dc05b0075 0x163c02dc00b0032))))) (q (q (q (q (w 0xee01880450076 0x2b8439180ad0e79 0xc400580191452 0xc42c7803b002e) (w 0x6601d80170132 0x1ed4426858f09d9 0x2c3d285e30c6a 0x1f1a01dc0190062)) (q (w 0xa7c00580110c52 0x229201dc0190076 0x141a022c81104c6 0xc4005803b0b1e) (w 0xa8c3e3403b8032 0x4400c800b0f4a 0x2c27684be80f7 0x21f2045c5e30c6a))) (q (q (w 0x163c045409b93da 0x6403d80310f6a 0xa7c31481008063 0xec00c80310022) (w 0x203a018c4d90033 0x206201dc04900ae 0x18d401d87c9079a 0x5b201dc00b0bc6)) (q (w 0x189416e82cf0386 0x28c00880490246 0x1ce40b0815b02ba 0xec407800b028e) (w 0x1f1403a880e8077 0xec00585e30c6a 0x6600c84371016 0x784209835f08b1)))) (q (q (q (w 0x2cf414a8297127e 0x48c2f0878704b2 0x6601880188077 0x3645a289231715) (w 0x1cb400c87a50c8a 0x57a018c00b028e 0xfdc2a3407582da 0x2e042a1407b8f7a)) (q (w 0x1f3403d800b0056 0x1b4c2f18677028e 0x2c09186250062 0x28c0e180748057) (w 0x12c4918b3b1436 0x4409186250056 0x1e9414f81470e5a 0x1d74638402b8016))) (q (q (w 0x70c0108bdd05a2 0x56c23480a302da 0xa7c015816102ba 0x1cb43e687a50022) (w 0x2c044800b028e 0x8415187a48043 0x22400580110f8e 0x7c1f440218016)) (q (w 0x8200fcafd0812 0x5c00584ed14fe 0x2c0a38052802f 0x16c12986ae8057) (w 0x48c31286190386 0x2c0a387410032 0x5c0108013053e 0x5c01580208027)))))) (q (q (q (q (q (w 0x4c00b80990057 0x2c0a386228027 0x1f42af40178042 0x95c5a281d513e2) (w 0x442f189210cee 0x6400984370466 0x4c21b880f0042 0x12e21b8bf28063)) (q (w 0x5740ad8a65190d 0xc40b0804b086e 0x6400582330022 0x271454540138026) (w 0x14644568bed0716 0x16ec53d852b15fa 0x184427c857b0652 0x1abc017846916ce))) (q (q (w 0x2b84010801716fe 0x1a3439582010e82 0x1cec2f186ab0676 0x2c0a380190026) (w 0xac21b40178022 0x1e43d8402b80fe 0x95c00f8418805f 0x7e16e8161034a)) (q (w 0xb740d2803b0fb9 0x40423486290342 0x198401787b1003e 0x642a2800b0b66) (w 0x4c008802b002e 0x55200fc02105ba 0x1b4421b83030136 0x2f8c21a8bd50306)))) (q (q (q (w 0x18ac0b080170042 0xbe015801f0016 0x7c0178079086d 0xac00b802105ba) (w 0x203c1518436802f 0xac08080170f72 0x1ec2009c0130022 0x31f200bc0130b1e)) (q (w 0x4c2ca8017006a 0x860d780ca803f 0x70c24880bb05a1 0x99c0758b450ba2) (w 0x2c7c484804104ae 0x36436d80210e32 0x48c2f086250df6 0x18ac350829f0052))) (q (q (w 0xb6416d82d50032 0x12400f875f0036 0x163c00984d9002e 0x4424e40198026) (w 0x4c26c8019002e 0x4a008c0130b1e 0x2645f940198b1e 0x1364008800b002e)) (q (w 0xa4c4c840118026 0x640084013869e 0x2c0a387290023 0x5c0088136802f) (w 0x6e008879a8033 0x6600d858f0031 0x4d200fc3550059 0x1c401c40218022))))) (q (q (q (q (w 0x1e3c09a85068053 0xae00c800b0022 0x223454483ed00ed 0xae00887a30056) (w 0x22b441a803d0dd9 0x1e34005878f1612 0x178c31a80110f46 0x28c02c402d8032)) (q (w 0x5c015879d005a 0xae00881350022 0x2c016cb630f1d 0x443cf80190022) (w 0x15ac35c8834805f 0x544266857b0c36 0x128438581db11de 0x1e541a5841b094e))) (q (q (w 0x144c00c83cf00aa 0x11a43a3800b0f1e 0xc600887a30056 0x6401884d303b5) (w 0x162a017c02f0056 0x1d24421809315f6 0xdc44588795021e 0x1b84250868d07da)) (q (w 0x1e5c1e785430c5a 0x1e8c0158469002e 0xf1c3ce84370022 0xbc01580190022) (w 0x2c7a015c011026a 0x1e3c3cf8263026a 0xbe00c80110016 0xac26c83cf0051)))) (q (q (q (w 0x1ca014c02f0022 0x3f4394402b879e 0xc601480110016 0x5e01884d9002d) (w 0x206a018c38b0cdd 0x5a01ac7bf1702 0xde200bc011026a 0x15b419b888d0536)) (q (w 0x245410385bb0af6 0x15140ed8537099a 0x18ac35086ab0036 0x18d42d9867b12e2) (w 0x6401487930bc6 0x1e343a3800b0f1e 0xee01780110f46 0x10bc19b82e30f05))) (q (q (w 0xedc25082e50d6a 0x200c2ee88510b82 0x18d42d9867b12e2 0x6401487930bc6) (w 0x1d1c3cb800b0f1e 0xec01780110f46 0x11ec4b883328077 0x19dc12781771512)) (q (w 0x18413083f70c6a 0x1e4c3d186cf0bc6 0x44005878f0f2e 0x64240803b0052) (w 0x31ec04080bc8033 0xd841e8866d0bd2 0x1dec1e183ed0906 0xbc44685dd10a2))))))) (q (q (q (q (q (q (w 0x19843cb800b0f1e 0x19dc4b8862f0cd6 0x1e8c01487930bc6 0x50400887950022) (w 0x163c0108019002e 0x2e00d84370036 0xc4c3e2401185f6 0xc4c00540178016)) (q (w 0x2dfc0b4879a8033 0x18d400b832f063a 0x113200dc00b0bc6 0x860058617012a) (w 0x17cc39c81b70295 0x38412b83370c6a 0x1f14010830b0426 0x7d418e801916fe))) (q (q (w 0x86005809f0b7e 0x6e01084d90035 0x2a010c31d0015 0x845bf40298612) (w 0xee0b580e6805f 0xc2c06385631171 0x16c201ec00b0f16 0x2a7c17780330b6e)) (q (w 0x2e4070806508c2 0x21243ce873b131e 0xef42868b7f0246 0x2bfa019c00b019a) (w 0x3942eb801505aa 0x263c4f280650b9e 0x1c640db852d0a5e 0x14640d1879b0fea)))) (q (q (q (w 0x48c31288490f8a 0x208200ac5bd0d1e 0x202c5bf80150716 0x1b40fb80330e72) (w 0xef40ec8019063a 0x3340f9801b062e 0xaac00540338016 0x126186800a8083)) (q (w 0x2a025c3170015 0x27c00540538422 0x16e2b9800a80b3 0x2a030c1110015) (w 0x45c005406d8236 0x1d6082800a80e7 0x2a03bc1130015 0x33400540798616))) (q (q (w 0x1f609c800a80f7 0x2a03fc3070015 0xc6c0054089841e 0x25644b800a8117) (w 0x2a04cc9b70015 0x1bac005409b912a 0x28647d800a813f 0x2a054c10d0015)) (q (w 0x65c00540ad818e 0x2ee526800a8167 0x2a05eca4b0015 0x77400540c7839a) (w 0x3365f2800a8197 0x2a06acbfb0015 0x7a400540d79836 0x39646f800a81b3))))) (q (q (q (q (w 0x2a073c1ed0015 0x47400540db81b6 0x3be10c800a81d7 0x2a078cbbb0015) (w 0x1acc00540f58c86 0x3fe0a9800a81fb 0x2a080c22d0015 0x7bc00540dd81ba)) (q (w 0x41e3c5800a820b 0x2a012c0250015 0x112c00541099232 0x436117800a8217) (w 0x2a088c23f0015 0x94400541139616 0x45e2fc800a822b 0x12d207dc0fb0015))) (q (q (w 0xadc00541198022 0x4600882a68237 0x2022005c11f0015 0xc400a411d8036) (w 0x1f741368a770942 0x19dc31a879b0f8a 0x4740fb80190bc6 0x7cc010801b003e)) (q (w 0x2fcc40587390066 0x64c0f340158032 0x22c018c04b003f 0x41c067801e8067) (w 0x4764c780e1003f 0x21ca00ac0150065 0x1f342e7826d16da 0x48c05c80ab00ca)))) (q (q (q (w 0x14bc3cd85e30c6a 0x1a4c28c84db0a5a 0xd64410838b0346 0x16f4347801910fe) (w 0x19407082a480cb 0x48c42481f71012 0x1f245c3887280cb 0x74091801900ca)) (q (w 0x19600d80150032 0x43402d84270001 0x1241de813f042a 0x192024c07d00f6) (w 0x203a032c01509b2 0x3b403ec0b90156 0x136403280190162 0x4743cd4065802a))) (q (q (w 0x1364091884901da 0x3f403280150032 0xee01d8118802b 0x852032c04b0779) (w 0x11542aa40ab98fe 0xd9c39281b28163 0x88c05841198726 0x13540f980010826)) (q (w 0x2c603f802900b2 0x44458f804b148d 0x314c63f810304ae 0x2c607e80150162) (w 0x4641c98a2507d1 0x2c404b82031326 0x4660148097802a 0x29f410181b5058d)))))) (q (q (q (q (q (w 0x38408c8c530206 0x2c400a84d9012e 0x25c01d86ae812f 0x25e00a80b10086) (w 0x156c04983c10d69 0x3463f8509180e 0x22e421284d90096 0x44426c80ad0eea)) (q (w 0x25c05880150127 0x6dc32f41038036 0x2c408180e114fa 0x2dfc03080928207) (w 0x6c04b81030076 0x4ca00ac0150162 0x1e5c3ca870b013e 0x1f141e684510e8e))) (q (q (w 0x64091863b0042 0x1c8425381328037 0x1fcc3b788050042 0x6400d87410f9a) (w 0xee07e801b802a 0x320c04580c308b9 0x2a408380790352 0x24e47180c680c3)) (q (w 0x25e26c83cf0761 0x135c04980ad018d 0x84388409f89b2 0x2a4113880a8153) (w 0x1fac20d80e917fa 0x1a843c084f50bda 0x212433b86550cd6 0x48c2f1862f0c56)))) (q (q (q (w 0x1c4204bc097013e 0x136204fc50516f2 0x5401d8739012e 0x164018403b81fa) (w 0x192018c03b0222 0x18204bcac50156 0x2e432f809701c2 0x1e544468208812f)) (q (w 0x25c00e40ab8e16 0x540f980210156 0xc408880190202 0xbf416340978076) (w 0x29f401c84d908c2 0xec00a8097079e 0x25c00c86ae812f 0x9aa01dc03b0086))) (q (q (w 0x2ff42e7824b00d2 0x3a405484750aaa 0x1fac20d80f301ee 0x1e0433085e30cee) (w 0x21242f6862b0d42 0x29f4317866b0246 0xec00a801b09b2 0x100a00ac0fd0062)) (q (w 0x22c006401b88d2 0xc6253881a801b 0x73c2bc81671341 0x4020805b03ce) (w 0x57c0678049001e 0x1354087806102b6 0x540f9806d0236 0x1f1c46485c08003))))) (q (q (q (q (w 0x15e4005403b902a 0x2e0368469152e 0x2c42980a30135 0x46c000806d0416) (w 0x13c40f9801500da 0x5a000c01500da 0x1ac433f863b079a 0x3740ae8025026e)) (q (w 0xfa41f68059032a 0x2e00a821701fe 0x2c04980db01e1 0x57a005c0010236) (w 0x268c56280230052 0x40058101043e 0x248c29f4025802a 0x31fc2ae40418af2))) (q (q (w 0x16941fa852b006e 0xec32c83af07da 0x84025800d0e8a 0x940008041021a) (w 0x7dc00a80190016 0x21441e68b80801b 0x40068021020a 0x178c33b86350032)) (q (w 0x202a006c015026e 0x22645c085f700ae 0x178c33b846910a2 0x1062538a8c8077) (w 0x1fcc40a87e50e42 0x38403a80290076 0x18bc3358137001a 0x6400580250002)))) (q (q (q (w 0x2fc0864001802a 0x56c42a810a8017 0x58400c8021013a 0x600a8001001b) (w 0x963eb80310e21 0x24dc018cbb310a5 0x57c051810f1216 0x234201dc01500da)) (q (w 0x1264250803b0ac2 0x54036815f001e 0x54036811a8077 0x43450f88b88087) (w 0x54036803d022a 0x426c803b0086 0x26c05180308077 0x54036803b0af2))) (q (q (w 0xee23584488063 0x1e201ec15f0029 0xf404786fb0016 0x54018803b022a) (w 0x1bea005c00109b2 0x15e426c803d8076 0xc400a80010016 0x2542628c8e8003)) (q (w 0x1dc039807501c2 0xc6060803c8017 0x1c9c36381eb109d 0xa401940438daa) (w 0x600a800d0002 0xcdc36983ff03c9 0x5145a2825702ce 0x18ec00c8065001b))))))))) (q (q (q (q (q (q (q (w 0x3f4000807b0246 0x1d844464015837a 0x39c2458b4111ea 0x2e1c12b835d001a) (w 0x3b453f8b1f06a6 0x18ec31786610bbe 0x1a843c080f90246 0x36400c83cf0c56)) (q (w 0x36000801501fa 0x13dc1c181d30a21 0x434052836b07d2 0x36400084d1001a) (w 0x2c7a006c001086e 0xef40a2816502e2 0x6403d80010096 0x1e400c802f001a))) (q (q (w 0xd5a006c01f00fe 0x19200ac08b020e 0x4006807b040a 0x83400a8078803f) (w 0xa40068001003e 0x36000858f0066 0x34000808b01f5 0x5a000c001086e)) (q (w 0x36405800116c6 0x5614c82d50595 0x3600c802f0019 0x16b436d8b4f008d) (w 0x1e6c0918233024a 0x7cc2ca87c518fa 0x3600680010032 0x24843be85b9059d)))) (q (q (q (w 0x4ec3ec8753002a 0x1ac31585db146e 0x645f9401780c6 0x1f22006c04b001a) (w 0x7143c4825f04ba 0xb600c802c803f 0xce2de86130491 0x23aa023c0af0c61)) (q (w 0x1262df80298052 0x178c31a83cd18f9 0x202bc0190e5a 0x1d3a016c79f005a) (w 0x291a02cc19f016a 0x1440ec804b0116 0x2efc12340518f82 0x2d8c3e08051003e))) (q (q (w 0xb4416785a3056a 0x185402c8625008e 0xd74027401f8246 0xe2c1da83eb072a) (w 0x18b434686930a2e 0x1a5c09e8288808f 0xb54496404f8bc6 0x230c14c85f505ae)) (q (w 0x18c0c3864d008e 0x9140a4806b00ce 0xb12023c001038a 0x116c2a9843906e6) (w 0x21404383310bea 0x13c297852d008e 0x7c121824501be 0x18bc33085e30d2e))))) (q (q (q (q (w 0x4091861500b2 0x163c285401f8292 0x340da801f0f92 0x2d8c3f0401f8002) (w 0x112023c06b0f7a 0x11c00f87c70b1e 0x178c31a8001001a 0xfa423484e8803f)) (q (w 0x17436987cd0812 0x91a022c0010b1e 0xb64402817d0f06 0x1834167801505ba) (w 0x189430a80670b46 0x524000858f0246 0x845a04015808a 0x5404280e30bea))) (q (q (w 0x562c78149008a 0x67c0d0819d1665 0x185400081b5002a 0x248200ac1230c4a) (w 0x1ef43f280170486 0x90c167401780d6 0x540a488a51192 0x7c2c78017036a)) (q (w 0x178c09186350c4a 0xaa400c800d0002 0x31f42c78596802b 0x3400a80190e5a) (w 0x8a451d849a802b 0xb94250879502fa 0x93c2e088510036 0x9743a385a1016e)))) (q (q (q (w 0x40918797102e 0x7e02588cc8037 0x1e4c30d85870a82 0x53407080810036) (w 0x177c33d86cf04ae 0x168445588170d1a 0x1e3c19d85b30246 0x342c780190f46)) (q (w 0x400a879d0e52 0x1d2200dc015005a 0x128460984130142 0xd74428848b08b2) (w 0x1e8c45883e9111a 0x1ca44a0858f0812 0x18bc33085e30cee 0x54006801b155e))) (q (q (w 0x2d8c000401b8002 0x643c7801b0f3e 0xaa402b4015802a 0x402b8019002e) (w 0x6e2c7800c802f 0x32407c4017802e 0x5400c87c1079e 0x11600d8017001a)) (q (w 0x11400d850b0001 0x1fcc17b8c8a808f 0x48c32f863b079a 0x2e4022804700aa) (w 0x5402b80170036 0x2c6c00f4017801a 0x128433980a6803f 0x22c2a3885107da)))))) (q (q (q (q (q (w 0x95c40b867f0f46 0x1e3c016808b003e 0x6c00680150032 0x3d2006c0fd002e) (w 0x2e0453b4015834e 0xac405940178f7a 0x233a00dc003000a 0x40ad80cb0316)) (q (w 0x3ac5b18016803f 0x19ec000801f006e 0x6c00680210c5e 0x104372401b8002) (w 0x269c56f8a9d153e 0x27b40b9854f013e 0x1b444d89570016 0x4010801b01c2))) (q (q (w 0x18bc33d866b001a 0x2d6a00dc1230c76 0x3d40fb80330436 0x14533401f84ca) (w 0x400f80090166 0x311c3ee401f801a 0xcdc250802d8c72 0x4131809101ca)) (q (w 0x5401b87c502be 0x11600680ef0b1e 0xcd2016c02d0b89 0x1e7c5e282db0ad2) (w 0x394250802d0dfe 0x55c11a83510856 0x3d42ba80a30f8a 0x114002815f13da)))) (q (q (q (w 0x163c0068001127a 0x54018815e805b 0x171400b4031801a 0x19ec31d8031006e) (w 0x3bc016862f0246 0x34010858f0002 0x6e025801a802f 0x1fac01d827b0dc9)) (q (w 0xb613180330fba 0x1f1401681f70751 0x19ec00589ed02e6 0x1cc036862f0cd6) (w 0x8400d801701c2 0x163c2df800d0002 0x8405e819a802f 0x6e006815b002a))) (q (q (w 0x1407a81f70105 0x3400080ef0036 0x5c132858f003e 0x10c5c0401f8002) (w 0x7c03680750e4e 0x5e00680170daa 0x7e0af802702b5 0x3d415881bb024d)) (q (w 0x299c05940278166 0x2240f1402d8002 0x400a80f501de 0xc62c78017001a) (w 0xc401b8b630f89 0xc62c7800d0002 0xdd4019cb6302e5 0xde0008113080e))))) (q (q (q (q (w 0xdc021c0210335 0x1f14468800d02b6 0x304007862f0cf6 0x342c7803102be) (w 0x131440d400f802e 0x1d403980e1012a 0xca00bc06d00ee 0x19ec006800113da)) (q (w 0x1fba018c0350c5e 0x86a019c84f1036 0x1d401a80170062 0x3c070800d00da) (w 0x13c4006400f8002 0x2a018c00f002f 0x27431789ed0cd6 0xde036807517f2))) (q (q (w 0x3e007800d0062 0x3c000850b02c9 0x1bc40668c1e8063 0x54317803f0cf6) (w 0x1e3c018800d021e 0xc600787cd08d2 0x1bc4051896b183d 0x18bc01f83c30cf6)) (q (w 0x1f3423480310f7e 0xc6007800d0f1e 0xc400785070001 0x19844298c708063) (w 0x30454b85070c5e 0x4018815f0146 0x2ea018c00f001a 0x35404c80d711b6)))) (q (q (q (w 0x13244598bd8807f 0x18bc33d854f1682 0x11442784c8808b 0x17aa022c62f0cf6) (w 0x153c47489ed07fe 0xd4022803304c6 0x3840368075007e 0x3c00680010062)) (q (w 0x5e01b8016801f 0x15d2007c00d001e 0xc607a8015009a 0x1b6a019c1f701e9) (w 0xcc01bc08304c2 0x5400f858f0f8a 0x8aa019c00d0002 0x424195804b051a))) (q (q (w 0x57c004800d011e 0x6c006800101d6 0x8aa01fc00f0012 0x23ac214804b0ce6) (w 0xca022c32b0a6e 0x163c01e403f807e 0x3401980bd007e 0x3407780148067)) (q (w 0xebc1fb8500807b 0x3140c287451132 0x5400f815f02b6 0x560198031001a) (w 0x14dc49e8915077d 0x24007800d0036 0x8442f401b802a 0x248c00d85c3011a))))))) (q (q (q (q (q (w 0x2f4019800f152e 0x24016800d002a 0xcc0f9800d002a 0x1140cd815a802b) (w 0x3400784d70042 0x34400680150af2 0x1a00dc00f09ae 0x1e1468915053a)) (q (w 0x155c20781d106d1 0x7cc003821d0252 0x14c0078001050a 0x15d428f8521073e) (w 0x6c00a800501ea 0x13ac2608744800f 0x3c06885370042 0x1c06885bf003f))) (q (q (w 0x4013800f0036 0x1e00a80050006 0x2fc00ac92314fd 0x1a843c080f902be) (w 0xf3c1ce862b08ae 0x3c003803d00aa 0x894021401b801a 0x57c0ad80c10046)) (q (w 0x3c003800d0036 0x404780b28037 0x300401c81b08047 0x232c07a80d3030a) (w 0x8c0048117021e 0x3c00383cf001a 0x1e006815f0036 0x1c0018005004d)))) (q (q (q (w 0x1aa2001c0010036 0x18bc3358029151a 0x2543aa81ab098a 0x1dc03a807301c2) (w 0x1b400f400580da 0x124006858f0006 0x1ba003c003001e 0x2a5c491812f0b82)) (q (w 0x27b441a40098c56 0x226c091863b0012 0x163c317866b12ae 0x1403680e10002) (w 0x1c006800f0006 0x1efc45a87c68013 0x1043ce401b8f7a 0x7e3c9870b0f2a))) (q (q (w 0x1e0c120824f05c5 0x18ec53f833705aa 0x226423384630246 0x1d7c37d89ed006e) (w 0x1e0400f80250076 0x19ac00d862b0d42 0x1400380090c5e 0x1d4070800f0002)) (q (w 0x16006800300da 0x20d2003c06d0015 0x12401588b10812 0x10040df40098002) (w 0x1bea005c8b106d6 0x169c009832d1502 0x7cc01c85ab00e2 0xf3c03980090016))))) (q (q (q (w 0x3403681230c76 0xd4317866b000e 0x1b403a80e1001e 0xe002800d0006) (w 0x6400180170019 0x1362002c4370007 0x8404e40078006 0x2e00287c48013)) (q (w 0x2400580070029 0xb7440740098032 0x1c002807c801b 0x42007c0050f36) (w 0x4001800b001a 0x2aa000c007000a 0x3c00380010042 0x60178007003a))) (q (w 0x27b406681170c9d 0x1400080090316 0x14003805e8003 0xc0108bf88007) (w 0x190002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h43 h48 h51 h55 h59 h61 h71 h91 h94 h95 h97 h107 h112 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u43 Z2388 43) 48) 63)
  have good : Claims4 f s2568399 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4147,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1038,Z2040,Z3491⟩,⟨(R u1 Z417 1),Z1218,Z2276,Z3765⟩,⟨Z645,(R (R (R Z1470 u30 30) u31 31) u61 61),Z2678,Z3937⟩,⟨(R u48 Z796 48),(R u98 Z1836 98),(R Z2990 u62 62),Z4027⟩⟩,⟨⟨(R u65 Z128 65),Z1076,Z2089,Z3575⟩,⟨(R Z510 u66 66),Z1251,Z2329,Z3837⟩,⟨Z665,(R u126 (R u94 Z1539 94) 126),Z2745,Z3959⟩,⟨(R u18 (R u1 Z838 1) 18),Z1892,(R Z3094 u59 59),(R Z4047 u91 91)⟩⟩,⟨⟨(R u1 Z211 1),Z1132,(R u98 Z2148 98),Z3633⟩,⟨Z543,(R u94 (R u82 Z1331 82) 94),(R u48 Z2450 48),Z3885⟩,⟨Z724,(R (R Z1657 u95 95) u128 128),(R u126 Z2794 126),Z3979⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1937 98),(R u63 Z3271 63),Z4071⟩⟩,⟨⟨Z310,Z1190,Z2223,Z3722⟩,⟨Z618,Z1404,(R u34 (R u18 Z2561 18) 34),Z3915⟩,⟨Z777,(R u43 Z1764 43),(R Z2911 u128 128),(R Z4006 u51 51)⟩,⟨(R u18 Z983 18),Z1985,Z3339,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4153 u51 51),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1051,Z2047,Z3500⟩,⟨(R u65 Z437 65),Z1225,(R (R Z2297 u47 47) u61 61),Z3794⟩,⟨Z650,(R u94 Z1481 94),Z2691,Z3943⟩,⟨Z806,Z1850,(R u126 Z3004 126),Z4031⟩⟩,⟨⟨Z175,(R u18 Z1089 18),(R (R Z2112 u97 97) u107 107),Z3591⟩,⟨(R u43 Z519 43),Z1267,(R u48 Z2342 48),Z3854⟩,⟨Z669,(R u126 (R u94 Z1545 94) 126),(R (R Z2752 u119 119) u125 125),(R Z3964 u91 91)⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1900 u97 97),(R u123 Z3101 123),Z4053⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1153 u31 31) u55 55),(R u98 Z2157 98),Z3642⟩,⟨(R (R Z564 u91 91) u107 107),Z1344,(R u48 (R Z2459 u47 47) 48),Z3897⟩,⟨Z735,(R u34 (R u1 Z1669 1) 34),(R Z2880 u55 55),(R Z3984 u91 91)⟩,⟨(R Z940 u51 51),(R u98 Z1944 98),Z3317,Z4075⟩⟩,⟨⟨Z318,Z1197,(R u48 (R u43 Z2229 43) 48),Z3737⟩,⟨Z622,Z1413,(R u98 (R u82 Z2587 82) 98),Z3921⟩,⟨Z783,Z1782,Z2922,Z4010⟩,⟨(R u82 Z1000 82),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3422,Z4126⟩⟩⟩,⟨⟨⟨⟨Z88,Z4158,Z88,Z88⟩,Z1058,(R Z2063 u112 112),Z3539⟩,⟨(R u65 Z447 65),Z1229,Z2307,Z3813⟩,⟨Z654,(R u94 Z1529 94),Z2699,Z3949⟩,⟨Z814,Z1867,(R u127 (R u123 Z3055 123) 127),(R Z4036 u91 91)⟩⟩,⟨⟨Z186,(R u82 Z1109 82),(R u34 Z2119 34),Z3596⟩,⟨(R u43 Z525 43),(R Z1285 u91 91),Z2362,Z3866⟩,⟨Z680,Z1623,Z2769,Z3969⟩,⟨(R u82 Z902 82),(R u34 Z1906 34),(R Z3123 u128 128),(R Z4059 u51 51)⟩⟩,⟨⟨Z287,(R (R (R Z1179 u71 71) u95 95) u119 119),(R u98 Z2163 98),Z3670⟩,⟨Z597,(R (R Z1367 u31 31) u59 59),(R Z2512 u51 51),Z3902⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1736 98),Z2897,Z3988⟩,⟨Z953,Z1959,Z3323,(R Z4091 u51 51)⟩⟩,⟨⟨Z372,Z1205,(R u48 Z2236 48),Z3746⟩,⟨Z630,Z1437,Z2630,Z3925⟩,⟨Z788,(R u34 Z1800 34),(R (R Z2938 u59 59) u61 61),Z4014⟩,⟨(R u82 Z1011 82),Z2014,Z3456,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4163,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1069,Z2070,Z3553⟩,⟨Z486,Z1239,(R (R Z2325 u111 111) u125 125),Z3829⟩,⟨Z659,(R u94 Z1534 94),(R (R Z2724 u55 55) u61 61),(R Z3955 u51 51)⟩,⟨(R Z825 u112 112),Z1877,Z3087,(R Z4043 u91 91)⟩⟩,⟨⟨(R Z190 u66 66),(R u94 (R u82 Z1120 82) 94),(R u34 Z2131 34),Z3618⟩,⟨(R u43 Z531 43),(R u18 Z1302 18),(R u126 Z2374 126),Z3881⟩,⟨(R u94 Z707 94),(R Z1631 u31 31),Z2782,(R Z3975 u51 51)⟩,⟨(R u82 Z909 82),(R u34 Z1918 34),(R u126 (R u94 Z3223 94) 126),Z4063⟩⟩,⟨⟨Z302,Z1184,(R (R (R u43 Z2191 43) u47 47) u59 59),Z3706⟩,⟨Z614,Z1399,(R Z2539 u97 97),Z3911⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1742 98),(R (R Z2906 u119 119) u128 128),Z3998⟩,⟨Z970,(R (R Z1979 u47 47) u55 55),Z3331,Z4106⟩⟩,⟨⟨(R Z402 u71 71),Z1214,Z2265,Z3760⟩,⟨Z634,(R Z1444 u91 91),Z2647,Z3933⟩,⟨(R u48 Z792 48),(R u34 Z1815 34),(R Z2963 u125 125),Z4020⟩,⟨Z1025,(R u48 Z2025 48),Z3465,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4148,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1039,Z2041,Z3493⟩,⟨(R u1 Z421 1),Z1222,Z2283,Z3773⟩,⟨Z646,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2679,Z3938⟩,⟨(R u48 Z797 48),(R u98 Z1837 98),(R Z2991 u62 62),(R Z4028 u51 51)⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1077 18),Z2096,Z3578⟩,⟨Z512,Z1254,(R u48 Z2330 48),Z3840⟩,⟨Z666,(R u94 Z1540 94),(R (R Z2747 u119 119) u125 125),Z3961⟩,⟨(R u18 (R u1 Z840 1) 18),Z1893,(R Z3096 u59 59),(R Z4048 u91 91)⟩⟩,⟨⟨(R u1 Z212 1),Z1135,(R u98 Z2151 98),Z3635⟩,⟨(R (R Z561 u91 91) u107 107),(R u94 (R u82 Z1332 82) 94),(R u48 (R Z2456 u47 47) 48),Z3886⟩,⟨Z725,(R u34 (R u1 Z1663 1) 34),Z2802,Z3981⟩,⟨Z917,(R u98 Z1938 98),(R u63 (R u48 Z3272 48) 63),Z4072⟩⟩,⟨⟨Z314,Z1191,(R u48 (R u43 Z2224 43) 48),Z3724⟩,⟨Z619,Z1406,(R u98 (R u82 Z2577 82) 98),Z3916⟩,⟨Z778,(R Z1769 u51 51),Z2912,Z4007⟩,⟨(R u18 Z985 18),(R (R Z2005 u111 111) u119 119),Z3341,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4154 u51 51),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1052,Z2053,Z3505⟩,⟨(R u65 Z441 65),Z1226,(R (R Z2299 u47 47) u61 61),Z3800⟩,⟨Z651,(R (R Z1499 u95 95) u125 125),Z2692,(R Z3944 u91 91)⟩,⟨Z808,Z1852,Z3015,Z4032⟩⟩,⟨⟨Z176,(R u82 Z1103 82),(R (R Z2114 u97 97) u107 107),Z3593⟩,⟨Z520,Z1268,(R u48 Z2344 48),Z3858⟩,⟨Z671,(R u126 (R u94 Z1546 94) 126),Z2753,Z3965⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1901 u97 97),(R u123 Z3105 123),Z4055⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1154 u31 31) u55 55),(R u98 Z2158 98),Z3651⟩,⟨Z565,(R (R Z1363 u31 31) u59 59),(R u48 (R Z2460 u47 47) 48),Z3899⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1719 34),(R Z2881 u55 55),Z3985⟩,⟨(R Z941 u51 51),(R u98 Z1948 98),Z3318,Z4076⟩⟩,⟨⟨Z320,Z1199,(R u48 (R u43 Z2230 43) 48),Z3739⟩,⟨Z624,Z1432,(R u123 Z2622 123),Z3922⟩,⟨(R u48 Z784 48),Z1791,(R (R Z2933 u59 59) u61 61),Z4011⟩,⟨(R u82 Z1007 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3434,(R Z4127 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4159,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1063,Z2064,Z3540⟩,⟨(R u65 Z450 65),Z1234,Z2311,Z3817⟩,⟨Z656,(R u126 (R u94 Z1530 94) 126),Z2700,Z3951⟩,⟨Z815,Z1872,(R u123 (R (R Z3068 u91 91) u107 107) 123),(R Z4038 u91 91)⟩⟩,⟨⟨Z187,(R u94 (R u82 Z1113 82) 94),(R u34 Z2122 34),Z3613⟩,⟨(R u43 Z528 43),Z1288,(R u126 Z2363 126),Z3868⟩,⟨(R Z694 u30 30),(R (R Z1628 u30 30) u31 31),(R Z2778 u62 62),Z3971⟩,⟨(R u82 Z903 82),(R u34 Z1910 34),(R u126 Z3220 126),Z4060⟩⟩,⟨⟨Z288,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2166,Z3684⟩,⟨Z598,Z1394,Z2525,Z3903⟩,⟨Z751,(R u98 Z1737 98),Z2898,Z3993⟩,⟨Z962,Z1962,Z3325,Z4097⟩⟩,⟨⟨Z377,Z1210,(R u48 Z2240 48),Z3749⟩,⟨Z631,Z1438,(R u123 Z2634 123),Z3928⟩,⟨Z789,(R u34 Z1801 34),(R u123 Z2940 123),(R Z4017 u91 91)⟩,⟨(R u82 Z1012 82),(R u48 Z2016 48),Z3460,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4165,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1070,(R u43 Z2076 43),Z3560⟩,⟨Z489,Z1242,(R (R Z2326 u111 111) u125 125),Z3830⟩,⟨Z660,(R u126 (R u94 Z1535 94) 126),(R (R Z2726 u55 55) u61 61),Z3956⟩,⟨(R Z829 u112 112),Z1880,Z3091,(R (R Z4044 u51 51) u91 91)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1121 82),(R u34 Z2132 34),Z3619⟩,⟨(R u43 Z532 43),(R u18 Z1303 18),(R u126 Z2375 126),Z3882⟩,⟨(R u94 Z709 94),(R Z1632 u30 30),(R u126 Z2787 126),Z3976⟩,⟨(R u82 Z910 82),(R u34 Z1922 34),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4065⟩⟩,⟨⟨Z303,Z1186,(R (R (R u43 Z2193 43) u47 47) u59 59),Z3716⟩,⟨Z615,Z1400,(R u34 (R u18 Z2551 18) 34),(R Z3912 u51 51)⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2907 u119 119) u128 128),Z4002⟩,⟨(R u18 Z971 18),(R (R Z1982 u47 47) u55 55),Z3333,Z4107⟩⟩,⟨⟨(R Z403 u71 71),Z1215,Z2269,Z3762⟩,⟨Z637,Z1447,Z2664,(R Z3934 u51 51)⟩,⟨(R u48 Z793 48),(R u98 Z1826 98),Z2965,Z4022⟩,⟨Z1027,(R u48 Z2028 48),Z3467,Z4144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4149,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1043,Z2043,Z3495⟩,⟨(R u1 Z423 1),Z1223,Z2285,Z3774⟩,⟨Z647,(R (R Z1473 u31 31) u61 61),Z2680,Z3940⟩,⟨Z804,(R u98 Z1839 98),(R u126 Z2997 126),Z4029⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1083 18),Z2097,Z3579⟩,⟨Z515,Z1259,(R u48 Z2331 48),Z3848⟩,⟨Z667,(R u126 (R u94 Z1541 94) 126),(R (R Z2748 u119 119) u125 125),Z3962⟩,⟨(R u82 (R u65 Z859 65) 82),Z1894,(R u123 Z3099 123),Z4050⟩⟩,⟨⟨(R u65 Z225 65),Z1141,(R u98 Z2152 98),Z3639⟩,⟨(R (R Z562 u91 91) u107 107),(R u82 Z1334 82),(R u48 (R Z2457 u47 47) 48),Z3895⟩,⟨Z726,(R u34 (R u1 Z1666 1) 34),Z2859,Z3982⟩,⟨Z922,(R u98 Z1942 98),(R u63 Z3273 63),(R Z4073 u51 51)⟩⟩,⟨⟨Z315,Z1192,(R u43 Z2226 43),Z3733⟩,⟨Z620,Z1407,(R u98 (R u82 Z2583 82) 98),Z3918⟩,⟨Z780,Z1778,Z2920,Z4008⟩,⟨(R u82 Z997 82),(R (R Z2006 u71 71) u111 111),Z3385,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4155 u51 51),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1053,Z2056,Z3521⟩,⟨(R u65 Z443 65),Z1227,(R (R Z2300 u47 47) u61 61),Z3803⟩,⟨Z652,(R u94 Z1527 94),Z2693,Z3945⟩,⟨Z809,Z1854,(R u127 (R u123 Z3045 123) 127),(R Z4034 u91 91)⟩⟩,⟨⟨Z184,(R u94 (R u82 Z1107 82) 94),(R (R Z2116 u97 97) u107 107),Z3594⟩,⟨(R u43 Z522 43),Z1280,(R Z2354 u62 62),Z3860⟩,⟨Z675,(R u94 Z1547 94),Z2756,Z3966⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1903 u97 97),(R u123 Z3106 123),Z4057⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1155 u31 31) u55 55),(R u98 Z2160 98),Z3665⟩,⟨Z588,(R (R Z1364 u31 31) u59 59),Z2488,Z3900⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R Z1729 u2 2) 34),(R Z2883 u55 55),Z3986⟩,⟨Z949,(R u98 Z1950 98),Z3319,Z4077⟩⟩,⟨⟨Z323,Z1200,(R u43 Z2233 43),Z3741⟩,⟨Z626,Z1433,(R u123 Z2628 123),(R Z3923 u91 91)⟩,⟨(R u48 Z786 48),(R (R Z1796 u97 97) u107 107),(R (R Z2934 u59 59) u61 61),Z4012⟩,⟨(R u82 Z1009 82),Z2011,Z3437,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4160,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1064,(R u43 Z2065 43),Z3543⟩,⟨(R u65 Z452 65),Z1235,Z2320,Z3823⟩,⟨Z657,(R u94 Z1532 94),(R (R Z2721 u55 55) u61 61),Z3953⟩,⟨Z817,Z1874,Z3071,(R Z4040 u91 91)⟩⟩,⟨⟨(R Z188 u66 66),(R u82 Z1115 82),(R u34 Z2125 34),Z3614⟩,⟨Z529,(R u18 Z1290 18),Z2364,Z3875⟩,⟨(R Z695 u30 30),(R (R Z1629 u30 30) u31 31),(R Z2779 u62 62),Z3973⟩,⟨(R u82 Z906 82),(R u34 Z1911 34),(R u126 (R u94 Z3221 94) 126),Z4061⟩⟩,⟨⟨(R Z296 u66 66),(R (R (R Z1181 u71 71) u95 95) u119 119),(R u43 Z2179 43),Z3686⟩,⟨Z612,Z1395,(R Z2537 u97 97),Z3906⟩,⟨(R (R Z771 u71 71) u95 95),(R u98 Z1739 98),Z2901,Z3994⟩,⟨(R Z967 u91 91),Z1965,Z3327,Z4099⟩⟩,⟨⟨Z399,Z1212,(R u48 Z2241 48),Z3756⟩,⟨Z632,Z1439,(R u123 Z2640 123),Z3930⟩,⟨(R u48 Z790 48),(R u34 Z1810 34),(R u123 Z2941 123),Z4018⟩,⟨Z1021,(R u48 Z2019 48),Z3462,(R Z4141 u51 51)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1072,(R u43 Z2077 43),Z3572⟩,⟨Z497,Z1247,(R Z2327 u125 125),Z3833⟩,⟨Z663,(R u126 (R u94 Z1536 94) 126),Z2732,Z3957⟩,⟨(R u18 (R u1 Z833 1) 18),Z1881,(R Z3092 u59 59),(R Z4045 u91 91)⟩⟩,⟨⟨(R u1 Z206 1),Z1129,(R u34 Z2134 34),Z3620⟩,⟨Z533,(R u94 (R u82 Z1319 82) 94),(R Z2377 u112 112),Z3883⟩,⟨(R u94 Z713 94),(R u94 Z1643 94),(R u126 Z2788 126),Z3977⟩,⟨(R u82 Z912 82),(R u98 Z1932 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4067⟩⟩,⟨⟨Z308,Z1187,(R (R (R u43 Z2195 43) u47 47) u59 59),Z3718⟩,⟨Z616,Z1401,(R u34 (R u18 Z2557 18) 34),Z3913⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),Z1746,(R (R Z2909 u119 119) u128 128),Z4004⟩,⟨(R u18 Z972 18),(R (R Z1983 u47 47) u55 55),Z3335,(R Z4108 u51 51)⟩⟩,⟨⟨(R Z404 u71 71),Z1216,(R (R Z2270 u107 107) u112 112),Z3763⟩,⟨Z638,Z1464,Z2665,Z3935⟩,⟨Z794,(R u98 Z1827 98),Z2968,Z4024⟩,⟨Z1032,(R u48 Z2029 48),Z3488,Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4150,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1046,Z2044,Z3496⟩,⟨(R u1 Z424 1),Z1224,Z2294,Z3793⟩,⟨Z648,(R u94 Z1478 94),Z2690,Z3942⟩,⟨Z805,(R u98 Z1840 98),(R u126 Z3003 126),Z4030⟩⟩,⟨⟨Z172,(R u18 Z1088 18),Z2109,Z3589⟩,⟨Z518,Z1260,(R u48 Z2333 48),Z3849⟩,⟨Z668,(R u126 (R u94 Z1542 94) 126),(R (R Z2750 u119 119) u125 125),Z3963⟩,⟨(R u82 (R u65 Z862 65) 82),Z1898,(R u123 Z3100 123),Z4051⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1151 u31 31) u55 55),(R u98 Z2154 98),Z3641⟩,⟨(R (R Z563 u91 91) u107 107),Z1343,(R u48 (R Z2458 u47 47) 48),Z3896⟩,⟨Z729,(R u34 (R u1 Z1668 1) 34),Z2878,(R Z3983 u91 91)⟩,⟨Z934,(R u98 Z1943 98),(R u63 (R u48 Z3274 48) 63),Z4074⟩⟩,⟨⟨Z317,Z1196,(R u48 (R u43 Z2228 43) 48),Z3735⟩,⟨Z621,Z1412,(R u98 (R u82 Z2586 82) 98),Z3919⟩,⟨(R u48 Z781 48),Z1779,Z2921,Z4009⟩,⟨(R u82 Z998 82),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3397,Z4125⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4156 u51 51),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1057,(R Z2059 u112 112),Z3538⟩,⟨(R u65 Z446 65),Z1228,(R (R Z2302 u47 47) u61 61),Z3806⟩,⟨Z653,(R u94 Z1528 94),Z2697,Z3946⟩,⟨Z811,Z1866,(R u127 (R u123 Z3049 123) 127),(R Z4035 u91 91)⟩⟩,⟨⟨Z185,(R u82 Z1108 82),Z2117,Z3595⟩,⟨Z524,(R Z1283 u91 91),(R u126 Z2361 126),Z3861⟩,⟨Z678,Z1606,Z2757,Z3967⟩,⟨(R u82 Z901 82),Z1905,Z3111,Z4058⟩⟩,⟨⟨Z275,(R (R Z1177 u95 95) u119 119),(R u98 Z2161 98),Z3668⟩,⟨Z590,(R (R Z1366 u31 31) u59 59),(R Z2511 u51 51),(R Z3901 u91 91)⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1735 98),(R Z2884 u55 55),Z3987⟩,⟨Z950,Z1958,Z3321,Z4088⟩⟩,⟨⟨Z363,Z1202,(R u48 Z2235 48),Z3745⟩,⟨Z628,Z1436,(R u123 Z2629 123),Z3924⟩,⟨(R u48 Z787 48),Z1799,(R (R Z2935 u59 59) u61 61),Z4013⟩,⟨(R u82 Z1010 82),(R u48 Z2013 48),Z3445,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4162,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1065,(R u43 Z2067 43),Z3546⟩,⟨Z455,Z1236,(R (R Z2323 u111 111) u125 125),Z3826⟩,⟨Z658,(R u126 (R u94 Z1533 94) 126),(R (R Z2722 u55 55) u61 61),Z3954⟩,⟨Z820,Z1875,Z3086,(R Z4042 u91 91)⟩⟩,⟨⟨(R Z189 u66 66),(R u94 (R u82 Z1119 82) 94),(R u34 Z2128 34),Z3616⟩,⟨(R u43 Z530 43),(R u18 Z1297 18),(R u126 Z2365 126),Z3880⟩,⟨(R u94 Z700 94),(R (R Z1630 u30 30) u31 31),(R u126 Z2781 126),Z3974⟩,⟨(R u82 Z907 82),(R u34 Z1916 34),(R u126 (R u94 Z3222 94) 126),Z4062⟩⟩,⟨⟨(R Z298 u66 66),Z1182,(R u43 Z2185 43),Z3703⟩,⟨Z613,Z1398,(R Z2538 u97 97),Z3908⟩,⟨(R (R Z772 u71 71) u111 111),(R u98 Z1740 98),Z2904,Z3997⟩,⟨(R Z969 u91 91),Z1971,Z3328,Z4104⟩⟩,⟨⟨(R Z400 u71 71),Z1213,(R u48 Z2242 48),Z3758⟩,⟨Z633,Z1440,(R Z2643 u119 119),Z3932⟩,⟨Z791,(R u34 Z1811 34),Z2946,Z4019⟩,⟨Z1023,(R u48 Z2020 48),Z3463,(R Z4142 u51 51)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1074,(R u43 Z2080 43),Z3574⟩,⟨Z498,Z1248,(R (R Z2328 u111 111) u125 125),Z3835⟩,⟨Z664,(R u94 Z1538 94),Z2736,Z3958⟩,⟨(R u18 (R u1 Z836 1) 18),Z1886,(R Z3093 u59 59),(R Z4046 u91 91)⟩⟩,⟨⟨(R u1 Z207 1),Z1130,(R u98 Z2145 98),Z3632⟩,⟨Z539,(R u94 (R u82 Z1325 82) 94),(R u48 Z2448 48),Z3884⟩,⟨Z719,(R u94 Z1646 94),(R u126 Z2793 126),Z3978⟩,⟨(R u82 Z914 82),(R u98 Z1936 98),(R u63 (R u48 Z3270 48) 63),Z4069⟩⟩,⟨⟨Z309,Z1189,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3719⟩,⟨Z617,Z1403,(R u34 (R u18 Z2560 18) 34),Z3914⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u43 Z1751 43),(R (R Z2910 u119 119) u128 128),(R Z4005 u51 51)⟩,⟨(R u18 Z981 18),(R (R Z1984 u47 47) u55 55),Z3337,Z4109⟩⟩,⟨⟨Z405,Z1217,(R (R Z2271 u107 107) u112 112),Z3764⟩,⟨Z640,(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z2670 u51 51),Z3936⟩,⟨(R u48 Z795 48),(R u98 Z1828 98),Z2969,Z4026⟩,⟨Z1037,(R u48 Z2031 48),Z3489,Z4146⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
