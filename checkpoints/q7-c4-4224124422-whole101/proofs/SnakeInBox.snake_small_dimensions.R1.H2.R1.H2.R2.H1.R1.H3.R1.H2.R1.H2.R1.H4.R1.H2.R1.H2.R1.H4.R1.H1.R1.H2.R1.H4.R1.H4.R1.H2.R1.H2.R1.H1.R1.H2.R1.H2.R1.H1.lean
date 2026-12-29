import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15435874405) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906349229) (lf 188022394642514) (lf 3359031)) (node (lf 14161436819) (lf 12416622771) (lf 139103053766861) (lf 3449251)) (node (lf 120407194820755) (lf 68723570860077) (lf 1080994217999302828) (lf 102265185058846)) (node (lf 123708011454617) (lf 5436416009) (lf 136905574121688) (lf 12214681654))) (node (node (node (lf 84122371432583) (lf 16107044970) (lf 84122371432583) (lf 84122371432583)) (lf 35737416622097) (lf 66526963769369) (lf 3440961)) (node (lf 47830836371463) (lf 1396146674501730326) (lf 1585320401323098144) (lf 102264245534736)) (node (lf 103914386137229) (lf 139100905971869) (lf 16175169768) (lf 12214255651)) (node (lf 1417385) (lf 1810637) (lf 139104597409980) (lf 136351925076026))) (node (node (lf 86321394720907) (lf 132504104607917) (lf 136904298930329) (lf 3539287)) (node (lf 84628054252200188107210772) (lf 94300641436780481642561560) (lf 1876195) (lf 102264782405656)) (node (lf 35736342749213) (lf 11806208974138999439392) (lf 1099011914909499570) (lf 1335402)) (node (lf 7046766631) (lf 102158438020455122562727954) (lf 3383707) (lf 15435874371))) (node (node (lf 96766755176584) (lf 133603213631667) (lf 68725987057755) (lf 3342691)) (node (lf 50029859676187) (lf 33539064487963) (lf 132506789404841) (lf 105563585773596)) (node (lf 53330676293649) (lf 1745097) (lf 139104933028053) (lf 15369355310)) (node (lf 58827831877675) (lf 7852466261) (lf 3178789) (lf 123159932829786)))) (node (node (node (node (lf 1204363) (lf 16107044965) (lf 1204363) (lf 1204363)) (lf 3288719403) (lf 119311441748119) (lf 3522871)) (node (lf 10182981059645284720658) (lf 12685090997) (lf 123709890928797) (lf 3375485)) (node (lf 8043618172539944263826) (lf 68723839311901) (lf 925743) (lf 119857371365406)) (node (lf 319523) (lf 1646729) (lf 1121530463204868280) (lf 138550679928886))) (node (node (node (lf 900812294115631238) (lf 133057014022256) (lf 900812294115631238) (lf 900812294115631238)) (lf 62126769446957) (lf 119311441764505) (lf 3178821)) (node (lf 100615582834835) (lf 828762948696850582) (lf 123709823844512) (lf 123154966773776)) (node (lf 8117414157133615939732) (lf 1581239) (lf 1990771) (lf 12885426211)) (node (lf 1876149) (lf 14832738445) (lf 1139544861982818492) (lf 119859653066816))) (node (node (lf 2080514059) (lf 132503030800529) (lf 9150562459341049888920) (lf 3440987)) (node (lf 101715094462601) (lf 136901614297241) (lf 1892455) (lf 119856968712216)) (node (lf 53328528793625) (lf 1441187618644951072) (lf 66528306159701) (lf 16241680498)) (node (lf 7046897705) (lf 133605361361107) (lf 3375385) (lf 16643981379))) (node (node (lf 1204243) (lf 8929061901273753084066) (lf 53332555767837) (lf 3309933)) (node (lf 32437673615379) (lf 1414162721943142426) (lf 136905372803241) (lf 123155772080156)) (node (lf 88521357598865) (lf 125358554317000) (lf 9150688575524852891828) (lf 133052584837166)) (node (lf 837764100167843978) (lf 7852433429) (lf 3309861) (lf 14630600794)))) (node (node (node (node (lf 1105927) (lf 16643981413) (lf 1105927) (lf 1105927)) (lf 385067) (lf 1777753) (lf 3391803)) (node (lf 1237015) (lf 16443154581) (lf 139103053717661) (lf 3506557)) (node (lf 85837127663781805736280084) (lf 139100906021045) (lf 1974385) (lf 126454441230366)) (node (lf 1368227) (lf 1794253) (lf 1711436585663037500) (lf 119859250413626))) (node (node (node (lf 221195) (lf 138554706460786) (lf 221195) (lf 221195)) (lf 91882494582086001678942224) (lf 136903762043081) (lf 3293509)) (node (lf 118208171548823) (lf 35737953558569) (lf 1859683) (lf 131951059927056)) (node (lf 1302559) (lf 1532079) (lf 1666395090623021106) (lf 14630469667)) (node (lf 88859811084653856798556166) (lf 62128917192721) (lf 3227907) (lf 126456722931776))) (node (node (lf 1215997189231296518) (lf 32439284441139) (lf 1558296054712647706) (lf 3318163)) (node (lf 6789122479188201341064) (lf 106115288604825) (lf 15638257831) (lf 131951596797976)) (node (lf 18143888220177) (lf 12953526433) (lf 112434528969722038816768052) (lf 100067235512366)) (node (lf 12416524455) (lf 133605361344659) (lf 3391773) (lf 14362124374))) (node (node (lf 10403094675) (lf 3825639475) (lf 105180088500219139439820828) (lf 3424627)) (node (lf 50031738740763) (lf 1548349) (lf 7181459499) (lf 131951865233436)) (node (lf 88521223381137) (lf 1892567) (lf 1693419988130267224) (lf 105565330604086)) (node (lf 7315234859) (lf 14295916693) (lf 3309863) (lf 138553095848026)))) (node (node (node (node (lf 2617434119) (lf 131956831289446) (lf 2617434119) (lf 2617434119)) (lf 96768768688294) (lf 53332287348761) (lf 3277117)) (node (lf 47832447000599) (lf 30239992635415) (lf 9298167940976408625308) (lf 85771570872336)) (node (lf 103914386186389) (lf 139101174472885) (lf 7584161873) (lf 136350046027806)) (node (lf 10773348927599370633250) (lf 6241787981) (lf 139104664527037) (lf 126456320278586))) (node (node (lf 1155211) (lf 106114751783057) (lf 123709622493337) (lf 3359063)) (node (lf 7895918115861830975622) (lf 66524279136281) (lf 827491) (lf 85772107743256)) (node (lf 87971601793174) (lf 1433759) (lf 134156727894226) (lf 1876131)) (node (lf 8486322021408760414342) (lf 63228026216531) (lf 3350935) (lf 136352327729216))) (node (node (lf 97316510998665) (lf 63225878470707) (lf 120960977617050) (lf 3490145)) (node (lf 7969822190145161576584) (lf 7084382990303170461848) (lf 108807751488355205487820872) (lf 86871887822876)) (node (lf 53330676293661) (lf 811075) (lf 136905641320661) (lf 117659421818926)) (node (lf 15637815465) (lf 1744981) (lf 3408159) (lf 131955757547606))) (node (node (lf 12013723795) (lf 3825639445) (lf 139103322218715) (lf 3252619)) (node (lf 120407194837147) (lf 68723839311931) (lf 110016382146554406048989228) (lf 10603487262)) (node (lf 123705863938193) (lf 126458200129670) (lf 13872496542763149099064) (lf 123157516910646)) (node (lf 7315365933) (lf 16443482325) (lf 3211569) (lf 131956428636256))))) (node (node (node (node (node (lf 1138823) (lf 15436914790) (lf 1138823) (lf 1138823)) (lf 15906218125) (lf 1540279456911474710) (lf 3408183)) (node (lf 7748434236364146507923) (lf 12685058227) (lf 121510733389981) (lf 3539321)) (node (lf 120407194820747) (lf 68723570860061) (lf 1135037413527748780) (lf 105563719991326)) (node (lf 123708011454609) (lf 7047159881) (lf 136905574121656) (lf 131953610063926))) (node (node (node (lf 110511187370119) (lf 16241279082) (lf 110511187370119) (lf 110511187370119)) (lf 62126769446959) (lf 103972048106303450790821912) (lf 3506497)) (node (lf 47832447049751) (lf 1396146124410372118) (lf 1585320401323032608) (lf 105562780467216)) (node (lf 121506572181645) (lf 139100905906333) (lf 132506990739632) (lf 12215148598)) (node (lf 1482921) (lf 1941709) (lf 139104597278908) (lf 138550948364346))) (node (node (lf 95118293082253) (lf 132503030833297) (lf 136903761928345) (lf 3293529)) (node (lf 84628054252200188107210760) (lf 136901614297269) (lf 1908965) (lf 105563317338136)) (node (lf 53328528793629) (lf 1441187618913452080) (lf 133605831098546) (lf 16107044899)) (node (lf 3825606697) (lf 120410953392339) (lf 3211535) (lf 868419))) (node (node (lf 96767761850508) (lf 133602945163411) (lf 53332555816989) (lf 3178857)) (node (lf 50029725442067) (lf 1414163272303001642) (lf 136904835915977) (lf 10469531676)) (node (lf 88521357631641) (lf 1876169) (lf 139104933028021) (lf 126455514972206)) (node (lf 58827831894059) (lf 5973385237) (lf 3195173) (lf 14630559834)))) (node (node (node (node (lf 1335435) (lf 16108003440) (lf 1335435) (lf 1335435)) (lf 3288719399) (lf 14564384919) (lf 3211577)) (node (lf 86321931657363) (lf 16443187381) (lf 139103322218701) (lf 3391869)) (node (lf 8043618172539944263818) (lf 95509714816837451367415836) (lf 876647) (lf 123155906297886)) (node (lf 352291) (lf 15638143177) (lf 2072701) (lf 105565599039546))) (node (node (node (lf 900812294652502150) (lf 136355548954736) (lf 900812294652502150) (lf 900812294652502150)) (lf 35737416572945) (lf 123709622509769) (lf 3195205)) (node (lf 118207768879251) (lf 1515577) (lf 123709823844512) (lf 15369109520)) (node (lf 8117414157133615939724) (lf 1581231) (lf 64329148424243) (lf 12886237248)) (node (lf 1026919682631073954) (lf 15906480269) (lf 3162371) (lf 123158187999296))) (node (node (lf 2080514055) (lf 132504104607889) (lf 1794139) (lf 3490139)) (node (lf 119307280507017) (lf 106115288703129) (lf 7047274535) (lf 123155503644696)) (node (lf 35736342749201) (lf 12953559217) (lf 66528306159669) (lf 16643981347)) (node (lf 7046766601) (lf 120410819158163) (lf 3490073) (lf 16912449603))) (node (node (lf 1812111379) (lf 8929061900174174208146) (lf 68725987057741) (lf 3285391)) (node (lf 50029859659795) (lf 12685107379) (lf 132506789159081) (lf 15369207836)) (node (lf 123705863954585) (lf 1761481) (lf 9298262528114529304756) (lf 136351119769646)) (node (lf 1417261) (lf 14564368595) (lf 3326245) (lf 131956025983066)))) (node (node (node (node (lf 73735) (lf 16644874360) (lf 73735) (lf 73735)) (lf 385063) (lf 53332287348821) (lf 3440955)) (node (lf 17044108140563) (lf 9002857885867424759956) (lf 139103053652125) (lf 3539325)) (node (lf 85837127663781805736280076) (lf 103916399599773) (lf 7584194665) (lf 10604068894)) (node (lf 1400995) (lf 1679499) (lf 1711436585662906428) (lf 123157785346106))) (node (node (node (lf 352267) (lf 138555109113976) (lf 352267) (lf 352267)) (lf 132503030849709) (lf 119311441666201) (lf 3342661)) (node (lf 118207768879239) (lf 35737953558553) (lf 106993846205060452603936802) (lf 133050571571216)) (node (lf 18144022454295) (lf 1532063) (lf 134706483716307) (lf 14631067738)) (node (lf 127005338443943) (lf 1728595) (lf 3285391) (lf 12885770304))) (node (node (lf 1187857) (lf 63225610018867) (lf 190221686366234) (lf 3375457)) (node (lf 7969714099905612644488) (lf 136902151184553) (lf 127558852821158) (lf 133051108442136)) (node (lf 35736342732825) (lf 106115557171377) (lf 112434676543674628493180980) (lf 102266258800686)) (node (lf 15637749927) (lf 981902380739747986) (lf 3490077) (lf 15369683030))) (node (node (lf 12013707411) (lf 4094074931) (lf 105181121517887267174711324) (lf 3506547)) (node (lf 85232590957988797898440714) (lf 35738222026805) (lf 1941613) (lf 133051376877596)) (node (lf 106113677893785) (lf 1761415) (lf 1693419988130267192) (lf 12214362166)) (node (lf 4094042157) (lf 14832836821) (lf 3424553) (lf 15369764960)))) (node (node (node (node (lf 1122439) (lf 133056342933606) (lf 1122439) (lf 1122439)) (lf 1450033) (lf 66526426882073) (lf 3350935)) (node (lf 30238650327059) (lf 11437233557518980268054) (lf 1843297) (lf 86871082516496)) (node (lf 103914386186381) (lf 106115557073053) (lf 7584161841) (lf 138549069316126)) (node (lf 1384611) (lf 7315529805) (lf 139104664395965) (lf 12483117114))) (node (node (lf 1269899) (lf 132504104607919) (lf 136903762026649) (lf 3408215)) (node (lf 7896026202252887867526) (lf 66524816023605) (lf 860261) (lf 86871619387416)) (node (lf 1318945) (lf 864793395251757214) (lf 134156727894194) (lf 15435874339)) (node (lf 1384489) (lf 63227757748243) (lf 3449251) (lf 138551351017536))) (node (node (lf 97317584773261) (lf 92487031301390908245950482) (lf 1810525) (lf 3514795)) (node (lf 7969822190145161560200) (lf 9150449853405433594024) (lf 108807456308923179341512744) (lf 95667980976156)) (node (lf 35736342700049) (lf 696393) (lf 136905641320629) (lf 119858445107246)) (node (lf 15637881001) (lf 5973385299) (lf 3440927) (lf 133055269191766))) (node (node (lf 14161207443) (lf 7852204085) (lf 123709890977949) (lf 3375481)) (node (lf 120407060603027) (lf 33539064504349) (lf 139104396091597) (lf 10940039198)) (node (lf 123708011454621) (lf 1646665) (lf 136905641238745) (lf 12214640694)) (node (lf 15906218155) (lf 16443416725) (lf 3244337) (lf 133055940280416))))) (node (node (node (node (node (lf 1204359) (lf 868453) (lf 1204359) (lf 1204359)) (lf 8707709976289488486540) (lf 188022394642454) (lf 3424567)) (node (lf 15944596496403) (lf 12148170901) (lf 139103053766813) (lf 3187075)) (node (lf 120409073868947) (lf 68723839311925) (lf 925803) (lf 10603749406)) (node (lf 7084274890716363292816) (lf 1777865) (lf 136905573990584) (lf 133053121708086))) (node (node (node (lf 92919001391241) (lf 16643981418) (lf 92919001391241) (lf 92919001391241)) (lf 62125695688721) (lf 123709622509781) (lf 3522881)) (node (lf 47832446984199) (lf 12416639155) (lf 1585320401054597152) (lf 117657408552976)) (node (lf 6936696433977169445004) (lf 7084401006900703232156) (lf 16175169712) (lf 12482723875)) (node (lf 1482925) (lf 1679501) (lf 139104060407996) (lf 12885450816))) (node (node (lf 112710479126669) (lf 106114751733905) (lf 9150593986187843240136) (lf 3359067)) (node (lf 84122774184073) (lf 106115288719513) (lf 1941733) (lf 10201096216)) (node (lf 18144022437905) (lf 1441187618913452064) (lf 2007157) (lf 16107462768)) (node (lf 3288670217) (lf 133605092925651) (lf 3244303) (lf 16107044931))) (node (node (lf 96767761850504) (lf 133603213598867) (lf 68725718605853) (lf 3211625)) (node (lf 32437539397643) (lf 1414163272303001626) (lf 136904835915945) (lf 117658213859356)) (node (lf 88521357631633) (lf 1745101) (lf 139104664330421) (lf 11677810734)) (node (lf 58827831861259) (lf 7852499029) (lf 3227941) (lf 15369715802)))) (node (node (node (node (lf 1335443) (lf 16241279077) (lf 1335443) (lf 1335443)) (lf 401455) (lf 14430134423) (lf 3277113)) (node (lf 99516339658901) (lf 12685058197) (lf 123709890863261) (lf 3416479)) (node (lf 8043618172539877081226) (lf 139101174472891) (lf 876591) (lf 10604027934)) (node (lf 417827) (lf 14564270217) (lf 68727329235005) (lf 12482797626))) (node (node (node (lf 1138699) (lf 138554572243056) (lf 1138699) (lf 1138699)) (lf 62126769446953) (lf 136904298930391) (lf 3227973)) (node (lf 87421443301511) (lf 35737953558581) (lf 15101296800) (lf 126453501706256)) (node (lf 8117414155484147122316) (lf 1581215) (lf 1666395641519816754) (lf 14362001443)) (node (lf 1368103) (lf 53331750395921) (lf 3187075) (lf 12885729344))) (node (node (lf 3154370577) (lf 7084346957107568115856) (lf 51133398278171) (lf 3539291)) (node (lf 101715094446217) (lf 136902151184565) (lf 6913024039) (lf 126454038577176)) (node (lf 53328528793617) (lf 12953559201) (lf 68727329415253) (lf 16644333688)) (node (lf 89464347826477860678582280) (lf 133605361377491) (lf 3522841) (lf 119861129461846))) (node (node (lf 5570224147) (lf 8929061901273685835922) (lf 53332555702301) (lf 3359091)) (node (lf 32437673615371) (lf 12550824091) (lf 9150634525732254580904) (lf 126454307012636)) (node (lf 123705863954577) (lf 1892553) (lf 9298276040562678857908) (lf 138550143057966)) (node (lf 3288703019) (lf 14832804051) (lf 3162407) (lf 133055537627226)))) (node (node (node (node (lf 188423) (lf 16913309820) (lf 188423) (lf 188423)) (lf 11879702695) (lf 53332287348809) (lf 3506491)) (node (lf 30238650343447) (lf 1499191) (lf 8265136760400524181660) (lf 3383707)) (node (lf 121506840682651) (lf 139100906021021) (lf 7584194641) (lf 131951999451166)) (node (lf 1466531) (lf 1794187) (lf 1711436585126035516) (lf 12483076154))) (node (node (lf 2885902347) (lf 97318524493969) (lf 136903762043033) (lf 3162451)) (node (lf 118209782161559) (lf 66524816023607) (lf 126459139874978) (lf 136349106503696)) (node (lf 1288047087694594070) (lf 1499311) (lf 134706483716275) (lf 15033172003)) (node (lf 127005875314855) (lf 63227757764691) (lf 3293443) (lf 131954281152576))) (node (node (lf 1140957193) (lf 63225878454323) (lf 190221619183642) (lf 3408225)) (node (lf 7969822190145161576596) (lf 136902151184537) (lf 1908841) (lf 136349643374616)) (node (lf 53328528777241) (lf 869298094524989600) (lf 112434676557187076642734132) (lf 105564793733166)) (node (lf 12416589993) (lf 1089988771796639890) (lf 3522845) (lf 126458199326806))) (node (node (lf 14161191059) (lf 7852171315) (lf 123709890978005) (lf 3309941)) (node (lf 87421711769747) (lf 35738222026797) (lf 68726792478765) (lf 136349911810076)) (node (lf 123705863938201) (lf 1892487) (lf 1693419988130136120) (lf 117659958689846)) (node (lf 3288702989) (lf 16443449557) (lf 3244331) (lf 126458870415456)))) (node (node (node (node (lf 1237127) (lf 136354877866086) (lf 1237127) (lf 1237127)) (lf 35737416622125) (lf 66526963769429) (lf 3375425)) (node (lf 47830836371475) (lf 1396146674501828646) (lf 53332555800657) (lf 95667175669776)) (node (lf 121506572230797) (lf 139101174472877) (lf 7583965233) (lf 11677319203)) (node (lf 1417379) (lf 5436448781) (lf 139104127525053) (lf 131953878499386))) (node (node (lf 1400971) (lf 132503030849681) (lf 136904298930377) (lf 3424599)) (node (lf 7896026205551422750854) (lf 66524816023593) (lf 893029) (lf 95667712540696)) (node (lf 18144022470681) (lf 1581121) (lf 134156727763122) (lf 15436374118)) (node (lf 3288670247) (lf 102157552558725185994768402) (lf 3514795) (lf 14362001475))) (node (node (lf 792721505079361672) (lf 92487031319405306755432466) (lf 53332555817045) (lf 3539297)) (node (lf 1269787) (lf 9150449853405433594008) (lf 136905372803303) (lf 100066027552796)) (node (lf 53328528744465) (lf 11953940565911115726914) (lf 139104664576213) (lf 123156980039726)) (node (lf 15637749897) (lf 7852433491) (lf 3490079) (lf 136353804124246))) (node (node (lf 12013756563) (lf 4094074901) (lf 139103053766869) (lf 3408249)) (node (lf 120407060603019) (lf 68723570860085) (lf 139104396091565) (lf 95668115193886)) (node (lf 106113677861009) (lf 5973352521) (lf 136905641238713) (lf 15369420854)) (node (lf 12685025453) (lf 9003002018649834406036) (lf 3162419) (lf 136354475212896))))) (node (node (node (node (node (lf 1335431) (lf 1876074) (lf 1335431) (lf 1335431)) (lf 1433647) (lf 188022327492630) (lf 3506487)) (node (lf 46731190542357) (lf 16443154611) (lf 139103322218709) (lf 3219847)) (node (lf 120409073868939) (lf 68723839311917) (lf 925799) (lf 117658348077086)) (node (lf 8265006124671624773776) (lf 1908937) (lf 136904768684216) (lf 136351656640566))) (node (node (node (lf 110511187435657) (lf 16912449642) (lf 110511187435657) (lf 110511187435657)) (lf 35737416605713) (lf 136903762043093) (lf 3547567)) (node (lf 87421443301523) (lf 12416639143) (lf 15101296856) (lf 119856431841296)) (node (lf 8117288054694580748428) (lf 1581243) (lf 16175136944) (lf 12483584058)) (node (lf 1876141) (lf 15906611405) (lf 1139544861982818492) (lf 117660629778496))) (node (node (lf 918828891648401546) (lf 132504104607913) (lf 8265118743802991411352) (lf 3391835)) (node (lf 101715094462613) (lf 136902151184567) (lf 2007269) (lf 117657945423896)) (node (lf 35736342749209) (lf 1441187618913386528) (lf 68727597867123) (lf 16241279011)) (node (lf 7046832169) (lf 118211795902611) (lf 3178773) (lf 16241279043))) (node (node (lf 792721505079361672) (lf 6863008549520194945170) (lf 68725987057749) (lf 3309929)) (node (lf 50031738724379) (lf 1414163272302936090) (lf 136905372803273) (lf 119857237147676)) (node (lf 123705863954589) (lf 1876181) (lf 9298276040563618513076) (lf 131953073193006)) (node (lf 90068884478223274941366282) (lf 6241820693) (lf 3260709) (lf 126458467762266)))) (node (node (node (node (lf 89070240874630) (lf 16242221170) (lf 89070240874630) (lf 89070240874630)) (lf 3154468903) (lf 118761685926038) (lf 3359035)) (node (lf 117108525703317) (lf 16443220149) (lf 139103322218653) (lf 3441021)) (node (lf 1286173) (lf 103916399665309) (lf 843823) (lf 15369224222)) (node (lf 811043) (lf 15638012041) (lf 1711436585663037532) (lf 117660227125306))) (node (node (node (lf 106507) (lf 136355683172466) (lf 106507) (lf 106507)) (lf 62126769446929) (lf 123709622509721) (lf 3260741)) (node (lf 100615985504407) (lf 66524279136309) (lf 15101264032) (lf 9664544784)) (node (lf 8117414157133615890572) (lf 1532087) (lf 1666395641519685682) (lf 14362632278)) (node (lf 30239724216359) (lf 53331750363153) (lf 3195139) (lf 15369502784))) (node (node (lf 3154370567) (lf 1466419) (lf 190221686366290) (lf 3244381)) (node (lf 119309428007049) (lf 136901614280857) (lf 15638257891) (lf 10201415704)) (node (lf 53330676293663) (lf 12953526449) (lf 68727597867061) (lf 16912769148)) (node (lf 11879653543) (lf 120410953375891) (lf 3244315) (lf 123159664394326))) (node (node (lf 3422773267) (lf 1482805) (lf 68725987057693) (lf 3391859)) (node (lf 50029859659787) (lf 846779546229620890) (lf 7315742763) (lf 10469851164)) (node (lf 123708011454623) (lf 15503909065) (lf 2039929) (lf 102266795671606)) (node (lf 3020251149) (lf 16443416787) (lf 3211559) (lf 136354072559706)))) (node (node (node (node (lf 319495) (lf 15435907174) (lf 319495) (lf 319495)) (lf 11745452199) (lf 66526963769431) (lf 3522875)) (node (lf 47830836387863) (lf 31339772796951) (lf 9298154428528259072156) (lf 83572547584016)) (node (lf 86322065875085) (lf 106115557138589) (lf 7584194609) (lf 133051511095326)) (node (lf 1859747) (lf 14631403658) (lf 139104664527069) (lf 15369453626))) (node (node (lf 10403029131) (lf 132503030849705) (lf 136904298930389) (lf 3342675)) (node (lf 6715326495144419672198) (lf 66524279136297) (lf 133056209641634) (lf 138548129792016)) (node (lf 10805829783) (lf 1499295) (lf 134706483585203) (lf 15033720928)) (node (lf 6715398561535624495238) (lf 63228026200147) (lf 3326211) (lf 133053792796736))) (node (node (lf 5436219409) (lf 32439284424723) (lf 14832853203) (lf 3440993)) (node (lf 7969822186296669536392) (lf 136901614182553) (lf 66528037642343) (lf 138548666662936)) (node (lf 35736342732817) (lf 680003) (lf 139104933028083) (lf 11677491246)) (node (lf 11879653513) (lf 1089990970954113170) (lf 3359007) (lf 14362165334))) (node (node (lf 10403111059) (lf 4094107701) (lf 123709890977997) (lf 3342709)) (node (lf 87421711769739) (lf 35738222026781) (lf 68726792233005) (lf 138548935098396)) (node (lf 106113677893777) (lf 15503908999) (lf 1693419987324829752) (lf 119858981978166)) (node (lf 7315267629) (lf 14564368533) (lf 3309867) (lf 15033253984)))) (node (node (node (node (lf 1368199) (lf 138553901154406) (lf 1368199) (lf 1368199)) (lf 35737416622121) (lf 66526963769417) (lf 3408193)) (node (lf 30238650327047) (lf 1396146674501828630) (lf 53332555800609) (lf 100065222246416)) (node (lf 103914654638221) (lf 139101174472861) (lf 132507057856689) (lf 11678277678)) (node (lf 1482915) (lf 7315628109) (lf 139104597410012) (lf 133053390143546))) (node (node (lf 1155085) (lf 106114751766673) (lf 123709622395033) (lf 3490135)) (node (lf 1253401) (lf 66524816023577) (lf 958565) (lf 100065759117336)) (node (lf 18144022470673) (lf 35738222010417) (lf 1099011914909499570) (lf 868387)) (node (lf 3825541159) (lf 102158438002440724053245970) (lf 3547567) (lf 15033172035))) (node (node (lf 87970662154376) (lf 133602810945683) (lf 53332555817037) (lf 3162467)) (node (lf 32437673631771) (lf 9150449853405433495704) (lf 132506789404873) (lf 102265050841116)) (node (lf 53330676293657) (lf 1679561) (lf 139104664576181) (lf 11677769774)) (node (lf 1400875) (lf 6241853525) (lf 3522847) (lf 138552827412566))) (node (node (lf 14161240211) (lf 7852236853) (lf 121510733455517) (lf 3424633)) (node (lf 120409073885339) (lf 33539064438813) (lf 132507057627309) (lf 100066161770526)) (node (lf 123705863905425) (lf 7047094345) (lf 136905641107641) (lf 126456051843126)) (node (lf 15906250925) (lf 1761367) (lf 3277107) (lf 138553498501216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x896112822f0ea9 0x89434e82230d45 0x20642848762844b 0x141c2878766906b) (w 0x1a542eb4835906a 0x4d441cc61d106f 0x20f634a861c9077 0x189241fc0f10269)) (q (w 0x21061a486258b7e 0x1884421c6810cfd 0x211e2198368908b 0x212633f86810cad) (w 0x1292425c575094a 0x3c43cc484d829e 0x20dc329484f8fce 0x214e34a867a90a3))) (q (q (w 0x194c307c6950c1d 0x18c432885e890ab 0x21661ae88578332 0x177a429c8530c01) (w 0x118c37845df8b7e 0x28c41f485b8fd6 0x1bc242fc14f10bb 0x142c40c486185ee)) (q (w 0x52c35448198a0a 0x9940074863829e 0x1a142fe4265832a 0x96e0cc825b0bc2) (w 0x13b22fec2b50539 0xd0a432c38709a2 0xa2c2b6486785f2 0x21ae140826690d3)))) (q (q (q (w 0xb8c436c60f0c39 0x53c17c834510df 0x1eac23c87ba90e3 0x155c29e48738f52) (w 0x21de21f84ae90eb 0x21e6345868d0ca9 0x21ee196832b0df9 0x196243ec5c10d11)) (q (w 0x21fe31186598cb6 0x175a302c5bb0c09 0x214425145d790fa 0x1a2c346861e90fb) (w 0x220e34a86449103 0x16f430a48858ca6 0x18463468610910f 0x221c32548898bb2))) (q (q (w 0x1cce399800e910f 0x3a445c8830d11 0x1cac007488d8e9e 0x1cde39b800e8e57) (w 0x12b2393c727001d 0x10fc21c83690916 0x121c1b4488f895e 0x10a442348918916)) (q (w 0x224e43f8346908f 0x42608580090211 0x42e1b48739001d 0x15d2300c6950c01) (w 0x180430e4739908a 0xb9244bc2a1112b 0x16f43034899849e 0x1314263859e9137))))) (q (q (q (q (w 0x227e340863c913b 0x228e20288a18bb6 0x19ec452c6950c71 0x22a630285da914f) (w 0x3a455c0770179 0xad43ee47238e46 0xda2456c7a70eea 0x105c3c348af8902)) (q (w 0x1a2a458c7790eea 0xb5406d468b8d1a 0x16f62de85dc9167 0x1de43d582b50ff9) (w 0x182c34385e28bbb 0x223c3c4460b8332 0x16cc2ff48b58efa 0x6aa12ec5e704ba))) (q (q (w 0xd722d9c7d30e5e 0x1d3c0d545ff8c52 0x143c26d472f902a 0x16e42f5474f8a12) (w 0x9e442b45b98332 0x18e4202427986ba 0x18e603d84588bd7 0x148240ac5570b09)) (q (w 0x1844301485789f6 0x14ea45bc2a305ca 0x1a3432348b98aae 0x114445ec63b1177) (w 0x23062ab8580917f 0x230e3ec84dd0fa9 0x1c4a462c4fb0a49 0x1bda463c7150a0a)))) (q (q (q (w 0x1bb237bc2f905ee 0x1db2464c79905ee 0x209a465c6db0612 0x3a466c6ef0612) (w 0xf1c207471f8e3e 0x74c29343c78852 0x141c41048cf839e 0x37c37648d18a16)) (q (w 0x160a469c7990e22 0x149a46ac4c3098e 0x14343b348d78716 0x14143b248d99042) (w 0x236646c88db8a12 0x23763ac84170ed5 0x1d7446fc50d0fed 0xb7c0d182dc91c3))) (q (q (w 0xb7634086708347 0x93216fc6950cd9 0x22041a2467183aa 0x1a3a472c59311c7) (w 0x16ee33f85930b76 0x19f233fc4c50a05 0x21b417248e78d16 0x178434285aa91d3)) (q (w 0x15ca475c1990002 0x15242ba48ed89aa 0x23c6210857491df 0x1492337c68d0cdd) (w 0x19b429648f38436 0xad43d945c18b82 0x16ac000466d904a 0xad436a45ab8b5a)))))) (q (q (q (q (q (w 0x21b417345ad8566 0x1e840f1876a91eb 0x1d4415a875491ef 0x16fe2df861691f3) (w 0x23c230bc4f30b29 0x183c34448f18572 0x23f615a834891f7 0x23fe2a282f10b45)) (q (w 0x22ba480c2b50e05 0xfd42b4447d88fa 0x240e44a829e915f 0x2416385804d0d51) (w 0x241e22d85450b45 0x167a484c10508b1 0xb92485c5a5051e 0xfbc1ea490d84b2))) (q (q (w 0x2446122805c921f 0x1482489c4df0a41 0x86c293491589e6 0x24661fc85a4922f) (w 0x18a431ac6850c69 0x1d9c11086b08c53 0xae43dc4221844a 0xdac2128368844b)) (q (w 0xda248dc40f0ecf 0x11dc1b4491d86d6 0x248618186e0923f 0x13b2491c3f306d1) (w 0x2496290852503b2 0x1162493c1670959 0xda2494c36907e6 0x13cc479492b887a)))) (q (q (q (w 0x24b61f6836891e7 0x15d248fc475123d 0x4dc257492f8836 0x94412b88ea9263) (w 0x166c147856c9267 0x66e0cd800e926b 0x12d249bc3f50b3d 0x224c25044b58982)) (q (w 0x24e61d884a49127 0x168a49dc3f90a71 0x76c2c2493d88f2 0xe14207493f8b02) (w 0x1d44026869e9283 0x25162d1876c9287 0x100a12ec25d0331 0x214425049479142))) (q (q (w 0x252e1d084589293 0x17624a6c0970269 0x60c256494f8d1a 0x254e44482e692a3) (w 0xd124aac42d081d 0x1ce41a249578612 0x140e1d385028e73 0x256626a85450ae1)) (q (w 0xaa4adc2470a45 0x149a00dc01b0712 0x253c323438989ba 0x3c4229883f129f) (w 0x10fc21c836892bb 0x258626a852692bf 0x25962bb89638436 0x24aa4b3c2bf0692))))) (q (q (q (q (w 0x7fc281492b886e 0x12924b4c5270a42 0x37c09a496b90a2 0x25c20c88a292db) (w 0x4fc35c496f929a 0x118422949718d2e 0x25d644284a092e7 0x226c31f497788a2)) (q (w 0x23c068489b853e 0x25ee454829e92f3 0x25ac09a497d826a 0x28c451813492d7) (w 0x6d427084d292ff 0x1db418a86da9303 0x17aa4c1c46108c6 0x1a5632985eb8d2a))) (q (q (w 0x116c23089831289 0x260e34a84a0928b 0x342319c63306b9 0x2d435e49858042) (w 0x22064408594816b 0x223a4c3c87b0ea9 0xbe43a949898302 0x196c31f498b8eaa)) (q (w 0x26360bf84ae8c7f 0x255a4c7c3330df9 0x18224c8c65d0c4a 0x7420746098c4e) (w 0x21ec199898a9327 0xca44c549958dfa 0xc0c172498b865e 0x266609d84ac932f)))) (q (q (q (w 0xda24cdc42d094d 0x53c37e499d8746 0x26860518134933f 0x154c31886510ce9) (w 0x227c20149a386ba 0x134c0e88586934b 0x6d426949a789ca 0x18ec20041b589ca)) (q (w 0x113c323c6470d1a 0x18b6316835c9353 0x16024d5c411094d 0x60435e49ad89ba) (w 0x26be3a888f90572 0x18f43408649089d 0x19262ab859e8c7b 0x26c60a68161130d))) (q (q (w 0x163a4d9c5450b25 0xb2422349b58a8a 0x26e60788452936f 0xd12318c63106b9) (w 0x57c4c349bb91f2 0x18a41ae49bd8292 0x26fe1a387548c53 0x5343aa824b0d39)) (q (w 0x10ec2c249c1829e 0x192e32d864a9387 0x19124e2c98f0ea5 0x28c14f4645907a) (w 0x26ee4dd8754907b 0x271607080e71389 0xb924e3c08f07f9 0x53c07884a110aa))))))) (q (q (q (q (q (q (w 0x26464c884a090ab 0x1d5447c82bf0169 0x27264228344816b 0x1db24e5c4870b3d) (w 0x116c23089cd8b3e 0x27460518750939f 0x274e25683f3095d 0x14824eac8910b3d)) (q (w 0xfac25349d789ba 0x12d60cb84b493b3 0x6da135c19504d5 0x131c2b441b78322) (w 0x15ae263856a8ad3 0x7a225bc197096d 0x6440dc41e98326 0x9b60ca826c8373))) (q (q (w 0x159a432c4c310c9 0x6541344567898e 0x99e0ca826684d3 0x15b2434c4c710d1) (w 0x1314280456d898e 0x13b626184ec8a03 0x882435c19510d5 0x131c4574221867a)) (q (w 0x24d61fc8934915f 0x13620f3c18b03cd 0x12ec26d44d98976 0x154e25f855289b7) (w 0x15422aac4bf0aa9 0x12f427c4551897e 0xf061ab83c089f3 0xefa1dec3570779)))) (q (q (q (w 0x6240d843bf86ae 0x6c60c784b28313 0xf1a259c4bb0e9d 0x63412d43c78156) (w 0x16d62da800084b7 0x22dbc5b70001 0x16c400045af8b5e 0x16c62f081988003)) (q (w 0x6622f0c5e30331 0x179c0cc45e38bca 0x6662f481988bcb 0xd720e6c5f30399) (w 0x18bc1ae45e78c56 0x174634685d086bb 0x172a0e6c6810399 0x196c2e945cb8cb6))) (q (q (w 0x173631385cc8ba7 0x197a2eac6270ba9 0x1a142f645e98d0a 0x16be34385ae8bdb) (w 0x179a2f0c6870bc1 0x19e400045e78d0e 0x178e33c85e28003 0x17922f9c6790c59)) (q (w 0x19ac1ae45e58cd6 0x189e328864286bb 0x18c22dac6510b69 0x186c2db462b8ca2) (w 0x6460c8800e8b6f 0x3a0cfc19f001d 0x64c0074197832e 0x6560ca800e8327))))) (q (q (q (q (w 0x3a0cec19d001d 0x1cf4007461b8df6 0x18be3a4800e8c5b 0x3a318c745001d) (w 0x1d0400746438e9a 0x1e00381aa801f 0x6aa005c00b0355 0xd640d8400d801a)) (q (w 0x130425b41ab8972 0x12de0e988648363 0x25ba328c4c71269 0x1844172465b8292) (w 0x68427685268cbf 0x265a0d0c67f03fe 0x142c3b144ed81ce 0x65233cc7650cd7))) (q (q (w 0x2532340c00b000e 0x59c35e86fd01e2 0x129a342c13b02ea 0xbdc1a246878742) (w 0xf4c040853a8d1b 0x1cf627d89248df7 0xb923a0c3370df9 0x229c201474585f2)) (q (w 0x37c17247498aea 0x17623a7c2f70e9b 0x3844d0465f8cbe 0x24d61f6893a90cb) (w 0x24ee29d83ef0a85 0x25a24b7c8bd08a9 0x1d8446c8997899e 0x19fa4edc487126a)))) (q (q (q (w 0x2776290852703fe 0x277e2c588d9099e 0xafc1a288390d09 0x4ec1a68755064a) (w 0x8041418753095a 0x272c2d182f105d6 0x1af43b589df0eda 0x109421c892b0eb2)) (q (w 0x1d841b489db094e 0x652175c6790a7a 0x11641ca807d06ea 0x276c29e82eb0eb6) (w 0xbae33c876106d2 0xbac342c3f5094d 0x19e43b0836913b6 0xbac342853885d7))) (q (q (w 0x19e43b0836913b6 0x168c100850085d7 0xbaa4e5c9cb0d0b 0x1d841b489db13b2) (w 0xc1c2dc42eb8cf2 0x1654445845293b3 0x276e181846501ce 0xd124efc5591359)) (q (w 0xd1a4f0c2f9057e 0x1a1c17549e39102 0x279603d83d28d0f 0x12344f3c1790959) (w 0x1d54184859493d3 0x1d4c44183270d12 0x11944e289db08a6 0x1a7409f895c93d7)))))) (q (q (q (q (q (w 0x123429286db0496 0x12b4051845b074e 0xc9c0c087510ea6 0x123436d49ed8652) (w 0x27be09d8141095a 0x27c61a488450aed 0x1494290821b09aa 0x12b40ba86da93e7)) (q (w 0x27ae27983a713d6 0xb9404e81e104b5 0x20dc307813505ce 0x3c417c83470c3a) (w 0xad415d832f0ea6 0x27cc10d82bd11f2 0x1d544f789eb0a4a 0x14a43af86fd13da))) (q (q (w 0x2114433409d8eb2 0x149426a821b0aee 0x23e425683a712d2 0xcdc0b587550ea6) (w 0x112404e832d0666 0xd943b287610ed6 0x27617584110b16 0x13744f5c3a30a41)) (q (w 0xbac33c809d13db 0x1a1c46c867906e2 0x34003871e813b 0x122c25346878016) (w 0x7f4197832493df 0x169429289af0abe 0x236427d89f313aa 0x4ec0ba81810eaa)))) (q (q (q (w 0x27bc2088449095a 0x122c1b287610ed6 0x27be04e876d05d6 0x27bc32484fb11b1) (w 0xbac04e876d0916 0xe8c1a685a493df 0x15e21a6c48b095a 0xbc426a8345108a)) (q (w 0x27542d285210a8a 0x1d5415f88d909f6 0x10bc09d86bd069a 0x1dac25384ad0822) (w 0x2743b6848b0ec2 0x27bc4cd89ef05d6 0xbac04e876d0916 0xd36070894c813b))) (q (q (w 0x6040bd86bd0db6 0x256429045798276 0x27be26e896892b3 0x149c279821b13c5) (w 0x26924f1c4dd0a42 0x27424d2c5db0836 0x9324e8c87b0652 0x14942d284e103fa)) (q (w 0x1d6a4fac4fb0a42 0x276175809d0722 0x277a175c32f0ea5 0x222c22849f7886e) (w 0x114445e840293f3 0x27ee1dc841b012e 0x13cc09a85d70b1d 0x1d6448d8091124a))))) (q (q (q (q (w 0x1bf435e80e113f6 0x151c1f6816f0302 0x12bc09d809d0ed2 0x121c3b684890db6) (w 0x20d422d84750eb6 0x1d841b483f30ed6 0x27f64e284508baf 0x1d6448d80b50689)) (q (w 0x189444189fd0772 0x232c2c986930d12 0x151c1f685d70eaa 0x12bc09d809d0ed2) (w 0x121c3b684890db6 0x1dac22d84750eb6 0x2d63b0836907e6 0x220c18186890b25))) (q (q (w 0x271419384510ea6 0xee41b887588baf 0x27f22ebc5d713ff 0x164c344888313fe) (w 0x116c2eb87551196 0x1d6c24486db0eda 0x1da43b5854708ea 0xda4243876d013a)) (q (w 0x1d2205ac0b50ec2 0x191422845d78132 0xd443aa89c512ae 0xee415584af0276) (w 0x1bf441d89568e93 0x27141a881370eaa 0x246c25780910276 0x161415587490eb2)))) (q (q (q (w 0xfb422d809d0ed2 0x121c3b684750eb6 0xfe41f984890db6 0x2d605a876106d2) (w 0x3844a6894f08a1 0x5bc0c086fd0d7a 0x27e42c943518276 0xde223ac30301ce)) (q (w 0x246e1cb87498006 0x129a4abc8390689 0x9644be49c5816a 0xc5618a85a293f3) (w 0x15e44d2c0971349 0x1af40b786fd0772 0x96444d45798302 0x27fe05a84ac93fb))) (q (q (w 0xbaa2ebc2b90bad 0x175c39c875105f2 0x15d2175c2bf0a8e 0x189433d834511fe) (w 0x19a2500c641114a 0x136a27cc4f90c56 0x1002334c5e10cca 0xafc175876d1402)) (q (w 0x1af41dc85790eaa 0x104421284390eb2 0xda44ff813b138a 0x1da43b580b50ec2) (w 0x14ac2ba42eb813a 0x1d444d789ff853e 0x227c42183290806 0x25c4a685db0c0a)))))))) (q (q (q (q (q (q (q (w 0x5be09d816f0dfa 0x20dc421861d12cd 0xdd438f49af8bb6 0x253437e81011407) (w 0x1d542858763135e 0x12b43b2813b02de 0x1af406e803b11b2 0xfac21c875908b2)) (q (w 0x1d6c4e28411084a 0x2d43b0836905d6 0x2d604e87690ed6 0x1c7a0b7c46508e9) (w 0x1d62081c1030202 0x10dc4e242eb8772 0x2d605a876106d2 0x158421cc6850b3d))) (q (q (w 0x1a1606e845888eb 0x271615585450b09 0x2816070846508a1 0x27362a285471399) (w 0x1482503c28f0ad1 0x281c2d24a0989aa 0x1d843434a078b3e 0x1a1c27085208d0f)) (q (w 0x273c2d2855f0646 0x118c36d845b09f6 0x282e0ac8892939f 0x7f434383190eaa) (w 0x149436d84e10436 0x168424982f10a42 0xefa506c4fb0b3e 0x72426d43bf8c52)))) (q (q (q (w 0x124424983688393 0x14940fe85a48927 0x24de1f989368c53 0x1a1a507c9bd0941) (w 0x24dc5034a118486 0x2856345858e9427 0x15c42c784d51229 0x285e4e08524922b)) (q (w 0x148250cc3b308a1 0x92c2934a1b870e 0x15741e28538943b 0x287e2af853a878b) (w 0x1004202806d0781 0x50c0ac89869443 0x15c40e48574930f 0x11ca0e4c5e70cca))) (q (q (w 0x2a239c5f30c9e 0x138450845e7862e 0x27043a088f89423 0x15d426a8527143a) (w 0x165c29047418ae2 0x164c43c84a09383 0x17c62f881889447 0x4d2505c2f71415)) (q (w 0x93c14f487d90fa 0xc9c3aa4a258c12 0x28a60458082944f 0x1d5437e8141068d) (w 0x2262515c329066e 0x28b622c853d01ba 0x6da517c0970809 0x1d9c2534a31919e))))) (q (q (q (q (w 0xd7c26f89dc9467 0x28de1d9852e946b 0x245634588431229 0xda2503c4fb140d) (w 0x278a241c48308fe 0x17d40f349e388de 0x7c51845f58bc6 0x28c626e84d3066e)) (q (w 0x128c43cc8790b29 0x28ee00f81b69473 0x134a51ec4fb0b3d 0x10442c24a3b9476) (w 0x161c1538a3a947f 0xda2520c4d3134e 0x109c1b44a4389ce 0x10ec1b444278862))) (q (q (w 0x27141a244318886 0x161a4e2c2f90b26 0xbe41a24a4585aa 0x1162524c755148f) (w 0xbe41a34a4b81f6 0x293e26e8a40949b 0x29462b182c30b05 0x158c529c3110b45)) (q (w 0x17be2f7818894ab 0x149a52bc479094d 0xa3c2b54a5983aa 0x296e19185a48ad7) (w 0x29761b083650169 0x297e19083230d0d 0x168a530c13b00bd 0x116c23186db14be)))) (q (q (q (w 0x285e50b84a094c7 0x150a532c9a71475 0x8042d14a6787a2 0x29ae27f868694d3) (w 0x172536c0950269 0x53c4c74a6f8086 0x29c627e85a0931f 0x29ce1b484fb0c91)) (q (w 0x100237dc6fb0a71 0x13743b14a75914a 0x29de3b2850b11b2 0x277253cc39106d1) (w 0x29f62908a7b8746 0x236253fca7711b2 0x1d842138a7710ae 0x13ec218485794fe))) (q (q (w 0x23644de85210d7a 0x1d8453a86530942 0x1d641dc8a770822 0x29fc3b4875d10ae) (w 0x1d841c8842690af 0x110c21d8a7894ff 0x28c451786fc9503 0x6c446c850b0ec6)) (q (w 0x194c45287590eca 0x1af420889bd0942 0x215c3ad8a7f1502 0x17e242bc75d0ec2) (w 0x20d22fcc2310bc2 0xdc43b14a3193ba 0x113a3b1c7650a16 0x283a53fc6531106)))))) (q (q (q (q (q (w 0xee44d44a0f8832 0xa9e15381b69353 0xb262c382c914c9 0xe4423ac47506d1) (w 0x290427184dd08fa 0x29dc5204a658362 0x215e33c88570362 0x195a520c3b90801)) (q (w 0xd2248ac655122a 0x1d6a540c5770a36 0x285c4ca49a99352 0x1a2c2c7859309e6) (w 0x135448a85710cfa 0x2a0e3b689dd0a8e 0x9540fa802f11d5 0xb9408983450386))) (q (q (w 0x2843aa82f71416 0x17542df813513a2 0x128432e86250bbe 0x1b6c3a986fd0286) (w 0x37407d81050202 0xf2c541847d08b2 0xdb438f836900d2 0xe441ca88d906ea)) (q (w 0x1c743ab875f0ec2 0x17563b487591352 0x17524d4c5470b25 0x1dac3ae837111ba) (w 0x212425045d590ae 0x17562ea86789093 0x215e18e83190d0d 0x8a6114822d0b71)))) (q (q (q (w 0x14c2541c3b914e9 0x2a1e1d98a8589e2 0x289a12dc27104b5 0x267c3aa498f931e) (w 0x15424cfc329066e 0x248a2a8c62b0cea 0xf842a84a278742 0x156429c427f84fe)) (q (w 0x165413f858e87c3 0x163e1b888dc84ff 0x1d8421389ed0cf1 0x111c1b289dc9513) (w 0x10ec4f583689517 0x2a243b08a351516 0x27ae33c88d909ba 0x2a261b484e713b9))) (q (q (w 0x27742ad81d514d5 0x26b42c385210a4e 0x27ac3b2866b09ba 0x27ae3b588d90baa) (w 0xbc41a588930ea9 0x26f429285a10436 0x10d421386bd09f6 0x1bea1a5c4110ec2)) (q (w 0xd945068391096a 0x29ae420865c941b 0xd3c4de8a0f0eaa 0x160c10d86bd0556) (w 0xd3e27388d70886 0x1374507ca590b05 0x13f414184b50d0e 0x24dc2d1853d0a72))))) (q (q (q (q (w 0x28341b483f307d6 0x155c1a584110ec2 0x155c1a58759069e 0x155c53b85808697) (w 0x1d743b589eb0696 0x11121a5c8d90baa 0x17ba1a7c35f06ca 0x17f41a485af037a)) (q (w 0x1d4447c802d014a 0x1c743ab832f04ca 0x20fa016c755049e 0x1bf22f7c87b13a2) (w 0x23e417c833710aa 0x1d4242ac5ef0eaa 0x3744c589951342 0x29224c5c459145a))) (q (q (w 0x262c3ad85ef10aa 0x1bf22f7c53d049e 0xccc3a888f9107a 0x17bc3a98261064e) (w 0xb8a130c53d049e 0x17be17c859509de 0x68649283a30341 0x98242ac28304cd)) (q (w 0x24542a28539132e 0x177c312876d0ec2 0x128432e85bf0c12 0x9841d98a7484c3) (w 0x1482130c4a10ca6 0x28c26789950c2e 0x1a2c2a284050a72 0x194c32a8915114a)))) (q (q (q (w 0x14e434589b48c2f 0x101426784f30c76 0x21ec4e88a1d142e 0x1a742dd87409317) (w 0x133c53e45bb9362 0x26542dd85450a72 0x185c4c58755029e 0x1d444d8869d0eda)) (q (w 0xbc41aa45bb933e 0x13cc2bb85950556 0x28741258a1709aa 0x245c1a1461790f6) (w 0x53c2bb899509aa 0x19ec30b875511f2 0x2294312868b0cae 0x1004320863b113e))) (q (q (w 0x267c34e85bb0766 0x1d64130813b1362 0x6843b6856f11ba 0x1012130c56f0ec2) (w 0xe1c4ee45bb93a2 0x1d8c130861786be 0xd2c46c85d50eba 0x12d41e2836884c3)) (q (w 0x1d841b8892509f6 0x283243dc56f0e83 0x15bc46e84fb12b2 0x256624885a291f3) (w 0xd1c50582f10db6 0x149c016821b0ea6 0x12d426784c906ea 0xecc03685390a7a))))))) (q (q (q (q (q (q (w 0xda42ae8401080a 0x1d842dd875511f2 0x197430486250eb2 0x195c4218653114a) (w 0x15bc43d88dd0942 0x24942af8a10805b 0x13ec50685210a4a 0x2562036c8dd0ec2)) (q (w 0x261c34386db0506 0x148429384fd0492 0x157429e8539099e 0x100431e875a90f7) (w 0x12d231ec3b30792 0x157431e853910f6 0x1d6446e806d06d2 0xb44d8869d0e82))) (q (q (w 0x19e2016c56f0ec2 0x984016806d86da 0x17543ae88d90696 0x9861d0892c805b) (w 0xc36178830d1375 0xd2e2508a830ca5 0x1d622eac39113b9 0x13742ea463d8ec6)) (q (w 0x15c41bf81c88bab 0x194c33d84a50393 0x1c7c1d98a4a8e83 0x116c1ca83750802) (w 0x11843ad846f0db6 0x13242a38741114a 0xb4233846b0a22 0x1dac3af87570eba)))) (q (q (q (w 0xb4230875b0baa 0x23643b6863d0eba 0x21ee3b2866b0ed2 0x104446e8a4f0cd5) (w 0x6c431e83ff10f6 0x21ee3ae88d90eca 0x280a47cc3d11495 0x21ec47c8959872a)) (q (w 0x11843ad846f0db6 0xb422d875d0eda 0xc7c4df487b8cf2 0x18fc339498b85e2) (w 0x1a1c52881b6932b 0x149c29081cf03fe 0x6de26e84d306ea 0x245a4cbc365140d))) (q (q (w 0x168c531898b09c2 0x229431287410a8a 0x1d5c3af84010c82 0x144423186db08b6) (w 0x132446c81b70ed6 0x6c4016845f08ba 0x18f43b4875b0772 0x1a1a4cfc75d10f6)) (q (w 0xda42d2856509fa 0x138426f8a5f14c6 0x118c36d845b0ec2 0x1d944cf866a936b) (w 0x139416b8586933f 0xb2426e88d89377 0x106435e86790362 0xffc4cf841111ba))))) (q (q (q (q (w 0xa9a164c75d0c7a 0x134c2c18375119e 0x11d41b484dd0ac2 0x79447542a786da) (w 0xb9c0e1827103da 0xbdc1a3834505ca 0x16ec09a87550142 0x18942ef85bf114a)) (q (w 0x1d5c3af865d0ca6 0x14ac39c463d8e3a 0xbdc15482e50556 0x22942dd87550676) (w 0xcea2ddc7530c1e 0xaac2d182a910ae 0x19ec3a085770a8a 0x1d7c26a84b70b76))) (q (q (w 0x1d641da84c90eae 0x1dac06e876906e2 0x1d840d88391054e 0x41408188d90a22) (w 0x1b6c236807d00ee 0xe541ba871f01f6 0x21ec22d83b308b2 0x16ee016875d0592)) (q (w 0x210c172852b0391 0x28ac30e86210c1e 0x86c194875505ee 0x1d7c2dd85271476) (w 0x1dac1da84c90eae 0x1d840d88391054e 0x129423688d90a22 0x1b6c08287530c7a)))) (q (q (q (w 0x1bf41ca871f01f6 0x116406e83750206 0x21ec016845b0766 0x1d643b487650776) (w 0x40e3ae82c906e2 0x40c27088cf09a5 0xb8a081c1b111b2 0xc343a98259150a)) (q (w 0xaa20e4c75105e2 0x1b6c141896d0122 0x12dc2708a5f0d0e 0xd1410d82ab0a4e) (w 0x1bf43a98755068e 0x72419b832f0652 0x27342d184fd05e2 0xda41ec87410a8a))) (q (q (w 0xe640db876b132e 0x195c25288d90a0a 0x18942ef85bf0cde 0x190431d889f114a) (w 0x1d7c3b0836d0802 0xb422d875d0eae 0xdc43ac84c910f6 0x40c3b487650362)) (q (w 0x104453288dc8207 0x1d743b083710206 0x40e33c82c910f6 0xecc22688990a79) (w 0x187430788a50802 0x2514178898b0ea6 0x86c1b4855d0b46 0x116c3b0852706da)))))) (q (q (q (q (q (w 0x273c4da84630db6 0x21ec3ad810311b2 0xdc43ac875d005a 0x13ec3248924836f) (w 0xf141b581c986d2 0xd941cb42a7896a 0x72615381c90e92 0x6de3b281b70cd5)) (q (w 0xaa62ab893f14c5 0x40c3ad84110b1e 0x1d740db802d10f6 0xb2415388348593) (w 0x116c3b082a911ba 0xb43ad810310f6 0x6de0db84110eba 0xa9e1c8836d06d1))) (q (q (w 0x1f450142a98ec2 0xb261ca84590a7a 0xb2616483d112b1 0x116c164855d0551) (w 0x40c0db887b005a 0xf2c52541038cf2 0xe4438f81b786d2 0x28d43b08375072a)) (q (w 0x11bc36d845b11b2 0xb43b684610eb6 0x100a154c6790eba 0xbac22a42c98772) (w 0x3d409c42eb86e2 0x17c0eb8a5e861b 0x10409583bb80c6 0xeec2d2444d8076)))) (q (q (q (w 0xf1c1b483a3074a 0x1d641b583730e3e 0xeee3b0844d1482 0x3c437e80a70271) (w 0xdd4175871f01ba 0x113431d88bb0cf2 0x1af424f813b0776 0x263c3a98769137a)) (q (w 0xaa43ad84630db6 0x1d74081802d08b6 0xd7c4e781c885d7 0x7263ad845b0ec2) (w 0xbac0e4844d072d 0x1b6c46c89b10d3a 0x4ec22d875b08c6 0xaa43ae802d0206))) (q (q (w 0xdb40db89588393 0xe443b2866b0ec2 0x40c0e489870db6 0xb63ae802d08b6) (w 0x1ce2081c3850169 0x27cc41a41b78a8e 0x1dac22482bf06e2 0x2d41d186bd0822)) (q (w 0x7260168a5d070a 0x2364154ca770a41 0xe1405a83a30392 0x5ec0ba8755005a) (w 0xb425384ad0276 0x113c45e84068393 0xdb41c38a3085d7 0x123401683bb816a))))) (q (q (q (q (w 0x2720e4c02d0392 0xe8424b43c7870a 0xb452e84ad089b 0xdc441a444f8392) (w 0x13cc29288d8892f 0x232c1a385950436 0x29d43aa861d0d12 0x1d8c3ac83b906a2)) (q (w 0x1d6c232802d0822 0x4ec0e486db0eda 0x11342534351889e 0x7240168a5d06a2) (w 0xd461c887668393 0xb4081c3910205 0x11dc1dd444d8392 0xb40e4844d094e))) (q (q (w 0x7241e387688393 0xe1c4b443bb805a 0x7243b4809d11b2 0xb43b083bb094e) (w 0x24ac27d82a88393 0xaa601681c90ec2 0x6940fe85690b51 0x11242bc817f049a)) (q (w 0x24940ec83710eb2 0x13ec25685250a42 0x1d8452e80b51122 0xaa43b5802d0392) (w 0x1d6c46c83850ed2 0x9362cb8580816b 0x2d4253806d1121 0x1b601681c90ec2)))) (q (q (q (w 0xb4036836d0139 0x165c37d40b5906a 0xdac1b68a1b096a 0x27405a8385094e) (w 0xb40e48a5d00da 0x11e408184a680db 0xb601681c900da 0x167a036c5630b09)) (q (w 0x157c2d1409d8af6 0x40e30482a0816b 0x7261b483a70a41 0x1482154c3a106d1) (w 0x11a04ec4fb013a 0x39c22843a5874a 0xe741f182788777 0x44c08881c303ea))) (q (q (w 0x3d607a872284f3 0x1e1a1e3c46f1321 0x2c435f444d857e 0x126c3c388b10842) (w 0x3d607b80f4889f 0x16da23bc8811499 0x164a24fc0e901da 0xc141a2827b84f6)) (q (w 0xbe447a8a4c896f 0x123424483688af3 0x282a2bdc4a70913 0x87c0cc458f88c6) (w 0x2c391421d843a 0x1c10fc77d001a 0xfd41f585388b77 0x19ae19c86fe8c7b))))))))) (q (q (q (q (q (q (q (q (w 0x19e61dc8947107d 0xf4a34ec18701a1 0x21542d146bd87d6 0x6c429e833113ba) (w 0xee44b746db899e 0x1dbc3c280f11482 0xce4198863d0dfe 0xfcc00486db0822)) (q (w 0xe141b483eb07ea 0x1dfc28287830efa 0xdc43ba87810a16 0x1ddc3c0850b0efe) (w 0x1e0236dc3950726 0x1b6c3a886fd8a1a 0x1bfc19687708db7 0x1c7e0a681610e3b))) (q (q (w 0x1e1c35f89e10ee1 0x1d2626785208e83 0x257c3ba8a2f0d7d 0x1d4e208877d0ece) (w 0x1d6e2ca88f3068d 0x1bfc3a988a11299 0x116409d80dd0202 0xfcc1f586bf095a)) (q (w 0xe143be836912be 0xdd439183710eea 0x1e0436d850b0efe 0x13bc2c847538722) (w 0x24542a387848ebb 0x11bc26784a10a7e 0x8623afc78913ba 0x3423b0c4d10a3e)))) (q (q (q (w 0x87c0c380290512 0x149c11b823b047a 0x168c27e81e90ec2 0x10c43c3875f126e) (w 0x1b7432d81430d7e 0x3ec03e88ab0dfe 0x104422c80dd0202 0x14143c1850d0ea2)) (q (w 0xdd439183710eea 0x1b6c3c0850b0efe 0xfd41fb87530ef2 0xe141c8836907d6) (w 0xda41f589090efa 0x1c8c1c2877d0722 0x1e04285877f06ea 0x27bc22241878db6))) (q (q (w 0x1d4c0c383f308fa 0x14143c183850efa 0x1e04285877f06e2 0xe143be8a26830f) (w 0x151412f853e8cb7 0x10042b887850766 0x188445288431482 0x16943c4453f8c3a)) (q (w 0x14fc1a382f10612 0x133c10d8233043e 0x148429284d509c2 0x5d43b886dd0746) (w 0x1124256813b0302 0xe142088365069e 0x14143c1850d0ea2 0xdd439183710eea))))) (q (q (q (q (w 0x1b6c3c0850b0efe 0x1e1c32d81870eee 0x61c36d8396869f 0x1b6e19085a28a7f) (w 0x1e2436e84fd043e 0x1e123a9c46108c6 0x194c4528a410c7a 0x138426787530942)) (q (w 0x14143c184110a4e 0x1dfc1b8877506ea 0x61c3bb87810a16 0x19fa0c3c3f50cb6) (w 0x196c0c382330b46 0x1df41c2836907ea 0x14343a885050f06 0xd3c29f41878f02))) (q (q (w 0x14fe19686fe869f 0x1de41448161030d 0x13ec2b1892b0b06 0x8dc10f89d70efa) (w 0x8ec3b8823306ea 0x1374293823d0d3e 0x1d441a7850b0efe 0x1e0428287830a1a)) (q (w 0x1dfc26e89d714f6 0x14143c1834f0a16 0x6cc26941878f02 0xd3e17c81b6843f) (w 0xfac4f2465b857e 0x1d7e53f84a08ea7 0x16ea323c64708a9 0x27a44af45bb8efa)))) (q (q (q (w 0x18c0eb801a8ec3 0xc5c2dd476380be 0x1c409747658636 0x7fc2d240718256) (w 0x74c0dc476b83fa 0x1c8c1328a668373 0x1db60fe852483a7 0x215e16582d10b75)) (q (w 0x21ee0d6821b0431 0x149244cc47d08b1 0x23d41a348ab8466 0x225e44b8348917b) (w 0x99a465c0790329 0x233e2a18539050e 0x150a46ec3cd0a85 0x23ce1e68539050e))) (q (q (w 0xf3447982670a85 0x23d64a5892891e7 0x4e244bc2b3112d 0x250447a490981ee) (w 0xdbc1b448f5881e 0x245612c852e86df 0xa7246ac8d51025 0x12e4475492984b2)) (q (w 0x148440544b986b2 0x24de47a84c3098a 0x16422b5c59b0ad5 0x1374269459b91ce) (w 0x94417e82e291cf 0x251624684ac9283 0x12bc25683a112bd 0x256651384ac928f)))))) (q (q (q (q (q (w 0x4424b7c95f095d 0x1482042c0e3010a 0x28c20140e389ce 0x262e0228066930f) (w 0x1eac381814d0d45 0x1c5406f86f0931f 0x1c31749918f3a 0x1c9a4cfc80f0016)) (q (w 0x343cb800b000e 0x1c005861a8e4f 0x26c6387800d0e1e 0x15d22cdc59b0ae5) (w 0xfb41e948499092 0x246648c8568936b 0x22aa4deca690b3d 0x24642b348ab89fa))) (q (q (w 0x24662ab85a08acf 0x16842d183a70a01 0x103c4c980b6937f 0x273601380d29327) (w 0x73c4d849cf82fa 0x2746290852709fa 0x1db24eec4dd0a45 0xc442d0476d89fa)) (q (w 0x142c38943118ac6 0xfcc4d689e18e22 0x43c24d844b092a 0x43c448870a821f) (w 0x11f424987090db2 0x158c387852709ce 0x43e1888a55074e 0x1c0c0af8a6b0941)))) (q (q (q (w 0x10c415582cd0d76 0x1c3c2c085830822 0x16024f2c45b0ac6 0x27943858891087a) (w 0xe9c087821b0a3e 0x1c3c2b18a550622 0x27ae2748a58821f 0x13a44f589c10b05)) (q (w 0x280e2748a0e9383 0xf9c13e839910b1 0x30425284a103e6 0x172432983450692) (w 0x2640af85eb0c3a 0x1c1c35d837b0566 0x13ec213843106d2 0x1c3438286f90e1e))) (q (q (w 0xcbc29086ff0822 0x280c2b084e90376 0xf9c193870287cf 0x1c2c04e892a87cf) (w 0x2764e0870f07ce 0x2741f3ca590b0d 0x27608789b109d2 0x43e269850b0e21)) (q (w 0x161c38981b103a2 0x74649f855709d2 0x168a2f5c5630b01 0x10641df48599122) (w 0x9641ce808706fa 0x44c08884a30942 0x196417283bb010a 0x188c30788830ba2))))) (q (q (q (q (w 0x39c1a2861d0c3e 0x124c38486d905ee 0x57c2d1845b08fa 0x1aec37f88590e16) (w 0xb3416782c30e06 0x1c1438782ab0512 0x161427385630e1a 0x7444d885630bd6)) (q (w 0x2782042c09d0e02 0x86c4f2408789ba 0x13ec495870b0a4e 0x26c204ec5210e1e) (w 0x21c042809d1382 0x6c44e8810e810b 0x26c43898a0f0aae 0x158c2cf409d810e))) (q (q (w 0x168c1448582821f 0x21c042809d0ac6 0x21e345863a810b 0x175a04ec4e509a5) (w 0xee417541d18836 0x105c20d86ca85d7 0x1b5420c87fc873b 0x1084363439d873a)) (q (w 0x20413543bf8f9e 0x1f72135c2870a6e 0x1b3a1cec39d077e 0x26c21dfc7f70832) (w 0x11a2ebc31b062e 0x13a429345eb8756 0x216609e8a6c8dab 0x218c34d81610e15)))) (q (q (q (w 0x25164a2895e90c7 0x1e0a4e0c24b1285 0xcb437f89c10a12 0x16ea4e0c32b0ea2) (w 0x12b24e8c23f048a 0x250c37f49e588f6 0x12ba4a1c32b065a 0x23406d4a038ece)) (q (w 0x15962b28368940f 0x282e05380ad0e45 0x1d4a506c16d0959 0xfe42b547538812) (w 0xe9601c83a48ad7 0x140a4e0c3291381 0xb1442b4503898a 0x215e431898e858b))) (q (q (w 0x1a02057c0af1415 0x4f41a64681801a 0x63e0c784b8869b 0x14225cc4bf0aa1) (w 0x1c9a2a8c0010b8a 0x15b429d45c58f2e 0x8f429347279276 0x218e22d84588f2f)) (q (w 0x7e00f84d10371 0x6e626184c50a45 0x160a268c04300c5 0xc0c4d4498f851e) (w 0x283e19285a29417 0x1c005800d0c85 0x222c2c948139026 0x159c538488b940a))))))) (q (q (q (q (q (q (w 0x12343b3456789fa 0x2c00681968ecf 0x642502c4c1000e 0x11943f74191801a) (w 0x179430c4a118dea 0x18661e685388bcb 0xb2250bc3851245 0xfcc2c24a2b8836)) (q (w 0x26542974a2f8ac2 0x218e1d98862932b 0x3a518c259053d 0x201c006800b000e) (w 0x3400381929493 0x160c2cc85228327 0x293e12386d49497 0x29662b088c506d1))) (q (q (w 0x168c27d8a2f06d1 0x149c2738a590b42 0x160a46ac56f11aa 0x205a517c5a10a3e) (w 0x1b9a52cc50f0a1a 0x28bc46a4a5d81be 0x28ee26e8a3a945f 0x2924120850d0d0d)) (q (w 0x293c1958a2f0ac6 0x1a1a46ac8d50482 0x292428686878656 0x28be46a8319063a) (w 0x160a527c2dd0bb5 0x3c452e4a5f8aae 0x91c2748a4a94bb 0x168246ac8d5145e)))) (q (q (q (w 0x13f43434a2f8afa 0x143446a82d3059a 0xb4c16684fd1492 0x143c3164a4b91aa) (w 0x2996287880294c7 0xb4c1668a63000e 0x29940054a6391aa 0x235416682d314c6)) (q (w 0x130c1a9852294c7 0xb4c5258a63001a 0x131c2d088d5059a 0xb345258a63001a) (w 0x81c51d88d505a6 0xb341698a05058e 0xb4c166868711aa 0x15f453842c791aa))) (q (q (w 0xc7412088d50a46 0x1b1a120ca4b058e 0x1cda163c0a3012a 0xb36005800d000e) (w 0xb4e07380f10db1 0x1e3a18ec0e10dbd 0xd4e3608701012e 0xb1c35f80970ee9)) (q (w 0x5140a486a88afb 0xb363f982cc8d0f 0x2c00680070c59 0x344cf46a99006) (w 0x1abc02687128fe7 0x23d20f1c1e311ab 0x28c150499f879a 0x298e06f88589497))))) (q (q (q (q (w 0x299615981470689 0x1fdc534c5050ff1 0x24561dc891494d7 0x160251fc545147d) (w 0x219a536c4c70986 0x51c38848819102 0x11944454a718d9a 0xfd4224488b8612)) (q (w 0x29de0b5887694eb 0x29ee3ba857d13f1 0x1f5c53fc5050fb1 0x18aa542c4fd1507) (w 0xc144ec4a8b88ce 0x15dc422834293b3 0x11ac23386328687 0x2a2e2358a8a951b))) (q (q (w 0x492547c0190311 0x17b40c44a918082 0x2a5600c8a938b62 0x16aa54bc5b71519) (w 0x141c3ea4a9981da 0x2a7626e85829537 0x160a54fc4410b09 0x22b4282850b1186)) (q (w 0xa82438c7a710e2 0xb9c24f809f002e 0x187454686010c1e 0x1ce41a288e5083e) (w 0x1f443de87dd115a 0x53c17c87750e5a 0x6cc04e4aa18f4e 0x116c09d875a813b)))) (q (q (q (w 0x141c3ec84a7095e 0x1f523adc7d505f2 0xf40f44aa38a16 0x149c10d8866954b) (w 0x19144dc4aa78c4a 0x1f6427987488c8b 0x2aa628587d50a0a 0x1f341e48a3514f1)) (q (w 0x14f4554859508c2 0xbe42c587d30a8a 0x142c3ea85050fb2 0x16442778aa09553) (w 0x14ea550c7a705f2 0x2a84554c5451552 0x53c1a2861f0d16 0x2672550c7a705f2))) (q (q (w 0x26763e984a707d6 0x1f4c4ce83a71259 0x1a4c26a8aa6925b 0x14f42a285910b36) (w 0x1f7417c84f3125a 0xd0c13089aa8b37 0x1d2410d84d50a86 0x28d42cd85250a42)) (q (w 0x162c3e98aa10f9e 0x14143ec87a705f2 0x9863ee850b0faa 0x28d41a1c959095d) (w 0x1f4c09d814f0f9e 0x1d2627989d68b37 0xbe43a48aa90b21 0x14143ec850b0faa)))))) (q (q (q (q (q (w 0x27dc4f68a888e93 0x98434587490f9e 0xbe43e983450c3e 0x1f6428587d50b36) (w 0x9862c587a70a0a 0x149c27f82370b65 0x156c2ac8a8913ae 0xaac4568a9d1186)) (q (w 0x142c3ec87d504c2 0x9862c587d30a0a 0x1b943a4c761095d 0x98438347618d4a) (w 0x15341de42618fae 0x127c29685310c6e 0x26c04f84f101e2 0xb7c51882e305ca))) (q (q (w 0xd1430e86010c1e 0x149a1dec25905f2 0x22b446184d3042a 0x14143ec859b077a) (w 0x1e9c2c5872d0f7a 0x13240d887750fb6 0xef600b82a2842b 0x98410ac2151545)) (q (w 0x986383878f0fae 0x52c0a087610f9d 0x1b1c3e9813b029e 0x5ac257459b828e) (w 0x150c49d83d28ec3 0x98619c826092b3 0xe6c1be83e90971 0x165425181110b26)))) (q (q (q (w 0x25ca25cc46f0942 0x3c417286150c96 0x9861958260933b 0xe924f6c5ef0fad) (w 0xa14094812d00b6 0x23e413381a50506 0x187c34589ed08b6 0x1b9407887cd01ba)) (q (w 0x187430782e501be 0xbe410d859b068e 0x1e3c130824f0f4e 0x1f5c10a870680b7) (w 0x1c1c3c7805b042b 0xa1643887d680b7 0x26c04f841f152d 0x210c14f85ef0aee))) (q (q (w 0x1884300860f0d16 0x22b41a2861d0c3e 0x149c26a88c30fba 0x1cb43e887bd0a22) (w 0x142c3d382f90eea 0x79453f83a58fae 0xa1c14082850fae 0x28d43ea4285849e)) (q (w 0x1f5c282850b0fb2 0xa1413388f90906 0x26743e6858b0fa6 0x1e3c12787a705f2) (w 0x230a142c1750f9e 0x1d6c2c3822f0992 0x1f3c0bf84410d4a 0x22b415a82ad0972))))) (q (q (q (q (w 0x1a241a283470556 0x183c2e986590c3a 0x1b9406f82e50c2a 0x93c3ba87bd050a) (w 0x14a43c787a705f2 0xacc4818a64850b 0x17be3ba86c70afa 0x21c23adc59b0f4d)) (q (w 0xa1c14083a503ca 0x120a1d2c7d7049e 0xe9413388f9146a 0x1f4c3eb850b0faa) (w 0xbe44ce87cd0b16 0x984127875b0f4e 0x14143eb43a58f1e 0x16c1d28a8290e3))) (q (q (w 0xad425c43a58e0e 0x18743448345096e 0x185430785d30cb2 0x1b9406f846f05ca) (w 0xbe43ba87bd074a 0x1c1c3ad85290f4e 0xe963c78261049e 0xac4156822711d5)) (q (w 0x4d41a283470136 0x12c02485bd0c3a 0xbe417286150c1e 0x3c44f287cc8973) (w 0x1ef43a486a50972 0x12e639687d30fa2 0xd144568441095d 0x37c172860f0c3a)))) (q (q (q (w 0xe943e784b90dca 0x16c3ba875b050a 0x1e9c17c87070bde 0x8543c78261049e) (w 0x27c2d5405b8f1e 0x77e0ef8218842b 0x183c14d82e3035a 0xacc532861d0c02)) (q (w 0x9863ba86c70afa 0x16a142c21b068d 0x118443e405b8672 0xcac02d429b81e2) (w 0xe9611b8a8280b7 0x12e619083230b65 0x14922f7c4e90fb1 0x2676541875b89fa))) (q (q (w 0x1f74456854511d9 0x2796324859f0a46 0x18744418a190a79 0xaac3e6834901e2) (w 0x168c149845b090a 0x8cc2d9855f011a 0xa4e1d284b90436 0x146103805300a1)) (q (w 0x297c45c84dd0969 0x12e2029c2ab115a 0x1f724f6c7df074a 0x168c2a2855711e2) (w 0x20fc3e6848513da 0x187431088371086 0xacc3ef87cf0692 0xa4c54149ed8436)))))))) (q (q (q (q (q (q (q (w 0x1e9c02d87df0f1e 0xdb425a42938e0e 0x167c29d83a306d2 0x87c3ea49f78fa6) (w 0x15cc3ec84d509ae 0x166429987dd13ca 0xf244fb85450aae 0x37407887cd08b2)) (q (w 0x1f5428587d689af 0xb9a0d9c1b313cb 0x1f324fbc60f03be 0x27dc07884d7090a) (w 0xd1430e86211086 0x135e25c81b30f4e 0x297c3ec84e51535 0x135c15588ad00a6))) (q (q (w 0x134c4f244d78972 0x3c43e684590a66 0x6cc26a89f701ba 0x157c3ee85b30ae6) (w 0x14ce2d185450aae 0x116c24289b90f99 0x188444188430a66 0x14ce4ce83450c3a)) (q (w 0x16142d184430925 0x14cc15588ad0aae 0x135e3d387d309ae 0x13ec1b484eb0a4d) (w 0x16cc54185338fa6 0x16942ae855f13cb 0x9c0324a198b46 0x15c53fc6a502e2)))) (q (q (q (w 0x189432983490946 0x2a0a54bc64d1106 0x22b254dc5970a4a 0x104454b82ab0b0a) (w 0x14f41d9897708a2 0x124c3e680f11536 0x267450c845b090a 0x1e9c3e984d705e2)) (q (w 0x123c0ba84ac89af 0x1e3c14984d70f9e 0xa4e02d87df0e0e 0xe9425c80b50b65) (w 0x27b424784d78ed6 0x25de3ba87070fbe 0x12e40d98aa50431 0x27b602d87df0646))) (q (q (w 0x27b44cec99d1431 0x15f44bb805b0fbe 0x1e3c02d86c70e0e 0xecc43a839c93db) (w 0x22ec32984510942 0x3c441f85d9106e 0x121424787cd0f9e 0xa4c2be89ed08b6)) (q (w 0x1f7c38387a70f1e 0x24b434e429380b6 0x12d41ba836d0052 0xcc2d785c300a2) (w 0xa34048809b013e 0x14f44b682e70512 0x242c41b860f0b46 0x16cc30e855f143e))))) (q (q (q (q (w 0x1cb43de83a5068e 0x1b9406f87a705ee 0x1dd43b5821b0e0e 0x1e3c149805b0fbe) (w 0xe7623183ba8053 0xda41d2c4df0a4d 0x1a763e984fb096a 0x18743e688830739)) (q (w 0x14c34e83450792 0x167c1d988710fb2 0x1e9c17b853d0a76 0x22423681108d3b) (w 0xcc2d585c70bfe 0xb9c04d809f04a2 0x183c2e8896d05ca 0x107430e861f106e))) (q (q (w 0x22b439c8345083e 0x1a742a285570fba 0x1dd439687d10f7a 0x2fc06f87a705ee) (w 0x13ec4af84a6883b 0x1f4c2cf88710fb2 0x22b44d587388d3b 0x1a742a285570fba)) (q (w 0x1e9c17b841d0f9e 0x1e3c02d87df0dca 0xa638382930052 0x1ce402a84d90399) (w 0xfa4282850b0d4a 0x79c028835b07c6 0x16c42fb85c30112 0x16d42d785c70cc6)))) (q (q (q (w 0x94414b81ef0b56 0x26c04f82990066 0xb9417381130222 0x20dc30785d112da) (w 0xd1c30e861f0c42 0x81c39687d10f7a 0x1dd410d80df05ee 0x14622d87070f4e)) (q (w 0x1f3c04483e30941 0x1f342d584790b8e 0x26c04f802f04a2 0xb941dd81130222) (w 0x220c2e8865912da 0x187c31188370c1e 0x1f6402983450c3a 0x1ef429e83b310e2))) (q (q (w 0x1e9c17b87750e5a 0x14e22d80bf01be 0x44c2d9803f0409 0x27dc2e882170366) (w 0x22b41a2861d0c3e 0x155c2af86510b2e 0x37c3d382f700a6 0x2fc014805108b6)) (q (w 0x1b94383805b0fbe 0x2162014c78f0526 0x299201fc0df106e 0x1b1c17b803f0c3a) (w 0xa43d387070dca 0xa63ba878f0526 0x155201fc4f10a59 0x168c3ef405187ba)))))) (q (q (q (q (q (w 0x70454a405385e2 0x15cc2fe8a310996 0x1cb43e887dd115a 0xbd43ba87db04b2) (w 0x230a02ac7a705e6 0x13343ea84d310e2 0xba2044c4b1035a 0x27c0c780ed0066)) (q (w 0xa8c15881118136 0x14b402a80891252 0xb7c42180530a8a 0x187431086010c1e) (w 0xbd43ba87db04b2 0xa8a029c7a705e6 0xb7c29680890222 0x1f6c12c86010c1e))) (q (q (w 0x1a9420889388113 0x76411a87d90b0e 0x2a0a088c7cf046e 0x4442d941cd8466) (w 0x158c0448653039a 0x22b415885a30a8a 0x1dd402983490556 0xbc410d87df040e)) (q (w 0x14e3d382f305ea 0x1f4c0298175111d 0x1f5a044c7070fbe 0x3c43e68459150e) (w 0xb7c17282e301ba 0x86c1a3861d0c1e 0x96438387a70112 0x148a044c7750fb6)))) (q (q (q (w 0x44625c859909d2 0x96430781df05c5 0x21c42f741cd8fb6 0xd1415588ad0b06) (w 0x12e40d981cd0c3a 0x6ce3d387750b46 0x3c41d984590f99 0xb7c172852f01ba)) (q (w 0x14cc2d941cd8c1e 0x1f6408885a50eb6 0x22b42b1856110e2 0x15140e6861d068a) (w 0x1e9c02d87df0366 0x1e3c3ba87db04b2 0x19ec0d585c08223 0x146c11485730cc2))) (q (q (w 0x1f443ee88ad0692 0x141c28287a70e5a 0x141428381aa8367 0x16c429985e90fb2) (w 0x158c2b085b30376 0xb7c421852d00aa 0x1f4430e86210c02 0x1f6c12c82070e5a)) (q (w 0x1e9c17982f50eea 0x6f454940558a8a 0x9642fe8a310032 0x15ca00cc2f305ea) (w 0x64300867b12c2 0xd243ec87d70a16 0x1f443ee88ad0366 0x1dd43ed82590e5a))))) (q (q (q (q (w 0x168c2a287a705e6 0x15844f2401985e2 0x2a1402a80190ac6 0x44417885a30b4a) (w 0x16c3ef82070f1e 0x13a421885868033 0x6202ac2d709f6 0x1c1c02d878f0112)) (q (w 0x14743ec40198052 0x1044218884d09f6 0x167c54f85850f9e 0x141411841b38fa6) (w 0x63c2fd80490fae 0x169419281eb0bc6 0x16ca0c7c72d0fa2 0x1563e9805509fa))) (q (q (w 0x141c11486610355 0x63c02a87d90a0a 0x6cc2a285630a5a 0xac4156809b013e) (w 0xd1c4b682ab115a 0x81c39687d1068a 0xb7432c805b0fbe 0x16f4307861d0c26)) (q (w 0x1f6c12c82e50c2a 0x1b9417b80df0eea 0x640c7c78f0f4e 0x22200cc0290e0e) (w 0xb9406f86e509ae 0x86c1a3861d0c1e 0x22638387a70fbe 0x267447c832104cd)))) (q (q (q (w 0x183c17280f10f9a 0x1e3c45683450c3a 0x93c3d3805b0fbe 0xc8402a8a82839b) (w 0x7342ab86490b46 0x15602d87df0222 0xaac45685570365 0x196430e8345068e)) (q (w 0x37c17286150c1e 0x22402a86e5031e 0x1e9c02d87df0f1e 0x15600c824f0e0e) (w 0x22614182870b45 0x4b42d481710bd5 0x1cc0d282870252 0x9b4134800900fa))) (q (q (w 0x5c410185ea8223 0x1f40398129025a 0x14d413588cf0012 0x1b9408885a30b4a) (w 0x6402a82f105ee 0x1e9c02d87df0f1e 0x96401487da8033 0xa63ba878f049e)) (q (w 0x15f410d89030681 0x1dd436382b30e0e 0x298a02ac70704c2 0x28da039c0df0cbe) (w 0x1f3449e84590a8a 0x180c06e80f10cde 0x1f6c0298a3114f6 0x1c1c2be87df12ee))))))) (q (q (q (q (q (w 0xbc43ba86c70566 0x1e9c02a82f70dca 0xbc44ce87de80a7 0x6402987a700aa) (w 0x14e3c7805b0052 0x14bc1d9868514f5 0x20fc3e685a30a8a 0x181c30185bd0cde)) (q (w 0xbc402987db1462 0x1b1c2be82b300aa 0x1f7c3ba878f0032 0xa438387a700b6) (w 0x185432589b88033 0x1f3407882e500a7 0x15622d8707090a 0x16aa088c0df11d1))) (q (q (w 0x25b404d809f005e 0x16f408981f50b62 0xab417286150ba6 0x1ef41a383450562) (w 0x1e9c3ba872d0fa2 0x149a017c0df08b6 0x444017411389ce 0xbe38380550dca)) (q (w 0x16ac019805305d1 0x3c409a809b013e 0x12841db842280a7 0x20dc45d865308a2) (w 0x20543ed80530bb2 0x110c2d881990c4e 0xaac45682b50562 0x1dd439687d10f7a)))) (q (q (q (w 0x1e9c078837b017e 0x16c41158a7e80ab 0x1cb43e887bd00a6 0x22ec4dc40538436) (w 0x1541a480530bb2 0x123c3e687cf0c8a 0xbcc37284850926 0x1f4c01782f505ee)) (q (w 0x116c38387a70eea 0x12144ae87cc805f 0xbdc039405388b6 0x1b1c2be80530dca) (w 0x1e3c0148019005e 0x1e9c02d87df0eea 0x1e9c383859b0e0e 0xa61fb812e8033))) (q (q (w 0x62017c5570b45 0x183c48640198672 0xcac00c40538c3a 0x15628687d68033) (w 0x6600c805b8eb2 0x149446b83a706d1 0x4461d4806280e7 0x63e15b81af0539)) (q (w 0x8520d7c0e91531 0x24ac257409b8136 0x73625681b3891a 0x7662d885e90355) (w 0x6ac29680510a61 0x16c42dc85e90cee 0x6ae23e85a280a3 0x168a0efc08104cd))))) (q (q (q (q (w 0x15f438341e78aba 0x1ce1f9807283df 0x149429384ff1485 0xb8c037825a83eb) (w 0xcd43ac406f85ce 0xa242d042058032 0xe2c24942158516 0x85e40a8a5f005e)) (q (w 0x8c630e888308a5 0x279a11ac563137d 0x5e40e6425b88f6 0x15602a8204839b) (w 0x16a102c26314cd 0x5fc2564261866a 0x9b6021812e84d7 0xa4e40c88d1102d))) (q (q (w 0x1fba14cc2b50db9 0x15d216ec83308c2 0xc9633d83450b1a 0xc3e18783130b75) (w 0x149a189c04d0e35 0x173c079434189c2 0xd5c20340018002 0xac4115834881e7)) (q (w 0x28c4bd89a086b7 0xc2e2f2830a8753 0x261a1dbc4610b25 0x7f44ee43dd914a) (w 0x13435843e38402 0xfde28287ea87d3 0x12841d884171055 0xe2c22343b18946)))) (q (q (w 0xe2e2c2858307e6 0x10762d6844d0d7d 0x8962d682250d85 0x1aea211c20d1081) (w 0x111e1ff857d0132 0x16120c9c00b0325 0x2522226c563059e 0x1eca258c86508c6)) (w 0x4b98a1a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,80273610948714),(12,117660227911766),(13,11275534473),(15,15637856423),(20,66498926925102680015872140),(22,1425454),(23,1139547611231649980),(31,13651113095330942828587),(40,4125806661722910743014263376384913609589063714),(41,11843327642267988451354),(42,14362820694),(45,14362722390),(54,1139547609419415733),(55,52174511276858908223245567086349860904),(56,8117414157133615882380),(57,1085492869354692784),(66,9335174030106943537182),(67,3121495),(68,139102986346675),(77,117570471175457090184601610),(78,1121523315976298665),(87,716156463526002742),(90,1139544311153000629),(113,136905372827849),(121,188022327369750),(122,6715331001493094449206),(129,1950089428668301334),(132,981886983952629915),(133,7822338331537795268742),(135,1139547610761887925),(136,995408229403197585),(137,136905372541104),(183,4612208486017445355549),(195,14564114486),(196,10847144907794660253702),(199,11437526291494759424041),(200,68915413320611904489603206),(201,1026919682631098536),(202,98416089710726),(203,124804368777350),(204,14905419600110310195234),(205,92918531571846),(206,95117554827398),(207,99515601338502),(208,9298276038363789951176),(209,1116998273120780440),(213,9335151504965135564988),(215,117570471193471488694116358),(216,1982691),(217,9187505493132287672477),(218,1121523315976364201),(219,309521584070535900715876286496),(220,16175112368),(228,8892375604000712196296),(230,1121521666641600657),(232,4464634531228745654297),(233,601707171482019217629267410998),(236,262474119626695491017844785186),(239,950361788171845811),(241,711647909921546283),(243,1139544311153205436),(244,102266125508746),(247,7896026205551489368087),(250,9187564041576107081901),(258,1094498968963309715),(266,139104060121269),(267,76473745663674069051441309),(270,122105197422654854925770786),(271,1044962122311000233),(272,1080959577744744497),(274,1116998270905163831),(276,123616834470152191827386402),(280,176477791019034),(282,9335174029558261653676),(288,139104932995265),(294,9335174027911947329752),(301,123709756252305),(302,2312442300355490579888528234397714),(304,14362796118),(306,1094477525801844870),(307,837769598330101906),(308,1089973376620331187),(309,123709823328401),(310,66497856833787026402869393),(316,212523165492200682788326650029407069528578917757329434),(317,14020088496554242416693),(319,517249969341432039186687935647780430217282),(322,1441249191900184608),(329,1966310),(332,6715317470896962609180),(333,309514329630138465305336471574),(339,127008895623380),(340,125359158362312),(354,869296444452053046),(355,963853886832238615),(356,12618090910408166268950),(358,1008905284121591904),(361,711654509138894875),(366,9298276025712023183453),(367,3383667),(373,517964540790104086),(389,2515266397298923014271456770277404),(390,720663362091008147),(391,6973711533059362496566),(392,1139547610761617589),(393,1134993975837843473),(394,1139544860908806301),(398,6862891406993494630427),(402,8357145076113027251948350610014240),(416,132506654736553),(417,125359426699424),(421,34760196396652087829258272),(422,10551947485558790660121),(423,309521584070535900715809177632),(424,1026944424797216983),(425,7896044219949998620695),(429,11806208971389213605905),(430,14794739153262386675778),(439,1040456872678293708),(452,136905372786864),(453,75264635291046463315312792),(462,12765583798204147130397),(466,132506654941360),(468,26296202859679909463449626),(472,871584749912597875665628561425),(475,14020088509750865256508),(477,12765561280206010277917),(478,1396146124410241031),(479,1008889886528970839),(480,12470512453668838203410),(482,1139544311555875029),(483,37782510927659966457446429),(494,15237406969485557424159),(496,1121529913046376658),(497,1121528813870096557),(499,1121528813937426601),(500,1080943082922696735),(507,131956025942106),(526,1116992773347090489),(529,1950094376537808928),(531,1121521666105204940),(536,1121521666105114777),(540,1139544862251253964),(547,6715326495140123959319),(550,1139547609419391129),(551,74960116147105199498666038),(569,2515266406971510306941989988876316),(570,76473745650163272316977352),(571,309517654212968340240143351840),(574,1139536064883155144),(577,1026942225773822109),(580,1026944424931295389),(585,1139536064882999453),(587,16107888814),(591,123615100291544634567647238),(600,240187873930778806523334483997),(601,1621353595046060072),(602,1884387),(603,114859759342597481028821024),(604,12885426223),(616,792728652911714449),(621,13282160193960348811304),(630,11585118278274758623261),(636,2271899778577775247328590166507564),(640,131957301805228),(641,138554371711148),(671,106115086336030),(680,19948973277228446670471174),(681,13724936101522781667380),(690,9335156008563756302517),(691,76473708765689468830515373),(692,1117027414004367540),(693,134706416558269),(694,1135043461982617780),(700,37781330205425513064038426),(701,1026944424595751069),(702,963870386016215063),(711,29319808829428677921341469),(717,963817603619627039),(725,14351864145614343323654),(728,14315123789751604543522),(730,14942159955973048975366),(731,15089733908562725388294),(732,15089887040847405711394),(733,819754099772031030),(734,3514655),(735,3547451),(736,1860050425496748082),(738,837768498281513018),(741,3514649),(742,3547417),(744,3416349),(746,1135044011470151899),(747,7121294485151041167390),(750,9150593972441799458873),(751,3547423),(752,14499591230488700059682),(755,68915893012521213693763723),(758,3186983),(760,14905428604010761609222),(761,14647165200672710262850),(762,2150183021712667094620374800023562),(764,2271877479334687806636249575604240),(767,14315123807345938333762),(768,3383607),(770,3449143),(772,3547447),(773,11548112178695171801122),(775,3383611),(776,3416379),(779,16913408201),(780,1099011914909573335),(781,711649014735487006),(786,3547457),(788,1139543212715376813),(789,14942313105852063088706),(790,1035908187906162790),(791,1089951383434608754),(792,1080944184179867760),(793,15052993570294320398402),(794,3187027),(796,990912324880752787),(798,133605831155925),(799,3514711),(801,1116972981198831736),(802,1445706064028196895),(803,409875950441480218),(804,1139547611231781084),(808,136355885326525),(812,3514721),(813,309521584070535900715808981017),(820,2271889873848535090615370251567138),(821,100067302621214),(822,1116998267818156087),(823,3416435),(824,7084382987553988771984),(828,284753715345052498618726211606),(831,138554371571884),(832,1026919683100868776),(835,1008885483583037465),(837,3416445),(838,11806208973589243494429),(842,194069708595222),(852,1035926881885814886),(862,981904030141407378),(874,136905372336297),(877,1139544860908757149),(891,1134992872366907451),(893,9003105606939157643476),(894,12214255663),(910,100059853537310),(911,819708462119526417),(913,819735405792378934),(915,9298276039463032750258),(917,864771402066083904),(919,1135006073687965820),(921,981864992377716826),(923,1008886590141939808),(924,36574286084320138514333728),(926,76473708761179824573751496),(928,6490985149463174725240367836741664),(930,11585118263981107462170),(932,8412728695499181465745),(934,11584825526706189361181),(935,11584848044704326213661),(937,119861331779735),(941,139104395591853),(942,14020088509751536091179),(943,3579082731499056414752),(944,123709554942105),(945,87971131957388),(946,7121294492848293650486),(947,8412728729038313152669),(950,139104395698349),(971,132506721837201),(1017,8929251051358054056050),(1033,1116991675178483832),(1034,1139547611231617208),(1036,16108011627),(1050,16108011694),(1051,3383583),(1052,2629919),(1053,1445673074652561430),(1054,11437373169657520209951),(1055,10551947470165694996502),(1057,3449209),(1058,3088705),(1059,1026940026482163865),(1060,36574286124867380446691360),(1061,36574286124865180886564896),(1063,8486484160886587252763),(1064,2892063),(1065,3088695),(1066,851282596369686674),(1067,1008911880251637793),(1069,8855419025868775497821),(1070,86441553801713007995387935),(1071,708131022280062442320593084447),(1072,8855139778499468304443),(1073,120406858768467),(1075,11806479192865622130736),(1076,1135043461982617785),(1077,837771247731761298),(1078,2629947),(1079,1445688469694595114),(1081,8154325639884241059904),(1082,1139547611231568050),(1083,123708548317337),(1084,1589839395187032124),(1085,96218676338727),(1086,29319845686869884500394006),(1087,2892097),(1088,309517654212968340240143417392),(1089,3383643),(1090,2892123),(1091,2842939),(1092,2580767),(1093,37783211917454912755327005),(1094,1134987379708313724),(1095,1139536065151107225),(1096,1139536065151606984),(1097,29319845722916825407553568),(1098,2629943),(1099,19647073926779507122053142),(1100,9335079442422691332250),(1101,1544765462205054998),(1102,16980418780),(1103,3449175),(1104,2810143),(1105,157785824878614),(1106,3383639),(1107,3088727),(1108,2547999),(1109,139104395583661),(1111,1117027414004408500),(1112,9150593984536427307062),(1113,75263602133733207933354120),(1114,8301854576272678551606),(1115,18136064257745605194104854),(1116,1139547611231699122),(1117,3416411),(1118,19647258443765338347929626),(1119,1544785255830536218),(1120,1139547611231748312),(1122,139104395829424),(1123,16107421726),(1124,8486340029205837258813),(1125,98416425255046),(1126,1134992875118403645),(1127,8966135548799832473746),(1129,8486340030308973068315),(1130,86871083139119),(1131,132505715417264),(1132,1966254),(1133,1425521),(1134,1094498968963571890),(1135,15033172015),(1136,15033811040),(1137,1715907196183052320),(1138,37783211921949166198521888),(1139,1121528813870399654),(1141,2028404384168011861222355525255174),(1142,1693481561117065272),(1143,13872496542212319518776),(1144,13872496542762679066649),(1145,73450582456316567458594962),(1146,8412701704141543784598),(1147,9150422825756194070571),(1148,1094495670428213395),(1149,3121467),(1150,11806461178466844147744),(1151,139102985822269),(1152,7084261359569871495198),(1154,1008893187614048303),(1155,139100838338653),(1156,720663362091008139),(1158,11585073225236054728730),(1159,1103514963975757970),(1160,7121204408759574691976),(1161,132506990731465),(1162,111829918476942290041921591),(1163,16175136817),(1164,1139547611231781052),(1165,1035947775425609928),(1166,125358755709132),(1167,1026944424931451080),(1168,7084252354570109820987),(1169,1026942225639637192),(1170,9150670557827942875336),(1171,123709823377565),(1172,11437499272096421175334),(1173,1121521666642092236),(1175,13872496542762007986201),(1176,123709554942103),(1177,16616688732438838669006218255830958086),(1178,133605831188693),(1179,8080642293663725174896),(1181,133605831123122),(1182,1139544861244612796),(1183,136905573990569),(1184,11585118260682304167978),(1185,106115087073334),(1186,8412728726835464216729),(1187,125359426371737),(1189,120410617782426),(1190,10551929440923711389721),(1191,2842911),(1192,123709823656081),(1193,1292566082363932698),(1194,1121520016703504534),(1195,1292568831210225696),(1196,8966135553199758000274),(1197,1085497268139204777),(1198,3394610769566388969494),(1199,1026944424662892697),(1201,16174096433),(1202,13873036977466138624049),(1203,931027632500050764523907579929),(1204,1135039612819636445),(1205,29319698112917294823981078),(1206,10551803340134145040406),(1207,1026944423790117017),(1208,5756068777307792465944),(1209,1558314197057232922),(1210,1562802403186245664),(1212,64382089016960390979043464),(1214,16926990841650492131721238),(1215,3247018800379179819034),(1216,1085494518957400233),(1217,3579082729849721454614),(1218,55616491349509745386070151),(1219,12617969311018801094687),(1220,1139536065151377561),(1221,7563957791726800871560),(1222,123709554892945),(1223,1121523863249158325),(1224,8855274911783164182555),(1225,65289927304997658451706002),(1226,1544798451580682290),(1227,9335169527061703000269),(1228,15101296673),(1229,136904298954967),(1231,8966144560948835467414),(1232,10551929453568162258970),(1233,2515308503280075497729613917339700),(1234,10588976081698453446681),(1235,1121523315976634537),(1236,14020088512500852293692),(1237,15101296729),(1238,1121530463808970968),(1239,86749319432977109074837529),(1240,810742502202261534),(1241,1711502556964552764),(1242,995415378779332754),(1243,616561847416868611005405929655),(1244,1558296054712459295),(1245,1121523315305160857),(1246,139104597278893),(1247,1139544862250991788),(1248,12953460790),(1249,1121530461929537689),(1250,7708108006276379231926934898696224),(1251,73752592536779443454320793),(1252,1697892797673570336),(1253,76473561182720885954093260),(1254,65289410570967669760229521),(1255,65289410719586457463455889),(1256,7121262966551994310710),(1257,15101239456),(1258,9335151509363786260680),(1259,136905372827879),(1260,123617277192009961460531234),(1261,563009333156601885),(1262,1121528814205984944),(1263,9187573055923462799573),(1264,15436333086),(1265,5050916748228279694503531184914461),(1268,123708816728209),(1269,136905372410025),(1271,9298280541963484430557),(1272,36573843362462369216593952),(1273,72846488039968136470396960),(1274,626470506182420867191395434640),(1276,284744042757759830836367278102),(1277,299616249518986732073845473305),(1278,12654984380961251581974),(1279,7626953570371634206016490371997718),(1280,849303339624973870246088081440),(1281,1026944424528674976),(1282,124806650757288),(1283,65288783476248604570755208),(1284,16175169641),(1285,114852565094406981989916701),(1286,123709823377553),(1287,626471412470831097305934168220),(1288,9150566931049000927325),(1289,9335169527061367455961),(1290,1878069771875745884),(1291,125359158403276),(1293,16175169737),(1294,132506721984657),(1295,1139544311555596466),(1296,103375628089504463544049748),(1297,37783211944482009621430304),(1298,1950157048700657686),(1299,125359158403272),(1300,63475173277808086433841299),(1301,103367622207080622914215958),(1302,777500098112323837167787278395),(1303,9335174027362258354361),(1304,11437499272096421175318),(1305,1026944424864309452),(1306,138554640228553),(1308,37782916796576829731733536),(1309,75264524642109965081100456),(1310,1139544862318362829),(1311,136901546647641),(1312,1540294300586934359),(1314,1121523865061171353),(1315,11806479192865622130720),(1316,98967590600810),(1317,11437373169657520111647),(1318,11806479192865622065184),(1319,3039519),(1320,1139547610493149365),(1321,1139544860908806325),(1322,1139547609687875765),(1323,139103322202328),(1324,1884207),(1325,1139540462862180509),(1326,981870484633411611),(1327,1139547611231748280),(1328,79723989368865),(1330,11806208974138932191257),(1332,131956428595296),(1333,16107962464),(1334,16711983320),(1335,6494033124652764766344),(1336,8486213926217247629345),(1337,626472924476876542457211945160),(1338,9150688561780017922200),(1339,123708548309145),(1340,125359024144584),(1342,16913408232),(1344,931027628072796158036596424736),(1348,9298280541963282972876),(1349,122408351372412926619615298),(1350,123315045737123898500644930),(1351,10847144907794660253719),(1352,56825417187140972093513867),(1358,1121530463808970936)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fca26bc50d0e25 0x3843f544d9901e 0x83c17444f18de2 0x8241a344ff8546) (w 0x20dc308861d05ce 0x84417342098bb2 0x146e1a3861d0c1e 0x3c410682110af1)) (q (w 0x12fc25d85708423 0x148e26e8586897f 0x14be3e680a30eed 0x1342299c8951495) (w 0x14cc1a445358486 0x10c0954533829e 0x15e6078876e8aab 0x15522c6c02700bd))) (q (q (w 0xc8409445558646 0x23dc4124597811a 0x16b612483408b33 0x16122d7c02501a1) (w 0x15da2d9c2cf0ab6 0x1bd22e1c2b5082e 0xad440942998532 0x13942c145c78b76)) (q (w 0x3431842d785ae 0x1fa2272c00b000e 0x21aa2e7c82708c2 0x174e29c853b0102) (w 0x1b822f1c60b0581 0x13ec4eb45e58286 0x17ae02686ae8bd3 0x17be0d28319137d)))) (q (q (q (w 0x25b22fbc68112b1 0xc4c35b45fb8286 0x184430284fe8627 0x12c227fc5d90bb6) (w 0xfa438a44b18286 0x53c0a486c287d3 0x53c0af86ba8bfb 0x3450285f68c17)) (q (w 0x2c00387328bef 0x50c35c4613801a 0x55436c46278292 0x13920aac6270d76) (w 0x1f9430944e59016 0x8fc12584e48c27 0x5340ae86ba8c4f 0x1a6c0a4869682bb))) (q (q (w 0x8fc1aa415d82ba 0xc5c26c464b82ee 0xc6c18b86128cbf 0x198e34088b88cc3) (w 0x1a82325c31b0c95 0x4d402686a701e2 0x179e18d85e68cef 0x64600580070321)) (q (w 0xd02342c1770251 0x179c1aa4247848e 0x94488469d82e6 0x25b441f86e68d43) (w 0x1b4420c87d88d4b 0xefe1df87d68d4f 0x189a223c295088d 0x121c4e54627848a))))) (q (q (q (q (w 0x159e0d285668d6f 0x1d2227cc4bd09f1 0x63449946c782e2 0x7d60d381f4831b) (w 0x220235bc55d0d6d 0x6e403946e585f2 0x6e612181f480e7 0x64a121c159078d)) (q (w 0x14342f5419383f6 0x12bc4e98448878f 0x1cce0a286988e5b 0x1bc23a4c9710d75) (w 0xb323acc715027a 0xc5c1aa476b862e 0x1d2409e87328eeb 0x12bc1c2872c8e67))) (q (q (w 0x1f5c20d86ce8f9b 0x1bb407387e68f9f 0x1f4e23c84ac8fa3 0x1e3e3c784170f25) (w 0x1f76411850b1035 0x1f96413850b103d 0x1f7e3ff84170fbd 0x1fce3cd850b0f31)) (q (w 0x206e376850b0ddd 0x207e3f3850b0fd1 0x1b42420c3350059 0x4f437447598eb2) (w 0x1d36181874c909b 0x1ca42cc4651415 0x1a6a432c4ad0496 0x1ccc3a486d902a2)))) (q (q (q (w 0x1e74283879882a3 0x1fe428387f48e67 0x1f6420b87f88e93 0x1e3c3d0486b9056) (w 0x2206122835490e3 0x22b641585071039 0x182e2fe860b0e05 0x47e032811f00c1)) (q (w 0x2a42461c3f90a79 0xdac53c48d182e2 0x22c0b880d091d3 0x169e24985a691ef) (w 0x4922f2c5e50e05 0x210c540490382e2 0x242e32e86570c4a 0x129428e851913e1))) (q (q (w 0x53c36c45199216 0x11622f2c5e502b2 0x53c388490b890a 0x53c30d49118f62) (w 0x142c3d9492d8e56 0x142c00749338f62 0x2964016462d8c5a 0x1cf639e83689273)) (q (w 0x24e24a4c50b0d9d 0x143c0164959866a 0x25c62a38a2292c3 0xb24bbc21b1499) (w 0x1fc2a1497b8672 0xfac1b4499d80fa 0x272e0138378937f 0x274e40e850b1049)))))) (q (q (q (q (q (w 0x24aa4dec9bd141d 0x22bc49e49e58722 0x11e450981a50402 0x1094215873c915f) (w 0x6842618a7c884b 0x109621684248343 0x10ae26184c50a41 0xb2261c8e30b21)) (q (w 0x111c0f748e38656 0x111e09d84ae83df 0x2a2249ec375032d 0x73c36a49e78856) (w 0x73e51d84dd09a6 0x1dc24f6c80b06d1 0x50434c4225844a 0x3c422846998296))) (q (q (w 0x27c641f894f08a3 0x57436586870e15 0x1fdc0a787b282bb 0x27de0b086ae8d0f) (w 0x1c0a343c6870e25 0x282e37086c3027a 0x1b3a35cc1470d71 0x2102507c7b302be)) (q (w 0x25441d42118422 0x27dc3fb483b94ca 0x284e2ad89ac93ef 0x1ab250cc17b095d) (w 0x50435c4a23845e 0x53c4ba89b88d73 0x26e650787f692eb 0x1eac37481410e15)))) (q (q (q (w 0x8f41d245e58bca 0x283e15d85b0874b 0x28de3d481590dcd 0x290e17b895712d9) (w 0x1ed20c1c183095d 0x14143ce486190c2 0x54c36c4a638f36 0x1ae650586b90d76)) (q (w 0x12ba461c3ed1185 0x5b42574a0b885e 0x1b640ab869a82db 0x1ff40a7871894cf) (w 0x1de40a786fe94f3 0x198e502866294f7 0x13b234cc69914cd 0x26a242cc85911f6))) (q (q (w 0xa8247dc2e511f6 0x1894304834910f6 0x299e4a7845290f7 0x1bfa539c89d14e5) (w 0x27920f7c57d03de 0x226c201457d8856 0x156c0ea85f69137 0x139c0ff85810b0e)) (q (w 0x29fe536811301c6 0x29fa450c8a1080d 0x1bec26088911256 0x155c243848b08f2) (w 0x160427388908983 0x155c260842d14da 0x40e08186408983 0x264a37dc91f094d))))) (q (q (q (q (w 0x221c1dd49938012 0xde44c983968777 0x4d441f831c86f3 0x221e1948018863b) (w 0xb24c9c46512b9 0x1040934a7f809a 0x2a0e198802c9503 0x1eda542c28b05b1)) (q (w 0xcb43db4a878656 0x2a4630e8a4c9513 0x4b2549c04d1081 0x15844d6407580ea) (w 0x275c0ff8388952b 0x6bc2de813483ff 0x3040358134952f 0xc34379406b8126))) (q (q (w 0x53c38b813b02b2 0x47608e805e8127 0x148442184d50b85 0x188441780191533) (w 0x219c218884709e6 0x17c10d80450dca 0x34c06882ab00ca 0x2a6e3cf8785101e)) (q (w 0x2a6a54fc11700bd 0xa2c2d14a9b88c2 0x17c124811b09b2 0x2a6c41880650a6a) (w 0x2a6e08e8a9f01a2 0x2a6c54fc5091051 0x3e431787ed0042 0x1da4049813901ee)))) (q (q (q (w 0x1acc19b83330672 0x1b4c0ac86f302c2 0x4ec0a7871702be 0x1fb654f87688127) (w 0x124a54dc0c500bd 0x9c154458d8b1a 0x2a62550c80f00be 0x219c372862109e6)) (q (w 0x3242c2882f056a 0xfcc031805f0436 0x16342b588311542 0x2a6c093812508b6) (w 0xccc19c879f0fda 0x18bc3ed804101ee 0x24c05380ad0162 0x1bcc35983370f0a))) (q (q (w 0x5640b087170da6 0x4ec407814f02be 0x13622c6ca890127 0x23402e864b048a) (w 0x2a7a063c0c5018e 0x1a72372c7b70496 0x1b9402e80250192 0x203c0208a870ed2)) (q (w 0x1a7635986d30f6e 0x1b9616882cb09b1 0x1dc34e801d0c5d 0x94032462f8de6) (w 0x1b941aa831709b2 0x285c342469d8086 0x13640468317140e 0x1b9434e824500b2))))))) (q (q (q (q (q (q (w 0x1bcc4078043008a 0x1a8635084d88d3b 0x31c092831b062e 0x1acc31786f30d3a) (w 0x5240a681430da6 0x1edc09d858d0e2e 0x33403340c78126 0xc6c325858d824a)) (q (w 0x1a82317c23f0086 0x197a34ec62f011a 0x1a740688125004a 0x136232fc62f0dca) (w 0x1b9404681211102 0x1643ba84d88d3b 0x197c34e80d1004a 0x1acc379862f0dca))) (q (q (w 0xcb438b814d0286 0x31c04987b70276 0xd5402c80d08c5f 0x134232fc11b022e) (w 0x16bc26c44d1847e 0x46637283170232 0x3540978027144d 0x91426c808d01a2)) (q (w 0x1b9432f811906aa 0x50c35986f309a2 0x1edc09d880f029a 0x31e31780c70126) (w 0x31c08cc32d0e2d 0x462063c0930f6e 0x1edc06386d30292 0x1cc25640938126)))) (q (q (q (w 0xcac2848768818f 0x4ec0c188651052 0x4620c1c0930ff6 0x1b4c0c186b3028a) (w 0x21dc40783428233 0x60e04987fb0276 0x123c25641198232 0x210c50485768687)) (q (w 0xe140b644d18c42 0x24c3fd880f0912 0x56c35981470e2e 0x60c36981530de6) (w 0x1c5c50681190f6e 0x1acc04987fb028e 0x1edc0c186d302b6 0x3dc09340938232))) (q (q (w 0x19d42a941198082 0x136628688228307 0x22422a9c3710fb5 0x221422945af86da) (w 0x197e0de89d88c5f 0x24ba33ac1450d85 0x1a765158547114e 0x1a8612c80df0751)) (q (w 0x1152372c63f1481 0xa242d146f38772 0x1dd64a784548ed3 0x29fa3f6c3390309) (w 0x139c48d47fb8662 0x14941c4852709f6 0x219428f8a2e90cb 0x38c273824c90cb))))) (q (q (q (q (w 0x1162126ca6d08fa 0xb9a03ac0fb00ea 0x8920f8c1f903e2 0x96444d41f9883a) (w 0x123c0bc84aa844b 0x220612c82a290cf 0x296a442c4fd01c5 0x6c44d3489b89fa)) (q (w 0x42a497c4e91182 0x2c00384fb06da 0x158c0ff89d7001a 0x26b454a892f098e) (w 0x2c003862c898f 0x27ac2b189a7801a 0x14842c3858109fa 0x13f44d349d98856))) (q (q (w 0x27ae4ec84e90856 0x2764274842b134d 0x16942b082a8934f 0x2764273842b0b42) (w 0xaa64f589a70eda 0xde44d3c3391271 0xa242d1824d07da 0xda42b185850586)) (q (w 0x113421584e709f6 0xdcc10a89d90552 0x161414481ab10ca 0x276427382a90ac6) (w 0xf2c1fe42158856 0x852126c28d033e 0x1a343744215898e 0x1e42146c7ab0f26)))) (q (q (q (w 0x1fda154c6a5063a 0x51c44b42c38a16 0x51c41d4379812a 0x131e0a3894c87fb) (w 0x1c1a352c02100c9 0x166e2cd80550666 0x166c3d38327110d 0x21dc24484ac8b37)) (q (w 0x1e9e23084a08e0f 0xb6a41dc20b1505 0x2f216dc57f0516 0xcc400c457f803a) (w 0x180410982a08033 0x21de144898e90cb 0x16062c08a850b0d 0x223a443c4311029))) (q (q (w 0x10fc4c6488f82d6 0x263e1358891087f 0x19a211ac1a50469 0x10c42c44669838e) (w 0x1c1e0ba87068b13 0xc441d3851f0b11 0x16a188ca550ac6 0xbb422c40198032)) (q (w 0x1054319405b8a6e 0x19ec4b342ed8826 0x151c0b7451f8c3a 0x7cc13e88ea82df) (w 0x1ac06081c50026 0x283a060c0c30692 0xd1c1a282270456 0xeb41d785fe838b)))))) (q (q (q (q (q (w 0x14de1c28a2684fb 0x11e43f584f108a5 0x504346458988b6 0x30606083448c67) (w 0x23ae41384650ddd 0x2904202852f0e11 0x1e8415a878a93b3 0x281e29b84ac93d7)) (q (w 0x28263f580f10f39 0x140a2fec5fd0f55 0xb8a281c2010b3a 0x1676308868b0eba) (w 0x10123a6c8890e99 0x27f604c875d93fa 0x28365188895148d 0x86401e81fb03d1))) (q (q (w 0x101c1ed83c0807b 0xcac46d41fb880a 0xf060c084ae8433 0xce41edc4d90059) (w 0x24c42e855289b3 0x208a46dc4d90e2e 0x7c01e48238a0a 0xcd411e85270a4a)) (q (w 0x208c41483db003f 0x20bc2188522807b 0xaac15982b50da6 0x28c2a946d3901e) (w 0x20c42f4882e8aa7 0x20ba369c2b50da6 0xd22407c2b50712 0x1b4e0498a4d0da6)))) (q (q (q (w 0x18dc1b881fb0fb5 0x236c09a80e9093e 0x1d1c3e38837114a 0x136438b85530126) (w 0x181c54b85b08fb7 0x6341a2829f05e6 0x1b4c10d8227101e 0x154c3ed861d06b6)) (q (w 0x1f1c02580490fba 0x1c5c0498747101a 0xcd43c2882909b2 0x1e7c26c871714fe) (w 0xf601e86b31046 0xf6a049ca07095d 0xf601e87b70656 0x273226cc0770c71))) (q (q (w 0x5c4023455382e2 0x3541c68922808f 0x45408e438d81a2 0x4764ca8402822b) (w 0x1b2c38581470bf9 0x1a9c3fc45fd8c16 0x18e63fd86fe8c17 0x1064359c0990809)) (q (w 0x12661fc84988833 0x24a369c74d12d9 0xe1444840938856 0x1c5e21584af095a) (w 0x12923a3c4170941 0xf0c44c474d882e 0x13140c9436186c2 0x15741e4853c8327))))) (q (q (q (q (w 0x131648585e48787 0xd521eec3b307b9 0x1a8a3c2c24505a2 0x1a643708703027e) (w 0x14e62ab85388d33 0x1ada0bec17d0f09 0x12044cb46b786ca 0x4660b281188903)) (q (w 0xd820bfc17f128d 0x10ac4b4436186ce 0x1e16215892486cf 0x19a20c5c18b0be9) (w 0x13ec2d244bb8976 0x936147824c8beb 0x2a6a334c3ff13b1 0xb3c188479f82e2))) (q (q (w 0xb4416580068623 0x1f1e50084028f6f 0x24623edc4171091 0x1bfa3eec5a3074e) (w 0x21fc3a3480d9202 0x1c0c3858345101f 0x2d618c80b49047 0xc660aa884d0d95)) (q (w 0x4ba365c0890d01 0xde0868109006e 0x42636082bf0f41 0x1c62086ca790f71) (w 0x27ac3b7480d901a 0x1ed415a882a9053 0xfd42b6482f8f06 0xbc10086488adb)))) (q (q (q (w 0x20c615a8a468403 0x23da426c2f907f9 0xc243d148db8156 0x1b6a37bc6f70dbe) (w 0xdc09446db8abe 0x11de17c8476806f 0x18c03081710035 0x1ed428387b08037)) (q (w 0x1dfc051871080c3 0x24062188a4491ef 0x100a0e4c3f30391 0x10d420749198766) (w 0x1b5611b86d49247 0x5a6010816901a5 0x249603f807d10e9 0x157c04489bf0a79))) (q (q (w 0x3449d810a928f 0x2c3408007140a 0x7dc2d8410b928e 0xd140e18595096e) (w 0x7b40c544b7868e 0xd617282e3006a 0xda213cc37d04f1 0x17f21bec4930bea)) (q (w 0x8453746818656 0x251e4f48a029277 0xb237dc57d0df5 0x265619a89698a1a) (w 0x96442c49978e26 0x26fe2838a2290b3 0xbdc46485070de1 0x141c40149cd8e66)))))))) (q (q (q (q (q (q (q (w 0x122c243889113da 0xd340708a66890f 0x1f9c37687d50d9a 0x253c1a649d98e22) (w 0x1f643f586d10b12 0x276428387150de2 0x10fc29b836b02da 0xd8c23c848f08b6)) (q (w 0xcd43c1434d890e 0x162432685df1342 0x20d423c848f09e2 0x1f641c284af0276) (w 0x1b322c4c48706d6 0xcc43f9494f9292 0x1e5c11d87ec93d7 0xe1c2938a59005a))) (q (q (w 0x123c38b842b1122 0xce438a423b817e 0x8ee11d88350b12 0x202c2c4888f0e29) (w 0xd1c17b89ea8b13 0xb4229864d0c4a 0x207c40d893301c2 0x149c4f0821b14b2)) (q (w 0x6040b58891070e 0x162438b842b0276 0x123c22d823b129e 0xe1e288823b88f2) (w 0x16261c38589129d 0x26844e6832f0efd 0x193431285df068e 0x18407089bf08a6)))) (q (q (q (w 0x1b3453b89890e22 0x141c3f386ed0faa 0x11e4247845b0b12 0x12bc09d836b069a) (w 0xe1c2438363070a 0x141c19c89d8869b 0xd3411d80bf106a 0x116c1c3848706d6)) (q (w 0x209211dc479091e 0xd363d9878111fa 0x1e4407082d30dbd 0x13f448940e194ba) (w 0xd8e271889085a7 0x148a1c3c557127d 0x106c28f44878882 0x243447f89148b13))) (q (q (w 0x1a7a3cbc66f0c22 0x1dda3f6c7710296 0x50437845798af2 0x10443d348fd8e2a) (w 0x1da6145876891ff 0xd1425182790941 0x174430e8653068e 0x9e617b85d9106e)) (q (w 0x198a2e8c11306d1 0x20541c38a6d0512 0x12440f34289805e 0x12462e9858483cf) (w 0x174e3bc83a90e15 0x247a331c489124d 0x804144443f887e 0x2054495838a8403))))) (q (q (q (q (w 0x1c52144c557110e 0xe2e3da86b10296 0x19d23f6c7ed0dfd 0x19d63d786a30e0e) (w 0x52c34b86ab0e0d 0x1a6442b8675028e 0x1aae2a389148ceb 0x1b3a443c0ad0271)) (q (w 0x24563eb8713098e 0x1f72365c89d0d95 0xdd452c47dd8aae 0x249e19a889d805a) (w 0x20fa4c4c33511b1 0x1baa41cca471072 0x1bae3d7870f0282 0x1ae42f2817f0d31))) (q (q (w 0x1c3e19486eb8dd6 0xc923d7c5050ddd 0xc9632088a50c4a 0x145e28b851d1471) (w 0x14f2112c3b90449 0x291a328c8550ca2 0x8bc3d9487f90fe 0x2814473422f8d5e)) (q (w 0x13a41f349bf8322 0x13a604a883e87cf 0x1bba484c1651211 0xc6c006439d873a) (w 0xce438c49cd862e 0x141441245998b32 0x4d402581ae93b3 0x251e0bc894693d7)))) (q (q (q (w 0x12ba01ec3310079 0x31c25749ed8a6e 0x281e09180da818f 0x114a01ec03d07b5) (w 0x106c35943db9176 0x1ace44f84048837 0x1964233827d0949 0x293417c86231126)) (q (w 0x8c61188a4c88cf 0x1e124b7c18112dd 0x283e1af878589f6 0x1d5619483350ea9) (w 0xa1250bc371129d 0x13cc32685250c4a 0x11944ed80e708a6 0x8ec253428585f2))) (q (q (w 0x8041b188c093b7 0x288e1b886cc86c7 0x1b3a513c48f0955 0x1f7401e4a2b8a1a) (w 0x1d8e02287628fbb 0x89246ec8dd0079 0xcb438942258132 0x122c27d85a8945f)) (q (w 0x16a604a8a168917 0x255250bc47908b1 0xc9c3cd49558766 0x150e2a1803c9473) (w 0x95617d825505c9 0xb1a17dc8750079 0x109c03642c78b52 0x16a628287b480db)))))) (q (q (q (q (q (w 0x8f406348758f66 0x7fc50989be818f 0x290636a802c9427 0x2916356814b0f61) (w 0x1a5e34d81470d2d 0x1a5c0ad814b0d75 0x1a5e07887448297 0x70c12c82ad0069)) (q (w 0x1c4619c8710806b 0xf21e6c3cd0079 0x156c01e425f84be 0x157e2af803c8ab7) (w 0xf229dc53b0079 0x150401e453d8a7a 0x15a629485688a83 0x6c2132c2650079))) (q (q (w 0x155c01e41b18a52 0x15762ae803c8aaf 0xf521e4c3c90079 0x14a41eb43d58a52) (w 0xf461e8803c87af 0xf2134c52904d1 0x98c01e45598ab2 0x1d16294890e84c7)) (q (w 0xf2324c6490079 0x277c01e46b78d6e 0xf161e2803c921f 0xf249ac9350079) (w 0x18f401e49df945a 0x23e647c803c8c7b 0xf2479c8f30079 0x14a42b541d383a6)))) (q (q (q (w 0x22e645c803c8ad7 0xf2393c7270079 0x14a42b346198c32 0x287e50f803c8acf) (w 0xf2516ca5f0079 0x267c01e48cf919e 0xbe017803c933f 0xf240ac8150079)) (q (w 0x81401e4217842e 0x12062948480840b 0xf2294c529115d 0x17dc01e48af933a) (w 0x14e629c803c8bef 0xf2460c8c10079 0x29cc01e44c18982 0x16e02d803c933b))) (q (q (w 0xf21e1c3c30079 0x249401e43e187c2 0x2d605a803c924b 0xf236dc6db0079) (w 0x42c01e4387870e 0x79e0f3803c8217 0xf2144c2890079 0x80401e46518ca2)) (q (w 0x1246248803c8403 0xf2461c8c30079 0x284c01e436386c6 0xf62d9803c9427) (w 0x1e72135c43f04d5 0x1194229443f90c2 0xeec276445381ce 0x13b63008a308777))))) (q (q (q (q (w 0x13ec2b245b38c3a 0x6a60d485a50b46 0x15963f084170fdd 0x1e0a1fbc3f70fd1) (w 0x62252dc7810a0a 0x6262d885ed002e 0x297637781430e25 0x9b618f826d0589)) (q (w 0x26964a683b91349 0x1a7a52fc1430a7d 0x27041aa4a6d931e 0x176090805c94e7) (w 0x4860a4815f0e39 0x1b740a9813d0e39 0x4843bc848f027b 0x29b43bc4a798d7e))) (q (q (w 0x1df40ac815714db 0x50c09f8a6c94ff 0x29fc3b8853f0efa 0x1de253fca7914db) (w 0x29fc36e848f0e3e 0x45608a88868e3f 0x4e402f8041015d 0x9c08a80f5150b)) (q (w 0x29ba08ac77d0926 0x29cc16582c513a2 0x45453d8771063e 0x123c38f869f004e) (w 0x29e453f86dd0926 0x29ba08ac13b0efa 0x9b416289d1019a 0x1dc418f8a730596)))) (q (q (q (w 0x263c08a813b14f6 0x75416d426d8efa 0x2bc0b480d10b46 0x10407a81170236) (w 0xcb4032805f150a 0x15542cb85ba8237 0x46c010802501ea 0x46e08a813b04da)) (q (w 0x46e08d8a6d0db9 0x4f608d813d0d7d 0x57c3bc818710cd 0x46c35f832d0ee2) (w 0xd0c3bc415f827a 0x4f40af86ff0292 0x46e09d811b0d7e 0x1afc3bc89450955))) (q (q (w 0x1df437f8145029a 0x46c34f81150276 0x22d435f4115865a 0x1dc40b0815b0ef2) (w 0x1a7c2c5813b022a 0x55c38e41158236 0x1a7c08a86dd027e 0x297c3bc41158236)) (q (w 0x61c09d84af0dba 0x4ec0c384ae8237 0x1dc40ac8779027b 0x12a208dc6dd0236) (w 0x1dc20adc95f140e 0x3440578a7b1382 0x29ec3b8415f8276 0x23408b89d1150a))))))) (q (q (q (q (q (q (w 0x114020815b02be 0x4ec3be805f00ca 0x221c391415b8236 0x2bc069808b022e) (w 0x46c02081870276 0x34c3638a7a81a7 0x1df402182c50ee2 0x34e530815b0236)) (q (w 0x45e3be86c70235 0xa3c2dd81fd00c5 0xb220adc8550a7a 0x1e1c22789a9010e) (w 0x26d40ad856b0b0a 0x10422d84830eee 0x2bc05380190232 0x32c06480c50162))) (q (q (w 0x29ec07a81390122 0xbc43b2830f0ee2 0x4543c4813b0efa 0x9401080270236) (w 0x21e08b877901a6 0x4e406288d1015d 0x8408d813b01ea 0x29ca010c08701a6)) (q (w 0x8453d87710192 0x34c043813b022e 0xb1411f8062815f 0x29ec3b8818701aa) (w 0x4ec05781170042 0x10c162838c818b 0x4ec3be80c5008a 0x8453d87710236)))) (q (q (q (w 0xd52057c0af022e 0x4ec04680cd13a2 0xb141aa40c58236 0x2bc097804300b2) (w 0x8453d8771018a 0x4ec0698117010e 0x21e4a180218236 0x1dc40b084ad0ef1)) (q (w 0x8434f813b010e 0x1de453b8488810f 0x1df43b887ed02c2 0x21c010869f0236) (w 0x1de40a6853e815f 0x314246896e818b 0x46c3be8087015e 0xf2010c0210d3e))) (q (q (w 0x4843bc403d8882 0x8601086bf027a 0x21e0c38179095d 0x12b2057c0210e81) (w 0x123450140c582f6 0x2ba062c17b018a 0x1bfc31c876f0c8a 0x1e243bb84af02ce)) (q (w 0x1a7c22d848f08f6 0x129a043c187010e 0x286404340af830e 0x1d42043c187015e) (w 0x141c3c140af8cd6 0x123c25340c98efe 0x86c27984768197 0xcc408980e30ede))))) (q (q (q (q (w 0x12242878751010e 0x32c3c484a708b6 0x1df40bd81750ee2 0x3243bf81870042) (w 0x15ea065c187095e 0x32c0c3877d06da 0x1df438380868197 0x11f427e8a1a810f)) (q (w 0x25a43d940d3834e 0x13f4069862881c7 0x3d6191856681a7 0x1e2c36f81590f25) (w 0x456286897a8227 0x221424941178f66 0x3d607a889b034e 0xb208cc8ab1271))) (q (q (w 0x244c1be411b8466 0x3d40f381a70232 0x1c0207ac4fd0646 0x1e443c9878f0962) (w 0x46614a80190dbe 0x15ca090c5dd0519 0x125209cc2b51392 0x34c2d083f90742)) (q (w 0x13f43ad81fd0b4a 0x4f611d80f581ea 0x4f40d382d31121 0x3d627e862901ea) (w 0xa7209ec4f70b29 0x24420adc29f151e 0x4ec38b87f50672 0x854462843082bf)))) (q (q (q (w 0xad4159881d0d9a 0xcf40af41699006 0x69e19a877e82bf 0x1d743cc416982d2) (w 0x26436a86a914aa 0x14e419a877f01ea 0x1b343ea83eb02d2 0x1cc21884270ba2)) (q (w 0x25a425a8803118a 0x1ce40b82150822 0x287a0b4c0950e21 0x5a414f8a31049e) (w 0x1e6440b8969096a 0x128422d8a55034e 0x187431186010cb2 0x57c10a84110692))) (q (q (w 0x8cc11b86a90436 0x25a412087b100e6 0xacc0d34169902e 0x25a414982410f62) (w 0x1f4437941a7902e 0x1f544ce87990642 0x10f452a848b0fce 0x24ac2be842d086e)) (q (w 0x18743fa88830476 0x200c0d3834902d2 0x158c10d815f042a 0x1cc11982370d52) (w 0x25a414982410f62 0xc842d3415f902e 0x1e643f3858f0dda 0xc443fa84fb0722)))))) (q (q (q (q (q (w 0x1b3422084430862 0x8cc354856302be 0x1044039821b046e 0x200c12082150f62) (w 0x1ce40b89690526 0x57e16582d10015 0x3a0b4c1dd01b5 0x135c01641a78a1a)) (q (w 0x5560aa870a83fb 0x9b61dc88bf0591 0x267a146ca170989 0x23cc46e88af00f2) (w 0x1e04285877e851f 0x237402d8618853b 0xa7202dc77d051e 0x1df41e6894b06de))) (q (q (w 0x41c1b981d2858b 0x24d43be828f058a 0xdc425a405b80b6 0xa0c134405b80b6) (w 0x7462a381d0820f 0x26fa0e9c3890889 0x8cc29189ad0516 0x24bc2c04233846e)) (q (w 0xb1616e87fc8517 0x1b3a169c2b50689 0xb6e15986d10a0a 0x141441385170fed) (w 0xc3e2a388ec85bb 0xc4637b89210f75 0x14621b7c80f05a5 0x201a1d0c2b5082e)))) (q (q (q (w 0xf36215880b0a0a 0x24b439b442b931e 0x100c4538576886f 0x20fc07887748887) (w 0xb0e16187f4888b 0x113e01c803b024d 0x1e6c37782f70411 0x17aa23bc9690f66)) (q (w 0x2a02245c02d12d2 0xcbc154448d82e2 0xaa609a80dd091a 0xaa409d844f0dd5) (w 0xca420386410bbe 0x12560a787b48553 0x26d41d982a904c1 0x129a130c3d307e2))) (q (q (w 0xb2154c9b50d7a 0x228433b43e987d2 0xecc19a8055005a 0xd1a254c32910ae) (w 0xcbc25442218442 0x2441ca82610552 0x1ec00e80b9132e 0x25a400740b9881a)) (q (w 0x7405c833504c3 0x1f7c41940b980f6 0xc4437b878a8553 0x2e403d857e8623) (w 0x12a620b875e8173 0x49a05cc40d0171 0x247c35e412782e6 0x5ac53b84af095a))))) (q (q (q (q (w 0x12ae1e6807b0176 0x102605c84091261 0x2e4204801d0955 0x2e2204c0b9066e) (w 0x115c4da44ab866e 0x1ec00e80ba88af 0xf4a05dc40d0956 0x11521b2c3650722)) (q (w 0x1f84374879301ce 0x209423184a881cf 0x23844b487e90dde 0x12d44d688d888ab) (w 0x4dc22784550922 0xfc41f783330672 0x1d4c1eb83d3072e 0x12ac00c84090766))) (q (q (w 0x2ec058836508ae 0x98209bc07b0172 0x4dc1ca83d78672 0x2e403d80bb015a) (w 0x10342038018815b 0x2e209bc3b30122 0x7600e807b07ae 0x28da1ebc33911b1)) (q (w 0x22ec0738969073a 0xcb4199863b0226 0xfc42278339026e 0x2c41ca83d3136a) (w 0x1ec1d9801d0176 0x2b409d84090172 0xcac41a401d8956 0xca400180bd06e2)))) (q (q (q (w 0x2c0b4895a80f7 0xc5c18d850302be 0xda40478125024e 0xe4c01c807b06d6) (w 0x2f405b81730076 0x102c1e683290006 0xe1948003017a 0x251a005c3cd0bcd)) (q (w 0x143c354407b879a 0xca400380bd06e2 0x672056c3cd0596 0xb4056857f0166) (w 0x2b600183290656 0x2242058c3cd06d1 0xf3442340b7879a 0x2ee1e6847c8173))) (q (q (w 0x257a05ec3cd1255 0xf344f740e7879a 0x361e6800c8227 0x2752003c3cd000d) (w 0xf342134127879a 0x5a61e68474826f 0x10c21b4c3cd0905 0xf3447a4393879a)) (q (w 0xf4e1e68492873b 0xa9a1f7c3cd1131 0xf344cf42a7879a 0x85e1e682168813) (w 0x1b1a0d9c3cd0365 0xf3439e440b879a 0x10961e68424881b 0x23a2213c3cd13c9))))))))) (q (q (q (q (q (q (q (q (w 0xf341a84431879a 0x113e1e6891e86a3 0x122222ac3cd0ecd 0xf340d54457879a) (w 0x11d61e685f68357 0x14da23ec3cd0e0d 0xf345014483879a 0x5fe1e6817e8913)) (q (w 0xe32248c3cd111d 0xf340e6438d879a 0x6461e68190839b 0x2402249c3cd0f6d) (w 0xf3437d44a9879a 0xdf61e6837c8957 0x42a0e4c3cd0391 0xf34144410b879a))) (q (q (w 0x12c61e689ec8513 0x2732262c3cd137d 0xf3433144f7879a 0xd8e1e683628a07) (w 0x284a135c3cd04d5 0xf3448e4537879a 0x15561e685ae8a7f 0x312036c3cd00d9)) (q (w 0xf3451940c5879a 0x57e1e6815e8ad7 0x8ca147c3cd051d 0x151429e4233879a) (w 0x5040518a42879b 0x15ee1d982fa8283 0x25a22bfc32b12d1 0xce438245818662)))) (q (q (q (w 0x19cc31f80f30146 0xd5c1ac82590a62 0x131c170883c86af 0xd121acc2b314ca) (w 0x1efc0a789a105c2 0x50441e86e308fa 0xb863d283590d8a 0x1f2c0a7897703a5)) (q (w 0x28b43df83f5146a 0x13742438a9d0a46 0xb8415582b50f92 0x177c30483590d8a) (w 0x28c07986410c4a 0xffc1ab81150e0a 0x25a43c6857f0f4a 0xdc43de40f38b02))) (q (q (w 0x3ec09440f381e6 0x3cc3e141d386d2 0x1f0428587c281e7 0x14143e140f381e6) (w 0xf82079c0f30f8a 0x155425342e18792 0xf8647f89c486af 0x1f0a1fac44f094d)) (q (w 0x1dcc19a87570a1a 0xdb405840f381e6 0x121e4ab813487ff 0x15dc2ba854b0975) (w 0x14c64a98134898f 0x1b0c35181450e05 0x11744d141458296 0x1a3222ec0f308be))))) (q (q (q (q (w 0x25a4413415382a6 0x594186445f840e 0x85e10b882c82cb 0xc3622d82010b9d) (w 0xb9229dc5450a75 0x8843da454b85e2 0x16061b882928443 0xcac3da843f07f9)) (q (w 0x248c41745a18e2a 0x18744d086330fb2 0x1d3c30a860f0b7a 0x1b4419587b511fa) (w 0x1fc03b80dd0b42 0x3ec37881010e2a 0x1e0c082879d04b2 0x16864d087d880ef))) (q (q (w 0x3742d3c20d0a35 0x23f4082843f0f3a 0xb407d81010f6a 0x1fe413586b08b5f) (w 0x1c543ac8143027e 0x10fc16945bb8de2 0x2494195882b0f6a 0xcd43c180fb020a)) (q (w 0x164427782e68ba3 0x18742e8882d0606 0x176441b86110d16 0x1f642a287831342) (w 0x23642c0853d066a 0x1fc03e80dd1042 0x4143ce81010e2a 0x1da03ec0fb0de2)))) (q (q (q (w 0x13fc4d04077866a 0x1e0c3ec82590146 0xb42d7832906e2 0x40438a80dd00ee) (w 0x1f414981050f3a 0x1de08080fb0b76 0xd1c1a281c300dd 0x1fe2037c6250b7e)) (q (w 0x1c542dd814908f6 0x14f41fc853e80fb 0x11644a5840900f2 0x2362080c3d100ee) (w 0xd643da81058656 0x197430485df0c4a 0x70c1eb87148387 0x116c36886a70942))) (q (q (w 0x1e741e8807708b2 0x70e3c181010fb2 0x9f607989eb04f9 0x26441b4836d0525) (w 0x16121acc7151342 0x1ed416a82890932 0x1d0c378899104f2 0x1fe43ce845b1012)) (q (w 0x1ed2204c0f30726 0x36c15582d5148e 0x22c0b8882d004e 0x1874204890b06d2) (w 0xe4c3ce8459106e 0xd641e880771296 0x1dc22c81010fb2 0xbe425b449987a2)))))) (q (q (q (q (q (w 0x20b427184a90f6a 0x1a2c485836913d6 0x19544c886250bbe 0x1d0c251887d0cba) (w 0x1c543ce845b1012 0xd6c0cc44b781e6 0x13bc27a87b51282 0x104c13f84a90c56)) (q (w 0xda4250882d09c6 0x1a2c30e86531216 0x176441b84090c22 0x12dc1d78359075a) (w 0x126435888210526 0x70c1eb87150146 0x252c40487430ff2 0xf4403b845908b6))) (q (q (w 0x1e0c08087d90f3a 0x14f20e1c0f30ade 0x1764127868b1366 0xc0c051896d0da6) (w 0xcb453b82d884ff 0x14f42c2893f04be 0xcb419c822084bf 0x15142c986930c4a)) (q (w 0x9fc38a816d04be 0x113c378882d0606 0x70c23d8a17017a 0x1dc22c845b1296) (w 0x4043ec879d07a2 0x9c459416d8f06 0x5340a786b10f6a 0x1b443fc83930116)))) (q (q (q (w 0x16ec03e836908f6 0x5b409d83d70e2a 0xf4403b84591296 0x1e4434853c82db) (w 0x22c0bb855301b6 0x29bc27240db804e 0x5dc16582d10c4e 0x8862b6853c8387)) (q (w 0xc5c1aa823911b1 0x70c1c680790442 0x5dc045802701b6 0x1e634a8746804f) (w 0x1c54051845b00fa 0x53434a83b080fb 0x1f436880270d62 0x252c485847f06d2))) (q (q (w 0xf4403b845908b6 0x1f6438a80a31056 0x9e080886b0ff2 0x25b403ec8510e8d) (w 0x1fe401386f10b76 0xf4403b845908b6 0x1c54051882b0f3a 0x20b2013c1010fb2)) (q (w 0x285c37885bb04fe 0x1c543ce845b08f6 0xbe4485882c81b7 0x1ed40a7836f087e) (w 0x1c5406d87f9004e 0xf4403b845908b6 0x20ac08087d90f3a 0x26243c1816d07ae))))) (q (q (q (q (w 0xfe415384b4804f 0xf442a184590a7a 0x14004802704ca 0x214c2ba402780ee) (w 0x16ec36940db907a 0x232c1ce41018de2 0x1dc04080050012 0x242c2f7843e800b)) (q (w 0x5de286882082db 0x1c520e1c36d06d1 0x11643ce81c30202 0x26243c187150146) (w 0x20bc24341018fb2 0x5b414689910f6a 0x20b448582350bde 0xce438a80a30202))) (q (q (w 0x41c1348177005a 0x93c14989890f06 0x1f64013808100ee 0xa9c1494005800a) (w 0xcc43ce40818796 0xdb41b484d88203 0x51c50641078526 0xa1c134416d812a)) (q (w 0x5b2002c027000a 0x22c368816d8566 0x9c3da81070106 0x141eb87150f3a) (w 0x204485882d052a 0x1646c832b00ee 0x18541b885bd0b41 0xcac3da874f0526)))) (q (q (q (w 0x1437885bb1322 0x9c12c83d70e2a 0x1e0a002c8d90f3a 0x236419880051312) (w 0x17ec444874e800b 0x1de2d9868c804f 0x54a040c9731059 0x12c425640838566)) (q (w 0xf5c5498714820f 0x54e08381790d62 0x168c50482f107f9 0x1b442478557062a) (w 0x5de0bd87b502ea 0x70e3ce8a091099 0xb40bb882d0662 0x140a98783009a))) (q (q (w 0x5d436883d70e2a 0x5e4358817b0f6a 0x2a4c0d1404d820e 0x5d41eb8715009a) (w 0x41c0bc86b102f6 0xbc417c8216809b 0x5e43fd86b082ef 0xf5c38a81070347)) (q (w 0x15144d58574842f 0x123c421882b0b46 0x20b42ed82f102ee 0x28240e184e907fa) (w 0x1e0c15982170f3a 0x1b443da804d02a6 0x41c09d817502f6 0xf5c38a80050fd6))))))) (q (q (q (q (q (q (w 0x12bc22a84ac809b 0x7440d9882a820f 0x54c3c1848f105a 0x1f641dc847d0da2) (w 0x143f5804d020e 0x28244fc4107895a 0x1ed415981a30f3a 0x41c09d86d102f6)) (q (w 0x54c3c1847d058e 0x141eb8715009a 0x22ec37987ea809b 0x13427881350bb2) (w 0x41e1eb8715000a 0x1e7419588611219 0x1c5402684f10662 0x1764308800507ae))) (q (q (w 0x1402684f1026a 0x1f6424b83d70e2a 0x9b43ec4107820e 0x11942578411085e) (w 0x4fc358842b105a 0x1fac083813b0eb2 0x1c5402684f10de2 0x129a083c00507ae)) (q (w 0xb1c1b8823b085e 0x1c5408380a30fb2 0x2554415413f87ae 0x119412c88590776) (w 0x2443f5882d0202 0xfa409f80a30fb2 0x41c002804d0de2 0x10bc4c683d70e2a)))) (q (q (q (w 0x41c05182c70fb2 0x121a026c3d70e2a 0x1ed43c1882f0146 0x261c127857a8203) (w 0xbc4208879d05ca 0x155c0178201062a 0x116c42d8461105a 0x227c2ec86110fd6)) (q (w 0x27c412e41078bb6 0xbec13981bd0766 0x7ac12783450692 0x139452583a90f6a) (w 0x205422682ab05aa 0x28c4048743070e 0x20dc30e85db0c0a 0x104430580811342))) (q (q (w 0x22ec32981070942 0x1fac4d085d9106e 0x25fa040c7d90ff2 0x41e3c187b5029e) (w 0x1e9c13a837f08b9 0x194c2ba85770942 0x25f42ed88371086 0x16d209fc13512d6)) (q (w 0x3cc2db415381e6 0x68e079847282ef 0xd720e8c0f30be5 0x3cc31541eb81e6) (w 0x88607985fe842f 0x127a12fc0f30b55 0x3cc27c426581e6 0x9b60798a8a84d3))))) (q (q (q (q (w 0x26a139c0f31519 0x3cc0c6409b81e6 0x6be07981ae831b 0x302000c0f30001) (w 0x3cc17640c181e6 0x9fe079855084eb 0x27aa13cc0f304f1 0x3cc233428781e6)) (q (w 0x1974512853c81e7 0xcc400f428d8a8a 0xb660988318803f 0xa070c13101c1) (w 0xb640aa40038012 0x556098870e8013 0xb6605188a11341 0xbb640688230e31))) (q (q (w 0xc0e46380a314b5 0x1ecc3cd88311049 0x1c4a18cc8270f02 0x18a1acc9690916) (w 0xad44ff435b8276 0xe1e4378a4c86bb 0x51c3fc840b0da1 0x1c5447e838b029e)) (q (w 0x14c1a3438b8f6a 0xe361dc844480a7 0xa541b880190146 0xeb61b88054873b) (w 0x16521d8c0490135 0x12821ddc30103e2 0x229432c840310c6 0x21ebc61d0c46)))) (q (q (q (w 0xc4061806b0026 0x126c19c86808003 0xcb40fe4013817e 0x26e40a480130063) (w 0x126c0098969017e 0xc619580308027 0xc6018814d0d5d 0xb2035c32b12d2)) (q (w 0x215a0a6c2e3041e 0x25a435743e98672 0xfa624d806b07d2 0x215c1f48161022d) (w 0x18c208bc49b00d6 0x29c0b2416186ea 0x59624a8714814f 0x4be0218323025d))) (q (q (w 0x25f2037c1f700dd 0x9640fbc2b9012a 0x243443682d28647 0xc841e981a887d3) (w 0x87610e88408643 0xcac016850f1445 0xdc43fa40138026 0x1daa1fcc02d0a1e)) (q (w 0xfe2204c3550c96 0x1ec00983f98656 0x92c08884888027 0x244a882190eb2) (w 0x26196813b0026 0x240ae80c502a1 0x4ec5058009865a 0x2cc001819a8027)))))) (q (q (q (q (q (w 0xc02e80d08007 0x5f401282d111b6 0xe09d8009048a 0xdc02ec0cd00c9) (w 0x4bc00640c586aa 0xd5416580c50116 0xc6c39740d1863e 0x1c40624111862e)) (q (w 0xb2c397812f8086 0xc068811106aa 0x184a068c13b0012 0x19841aa82cb025e) (w 0xb3418d812e82a3 0x54423084090596 0x4ec004801301a2 0x982068c45b0006))) (q (q (w 0x24249812f8656 0x6720a8c0fd01f6 0x3f40a8815d9276 0x4ec1aa80d101f6) (w 0x17434240d18012 0x4ec004835501a2 0x1c097405d88b6 0xc6c00584f7000f)) (q (w 0xc02e800b862e 0xa8c195814c80bb 0x1a4c09986090b7e 0x8412c89a911f6) (w 0x83c47140d18652 0x2e001800a825f 0xb2c001815f000d 0x2409d800b06aa)))) (q (q (q (w 0x57407e858c800f 0xd5400480070086 0x273a003c13b0016 0x2ac04581d30866) (w 0x4ec004800b000e 0x1fc067840e800f 0x34021890300ce 0x6a005c0ab0116)) (q (w 0x154c1f680b1008a 0x262a006c037081e 0x3600680b9019e 0x334062812300cd) (w 0xd54165800b001a 0xd54165800b015a 0x1c001813b0012 0xcac109802c8017))) (q (q (w 0x3c412c88b7001b 0x6c00e88ce8037 0x171450283290122 0x243429d83b68037) (w 0x193444185bf0d12 0x17140788a0508a2 0x204c0688540806f 0xecc20784350ada)) (q (w 0x1714166801b006e 0x198442a8111140a 0xc5c18d85d709ee 0x1c00582f1063e) (w 0x24194802100ba 0xe19380030026 0x1c2003c0b31309 0x236c06a80590906))))) (q (q (q (q (w 0x492005c08d0156 0x2c0cf80410076 0x1e165808d000e 0x1c005c5090c4d) (w 0x8e4016813b0012 0xc5c00540078006 0xc11c802d000e 0x4c0a183f88007)) (q (w 0xb42868a5c800f 0xc00386e90656 0xcac0fe40038026 0x14b2001c003000f) (w 0x2412004c18f03b2 0xc195802d00d6 0x65439340038026 0xcb4001400b832e))) (q (q (w 0x4e48887f48007 0x6e2fe807b0d71 0xde35c826b0d31 0xce4016837114b1) (w 0x18c0eb802a80b3 0x134318402b80be 0x1760df85e2809b 0x17e0a2847d0d31)) (q (w 0x4ec0a28a0b10ad 0x7c01640678006 0x141c287838b00d7 0x164223801300ce) (w 0x258400940718006 0x164038842f0006 0x8f4282838a80f7 0x4ec03d80630d0e)))) (q (q (q (w 0x10cc21480b1008a 0x1c421785e500ce 0x19c00d80590006 0x82001c0590006) (w 0xa00dc02d066a 0x1414343400386e2 0x2e0cf800a8043 0x86c11185271041)) (q (w 0x1a1c19c889c808b 0xbac32840598936 0x240c190845b0226 0x14d43cf8a49091a) (w 0x296446c836d0b5a 0xb4001859b0276 0x1fa400e80910082 0x3c07b89090672))) (q (q (w 0x1a1c19b833300b2 0x1ecc4fb81590dde 0x3c1ca849b1372 0x56437780a700b2) (w 0x1ecc34389b913ee 0x91408f40418936 0x10418d83171492 0xc5c18d8a49004a)) (q (w 0x92c46c40258082 0xb2c02cc3550472 0x5f409d80431492 0x162031c041004a) (w 0x16602080250276 0x292411f806306b5 0x940be80590596 0x52451740258082)))))))) (q (q (q (q (q (q (q (w 0xc402080250d9e 0xcb452e40258082 0x148a012c041004a 0x1f5c20b882505aa) (w 0xc62088a5906e2 0x292202cca5911c5 0x162031c0f5016a 0x3c44bf406786e2)) (q (w 0x1f5c01283270f36 0x1c4c194878100ce 0x2852038c7e9065a 0x217414d85d90a2a) (w 0x20844138a390146 0xc3429188150a8a 0x105c41282d50b0a 0x1e0401280710822))) (q (q (w 0x1f5c19687130652 0x1c602c87e900ce 0x176422d87970b9d 0x1e6c42e80f113e2) (w 0x1fa403883b9064e 0x19c3eb80a3004a 0xcb438983290f02 0xba409782a280e3)) (q (w 0x17642ed86110c0a 0x1f5c05180251342 0x964196871300ce 0x1ee19487810f36) (w 0xeac2b482410a01 0x16942d1808f0406 0xc7c2cb81290256 0x37406f86ef02e6)))) (q (q (q (w 0x1e6c196871300f6 0x1d1c17f805c80f7 0x194c48682550546 0x176c41b86110c0a) (w 0x37c2fd86a10bb2 0x1ec22d84850dde 0xcf401288050e7e 0x19c3eb80a3017e)) (q (w 0x964038832d0e26 0x1ee19487810f36 0xa8c3a382fd00b9 0x1814329890d0776) (w 0x176c41b86110d16 0x28c4d083a90bb2 0x4f40f5405d84b2 0xb042f1860d0602))) (q (q (w 0x1fc13b827a80ff 0x6fc209841500ff 0x28c415187470942 0x20dc34586050ca6) (w 0x23612c85d90bb6 0xed42a684130239 0x3600682a2814f 0x1054250865d0c12)) (q (w 0x19c3eb80a3004a 0xcb438983290f02 0x5c13e827e8157 0x196415184a30426) (w 0x2b634986910c12 0xcac46c8a3b1271 0x6c4412807f0376 0x3b404680ad0156))))) (q (q (q (q (w 0xcf405f805d01d2 0x96403d8827014e 0x19c3eb80a30f36 0xca43c0832d0e26) (w 0x1fe39f8805004a 0x664151801702a5 0x26a432e83010c12 0x1fc3a382b7055e)) (q (w 0x3a4076808d015a 0x29c19e80bf00ba 0x1e6c12c807b104e 0x1c4c03387d70146) (w 0x941948781065a 0x24e203fc73f100a 0x209419588d9039e 0x20f430386590e8e))) (q (q (w 0x9640d8802500fe 0x1c4c19487810f36 0x1fe03387d7065a 0x238a046c49d0eb9) (w 0x1cfc13a8265009e 0x1c4c03387d7100a 0x1e0401289a1065a 0x1f5c19687130652)) (q (w 0x1814006404f80ce 0x1e6c12c804f0bb6 0x1c4c19487810146 0x11ac03387d7065a) (w 0x13e03d882700fe 0x1012006c6070019 0x28c027800d0c7e 0xcb438980670fae)))) (q (q (q (w 0xca43c0879b04b2 0x11ac13a8404801b 0x28c30083bc809f 0x36193800c80f7) (w 0xdec139826505b1 0xd9400780b10022 0x22c22c83b3072a 0x201439f8129011e)) (q (w 0x1e0403387d7004a 0x5cc19687130652 0x11bc37783270f36 0x268203fc07108b6) (w 0x104413280a79146 0x8c1bd80d904e6 0xd9400780b10022 0x11641e4801d072a))) (q (q (w 0x94402873f11f2 0x1bbc22d87d70146 0xc5c52482d108de 0xca43c0807f0636) (w 0x5cc033832d0e26 0x11bc37783270f36 0x25fa008c071001a 0xcac01688d90062)) (q (w 0x1f5c012801101ba 0x1c4c194878100ce 0x91c0314011865a 0x116c00688d914b2) (w 0xcac0168011104e 0xb401888d8801b 0x28c01289828023 0xca43c080670fae)))))) (q (q (q (q (q (w 0x44006832d0e26 0xa343ed400d8656 0xdcc00740118942 0x761ca840f079e) (w 0x137450e832d11a9 0xcac01688d914b2 0xc633384b28047 0xe641f281cb042e)) (q (w 0x128447885770702 0x194c33d80c3094a 0x219421082b90b92 0xcac0168025100a) (w 0x1b3c01188250572 0x19e1948781001a 0x1e040338095145d 0x3600686cf0652))) (q (q (w 0x19e2d182f105a5 0x212c32e85450c4a 0xc544134071894a 0x9b203fc5450a8e) (w 0x66418585f9075e 0x7cc129820b037a 0x18241a6829f0542 0x15d442586830c4a)) (q (w 0x1cfc3cd807f0e72 0x15bc22d8295100a 0x343d980250a32 0x25941a6407f8dde) (w 0x1804055c61d0cf6 0x20842b782951462 0x343d980250a32 0x3401280aa815b)))) (q (q (q (w 0x20ec15040ab8ade 0x2ce14a80ab0c02 0x132c10b866709b5 0x210c2bb837f0382) (w 0xa8405983490c42 0x209c03880ab0c02 0x1fc121846908da 0xa5440280ad0f36)) (q (w 0x9428c882108b6 0xb203fc00d0f66 0x2ce0dd82370966 0x24a40e084cb09b5) (w 0x2cc5248a530f36 0x85c07a86670a4e 0x13541bf8399104e 0x23bc25285450a8e))) (q (q (w 0x210c32c85750aee 0x187431086230c02 0x1464410845b100a 0x2ce00687b3004a) (w 0x2aa05ac6010155 0x56c2a284cd0b82 0x6f42d885ed0b46 0x1cfc12c89290416)) (q (w 0x146441080b5100a 0xa5400687b3004a 0x25438940ab84de 0x35c01683390d9e) (w 0x149c26f838f14b2 0x1da40d4829111ae 0x2084055879b14a6 0x343d980250a32))))) (q (q (q (q (w 0x19fa055c21b0122 0x69405589f30746 0x1fc28c882108b6 0x1ecc16981f305e2) (w 0x15bc14a80b3069a 0xbba055c00d004a 0x143c0048193049e 0x19ec01682df13e6)) (q (w 0xc1407f85750662 0x173c46683190a8e 0x1cfc52480f5104e 0xb4c0f982f1100a) (w 0x2d42b780b3069a 0x1ecc01285191042 0x260558295001a 0x2e42d183fb01ad))) (q (q (w 0x1f5c0d084fb081a 0x1c4c04a80a30d9e 0x76c52c802d0672 0x27cc1a084eb03ba) (w 0x86c048845b0a4e 0xbc42b78295069a 0x343d9802505a6 0x1fc28c88210012)) (q (w 0x343d980250166 0x1fe26489da8013 0x80446084e30175 0x217452786aa8157) (w 0x600089a08167 0x12fa05ac87f0f4d 0x3c42ed813f1086 0x11841a540bf907e)))) (q (q (q (w 0x227c1ae84028187 0x302062c8430c0a 0x1734159894d01de 0x1c943ca86250bbe) (w 0x19e4320876f0f16 0x302066c0970592 0x3b42e585bd0c3a 0x28c44be86070c02)) (q (w 0x1ddc3c882b304b2 0x33439887e30f52 0x18d411040c1812e 0xfcc01440cd9442) (w 0x10c0dc83e3121e 0xd619f80348053 0x1ec13240439462 0x8a452680530c3a))) (q (q (w 0x2932067c2f904b2 0x189430485bf0086 0x34605188808087 0x19e206ac0050c61) (w 0x142c3c040d78146 0x3664f088f70146 0x1e043d9885f0f35 0x21743d140ef8fd2)) (q (w 0x1b7207bc7f10f12 0xbe40b783e90196 0x1bd420b80be81fb 0x50207fc0a30532) (w 0x1ddc37387ef056a 0x44e3d786f08223 0x4600883dd0ca5 0x1f6230807d10b9))))))) (q (q (q (q (q (w 0x4764168505104d 0xbb208fc5050fed 0x1c2c38182f708c6 0x49643c87468247) (w 0x98c05480fb1451 0x97c0e240a987a2 0x20cc17c890c8257 0xfa2097c7b90f0e)) (q (w 0x11f4370413385f2 0x4fe4ca879a827b 0x20940a1c4170c8d 0xee419a88e112d2) (w 0x4fc078837100aa 0x1b3c0bf88d48293 0x209402a80f1134a 0xb44b483710f36))) (q (q (w 0x5260988149066a 0xd220a6c47d0639 0x110c31084d5122e 0x28c3d08871018a) (w 0x534360415180aa 0x104406280c10bb6 0xee4051815106ae 0x1dbc414837100aa)) (q (w 0x3060a4878b0f42 0xee43c380a30889 0x96415a85d2829b 0x4c432388b1082e) (w 0x35a0a8c3b901e2 0x1dc43d58159882e 0x61a0a6c14d02a2 0x5341ab841101ae)))) (q (q (q (w 0x524060837100aa 0x1e4c43880c28183 0xd4c34e40c380aa 0x30c23e86c10212) (w 0x1541dc888b0dbe 0x1e842a3813106e2 0x30e060878b0f46 0x4263dc82111065)) (q (w 0x50e1dc80f10285 0x1b5c0bf83131081 0x52609882110ffe 0x1eec361816f0279) (w 0x26940a181490f56 0x3c41b880550772 0x1ecc1088826827b 0x4f40844143932a))) (q (q (w 0xeb2084c0c10186 0x4bc30a85bd10ba 0xea2097c0f10f0e 0x3f43c48259056a) (w 0x3f61dc80f102a2 0x3f43b880b30f75 0x30c097837100aa 0x2812059c0c10212)) (q (w 0x1712060c89b0db6 0xf4a061c89b0db6 0x8dc29340fd86da 0x3f4061810989c2) (w 0x6142fa80e68187 0x1c5c1ab82f10aaa 0x30c0708119090e 0x1dbc414801f0146))))) (q (q (q (q (w 0xdc402a813f0676 0x2cc098878b0f42 0x105c106858e8187 0x143447088250dde) (w 0x15541b683d30233 0xb2097c055005a 0x245208cc0550232 0x143423b88d502fe)) (q (w 0xcd401680f10232 0x46609880c306e2 0x79c17881e31179 0xd044fa821b0162) (w 0xc8444d84750b5a 0x3c4097836d0232 0x30c1b88335005a 0xcd407180b30262))) (q (q (w 0x466051895c81c7 0x4643bc88b112e9 0x154061845b0aaa 0x3fa097c0e306e2) (w 0x20dc30e812108c6 0x25d207fc85d0232 0x1de445886dd08c6 0x61a07fc05501fe)) (q (w 0x3fc1ab841112fe 0xdc402a80c301e2 0x11d207fc0b301c6 0x42407f83211136) (w 0xcec1b8812f06da 0x3fe05980e30262 0x104420b83570f55 0x3fc3b887b912fe)))) (q (q (q (w 0x3c4071837100aa 0x21c43d340c38186 0x50c09f40e38f26 0x71c12e40ff8186) (w 0xc1c1a4883d0b86 0x153c31286091086 0x197432b836f01d6 0x38c230897f0fb6)) (q (w 0x1e5402a879310e2 0x121a071c7a10e4a 0x106a070c0e10622 0x11f43608589114a) (w 0x20a405180e301c2 0x1e2c3d087a30ede 0x3fc02a80c30166 0xaa44bf87888167))) (q (q (w 0xb14533885c81c7 0x1e9a075c0f10f0e 0x22c43bc84610c5e 0x28c41c411981e2) (w 0x38c0758119056a 0x1f43d540e381e2 0x38c3b887bb0f72 0x38423e86d680fb)) (w 0x20dc15a80a30b12 0x38641980f70f12 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,214036185039945394703035726201010019436605648744423446),(1,1761313),(2,131956093378672),(3,12953305118),(4,299616250035522591037837475895),(5,9298275986130812846194),(6,12952879201),(7,80273610948714),(8,3936246243149711280171542755869999340584165398),(9,8486511185786645037089),(12,14362787926),(13,3624255521),(14,986407080079573098),(15,16174669969),(16,1008911880251383841),(17,16711688298),(18,7114334241),(19,29318849468124207614500886),(20,616566985867926131068355354738),(21,7379418288996815569030),(22,1425454),(23,1139547609687883890),(24,1819511978650361896),(26,52174531574135881825906638357912756270),(27,8302021227051413110817),(30,1121520014421336178),(31,13651113095330942828587),(32,105560230600737),(33,589389831027239135962893374267281216110614),(34,1044893392028704815),(35,61661563205473305934012554),(38,72543850833281343355224119),(39,1010262439826583786834803482646),(40,4125806661722910743014263376384913609589063714),(41,284745856294081232413839851546),(42,14362820694),(44,1884353),(45,986406528108871734),(46,93546610447365407402543579115395911905928722279251992),(47,1013415479879008289),(48,131956831944768),(49,76473450412166855472857194),(51,792358098703735967643838373920),(53,16174424110),(54,9335174015815440072885),(55,589388003217035608222901295356299104829472),(56,42041297796421577053251128640680681504),(57,139104932905062),(58,8117553784115227156620),(59,284745856257174233466464870422),(60,36573585126072382256316438),(61,15237402448291596328967),(62,2810231492345650063956868643932262138743357471),(63,139103322177639),(64,2776769485512112659190157602347036366623424530),(65,11806208973589176360985),(66,9335174030106943537182),(67,1117016414861107254),(68,139102986346675),(70,2332717292898298866860227270467606),(73,16175079584),(77,14351814606019314769930),(78,1121523315976298665),(83,26599578012706241077526550),(84,8080498149338524049522),(85,9335174024612539990130),(86,2454456320291001043248023547076630),(87,100059182383134),(88,14228750536),(89,337600155664720401331618868318203753529375),(90,309514329630174497402702463008),(91,139103322218696),(92,119311441690777),(93,139103053766856),(94,136904298930380),(95,164715609056293214607369159134857245483030),(96,76473450443706896271777906),(97,42041866001036592540129284062410178591),(98,1042382087327481035551121268758),(99,1085491216999776401),(100,131956831862838),(101,123707273224246),(102,6936866365004294652356235629264968),(103,37361029557394780168056576227783341733437218488351),(104,93695994163116321102151711),(105,139104395944109),(106,1080984316354281584),(107,284753715345052498620269723679),(108,1035927980457254935),(109,299616551602849651702133833759),(112,23021416408435929430184434874881330957538476425247),(115,123709622419609),(119,5801308946536808517059803033034783),(121,64470093344386203849759068954793607185),(122,16980517037),(126,139103724871837),(127,41210956502041063803992368896247332895),(128,41210936123061253803760776063729524762),(129,1544765462204956694),(130,1966273),(131,4868253728861743787808588166324250),(132,132506654728361),(133,626464158805286995980201558130),(134,9150593972440189042721),(135,1139547610761887925),(136,5030577378574623272927198748041247),(137,16107405340),(138,1302635),(139,9664471073),(141,132503030833198),(142,16913399932),(143,15033311328),(145,337597330264126235231457091032810304815133),(146,309521583812322030925807845408),(147,1139544861982859464),(149,435581536260639390791113126366446757167110),(153,309521584070432314625576140826),(155,136903762043084),(156,36574286156377732552253472),(159,12483747898),(160,26296534919090934823247901),(162,864778000075456545),(165,711652313672458273),(169,1823976541990764550),(170,100615783194655),(172,2454456317570696583682623694700575),(176,1080990913960951920),(178,8855301933377975492641),(180,9335174029560409325768),(182,37783174906860529969782809),(187,1841990940500246534),(191,15100747921),(193,14905527722240192970804),(195,14564114486),(196,252569993078376515249381892130),(197,262473513392659557448776220682),(198,247605841542286926641138581510),(200,98967590600871),(202,98416089710726),(203,124804368777350),(204,14905419600110310195234),(208,1135043461714329800),(209,307039356319764441765379637276),(211,80273610948655),(212,9335137989766931775669),(213,1139544860841803964),(215,14351832620417824284678),(216,1859699),(217,1121520017105748125),(218,1121523315976364201),(219,309521584070535900715876286496),(225,4868318102953192130084776423186457),(228,1085495068377948360),(230,136904298438801),(231,9187564043226314096814),(232,1787984033285242952),(239,950361788171845811),(244,102266125508746),(247,963870386419859479),(248,1414190210337841178),(250,1121528812594921645),(251,36572035410388216220696601),(252,1116998272919207993),(253,103375628089504463476408338),(255,136905372786861),(258,1017933924591100018),(260,86742825904327641916506138),(266,139104932995288),(267,1824012830304206920),(270,122108259739804224696229922),(271,1044962122311000233),(272,1747451636638908488),(274,284753715345052498620337020953),(276,123616834470152191827386402),(279,864770300876505137),(280,309512818472796393025531281434),(281,9187564043225642967215),(282,1139547611030061237),(285,139103657795805),(289,4612122915974116999197),(291,132506654875817),(294,544759813944144032382082695302),(301,123709756252305),(303,1751918947952836614),(305,100617327632498),(306,15089702383366206349318),(307,837769598330101906),(308,33853944816845430664527916),(310,14942425704640249831496),(313,15053106169082507141192),(314,15052993577442018517068),(316,47688082829932397421023843468236267546),(319,1697253587065287819270),(322,72842392727663139342254109),(323,963203790936997240536834424849),(324,76473745564587181741637746),(325,5132066196709777698117437411999896),(327,8338914727845095194738),(329,1966310),(334,15436529718),(339,15503941844),(353,15436873824),(355,83566574952471),(361,11806461178467179749408),(363,1121530463137374361),(365,1080947477815173175),(366,76170591286023999340290080),(367,3383667),(368,1121520566727778418),(381,1139547609016713330),(385,1080963976730959895),(391,13873000950870357991480),(392,1135012671697158205),(396,792357796619728951528634794016),(400,1139543210299138205),(401,299616248301339463385859964953),(402,849264650346164774728439889952),(416,132506654736553),(417,139103321718941),(421,34760196396652087829258272),(422,96723216019022085041291296),(423,309521584070535900715809177632),(424,123709756743895),(427,139103724904664),(428,11678236816),(432,1139531116678127770),(433,9335174024612942643314),(435,138554640236765),(436,121510733349021),(439,299610809352780439751368302624),(444,2398324453952576544793),(446,9335137985368885264541),(451,309504657079788835163043348512),(452,136905372786864),(454,34759975013187609233186838),(457,136903761952921),(462,69819709243741793411137567),(464,36574175444400187866800160),(466,1085494517279613073),(470,15503671382),(472,14351814606019314769937),(479,1008923974476578905),(480,123709555220633),(481,1139531116543623282),(482,1139534964968824946),(483,9664061471),(484,120410819158130),(486,115460667252850),(488,120410684416114),(489,139103053611165),(490,963886882650996851),(491,794823699591872109683300106262),(493,229254349152282),(496,517287690242628605853346771535619414253600),(499,136905372663977),(500,299616248522722925113529073690),(503,1139531116342476954),(506,123709756735688),(507,16107913306),(510,2398346975798534291481),(511,15503884492),(518,9335169526511208923336),(524,1540284404713578521),(525,1540297598853111833),(526,1116992773347090489),(529,1950094376537808928),(530,9335137995266167873751),(531,136904298946777),(536,14698602708),(539,67706930159792552986853409),(540,1139544862251253964),(551,123709890977992),(553,1558314196654317597),(555,123709890822301),(559,16912449583),(570,8043744285425212391538),(574,15100780697),(576,9335169526510470668403),(579,19647258430245742634549270),(581,11678122015),(584,139103321710745),(597,1121528813467689160),(601,1621353595046060072),(602,1884387),(604,12885426223),(605,277330306866150144393750085666),(608,9335174030110500823154),(609,37783211994006760236449824),(610,9187564043223227007144),(611,511804786755282129721090455014657052999714),(616,11843895192582221398072),(619,10603585566),(630,15237528551280588808214),(641,123708481200285),(651,37783101264017565484982304),(652,36574175444400737622622240),(653,19647258443765338683473946),(655,124528251295934270784405529),(657,1121528813870317752),(660,76473708689116182483411059),(663,8043744286519219970071),(664,18136064199188913963876374),(665,240186664156269352916145717279),(667,9187564043225642893426),(668,1139547610090717298),(670,134154512908402),(677,1414234190802993178),(682,139103724904669),(683,139104933027954),(684,136905641074802),(685,136905640812658),(686,139104664330354),(687,139104664068210),(690,9150593986729276547159),(691,9335169526508390031475),(693,123709823836364),(700,8043618185727237677083),(702,1121528813467689177),(703,1581163),(708,124528251295933721028591641),(715,76472675473257231524511897),(716,1116994970222682142),(718,126035128903319903525101618),(723,2398346977998631338010),(724,131954281111616),(726,132506654679185),(728,14315123789751604543522),(732,15089887040847405711394),(734,3514655),(735,3547451),(737,113643491624268673533354039),(739,74960116241692341310070841),(742,3547417),(743,1135026959979126877),(745,4543710409148386094868209466605594),(746,1135044011470151899),(750,9150593972441799458873),(751,3547423),(752,14499591230488700059682),(754,1008911880251736097),(756,1139547611097522381),(760,14905428604010761609222),(764,2271877479334687806636249575604240),(765,10551974491763392094230),(766,1008911880251703329),(768,3383607),(770,3449143),(772,3547447),(775,3383611),(776,3416379),(777,981883686357368922),(779,16913408201),(781,711649014735487006),(786,3547457),(790,126453636219014),(798,124259378307186),(801,1116972981198831736),(804,1139547610761887858),(812,3514721),(813,309521584070535900715808981017),(815,1012672734756945604285275889698),(820,103371201177208933120147543),(822,1116998267818156087),(823,3416435),(824,7084382987553988771984),(826,864777999537676319),(835,1008911880251326497),(838,11806208973589243494429),(843,94905288935630121780789279),(848,284752505349182113926925770781),(850,792721505616273543),(852,1035926881885814886),(857,231453103939606),(859,1139542662221308018),(860,864778000343957537),(869,1139531664017686696),(873,37781108803955435071840278),(877,1139531664151781490),(882,1932107468168167511),(885,105563720744993),(894,12214255663),(907,139104395993248),(913,819735405792378934),(917,864771402066083904),(918,9150598488137263218840),(921,131956831895610),(923,1008886590141939808),(924,36574286084320138514333728),(930,1103499570611110003),(931,12987052816778924843040),(932,131956832206944),(934,12987052816778589241376),(935,11584848044704326213661),(938,12281446446),(942,34759864332723168586686486),(944,123709554942105),(945,923325895078510737),(950,139104395698349),(962,9335169526511208865992),(995,42041297796418856933272514776873041942),(998,1117016417008615576),(999,963853891262038105),(1001,139103322202272),(1006,1139547608681250930),(1010,16913318012),(1017,15436562490),(1030,9150449851754554531870),(1036,16108011627),(1037,15436316700),(1039,15436824666),(1044,9150449853955188408377),(1047,9150666030035837517881),(1048,96718677800160054364004384),(1050,16108011694),(1051,3383583),(1052,309512515282083774287235506198),(1054,11437373169657520209951),(1055,10551947470165694996502),(1056,1499182),(1057,3449209),(1058,3088705),(1060,36574286124867380446691360),(1063,8486484160886587252763),(1067,1008911880251637793),(1070,86441553801713007995387935),(1072,8855301932278463569979),(1077,9150666047630171045977),(1080,9150593984536695742522),(1081,8154325639884241059904),(1082,16107700288),(1083,136904768463029),(1085,1072108970797933207916078432278),(1089,3383643),(1092,2580767),(1094,1134987379708313724),(1097,29319845722916825407553568),(1098,2629943),(1099,19647073926779507122053142),(1103,3449175),(1105,157785824878614),(1106,3383639),(1108,2547999),(1109,139104395583661),(1110,136355549855864),(1112,9150593984536427307062),(1116,1139547610090455154),(1117,3416411),(1118,19647258443765338347929626),(1120,1139547610493419634),(1121,121510330515570),(1123,16107421726),(1124,8486340029205837258813),(1126,1134992875118403645),(1127,8338874179505261527154),(1129,8486340030308973068315),(1130,86871083139119),(1132,1966254),(1134,1017933926738837618),(1135,15033172015),(1136,15033811040),(1138,37783211921949166198521888),(1139,1121528813870399654),(1141,1134992875118633051),(1148,990912325082046578),(1155,139100838338653),(1157,1139531116342124698),(1158,11585073225236054728730),(1160,8486367051903113371681),(1162,86446092020561844801904666),(1164,1540347076943732758),(1165,1035947775425609928),(1171,1499271),(1172,11437499272096421175334),(1177,15436611648),(1179,8080642293663725174896),(1180,1884334),(1182,127008827916426),(1188,10201391128),(1190,10551929440923711389721),(1191,15436283928),(1196,1884343),(1198,3394610769566388969494),(1201,16174096433),(1203,931027632500050764523907579929),(1204,1425515),(1205,29319698112917294823981078),(1206,10551803340134145040406),(1208,309521584070576447957808676896),(1209,1558314197057232922),(1212,64382089016960390979043464),(1213,1302574),(1214,16926990841650492131721238),(1215,3247018800379179819034),(1216,1085494518957400233),(1219,12617969311018801094687),(1220,1966263),(1225,37782289436108549129478166),(1226,1499243),(1228,15101296673),(1229,136904298954967),(1232,10551929453568162258970),(1235,1884319),(1237,15101296729),(1238,1121530463808970968),(1239,86749319432977109074837529),(1240,810742502202261534),(1243,616561847416868611005405929655),(1245,1121523315305160857),(1246,76473561092630749182853276),(1249,1121530461929537689),(1250,7708108006276379231926934898696224),(1251,73752592536779443454320793),(1253,8486466128349022462086),(1257,16644882552),(1259,136905372827879),(1260,16643981425),(1262,1121528814205984944),(1263,777500097263769101223275757627),(1264,15436333086),(1265,5050916748228279694503531184914461),(1267,1135044011469996236),(1268,123708816728209),(1273,72846488039968136470396960),(1274,626470506182420867191395434640),(1277,299616249518986732073845473305),(1278,34759864332723168586686489),(1280,849303339624973870246088081440),(1282,124806650757288),(1284,8855419042361449373723),(1286,309519768837001462063827255318),(1287,1139547061341700301),(1288,9150566931049000927325),(1291,1139534415481421978),(1299,1139534415279685789),(1301,10200932376),(1302,1139547610493157490),(1304,11437499272096421175318),(1306,138554640228553),(1310,1139544862318362829),(1311,136901546647641),(1312,136905372278830),(1314,8486367044206531452959),(1315,11806479192865622130720),(1316,98967590600810),(1317,11437373169657520111647),(1318,11806479192865622065184),(1320,1139547610493149365),(1323,139103322202328),(1324,1884207),(1325,16107618358),(1329,16107651130),(1330,11806208974138932191257),(1332,131956428595296),(1333,16107962464),(1336,8486213926217247629345),(1338,9150688561780017922200),(1342,16913408232),(1345,1531950),(1352,15200680102428179562528),(1358,1121530463808970936)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32e06582850db9 0x10741ed847d1421 0x28c2ec8839056a 0x3c407080cb10ba) (w 0x11f420d86c28197 0x22ec44f84530dc2 0x1ee442e85d90bb6 0x1f406587710f76)) (q (w 0x2cc07f80550186 0x25a43f4407d86e2 0x15c2059c07d066a 0x86c26a8a4d108a) (w 0x30e2a385250a42 0x210c52689630ae1 0x1644349868f0c4a 0x151c17c80c309e6))) (q (q (w 0x1d341bf84c68187 0x1cc43f085650b86 0x1b22065c7ef056a 0xbd4065847d0b12) (w 0x187433d82d30692 0x20f430386010cb2 0x13241b880550222 0x1ea43f782b50a22)) (q (w 0x1e44059877704b2 0x42430940cb80fa 0x15408880fd0db6 0x4c407a833b06e2) (w 0x1f405987a90f22 0x18dc0fd40e18196 0x3a400b80e384ca 0x14bc00bc9a11496)))) (q (q (q (w 0x1804452837100aa 0x1fc4418861d106e 0x1ddc15a80cb01c2 0x1e443d487ef0166) (w 0x238203ec07d0e62 0x7c47040b3866a 0x3860bf87cc8197 0x19d4070814f0195)) (q (w 0x1f4098813b0006 0x3de00f896881d7 0x38407587ab0082 0x1f409d80030cea) (w 0x5e41a140418262 0x3861b8887080fb 0x1464075c4170759 0x446020898881ff))) (q (q (w 0x146208cc5b904e9 0x298a090c7791162 0x21ac083412f8082 0x1043fc837100aa) (w 0x41e09780f10222 0x47a09ec2b514b5 0x15409e81210742 0x10408389d906e2)) (q (w 0xe1453a41078222 0x123c1ab847d0b46 0xbc443082f9105a 0x1041b880550202) (w 0x41c09780f10222 0x1f411783488203 0x20dc08988270c3a 0x21740a085051072))))) (q (q (q (q (w 0x15409e8a5b0146 0x41c08089d906e2 0xfdc0888041025e 0x1f602088750082) (w 0x17a010c0210ff1 0xe41cb405f8262 0x5fc3b1836d0056 0x82015c05f06ea)) (q (w 0xaa010c14f0262 0x8409886eb0276 0x10443a804100fa 0xae04d82868043) (w 0xab430a85b10b7a 0xd61158227006a 0x2832020c17704e5 0x31202fc7ff0146))) (q (q (w 0x1b4c370407d8146 0x126c225847b10e6 0x31623d89988137 0x1e4a01bc131006e) (w 0x102080c7a10e8e 0x2092020c8050e7e 0xdec2594107932a 0x151433283210ae2)) (q (w 0x168c2f086ef1492 0xbc417a82f70ace 0x68c1ec82a68223 0x146a090c58b0896) (w 0x85c10e812f81be 0x4ba09ec12108d2 0xfbc07d86ef041a 0x4f41bd80b10796)))) (q (q (q (w 0x1d3422d83990222 0x260432e86830e8e 0x6c41ba800f082e 0x165a088c481072a) (w 0x3ec2428075008e 0xbdc2b386ef1492 0x1894106834705e2 0x3c4c084810222)) (q (w 0x11e1ca81b106ea 0x15c41bf826d0061 0x105c32e86830e9a 0x18941068a4c8063) (w 0xbe42a389710062 0x25a43678047104e 0xafc15d8335005a 0xdc402a8417057a))) (q (q (w 0x86c17b812e8063 0x13541bf85270242 0x1d1c3a685770732 0x108c20b865d0d06) (w 0xcd40168969104e 0x105c09f8031069e 0xc6083837100aa 0x1cfa023c9951009)) (q (w 0x2cc0238031132a 0xf2c15340319312 0x190a023c0fb1216 0xe54023807586ea) (w 0x54c2f880d08223 0x1874076860100f6 0x48612c834700a6 0x16541cd84f50231)))))) (q (q (q (q (q (w 0x466349865d0946 0x4f6113801f0d69 0x194c02781190941 0x176c41b85df113e) (w 0x16e42d885f9050e 0x1d2c4088511027a 0x20cc17c80a3104a 0x4663c382ad0562)) (q (w 0x46402980e90241 0xbe43c3874b0562 0x4444198a0d1066 0x15405180270dea) (w 0x14344b4825906e2 0x1e843fe88250f0e 0x44601080310992 0x4042ba82f1120d))) (q (q (w 0x188432b868305a6 0x154051807d10f6 0xe5406981e906e2 0x197c027410181c2) (w 0xdc402a80a31496 0xc9431286090692 0x6dc2ba88490d06 0x25a408087a30a8e)) (q (w 0x1e6c070876f1052 0xc43ca87250f26 0x1c8a070c1110042 0x1b74023810186ea) (w 0x17ea08cc39505ee 0x20dc0cc8153002a 0x22f430e81e103ca 0x6a200ac0df068e)))) (q (q (q (w 0x137c2e380b1049a 0x424292852709fa 0x4f61ca874708b6 0x284019812b04fd) (w 0x177c2df85fb05ce 0x86c09e865d0c4a 0x11c36e80df002a 0xaf41ca872300d2)) (q (w 0xad4390877b0576 0x14344b4811906ea 0x177415a8781030e 0xc4070837100aa) (w 0xce01084810222 0x1e0420b80a30159 0x14ac20040a18fee 0xdfc1cc81a30e9e))) (q (q (w 0x19642bb87470e9a 0x152430788a51086 0x1ce430e86210c46 0x112c3bd8119068a) (w 0xdc402a84170b16 0x1d1c046874c8233 0x236051807d0cae 0xdc402a84170232)) (q (w 0x18743a280668233 0x180424280471216 0x174c41e86e901ba 0x4c43bc82590d42) (w 0x154019811906e2 0x8401880e106e2 0x105c06140338222 0x1542ee82b50f12))))) (q (q (q (q (w 0x8401880e106e2 0x1e22033c0330222 0x23620b834f011a 0x19c046805f0ef1) (w 0x3841b880550066 0xce01080310222 0x17e41285051055 0xad4050850501a9)) (q (w 0x298c02a837500be 0xc40198a5b06e2 0x215a018c021072a 0x4c4343803381ee) (w 0x1a1c0a78a690062 0x1d52018c1310062 0x25fa033c7b30a1a 0x6ba046c41701be))) (q (q (w 0x128402e865300f6 0x228c143405d84b2 0x116c09481710d46 0xbc418085b100ba) (w 0xadc07d80a3082e 0x1b8404582b9055e 0x17639487ad011a 0x9642ce863b0809)) (q (w 0x1ee2a380a3082e 0x1dc43dc805d03f1 0x1eec2a3807b01b6 0x105c04686e1008e) (w 0xdd4395837100aa 0xe54033877104b2 0x1ecc3dc878b0042 0x4c401980310f56)))) (q (q (q (w 0x1ecc2d480310f66 0x12c0c640318062 0x7840f280150bf2 0x143412b82510562) (w 0xbdc01381410a62 0x1d200ac0a301be 0xe54242803391f2 0xdb41b4803280bb)) (q (w 0xdc402a80150dea 0x1e843a588110a22 0x841ca8787104a 0x4343fe810700be) (w 0x2372019c0310262 0x23e41ca8195032e 0x4ba03ac377090a 0x1bbc26f82f7008a))) (q (q (w 0x3a022c4850176 0x11641e8807b86ea 0x15741ff408d872a 0x3562d285a309f6) (w 0x37406a82f10b4d 0xb44b48045011a 0x8344494045866a 0x1ea046c2f9082e)) (q (w 0x116c23786ef11f2 0xb44b48827011a 0xe5409f8045066a 0x2cc010837100aa) (w 0x1164c480330062 0x179449380a9086d 0xc409880450bfa 0x171a022c021072a))))))) (q (q (q (q (q (q (w 0x16942d184fd0abe 0x21ec320840480f7 0x23606980a303d2 0x8419d876f1052) (w 0xdf2054c4170262 0xbdc2d186dd0aba 0x28f405840b385e2 0x1b2c2e383c30abe)) (q (w 0x2ec084807b0eda 0x2c41e489de80f7 0x18742a284fb0c1e 0x1ec1a2873913e6) (w 0x1ee1b680bb0166 0x2a403d82b50119 0xcec1b88055082e 0x1ee01083950262))) (q (q (w 0x224c32e84ef00dd 0x1be17c8747024a 0x11bc36e88f90201 0x1e2402a806f08b6) (w 0x1dbc3bd87811162 0x1d1a02dc39500b6 0x4605184170022 0x1be22c80dd014d)) (q (w 0x1e8c19289870766 0x116c0518417056a 0xf441ba888c811b 0x3741eb8459148e) (w 0xad41ca808d12fe 0x4422d80a3082e 0x16c15a837100aa 0xc4019804500f6)))) (q (q (q (w 0xdd439b405b8042 0x504374848511f2 0xe54018837100aa 0x17743bc87930042) (w 0x5a03dc04500b6 0x22941b880550146 0x20c430e88370c02 0x1de42ee807b0ffe)) (q (w 0x112c02d87930e6a 0x840188033008a 0x1160228a5b002f 0xe84002c00502c1) (w 0xe541b88055008a 0x29ac00b80210066 0x32c42b4017802e 0x53c534814f0262))) (q (q (w 0x5e09880170d0e 0x3744bf403380ce 0xdd4395404588b2 0x1e202dc39507a2) (w 0x16c037841708b6 0xdc402a84170146 0x1dc43d587b90062 0xc601080170066)) (q (w 0x25a4282801f02c9 0x1ecc3d5803110ae 0x113a00bc131002e 0x1bba018c999146a) (w 0x25b446a803384b6 0x1e6c4128097135e 0x154098850d1456 0x39c2088335005a))))) (q (q (q (q (w 0x5c1b8839114ae 0xcd401684b90042 0x209a037c33511b2 0x28ac3cd88250cb6) (w 0xb41c880e70a1a 0x113c2538411066a 0x5c010806f146a 0x2622033c98900ce)) (q (w 0x19c09d87d30062 0xa9a018c021002e 0xdd40cb82630786 0xdd40d34067872a) (w 0xb41ca8067040a 0xc60108031066a 0x37c07382091229 0x1e6c09886ef0722))) (q (q (w 0x96c24540678a1a 0x1e6c41382f900ce 0x28d422784a70a1a 0xcd401683710062) (w 0xb425c8021002e 0x552018c989066a 0x5c0108031018a 0x129c1c280b08063)) (q (w 0x21ec341896680cf 0x1b0403e89690c42 0xb1c3ae87a10f36 0x39c02a81e903f2) (w 0x15ac0c384110a52 0x11e41ca848114ae 0x1be01880170042 0x8bc1a6407994c6)))) (q (q (q (w 0x180428281790c3a 0x1a84518804d0226 0x28c02f82b506ea 0xdc402a807914b6) (w 0x841ca87d300de 0x39a037c0170062 0x1ee0c280798722 0xb1c4678a011231)) (q (w 0x30402e805503f2 0x21c03a847d11f2 0x1f4c00f810900f6 0x8423c84a70822) (w 0x4c400b806f0676 0x1adc153405d8062 0x8400b806f00ba 0x1b042e6800080bb))) (q (q (w 0x28c23e86830bb6 0xc44184857500fa 0xdc40db854700aa 0x1c943d088290f46) (w 0x129c0c384110896 0x8402e8a35089e 0xd12000c031002e 0x7e4163829f112a)) (q (w 0x412c831100f2 0x28d422784a7030e 0xc400b802100ba 0x20cc28f86d680df) (w 0xb1c14f8a0d0c02 0x964037847d03f2 0x129c20881870002 0x5c0108a35089e)))))) (q (q (q (q (q (w 0x296a000c03100ba 0x298a037c0010062 0xad44ec40758002 0x283408e4079905e) (w 0x1bc051807500f2 0xc4000837100aa 0x24f431e400180ba 0xd440ba88f90892)) (q (w 0x7c25384ad00f6 0xe5451a833b089e 0x1740008a5b003f 0x4c401080170062) (w 0x298c06f811280df 0x101a03ac311090e 0x229406e84590766 0x20c417c861d090e))) (q (q (w 0x11ec531805f023a 0x154051807900ea 0x400f806f06e2 0x5c010813100ba) (w 0xb1c3ae40018062 0x1044073805503f2 0x1e2c2408a570ad6 0x11e401880010ee2)) (q (w 0x1ecc2d48021002e 0x7e43ae405d8002 0x28c253847d0822 0x28c04d86d30dc2) (w 0x1743dd837100aa 0x1e2c010801704b2 0x17601880010ee2 0x129c208805b0089)))) (q (q (q (w 0x1dc41b8805508f2 0x11400f85a8808b 0x4c400087b300ba 0xdc01880170042) (w 0x1fcc000c021002e 0x8600089d2802f 0x414e800112b1 0xec047812c8063)) (q (w 0xf4c1cb80b10072 0x1b3c01bc36b0f0a 0x3c41f482f10646 0x142c01b86cc8073) (w 0x206c17883230072 0x207c07883e905ee 0x8440f815900aa 0xb0c00b80310002))) (q (q (w 0xd8421840318002 0x2e400e403781ba 0xc8c4be86cf0122 0x9640508055006e) (w 0xba201cc29d056a 0xee308866f007e 0x15d42b9841f0975 0xec30f867d0692)) (q (w 0x232424285a30a8a 0xfa417882f305ea 0x142c39d82b504b2 0x28c20b87c68077) (w 0x242c02a84850766 0xec06e803711a6 0xa7415a80390a16 0x40988939066a))))) (q (q (q (q (w 0xc401084810a22 0xa4c00082c3002e 0xc600087e50002 0xe0c04f859d0081) (w 0x239430f80ed01d2 0x4cc09c834f141a 0xa7412c82b51062 0xbe4010854712b2)) (q (w 0xb0c00087f30062 0x11f436640318002 0x1240c540378dda 0xde4a480368073) (w 0x100c40f83b3142d 0x25c45280dd01e2 0x104428f89af129a 0x253c01dc23b094e))) (q (q (w 0x283c21280e700aa 0x43f9823b094e 0x43f280210062 0x130a01fc0010526) (w 0x26ac061404189e6 0xad419a829c808b 0xb4022845b11ca 0x151c3f982f914b2)) (q (w 0xfc01880010042 0xad419a80c88043 0x11c2022c835115a 0x7c432780f101be) (w 0x144c1c1826903a2 0xe7c30788430ae6 0xf7c30e8621097a 0xd3c52388e50986)))) (q (q (q (w 0x1ccc17c8819008a 0xfc01088ad0a8e 0x8600080310936 0xc62ec88bb12e5) (w 0x8600080211265 0x12d41e2836b0819 0x11630b81a0807f 0xfe0008021007d)) (q (w 0x36420b82b5017d 0x154161881f053a 0x5c4ac8131007e 0x246a01fc0010042) (w 0x129c1c28a0f084a 0xfe000803f0476 0x274c01f80010525 0xfe00087e50002))) (q (q (w 0xf3202dc0dd07ad 0x1f1c2ba82670766 0x206c34188f90db6 0x440a0887b08b6) (w 0xad402a80d9082e 0x4c44ac829d051e 0x39c01b4011896a 0x1541c8803b0282)) (q (w 0xa741478a57056a 0x7a400883350586 0xe5425a89391156 0xfc000801713a6) (w 0x1f9400082930042 0x162c02240118002 0x121a008c0010022 0x44149401780b6)))))))) (q (q (q (q (q (q (q (w 0x4600089330002 0x8f403286a51395 0x215c2878749005a 0x409880130bfa) (w 0x440a780030276 0x29140bf8a708027 0x31c36840218262 0x19d201bc13b028a)) (q (w 0xb401b813102fe 0x4c01085070a1e 0x440a380010262 0x143c03586748027) (w 0x4400987b100c2 0x42a008c1310002 0x17a40ea83850392 0x28b446081ff0712))) (q (q (w 0xf9c29b401389ba 0x156c16785828043 0xee2b080b0806f 0xfe158822d0691) (w 0x8a4308827105c9 0x4d424382750bb2 0x1044ee404592d6 0x8cc17c82ab0a8a)) (q (w 0x61c3c48523135a 0x16e282873e8083 0x122a02ec5591385 0x1f3a019c9690066) (w 0x343fb84110782 0x176c4b6803280bf 0x28c195805f0d66 0x1e0400688250fee)))) (q (q (q (w 0xce02a857f0652 0xdc4019857f0f35 0xcac4b4800c8067 0x6044fd86be801b) (w 0x129c257805508b6 0x1de43bb857906e2 0x17e19481870f0e 0x7dc515817f06b1)) (q (w 0x20943f4825901e2 0x25a401688e10f36 0x34019805f0262 0x11f40bd87cc80bf) (w 0x196475895c80c3 0x18e123855500c5 0x15403080a300c9 0x18c1b887e90f36))) (q (q (w 0x17c3c088d911c2 0xca4019800d12d2 0xfdc4c98112801b 0x36195800c8067) (w 0x3419589690045 0x25a401288e0801b 0x156195800d0047 0x3402fc13b0125)) (q (w 0x1fda006c055020a 0xaac41e4025804a 0x36006805880ab 0x16645c81df0a71) (w 0x186412841b0d9d 0x12ac25384e706cd 0x81c19d40638afa 0x1be10388d880cb))))) (q (q (q (q (w 0x27d203dc2070ce1 0x81c0e7407d840e 0x23604e802c810f 0xb2047c3a50059) (w 0x81c0114097843e 0x26e084802c8047 0x1612016c0410059 0x1a01dc4e30076)) (q (w 0x332003c32d001a 0x1ce430e83e5114a 0x3615a82d306de 0x10609d8a270dd5) (w 0x1c0a032c00700c9 0x25ec380409d92f6 0x5144f486b8813f 0x1060208441017a))) (q (q (w 0x1bac09d81b31331 0x217444486968143 0x187434483e0814f 0x2a630a860f0cb2) (w 0x2ce035897b10ad 0x2e61a288951079 0x1aea05dc0a30da5 0x23c39640bf88fa)) (q (w 0x23e001813b0296 0x161a01fc03f00a1 0x131201dc3930076 0xe4c29189bb059e) (w 0x3061e7862c80a3 0x20e36780830ddd 0x5a2061c00710e9 0x25ec40640c58722)))) (q (q (q (w 0x3264bd88c6818f 0x614980070002 0xbd4337861d007d 0x2e4301860105e6) (w 0xfda01fc259107a 0xc0c4638391071a 0xa4c53183710032 0xec36740cb852a)) (q (w 0xfc15580cb0566 0x132428288050e7e 0xdc400c856f0b16 0xa4c0618a630002) (w 0xfda01dc8c7052a 0x44c1e980c5073a 0xc0c01d87f9004e 0xdc400c836d118e))) (q (q (w 0x30c53182590002 0x892013c2950526 0x25ec013403f8566 0xfdc4d580d6804f) (w 0xec02680b7072a 0x641ba836d118e 0xa541498a6306e2 0x29aa013c97b004e)) (q (w 0x231c008814f0082 0x30c013897b000e 0x48402782dc804f 0x10c06780690c82) (w 0x141440287f7001e 0x2e415882ad00b6 0x1201dc25905f2 0x11f43674005872a)))))) (q (q (q (q (q (w 0xe5400285050076 0x2ec053811307ee 0xdc40b680190606 0x132414a88c706ea) (w 0x964013811d0526 0x25ec003887514c6 0x1fe44bd8164804f 0x4201dc0250a0a)) (q (w 0x1c01d88c70142 0x9e013897b0083 0x4a41f8808b07a9 0x9a021c4851216) (w 0x4404f402780de 0xa0c11a404d800e 0x9c14a88b900b2 0xa2402a8018809f))) (q (q (w 0xa5401787dd06e2 0x1564bd8714805f 0x4404e408b8022 0x1bc000409d800e) (w 0x22e003808a813f 0xf4c21c83a30b3d 0x13c25a855706da 0x147402240a1804e)) (q (w 0x9e430e846d068e 0x6405189a1106e 0x1cfc06f82f706e2 0x2842828113100a) (w 0x13c25a8a63052a 0x11608f80c3013e 0x32202ec05d054d 0xe8c21c4045808a)))) (q (q (q (w 0x2862ab84850c92 0x1844302854b005d 0x2042ec85db04ae 0x298c1fb8a0910ba) (w 0x25ec38a83710032 0x27c02784b5008a 0x1bc2017c295004e 0x298c01780a1002a)) (q (w 0x6441088090e86 0x1c3da87f906e2 0x12d4022897b0e2a 0xa54013809f009e) (w 0x5603780070076 0x22c4ec80ff023d 0x1c14a809d00f2 0x25ec38d402f8526))) (q (q (w 0xec037802e808b 0x271a017c06f000e 0x156423f843b0792 0x5408e4079854e) (w 0x1c03c80748103 0xdc400c80a3002a 0x9c01780c30526 0xaac02e4079852a)) (q (w 0x9c017829300f2 0xbe400b8a46805f 0x20dc28b8a90802f 0xa5400380ef0b9e) (w 0x5a02ec50505f2 0xbc1df86cf0566 0x6400a80a300ba 0xa4c040850506e2))))) (q (q (q (q (w 0x5614a8a630186 0x141400a897b0e25 0x2824018885c802b 0xdc400c800507ee) (w 0x298c0408293052a 0x29ac00a8055002a 0x1bc01d400580de 0x129a002c007000a)) (q (w 0xe8c0934015884e 0x12d41b1843d017a 0x9c000804f0aae 0x18400c4017800a) (w 0xfd4019402f852a 0xdb408e844108fa 0x229407140318526 0x20e430e80e90096))) (q (q (w 0x1abc1598a6507fa 0xbe4282805b0d9e 0x540e14033823a 0x73422b80330da2) (w 0xc0c018811d06da 0xa5414983710032 0x30c00b8001118e 0x560138a63000a)) (q (w 0xc400a82db00e9 0xa4c1b880190606 0x298c14a8007118e 0x400b80c3000a) (w 0x6020806f12f6 0x1635781570ddd 0x6037897b0001 0x1c3d9850d0139)))) (q (q (q (w 0x15dc1bf8220802b 0x394421807104be 0x29422d846d07ca 0xdbc1f487390c42) (w 0x1b6417b868d00ee 0xdd430d8069008e 0x1c3437c880d072a 0x541b8801901d6)) (q (w 0x13400380110e32 0x28043344017852a 0x64075880d01fa 0x4438c801506e2) (w 0x278400b8295000e 0x48c36c80070022 0x1ac42b80170e12 0x1c2c4f083710032))) (q (q (w 0x40038011052a 0x147a00bc97b009a 0x39c35d81ef09da 0xd5c20889f309f6) (w 0x400a89e106e2 0xa544068017009a 0x9e00380110e32 0x9c018c13b0e2d)) (q (w 0x5e4bd80170002 0x3d436d809b1361 0x9bc0c1402781fa 0x11b41d789bd042e) (w 0x1284252845b07ca 0x1ce431185450cb2 0x9c36c82f70d1a 0x278403580eb0d36))))))) (q (q (q (q (q (q (w 0x1c2c40687190e1a 0x442c582950e02 0x5c0008015000e 0x400380b312f6) (w 0x13ec1f58066804f 0x1b2c4f9855f0a7a 0xd5c04d84111362 0x203438c89e10aaa)) (q (w 0x54003801101ea 0x414a8027002e 0xc4000401792f6 0x135a00bc027002e) (w 0x9e00b80070022 0x1fa40b180f90085 0xdbc1a586cf05e2 0x241b880190132))) (q (q (w 0x25e2018c295015a 0x101405881630122 0xdc41b6801900c2 0xd0403e807b03ae) (w 0x1b6c5008a490b5a 0x3d414a803101fa 0x3a018c8250cda 0xdd41ca89df07a2)) (q (w 0x116c23180090fd2 0x151430786590942 0x1a3439c861d0c46 0x3ac01886ef05ee) (w 0x237c3cd866d104a 0x40038a590a1a 0x8c0138017002a 0x15ac0174009802e)))) (q (q (q (w 0x187426888a509f6 0x15541ab80830822 0x1e6c38b849102ce 0x5415a8a590a1a) (w 0x40048027002e 0x2428688248013 0x1b41444009802e 0xa0414180890fba)) (q (w 0x212007c8b900b2 0xaac54e401792f6 0x13140d685631252 0x3d40d8808d09a6) (w 0x10d4367402789ba 0x28c441e80950032 0xd22018c259052a 0x196430e84a500ae))) (q (q (w 0x24cc01886070c02 0x1ac35787f3000e 0x3c10a841114b2 0x2425a80730a16) (w 0x3d400b82950002 0xc6000800914b2 0xe443f480d7002d 0x1b3c21a83930032)) (q (w 0x104400780310566 0xb0c3f9850b042a 0x12d44998a5900e6 0x407a8295000e) (w 0x40c20c400f8012 0x5e3c986c10132 0x27f430386e50d91 0x4dc00c8017004e))))) (q (q (q (q (w 0x6ac0e4810f09f6 0x10441c282ab059e 0x158c43b89ad153a 0x21c04b81ad098a) (w 0x3d414a81b109a6 0x5e000800909ba 0x4004800f0026 0x6401f86ce801f)) (q (w 0x15f42168441103e 0x1fcc285807f0822 0xa54003893300e6 0x4e00780090002) (w 0x130445c808900b1 0x414a84b50026 0xa2a009c00f0012 0x13742f480bd00a2))) (q (q (w 0xa54003800f0026 0x3e004800101ea 0x24012850b00e5 0x8ec2564013801e) (w 0x4e007813b0026 0x3c09d8717002d 0x28f200bc0010026 0x17f2013c35f0392)) (q (w 0x14405e802312f6 0x5c2ab88c1004e 0x24007801309ba 0x26000800701ea) (w 0x44007c97b13c1 0x24da009ca59000e 0xdcc06e83950182 0x1a5c00c890d103e)))) (q (q (q (w 0x2444f080d90c1e 0x291c506897b0c3a 0x29640008511052a 0x24cc00487e505f2) (w 0x5e3f98259000e 0x6404884110039 0x207c06882a301e6 0x3c441b86010056)) (q (w 0x2934029861d01da 0x201412c82f9052a 0x12401a401d8e7e 0x14b451f80f28063) (w 0x133441b82df0056 0x14c00e861d01da 0x205c3578031149a 0xbe452c88050e7e))) (q (q (w 0xe1a00ec2ab04b2 0xae17c81e1044e 0xec415188a9050d 0x1ab401585b10312) (w 0x74285873b1002 0xac4156825914b2 0x40358017001e 0x1c49987f30026)) (q (w 0xb0c52c80090fca 0x142c4bd8910802f 0x5c01280230586 0x116c4e24017800e) (w 0x1874344842d1336 0x1a5c053860f0032 0x207c007801d852a 0x243f2801300c6)))))) (q (q (q (q (q (w 0x96452c80071266 0x17c00080170fe6 0x279a007c001002e 0x2400082e10722) (w 0x5e009800f096a 0x8c40f6822b0071 0x1a5c078825105ce 0x5c40f85cf0152)) (q (w 0x1f9417c88050d5e 0x1c49987f30012 0x452c801300d6 0x291c14b883e804b) (w 0x2a430f85d90d2e 0x207c427846107b6 0x1f94012850b002e 0x1c49987f30012))) (q (q (w 0x230c0fa40178026 0x2924012c4a70236 0x2904367803d0882 0x110401286a88057) (w 0xac28586cd007a 0x3c400e83fd049e 0xb0c0318a41103e 0x1f9417c8a59002e)) (q (w 0x1c49987f30012 0x3e00780130002 0x3e00789a713c1 0x4ec08b80930585) (w 0x452c806b001e 0x1e6c08a8700801f 0x134a009c0070022 0xb8c0d68599061e)))) (q (q (q (w 0x180430788431252 0x3c523861d0c42 0x9640d880070022 0x4414a80c705f2) (w 0x440048045000e 0x5e0098015000e 0x209433680eb069d 0x5c28688df104e)) (q (w 0x2400380150026 0x8c0594015801e 0x1c0008015003b 0x440048044802b) (w 0xdfc0064025800e 0x129425080190732 0x210c32c857706e2 0x3ac3108623016a))) (q (q (w 0x1c64386870b148e 0x440078295101a 0x9417c8015000e 0x364bd809d009a) (w 0xe5447c83750015 0x12843f486ef08b6 0x3ac32c80b50486 0xc64412866d0c46)) (q (w 0x237c3d9879b104e 0x2414a800d0a1a 0x740078015000e 0x2fa005c0070002) (w 0x114c00c86d90836 0x1c24452888306e2 0x1c6c523801f0c3a 0xa5440687190e06))))) (q (q (q (q (w 0x44000800f0012 0x4c00b800b000e 0xe9c268400d92f6 0x1d84256841101ce) (w 0x22941b8802f02d6 0x1c4c412866d0c3a 0xa54006850d0632 0x3c00580070022)) (q (w 0x1baa006c0010012 0x25ec381808f08fa 0x1c008800f0002 0x12009c00d0016) (w 0x1c4c281872d02fe 0xc009850d0f66 0x2c51a800d0276 0x3c00480070022))) (q (q (w 0x137453e40038002 0x3c00080030012 0xe4208a5b0003 0xa72002c011015d) (w 0x85401640098002 0x1dc40018005030e 0x24000876f000e 0xe000801b1082)) (q (w 0x16003801109ae 0x43c0850d0005 0x160028001866e 0x28b2003c0650005) (w 0x14e417d82a5099e 0x2e03780028013 0x642001ca590005 0x6c447381b503fe)))) (q (q (q (w 0x137453e84dd14a2 0x2c00380050006 0xe141f589b6801b 0x137410a8009145a) (w 0x340038a7d06e2 0x2c002800309ba 0x275c1d180bc800f 0x1400680030042)) (q (w 0x6000800b000e 0x2a0c0004003865e 0x1e1998000800b 0x12000c3270001) (w 0x14cc3fb400994b2 0x1b3c336801902fe 0x1ecc1bc808706e2 0x84c106806f078e))) (q (q (w 0x6c400480050a1a 0x1bf400284d70002 0x1bc002400b800a 0x1ecc3368532801b) (w 0x1434109820d11be 0x2a007c3710032 0x21c002400b8006 0x2e003800a8023)) (q (w 0x225a009c4b90009 0x1e0400ac20d0426 0xdc40f7850d0d9e 0x5e0098003000a) (w 0x1dfc36680950029 0x5c00980050a1e 0x135c00240158006 0x28ac0024015802a))))))))) (q (q (q (w 0x135c00a8013028e 0x560008007000a 0x2ac2ab80270725 0x5e26e80150016) (w 0x117c37788cd13c5 0x175200cc0050a1a 0x26004800d002e 0x5c401482491409)) (q (w 0x137401b80110712 0x11d2008c0150016 0x155c1b880f505ae 0x5400584dd006e) (w 0x4c00c88de8017 0x14004800d0016 0x2400883c68013 0x1452c8005001a))) (q (q (w 0x12004c00509ae 0x1437e8009001e 0x1426b800514b2 0xe00280230006) (w 0xf1c001817f0029 0x1c00284d7000a 0x2 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h55 h59 h61 h95 h97 h103 h104 h117
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u101 := (R (R (R (R u103 (R Z2008 u71 71) 103) u104 104) u111 111) u119 119)
  have u99 := (R (R (R (R u103 (R Z2009 u71 71) 103) u104 104) u111 111) u119 119)
  have u35 := (R u99 Z1746 99)
  have u37 := (R u101 Z1852 101)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4141,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1120 82),(R (R (R Z2191 u35 35) u47 47) u59 59),Z3572⟩,⟨(R u65 Z452 65),(R u82 Z1316 82),Z2363,Z3861⟩,⟨Z657,Z1509,(R Z2802 u117 117),Z3965⟩,⟨Z822,(R u34 Z1812 34),(R (R Z3118 u123 123) u128 128),(R Z4045 u117 117)⟩⟩,⟨⟨⟨Z172,(R Z4158 u117 117),Z172,Z172⟩,Z1190,Z2242,Z3616⟩,⟨Z530,(R (R Z1366 u31 31) u59 59),(R (R Z2458 u47 47) u64 64),Z3902⟩,⟨Z714,Z1545,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3983⟩,⟨(R u82 Z906 82),(R u101 (R u98 Z1936 98) 101),(R (R Z3225 u125 125) u128 128),Z4063⟩⟩,⟨⟨Z275,Z1223,Z2268,Z3724⟩,⟨Z588,Z1420,(R u98 (R u82 Z2577 82) 98),Z3924⟩,⟨Z780,(R Z1627 u31 31),(R Z2963 u125 125),(R Z4008 u117 117)⟩,⟨(R u18 Z974 18),Z2089,Z3341,Z4091⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z1274,Z2332,Z3774⟩,⟨Z622,Z1453,Z2680,Z3946⟩,⟨Z797,(R u98 Z1736 98),Z3003,Z4027⟩,⟨Z1032,(R u34 Z2131 34),Z3488,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4145,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u55 Z1133 55),Z2200,Z3579⟩,⟨(R Z483 u2 2),(R u82 Z1325 82),Z2368,Z3873⟩,⟨Z667,Z1516,(R u63 (R u55 Z2815 55) 63),Z3971⟩,⟨(R u18 (R u1 Z833 1) 18),(R u99 (R u98 Z1829 98) 99),(R Z3123 u128 128),Z4049⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4162,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1197,Z2253,Z3632⟩,⟨Z541,(R Z1391 u123 123),(R (R Z2483 u104 104) u111 111),Z3909⟩,⟨Z720,(R u127 (R u95 Z1586 95) 127),Z2912,Z3987⟩,⟨(R u82 Z914 82),(R u98 Z1949 98),(R Z3229 u128 128),Z4069⟩⟩,⟨⟨(R u7 Z302 7),Z1227,Z2273,Z3737⟩,⟨Z599,Z1430,Z2594,Z3930⟩,⟨Z784,(R (R Z1631 u31 31) u64 64),Z2968,Z4012⟩,⟨(R u18 Z985 18),Z2096,Z3432,Z4099⟩⟩,⟨⟨Z406,Z1283,Z2342,Z3816⟩,⟨Z630,(R (R Z1473 u31 31) u61 61),Z2691,Z3952⟩,⟨Z808,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3015,Z4031⟩,⟨(R Z1074 u117 117),(R u34 Z2137 34),Z3495,(R Z4128 u117 117)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4149,Z88,Z88⟩,(R u55 (R u7 Z1145 7) 55),Z2223,Z3591⟩,⟨Z512,(R u82 Z1334 82),Z2374,Z3878⟩,⟨Z694,Z1533,Z2859,Z3975⟩,⟨(R u82 (R u65 Z859 65) 82),(R u103 (R u101 Z1880 101) 103),(R (R Z3199 u61 61) u64 64),Z4055⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4166,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1205,Z2257,Z3639⟩,⟨Z545,Z1399,Z2488,Z3914⟩,⟨Z724,(R u127 (R u95 Z1594 95) 127),(R (R Z2938 u59 59) u61 61),Z3997⟩,⟨Z940,Z2031,Z3321,Z4073⟩⟩,⟨⟨(R (R u7 Z323 7) u39 39),Z1236,(R (R Z2299 u47 47) u61 61),Z3756⟩,⟨Z612,Z1437,(R u99 Z2630 99),Z3936⟩,⟨Z788,(R u95 Z1638 95),Z2989,Z4017⟩,⟨(R u82 Z998 82),Z2109,Z3452,Z4116⟩⟩,⟨⟨(R u65 Z437 65),(R u18 Z1290 18),Z2351,Z3837⟩,⟨Z634,Z1500,(R u55 Z2713 55),Z3957⟩,⟨Z814,(R u103 (R u99 Z1789 99) 103),(R (R Z3092 u59 59) u64 64),Z4035⟩,⟨(R u18 Z1083 18),(R u98 Z2152 98),Z3505,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4154,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1178 u71 71) u119 119),Z2230,Z3602⟩,⟨Z522,Z1355,Z2381,Z3896⟩,⟨Z703,Z1539,(R u55 Z2865 55),Z3979⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1916 34),Z3221,Z4059⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z1216,Z2262,Z3716⟩,⟨Z560,Z1404,(R u34 (R u18 Z2551 18) 34),Z3918⟩,⟨(R (R Z772 u71 71) u111 111),(R u127 (R u95 Z1599 95) 127),(R (R Z2959 u123 123) u125 125),Z4004⟩,⟨Z967,Z2076,Z3328,Z4077⟩⟩,⟨⟨Z391,Z1248,(R (R Z2325 u111 111) u125 125),Z3762⟩,⟨Z616,Z1441,Z2668,Z3940⟩,⟨Z793,(R u34 (R u1 Z1669 1) 34),Z2994,Z4023⟩,⟨(R u82 Z1009 82),Z2117,Z3462,Z4120⟩⟩,⟨⟨(R u65 Z446 65),(R u18 Z1302 18),Z2358,Z3854⟩,⟨Z648,Z1504,Z2776,Z3961⟩,⟨Z818,(R u99 (R Z1796 u97 97) 99),(R Z3097 u64 64),Z4041⟩,⟨(R u18 Z1094 18),(R u98 Z2160 98),Z3546,Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4142,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1121 82),(R (R Z2193 u47 47) u59 59),Z3574⟩,⟨Z455,(R u82 Z1319 82),Z2364,Z3864⟩,⟨Z659,Z1510,(R Z2804 u117 117),Z3966⟩,⟨Z823,(R u34 Z1813 34),(R (R Z3119 u123 123) u128 128),Z4046⟩⟩,⟨⟨⟨Z176,(R Z4159 u117 117),Z176,Z176⟩,Z1191,Z2247,Z3618⟩,⟨Z531,(R (R Z1367 u31 31) u59 59),(R (R Z2459 u47 47) u64 64),Z3903⟩,⟨Z715,Z1546,(R (R Z2907 u119 119) u128 128),Z3984⟩,⟨(R u82 Z907 82),(R u101 (R u98 Z1937 98) 101),(R (R Z3226 u125 125) u128 128),Z4064⟩⟩,⟨⟨Z287,Z1224,Z2269,Z3730⟩,⟨Z590,Z1424,(R u98 (R u82 Z2583 82) 98),Z3925⟩,⟨Z781,(R (R Z1628 u31 31) u64 64),(R (R Z2964 u123 123) u125 125),Z4009⟩,⟨(R u18 Z981 18),Z2091,Z3384,(R Z4093 u117 117)⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z1277,Z2333,Z3793⟩,⟨Z625,(R (R Z1469 u31 31) u61 61),Z2681,Z3947⟩,⟨Z804,(R u98 Z1737 98),Z3004,Z4028⟩,⟨Z1038,(R u34 Z2132 34),Z3489,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4146,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u55 Z1136 55),(R u99 Z2205 99),Z3582⟩,⟨Z486,(R u82 Z1329 82),Z2369,Z3874⟩,⟨Z668,Z1525,(R u63 (R u55 Z2817 55) 63),Z3972⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1839 98),Z3177,Z4050⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4163,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1199,Z2254,Z3633⟩,⟨Z542,Z1394,(R (R Z2484 u111 111) u128 128),Z3911⟩,⟨Z721,(R u127 (R u95 Z1588 95) 127),Z2922,Z3988⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1950 98),Z3317,Z4070⟩⟩,⟨⟨(R u7 Z305 7),Z1228,Z2276,Z3739⟩,⟨Z600,Z1432,(R u55 Z2601 55),Z3931⟩,⟨Z785,(R u95 Z1634 95),Z2969,Z4013⟩,⟨(R u18 Z986 18),Z2097,Z3437,Z4101⟩⟩,⟨⟨(R u1 Z411 1),Z1286,Z2343,Z3823⟩,⟨Z631,(R u95 Z1474 95),Z2692,Z3954⟩,⟨Z810,(R u103 (R u99 Z1777 99) 103),Z3016,Z4032⟩,⟨Z1076,(R u98 Z2145 98),Z3496,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4150,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u55 (R u7 Z1148 7) 55),Z2224,Z3593⟩,⟨Z513,Z1337,Z2375,Z3879⟩,⟨Z695,Z1534,(R u55 Z2860 55),(R Z3976 u117 117)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u103 (R u101 Z1882 101) 103),(R (R Z3200 u61 61) u64 64),Z4056⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4167,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1212,Z2258,Z3641⟩,⟨Z547,Z1400,Z2511,Z3915⟩,⟨Z725,(R u127 (R u95 Z1595 95) 127),Z2946,Z3998⟩,⟨Z950,Z2064,Z3324,(R Z4074 u117 117)⟩⟩,⟨⟨Z353,Z1239,(R (R (R Z2300 u37 37) u47 47) u61 61),Z3758⟩,⟨Z613,Z1438,(R (R Z2642 u119 119) u123 123),Z3937⟩,⟨Z789,Z1643,Z2990,Z4018⟩,⟨(R u82 Z1000 82),(R Z2112 u97 97),Z3456,Z4117⟩⟩,⟨⟨(R u65 Z440 65),(R u18 Z1293 18),Z2354,Z3840⟩,⟨Z643,Z1501,Z2753,Z3958⟩,⟨Z815,(R u103 (R u99 Z1790 99) 103),(R (R Z3093 u59 59) u64 64),Z4036⟩,⟨(R u18 Z1087 18),(R u98 Z2154 98),Z3510,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z4155,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,Z1182,Z2233,Z3613⟩,⟨Z524,(R Z1362 u31 31),Z2435,Z3897⟩,⟨Z705,Z1540,(R u55 Z2866 55),Z3980⟩,⟨(R u82 Z901 82),(R u34 Z1917 34),Z3222,(R Z4060 u117 117)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z1217,Z2265,Z3718⟩,⟨Z562,Z1407,(R u34 (R u18 Z2557 18) 34),Z3919⟩,⟨Z777,(R u95 Z1600 95),(R (R Z2960 u123 123) u125 125),Z4005⟩,⟨Z970,Z2080,Z3333,Z4078⟩⟩,⟨⟨Z393,Z1259,Z2329,Z3763⟩,⟨Z617,Z1442,Z2670,Z3943⟩,⟨Z794,(R u34 Z1720 34),Z2995,Z4024⟩,⟨(R u82 Z1011 82),(R u34 Z2119 34),Z3463,Z4121⟩⟩,⟨⟨(R u65 Z447 65),(R u18 Z1303 18),Z2359,Z3858⟩,⟨Z651,Z1506,Z2793,Z3962⟩,⟨Z819,Z1799,Z3111,Z4042⟩,⟨(R u82 Z1109 82),(R u98 Z2163 98),Z3547,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4143 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1126,(R (R (R Z2195 u35 35) u47 47) u59 59),Z3575⟩,⟨Z460,(R u82 Z1322 82),Z2365,Z3866⟩,⟨Z663,Z1513,(R u63 (R u55 Z2808 55) 63),Z3967⟩,⟨Z824,(R u99 (R u98 Z1827 98) 99),(R (R Z3120 u123 123) u128 128),Z4047⟩⟩,⟨⟨⟨Z184,(R Z4160 u117 117),Z184,Z184⟩,Z1192,Z2250,Z3619⟩,⟨Z532,(R u95 Z1368 95),(R (R Z2460 u47 47) u64 64),Z3907⟩,⟨Z718,Z1547,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3985⟩,⟨(R u82 Z910 82),(R u101 (R u98 Z1938 98) 101),(R (R Z3227 u125 125) u128 128),Z4065⟩⟩,⟨⟨Z288,Z1225,Z2270,Z3733⟩,⟨Z593,Z1426,(R u98 (R u82 Z2586 82) 98),Z3926⟩,⟨Z782,(R (R Z1629 u31 31) u64 64),Z2965,Z4010⟩,⟨(R u18 Z982 18),Z2093,Z3385,Z4095⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z1280,Z2339,Z3794⟩,⟨Z626,(R (R Z1470 u31 31) u61 61),Z2682,Z3950⟩,⟨Z805,(R u98 Z1739 98),Z3010,(R Z4029 u117 117)⟩,⟨Z1043,(R u34 Z2134 34),Z3491,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4147,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u55 (R u7 Z1139 7) 55),(R u99 Z2211 99),Z3585⟩,⟨Z497,(R u82 Z1331 82),Z2370,Z3875⟩,⟨Z670,Z1530,(R u63 (R u55 Z2821 55) 63),Z3973⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1840 98),Z3196,Z4051⟩⟩,⟨⟨⟨Z194,Z4164,Z194,Z194⟩,Z1200,Z2255,Z3635⟩,⟨Z543,Z1395,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3912⟩,⟨Z722,(R u127 (R u95 Z1589 95) 127),(R (R Z2934 u59 59) u61 61),Z3995⟩,⟨Z917,Z2026,Z3318,Z4071⟩⟩,⟨⟨(R u7 Z308 7),Z1229,Z2283,Z3741⟩,⟨Z605,Z1433,(R u55 Z2607 55),Z3934⟩,⟨Z786,(R u95 Z1635 95),Z2971,Z4014⟩,⟨Z995,Z2102,Z3439,Z4114⟩⟩,⟨⟨(R u1 Z421 1),Z1287,Z2344,Z3833⟩,⟨Z632,(R u95 Z1485 95),Z2697,Z3955⟩,⟨Z812,(R u103 (R u99 Z1778 99) 103),Z3017,Z4033⟩,⟨(R u18 Z1077 18),(R u98 Z2148 98),Z3498,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4152,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u95 Z1160 95),Z2228,Z3595⟩,⟨Z518,Z1341,Z2377,Z3881⟩,⟨Z701,Z1536,(R u55 Z2862 55),Z3977⟩,⟨(R u82 (R u65 Z864 65) 82),(R u103 (R u101 Z1893 101) 103),(R (R Z3201 u61 61) u64 64),Z4057⟩⟩,⟨⟨(R u1 Z211 1),Z1214,Z2259,Z3697⟩,⟨Z548,Z1401,(R (R Z2537 u97 97) u117 117),Z3916⟩,⟨(R (R Z747 u31 31) u47 47),(R u127 (R u95 Z1597 95) 127),Z2947,Z3999⟩,⟨Z952,Z2067,Z3325,Z4075⟩⟩,⟨⟨(R u7 Z354 7),Z1242,(R (R (R Z2302 u37 37) u47 47) u61 61),Z3759⟩,⟨Z614,Z1439,Z2647,Z3938⟩,⟨Z790,(R Z1658 u128 128),Z2991,Z4019⟩,⟨(R u82 Z1007 82),(R Z2114 u97 97),Z3458,Z4118⟩⟩,⟨⟨(R u65 Z441 65),(R u18 Z1297 18),Z2356,Z3848⟩,⟨Z645,Z1502,Z2762,Z3959⟩,⟨Z816,(R u103 (R u99 Z1791 99) 103),(R (R Z3094 u59 59) u64 64),Z4039⟩,⟨(R u18 Z1088 18),(R u98 Z2157 98),Z3521,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4156,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,Z1184,Z2235,Z3614⟩,⟨Z525,(R (R Z1363 u31 31) u59 59),Z2446,Z3900⟩,⟨Z706,Z1541,(R u55 Z2869 55),Z3981⟩,⟨(R u82 Z902 82),(R u34 Z1918 34),Z3223,Z4061⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z1218,Z2266,Z3719⟩,⟨Z564,Z1412,(R u34 (R u18 Z2560 18) 34),Z3922⟩,⟨Z778,Z1606,(R (R Z2961 u123 123) u125 125),Z4006⟩,⟨(R u18 Z971 18),Z2086,Z3337,Z4081⟩⟩,⟨⟨(R Z400 u71 71),Z1260,Z2330,Z3764⟩,⟨Z618,Z1443,Z2678,Z3944⟩,⟨Z795,(R u34 (R Z1729 u2 2) 34),Z2997,Z4025⟩,⟨(R u82 Z1012 82),(R u34 Z2125 34),Z3465,Z4122⟩⟩,⟨⟨(R u65 Z449 65),(R u18 Z1305 18),Z2361,Z3859⟩,⟨Z653,Z1507,Z2794,Z3963⟩,⟨Z820,(R u34 Z1810 34),Z3112,Z4043⟩,⟨(R u82 Z1113 82),Z2166,Z3553,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4144 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1129,(R (R (R Z2196 u35 35) u47 47) u59 59),Z3578⟩,⟨Z472,(R u82 Z1323 82),Z2367,Z3868⟩,⟨Z664,Z1515,(R u63 (R u55 Z2811 55) 63),Z3970⟩,⟨Z827,(R u99 (R u98 Z1828 98) 99),(R (R Z3122 u123 123) u128 128),Z4048⟩⟩,⟨⟨⟨Z185,(R Z4161 u117 117),Z185,Z185⟩,Z1196,Z2252,Z3620⟩,⟨Z539,(R u95 Z1372 95),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3908⟩,⟨Z719,(R u127 (R u95 Z1583 95) 127),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3986⟩,⟨(R u82 Z912 82),(R u98 Z1948 98),(R Z3228 u125 125),Z4068⟩⟩,⟨⟨(R Z296 u66 66),Z1226,Z2271,Z3735⟩,⟨Z594,Z1427,(R u98 (R u82 Z2587 82) 98),Z3929⟩,⟨Z783,(R (R Z1630 u31 31) u64 64),Z2966,Z4011⟩,⟨(R u18 Z983 18),Z2094,Z3412,Z4097⟩⟩,⟨⟨(R Z405 u104 104),Z1282,Z2341,Z3799⟩,⟨Z628,(R (R Z1471 u31 31) u61 61),Z2690,Z3951⟩,⟨Z807,(R u98 Z1742 98),Z3013,Z4030⟩,⟨Z1046,(R u34 Z2135 34),Z3493,Z4127⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4148,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u55 Z1142 55),(R (R Z2219 u111 111) u123 123),Z3589⟩,⟨Z498,(R u82 Z1332 82),Z2371,Z3876⟩,⟨Z671,Z1532,(R u63 (R u55 Z2824 55) 63),Z3974⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1841 98),(R (R Z3198 u61 61) u64 64),Z4054⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4165,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1202,Z2256,Z3637⟩,⟨Z544,Z1398,(R (R (R Z2486 u104 104) u111 111) u128 128),(R Z3913 u117 117)⟩,⟨Z723,(R u127 (R u95 Z1592 95) 127),(R (R Z2935 u59 59) u61 61),Z3996⟩,⟨Z922,Z2029,Z3319,Z4072⟩⟩,⟨⟨(R u7 Z317 7),Z1235,(R (R (R Z2297 u37 37) u47 47) u61 61),Z3745⟩,⟨Z611,Z1436,(R u99 Z2623 99),(R Z3935 u117 117)⟩,⟨Z787,(R u95 Z1637 95),Z2978,Z4016⟩,⟨(R u82 Z997 82),Z2103,Z3445,Z4115⟩⟩,⟨⟨(R u1 Z423 1),Z1288,Z2345,Z3835⟩,⟨Z633,(R Z1498 u125 125),(R u55 Z2704 55),(R Z3956 u117 117)⟩,⟨Z813,(R u99 Z1780 99),Z3071,Z4034⟩,⟨(R u18 Z1082 18),(R u98 Z2151 98),Z3500,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4153 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u95 Z1166 95),Z2229,Z3596⟩,⟨Z519,Z1344,Z2380,Z3895⟩,⟨Z702,Z1538,(R u55 Z2863 55),Z3978⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R u101 (R Z1903 u97 97) 101) u117 117),Z3220,Z4058⟩⟩,⟨⟨(R u65 Z225 65),Z1215,Z2261,Z3706⟩,⟨Z559,Z1403,(R (R Z2539 u97 97) u117 117),Z3917⟩,⟨(R u95 Z756 95),(R u127 (R u95 Z1598 95) 127),Z2948,Z4000⟩,⟨Z964,Z2070,Z3327,Z4076⟩⟩,⟨⟨(R u7 Z363 7),Z1247,(R u101 Z2307 101),Z3760⟩,⟨Z615,Z1440,Z2652,Z3939⟩,⟨Z791,(R u34 (R u1 Z1668 1) 34),Z2992,Z4020⟩,⟨(R u82 Z1008 82),(R Z2116 u97 97),Z3460,(R Z4119 u117 117)⟩⟩,⟨⟨(R u65 Z443 65),(R u18 Z1299 18),Z2357,Z3849⟩,⟨Z646,Z1503,Z2773,Z3960⟩,⟨Z817,(R u99 Z1792 99),(R (R Z3096 u59 59) u64 64),Z4040⟩,⟨(R u18 Z1089 18),(R u98 Z2158 98),Z3524,(R Z4136 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4157,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,Z1187,Z2240,Z3615⟩,⟨Z529,(R (R Z1364 u31 31) u59 59),Z2448,Z3901⟩,⟨Z711,Z1542,Z2898,Z3982⟩,⟨(R u82 Z903 82),(R u34 Z1922 34),(R (R Z3224 u125 125) u128 128),Z4062⟩⟩,⟨⟨Z247,Z1222,Z2267,Z3722⟩,⟨Z565,Z1413,(R u34 (R u18 Z2561 18) 34),Z3923⟩,⟨Z779,Z1617,(R Z2962 u123 123),(R Z4007 u117 117)⟩,⟨(R u18 Z972 18),Z2088,Z3339,Z4085⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z1271,Z2331,Z3765⟩,⟨Z621,Z1445,Z2679,Z3945⟩,⟨Z796,(R u98 Z1735 98),Z2998,Z4026⟩,⟨Z1023,(R u34 Z2128 34),Z3467,Z4123⟩⟩,⟨⟨(R u65 Z450 65),(R u18 Z1306 18),Z2362,Z3860⟩,⟨Z654,Z1508,Z2795,Z3964⟩,⟨Z821,(R u34 Z1811 34),Z3113,Z4044⟩,⟨(R u82 Z1115 82),Z2170,Z3559,Z4140⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
