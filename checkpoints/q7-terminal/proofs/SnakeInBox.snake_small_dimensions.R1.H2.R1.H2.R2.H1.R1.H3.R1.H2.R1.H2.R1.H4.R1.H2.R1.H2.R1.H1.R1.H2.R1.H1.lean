import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit003456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 20, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 20, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit003456
namespace Q7.Orbit003456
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
    (ports : Ports p a b c d e len = [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit003456
namespace Cert003456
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
end Cert003456
namespace Cert003456
open Q7.Orbit003456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 20, 36, 56]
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
end Cert003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 36 56 = [0, 0, 3, 4, 5, 6] := by decide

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
end Q7.Orbit003456

namespace Q7.Orbit003456
open Cert003456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit003456


open Q7.Orbit003456 Cert003456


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
private def s2599544 : Store4 := (node (node (node (node (node (lf 57349) (lf 29141420695613) (lf 2056437) (lf 57349)) (node (lf 3691143191) (lf 72583069925573) (lf 122611587621119) (lf 57349)) (node (lf 127002654089383) (lf 13289373906) (lf 3522871) (lf 57349)) (node (lf 3959857203) (lf 11343290601) (lf 57349) (lf 57349))) (node (node (lf 11074183301) (lf 139098758422717) (lf 434293) (lf 57349)) (node (lf 73761) (lf 181425459019852) (lf 16175325441) (lf 57349)) (node (lf 8559901840917436612777) (lf 17050953801823) (lf 3211615) (lf 57349)) (node (lf 93091567845043334852001845) (lf 112715311751405) (lf 57349) (lf 57349))) (node (node (lf 2751602697) (lf 87423456911551) (lf 6107930747) (lf 57349)) (node (lf 4362330145) (lf 6376005711) (lf 3482023) (lf 57349)) (node (lf 15906349229) (lf 107595726633752241019568229) (lf 3539313) (lf 57349)) (node (lf 747702003695026359) (lf 96224382165231) (lf 57349) (lf 57349))) (node (node (lf 7674638256167648854161) (lf 96715246376994623854198849) (lf 114850166887069164680200317) (lf 57349)) (node (lf 125906229502117) (lf 79730767929553) (lf 3162411) (lf 57349)) (node (lf 9350211280945) (lf 108200263123375765546926183) (lf 125351037632528) (lf 57349)) (node (lf 12148203705) (lf 97320806916337) (lf 57349) (lf 57349)))) (node (node (node (lf 9798992004) (lf 15946475905085) (lf 1859835) (lf 57349)) (node (lf 10671513751) (lf 15503843527) (lf 999929975939268863) (lf 57349)) (node (lf 1035901593252593831) (lf 6376104027) (lf 3473729) (lf 57349)) (node (lf 12282405043) (lf 1974505) (lf 57349) (lf 57349))) (node (node (lf 4764803079) (lf 69822948319295) (lf 15370002677) (lf 57349)) (node (lf 120407194837147) (lf 14631420108) (lf 12953985281) (lf 57349)) (node (lf 1532077) (lf 10672103647) (lf 3457381) (lf 57349)) (node (lf 9002677744081554522293) (lf 774731303007158509) (lf 57349) (lf 57349))) (node (node (lf 9731874953) (lf 140200014995647) (lf 17114833147) (lf 57349)) (node (lf 106112604151969) (lf 7449862223) (lf 3293449) (lf 57349)) (node (lf 4228177967) (lf 6051631064243754516709) (lf 3375485) (lf 57349)) (node (lf 675631216322822327) (lf 783765988576198895) (lf 57349) (lf 57349))) (node (node (lf 7748434236364146507923) (lf 96718788079794783735218241) (lf 6937038755384451350781) (lf 57349)) (node (lf 1368103) (lf 745555) (lf 3178801) (lf 57349)) (node (lf 62123548155953) (lf 747706404963156199) (lf 1474612) (lf 57349)) (node (lf 11342880953) (lf 1007733) (lf 57349) (lf 57349)))) (node (node (node (lf 4630585349) (lf 68722497069117) (lf 1466595) (lf 57349)) (node (lf 12282224791) (lf 9195528391) (lf 855805990965035263) (lf 57349)) (node (lf 89464347826477860343037993) (lf 8389238877) (lf 3227975) (lf 57349)) (node (lf 1482805) (lf 42337976590445) (lf 57349) (lf 57349))) (node (node (lf 10134560903) (lf 69822143012927) (lf 3691831415) (lf 57349)) (node (lf 8117197977754633715869) (lf 7315431501) (lf 3227907) (lf 57349)) (node (lf 4094042157) (lf 10672398559) (lf 3424615) (lf 57349)) (node (lf 93692562848043878316441655) (lf 25845436391535) (lf 57349) (lf 57349))) (node (node (lf 1155085) (lf 140198404350143) (lf 12551446779) (lf 57349)) (node (lf 2752336175141) (lf 16040845519) (lf 3178789) (lf 57349)) (node (lf 12819161263) (lf 6051414895859955728613) (lf 3506557) (lf 57349)) (node (lf 3557220409) (lf 1974385) (lf 57349) (lf 57349))) (node (node (lf 3556810773) (lf 1613893) (lf 2089087) (lf 57349)) (node (lf 56625318928423) (lf 761939) (lf 3473717) (lf 57349)) (node (lf 132502493978801) (lf 22546767208553) (lf 1867876) (lf 57349)) (node (lf 4228358203) (lf 417911) (lf 57349) (lf 57349)))) (node (node (node (lf 10000343173) (lf 139098758537405) (lf 6779019381) (lf 57349)) (node (lf 270359) (lf 74780750938310) (lf 35741712244865) (lf 57349)) (node (lf 75328426139817) (lf 85775598960861) (lf 3244363) (lf 57349)) (node (lf 93088026142251970527117365) (lf 42339587104877) (lf 57349) (lf 57349))) (node (node (lf 11208417415) (lf 69822142931007) (lf 12350128372) (lf 57349)) (node (lf 122608365461663) (lf 15906414797) (lf 3326211) (lf 57349)) (node (lf 11074412717) (lf 15504023779) (lf 3375473) (lf 57349)) (node (lf 93696104550835243178197047) (lf 25847046922351) (lf 57349) (lf 57349))) (node (node (lf 96217938927759) (lf 26942129037377) (lf 33541346664573) (lf 57349)) (node (lf 55525673181221) (lf 16174932177) (lf 3408169) (lf 57349)) (node (lf 1450033) (lf 21445242380391) (lf 3441023) (lf 57349)) (node (lf 22544350879801) (lf 111222946652335306103963761) (lf 57349) (lf 57349))) (node (node (lf 98966516678805) (lf 15369609413) (lf 115454703592861072469524607) (lf 57349)) (node (lf 10847144885805367279655) (lf 1409851485) (lf 3408183) (lf 57349)) (node (lf 132500883349681) (lf 15369822441) (lf 2080894) (lf 57349)) (node (lf 16845889723) (lf 680035) (lf 57349) (lf 57349))))) (node (node (node (node (lf 141838207991812) (lf 68723839295549) (lf 1859829) (lf 57349)) (node (lf 3691241495) (lf 1630279) (lf 105019401576703) (lf 57349)) (node (lf 127005875364007) (lf 10068148434) (lf 3375425) (lf 57349)) (node (lf 1275502643) (lf 16175112425) (lf 57349) (lf 57349))) (node (node (lf 13221666949) (lf 5756158869102220755133) (lf 2072821) (lf 57349)) (node (lf 10330428887256675811350) (lf 1695949) (lf 12954099969) (lf 57349)) (node (lf 8559901840917436596393) (lf 17050953703519) (lf 3375461) (lf 57349)) (node (lf 93091567845043334852050997) (lf 95123125706989) (lf 57349) (lf 57349))) (node (node (lf 9740061023700099579913) (lf 140200015044799) (lf 3960447099) (lf 57349)) (node (lf 4362313761) (lf 7449747535) (lf 3514795) (lf 57349)) (node (lf 2617647151) (lf 107595726417583856952295525) (lf 3391859) (lf 57349)) (node (lf 675644409657098423) (lf 113816568127727) (lf 57349) (lf 57349))) (node (node (lf 1543675923) (lf 96718788151856776088109121) (lf 114850166887069163874893949) (lf 57349)) (node (lf 125903008342181) (lf 9732759761) (lf 3195179) (lf 57349)) (node (lf 62126769414193) (lf 108200263123375765546877031) (lf 1277980) (lf 57349)) (node (lf 12953510073) (lf 6494190790227443695857) (lf 57349) (lf 57349)))) (node (node (node (lf 1089541) (lf 68723034038333) (lf 1728763) (lf 57349)) (node (lf 12282126487) (lf 1892551) (lf 855814787863412991) (lf 57349)) (node (lf 1035901593789513895) (lf 16846151899) (lf 3522881) (lf 57349)) (node (lf 9866485939) (lf 1384681) (lf 57349) (lf 57349))) (node (node (lf 2617434119) (lf 25842214772799) (lf 12148580597) (lf 57349)) (node (lf 85837127663775208867840029) (lf 1679437) (lf 864823086763983105) (lf 57349)) (node (lf 1532079) (lf 87428288962783) (lf 3539301) (lf 57349)) (node (lf 9002677730887414988981) (lf 1957999) (lf 57349) (lf 57349))) (node (node (lf 11342487689) (lf 140198404382911) (lf 14698914043) (lf 57349)) (node (lf 1351717) (lf 14966989007) (lf 3408153) (lf 57349)) (node (lf 7449600047) (lf 6051414891461640732901) (lf 3391869) (lf 57349)) (node (lf 1515577) (lf 783739600297132271) (lf 57349) (lf 57349))) (node (node (lf 3556925461) (lf 9445453642847357485249) (lf 6936966697790413422845) (lf 57349)) (node (lf 30239724216359) (lf 155731) (lf 3375413) (lf 57349)) (node (lf 62123548352561) (lf 747706405768462567) (lf 1490998) (lf 57349)) (node (lf 11342979257) (lf 417909) (lf 57349) (lf 57349)))) (node (node (node (lf 4630618117) (lf 68721423327293) (lf 1466579) (lf 57349)) (node (lf 12282028183) (lf 9195626695) (lf 2105473) (lf 57349)) (node (lf 89464347610309476275765289) (lf 1947181149) (lf 3293511) (lf 57349)) (node (lf 33538930270261) (lf 24745790546029) (lf 57349) (lf 57349))) (node (node (lf 11208302727) (lf 69821069271103) (lf 12417245429) (lf 57349)) (node (lf 8117414146137895731357) (lf 7315628109) (lf 3252619) (lf 57349)) (node (lf 7315267629) (lf 711708392927477983) (lf 3457383) (lf 57349)) (node (lf 93696104622906030550351927) (lf 43439233048687) (lf 57349) (lf 57349))) (node (node (lf 86320589447309) (lf 140198404284607) (lf 12551151867) (lf 57349)) (node (lf 55528894308389) (lf 9598525647) (lf 3211559) (lf 57349)) (node (lf 16040386735) (lf 1892455) (lf 3539325) (lf 57349)) (node (lf 22544350896185) (lf 26945350656113) (lf 57349) (lf 57349))) (node (node (lf 434197) (lf 6778626117) (lf 115455884256543781965267071) (lf 57349)) (node (lf 56628540203047) (lf 565331) (lf 3506485) (lf 57349)) (node (lf 79727546458289) (lf 22547572514921) (lf 1884262) (lf 57349)) (node (lf 3423051835) (lf 811131) (lf 57349) (lf 57349)))) (node (node (node (lf 11074084997) (lf 86323274195133) (lf 1024117) (lf 57349)) (node (lf 73751) (lf 74782361551046) (lf 35741712228481) (lf 57349)) (node (lf 75328963010729) (lf 85778820186333) (lf 3293515) (lf 57349)) (node (lf 93091567917114122761027637) (lf 24747401060461) (lf 57349) (lf 57349))) (node (node (lf 1122313) (lf 69821069189183) (lf 12349931764) (lf 57349)) (node (lf 8191210130731902959775) (lf 15906611405) (lf 3350935) (lf 57349)) (node (lf 12684927149) (lf 15436906723) (lf 3408241) (lf 57349)) (node (lf 83025141899447) (lf 140203236663535) (lf 57349) (lf 57349))) (node (node (lf 113810124972175) (lf 18146036015169) (lf 114851347550751874175942781) (lf 57349)) (node (lf 10773348901211091566629) (lf 9732481233) (lf 3424553) (lf 57349)) (node (lf 62125158817841) (lf 108201443931164866220195943) (lf 3473791) (lf 57349)) (node (lf 4362510393) (lf 111222946652335306103947377) (lf 57349) (lf 57349))) (node (node (lf 98964906066069) (lf 8927158469) (lf 115454703592861072201089151) (lf 57349)) (node (lf 100617059377319) (lf 12543876105891281076306) (lf 3424567) (lf 57349)) (node (lf 132500883316913) (lf 92924102369513) (lf 126450684166244) (lf 57349)) (node (lf 10403340475) (lf 417891) (lf 57349) (lf 57349))))) (node (node (node (node (lf 1106053) (lf 68723033989181) (lf 1728757) (lf 57349)) (node (lf 3691044887) (lf 179220798619719) (lf 105018327834879) (lf 57349)) (node (lf 127002654204071) (lf 10067951826) (lf 3408193) (lf 57349)) (node (lf 3959873587) (lf 1876201) (lf 57349) (lf 57349))) (node (node (lf 13221798021) (lf 1564735) (lf 1876213) (lf 57349)) (node (lf 1269787) (lf 1794253) (lf 16175309057) (lf 57349)) (node (lf 163831125229612) (lf 1576276367489319007) (lf 3391845) (lf 57349)) (node (lf 81924690747573) (lf 95121515094253) (lf 57349) (lf 57349))) (node (node (lf 9731891337) (lf 140198404432063) (lf 3960463483) (lf 57349)) (node (lf 4362215457) (lf 6375923791) (lf 3547567) (lf 57349)) (node (lf 4228259887) (lf 107595726417583857220780133) (lf 3473779) (lf 57349)) (node (lf 675631215517565111) (lf 96221161054447) (lf 57349) (lf 57349))) (node (node (lf 10134659219) (lf 96718788079799182050181185) (lf 114850166887069163874943101) (lf 57349)) (node (lf 594574118403506341) (lf 648650301428580561) (lf 3244331) (lf 57349)) (node (lf 9350211248177) (lf 891843583271567591) (lf 1294366) (lf 57349)) (node (lf 11342897337) (lf 6494190803421314793713) (lf 57349) (lf 57349)))) (node (node (node (lf 1409359877) (lf 68722497167421) (lf 1466619) (lf 57349)) (node (lf 100614374940823) (lf 1106119) (lf 855805991770390783) (lf 57349)) (node (lf 1384489) (lf 5682723190073005408475) (lf 3293509) (lf 57349)) (node (lf 12550856883) (lf 1941613) (lf 57349) (lf 57349))) (node (node (lf 4764917767) (lf 17046121750591) (lf 6913253495) (lf 57349)) (node (lf 85837127663770810016071709) (lf 4631175245) (lf 3187075) (lf 57349)) (node (lf 12483674284) (lf 17114456287) (lf 3359079) (lf 57349)) (node (lf 9002677730887683424437) (lf 69825901502575) (lf 57349) (lf 57349))) (node (node (lf 11342585993) (lf 87422919958719) (lf 12551430395) (lf 57349)) (node (lf 29140078370853) (lf 16040730831) (lf 3490073) (lf 57349)) (node (lf 11208630447) (lf 6051414895859687244005) (lf 3441021) (lf 57349)) (node (lf 35737685123129) (lf 783739601907745007) (lf 57349) (lf 57349))) (node (node (lf 3557007381) (lf 9445453638449042538689) (lf 6936966693392366911741) (lf 57349)) (node (lf 56628003282983) (lf 1794259) (lf 3391797) (lf 57349)) (node (lf 91882494433477109580415025) (lf 1908841) (lf 139646433935414) (lf 57349)) (node (lf 756710302595596473) (lf 1007735) (lf 57349) (lf 57349)))) (node (node (node (lf 2483200005) (lf 86324616323261) (lf 801756197561516276) (lf 57349)) (node (lf 819728810064887959) (lf 9195823303) (lf 62130796617857) (lf 57349)) (node (lf 89464347610309477081071657) (lf 86328643117277) (lf 3162443) (lf 57349)) (node (lf 20344790736949) (lf 42339587203181) (lf 57349) (lf 57349))) (node (node (lf 13355786375) (lf 69822679834687) (lf 12417048833) (lf 57349)) (node (lf 78625216094367) (lf 13222158541) (lf 3293443) (lf 57349)) (node (lf 4093943853) (lf 1859683) (lf 3539303) (lf 57349)) (node (lf 93696104550848436512423991) (lf 25847047004271) (lf 57349) (lf 57349))) (node (node (lf 95118293082253) (lf 9371657653855572197567) (lf 837789394506055931) (lf 57349)) (node (lf 55525673082917) (lf 5239947295703906779343) (lf 3227943) (lf 57349)) (node (lf 16040583343) (lf 21447926636647) (lf 3359103) (lf 57349)) (node (lf 4362526777) (lf 111224127460115611757953137) (lf 57349) (lf 57349))) (node (node (lf 99516339609749) (lf 336371781) (lf 115454703664923064553963647) (lf 57349)) (node (lf 56625319043111) (lf 565341) (lf 3522869) (lf 57349)) (node (lf 132502493962417) (lf 22547572498537) (lf 1966192) (lf 57349)) (node (lf 12819341499) (lf 680059) (lf 57349) (lf 57349)))) (node (node (node (lf 13221568645) (lf 86323274096829) (lf 3557793909) (lf 57349)) (node (lf 270357) (lf 74782361649350) (lf 16980631809) (lf 57349)) (node (lf 75328962994345) (lf 85778820071645) (lf 3342667) (lf 57349)) (node (lf 93091567845056528723099701) (lf 13429427885833922150509) (lf 57349) (lf 57349))) (node (node (lf 2751520777) (lf 100617864880319) (lf 12349931776) (lf 57349)) (node (lf 8191210130731634524319) (lf 5166151311110167986381) (lf 3416479) (lf 57349)) (node (lf 9463701677) (lf 20348280840293) (lf 3441009) (lf 57349)) (node (lf 83025947205815) (lf 113814957596911) (lf 57349) (lf 57349))) (node (node (lf 6493974564662328541329) (lf 18145767579713) (lf 114850166959131156764639357) (lf 57349)) (node (lf 10773348901211628470309) (lf 16174915793) (lf 3457321) (lf 57349)) (node (lf 62126769430577) (lf 108200263339544148808892519) (lf 3539327) (lf 57349)) (node (lf 2751897657) (lf 114916214038769) (lf 57349) (lf 57349))) (node (node (lf 98964906147989) (lf 8927355077) (lf 131408485949695) (lf 57349)) (node (lf 127005338443943) (lf 10135265491) (lf 3473719) (lf 57349)) (node (lf 1466419) (lf 16175128809) (lf 139646434312292) (lf 57349)) (node (lf 16845594811) (lf 417875) (lf 57349) (lf 57349))))) (node (node (node (node (lf 1204357) (lf 24742568927293) (lf 1466613) (lf 57349)) (node (lf 100615985455255) (lf 1695943) (lf 105019401527551) (lf 57349)) (node (lf 603582417304092839) (lf 10067951838) (lf 3440961) (lf 57349)) (node (lf 1275519027) (lf 11343274217) (lf 57349) (lf 57349))) (node (node (lf 2617319431) (lf 30240529719359) (lf 1482997) (lf 57349)) (node (lf 80824776237211) (lf 1794255) (lf 12954083585) (lf 57349)) (node (lf 1433773) (lf 17114554591) (lf 3424613) (lf 57349)) (node (lf 9002749801675592450229) (lf 112716922265837) (lf 57349) (lf 57349))) (node (node (lf 11342504073) (lf 87423456862399) (lf 3960168571) (lf 57349)) (node (lf 79725130408097) (lf 7449665615) (lf 3383707) (lf 57349)) (node (lf 7449485359) (lf 7232222684961165820133) (lf 3539315) (lf 57349)) (node (lf 675631216322871479) (lf 927881176652054767) (lf 57349) (lf 57349))) (node (node (lf 14161191059) (lf 96718788079794783735234625) (lf 8117630376101862654205) (lf 57349)) (node (lf 1026893294352007333) (lf 1728595) (lf 3309867) (lf 57349)) (node (lf 62126769381425) (lf 747728395195711719) (lf 1376296) (lf 57349)) (node (lf 12953493689) (lf 6494190803421314777329) (lf 57349) (lf 57349)))) (node (node (node (lf 2483101701) (lf 68721423425597) (lf 1728739) (lf 57349)) (node (lf 9060999319) (lf 9061589191) (lf 855805990965084415) (lf 57349)) (node (lf 26940518228009) (lf 8389353565) (lf 3211591) (lf 57349)) (node (lf 9866502323) (lf 68726255657069) (lf 57349) (lf 57349))) (node (node (lf 4765048839) (lf 69822679883839) (lf 3692028023) (lf 57349)) (node (lf 6936606357037222412445) (lf 6241787981) (lf 3219847) (lf 57349)) (node (lf 2483429421) (lf 10672005343) (lf 3408231) (lf 57349)) (node (lf 1499191) (lf 43437622435951) (lf 57349) (lf 57349))) (node (node (lf 756683911094911113) (lf 140199478091967) (lf 14698930427) (lf 57349)) (node (lf 55528357437477) (lf 16040648911) (lf 3490077) (lf 57349)) (node (lf 12819243183) (lf 6051414895859955679461) (lf 3473789) (lf 57349)) (node (lf 22543545589817) (lf 783739601907663087) (lf 57349) (lf 57349))) (node (node (lf 237589) (lf 9445453638449042522305) (lf 6936966693391561654525) (lf 57349)) (node (lf 56628540153895) (lf 1204435) (lf 3424565) (lf 57349)) (node (lf 79725935845553) (lf 62129185808489) (lf 1572928) (lf 57349)) (node (lf 1531963) (lf 680055) (lf 57349) (lf 57349)))) (node (node (node (lf 4630683653) (lf 86323811016893) (lf 2007157) (lf 57349)) (node (lf 172055) (lf 127557309071558) (lf 35742517551233) (lf 57349)) (node (lf 89464347610309477081055273) (lf 86328643002589) (lf 3195211) (lf 57349)) (node (lf 20345059172405) (lf 24747401158765) (lf 57349) (lf 57349))) (node (node (lf 11208351879) (lf 69821069221951) (lf 15571353844) (lf 57349)) (node (lf 122605681205407) (lf 15906513101) (lf 3318163) (lf 57349)) (node (lf 7315365933) (lf 6913040483) (lf 3178861) (lf 57349)) (node (lf 93696104550835242372890679) (lf 43439232966767) (lf 57349) (lf 57349))) (node (node (lf 112710479126669) (lf 1581121) (lf 2072701) (lf 57349)) (node (lf 55528894341157) (lf 1712209) (lf 3375401) (lf 57349)) (node (lf 16040190127) (lf 21448463605863) (lf 3408255) (lf 57349)) (node (lf 2751914041) (lf 111222946868494894346649713) (lf 57349) (lf 57349))) (node (node (lf 99514729078933) (lf 1459168485002805317) (lf 115454703592865470516035711) (lf 57349)) (node (lf 10846712566628881858599) (lf 172125) (lf 3359031) (lf 57349)) (node (lf 79727546441905) (lf 132506520969449) (lf 2064508) (lf 57349)) (node (lf 16845873339) (lf 417915) (lf 57349) (lf 57349)))) (node (node (node (lf 11074117765) (lf 139098758488253) (lf 3557597301) (lf 57349)) (node (lf 73749) (lf 74782361649348) (lf 106119852712193) (lf 57349)) (node (lf 8559901836518584795305) (lf 1826911) (lf 3490133) (lf 57349)) (node (lf 93091567845043334583566389) (lf 139103590818029) (lf 57349) (lf 57349))) (node (node (lf 2751504393) (lf 96219549933759) (lf 8523849851) (lf 57349)) (node (lf 1318945) (lf 4765392975) (lf 3449251) (lf 57349)) (node (lf 15906152621) (lf 107596907225372958430871653) (lf 3457393) (lf 57349)) (node (lf 83024336593079) (lf 96222771552495) (lf 57349) (lf 57349))) (node (node (lf 7674638256167917306001) (lf 18145230692417) (lf 114850166887073562726711421) (lf 57349)) (node (lf 125903008243877) (lf 9732464849) (lf 3522857) (lf 57349)) (node (lf 62125158801457) (lf 108200263123375764741619815) (lf 1179664) (lf 57349)) (node (lf 2751995961) (lf 114916214022385) (lf 57349) (lf 57349))) (node (node (lf 1237015) (lf 73132892856517) (lf 122612392927487) (lf 57349)) (node (lf 127005875314855) (lf 10135068895) (lf 3506487) (lf 57349)) (node (lf 3691421747) (lf 1892585) (lf 57349) (lf 57349)) (node (lf 1548349) (lf 111827483358109623317872756) (lf 57349) (lf 57349))))))
set_option maxRecDepth 65536 in
private def p2599544 : Prog := (q (q (q (q (q (q (q (q (w 0x11da2bfc1890385 0x1606217823b087e 0x14ec292c4bd0a49 0x11bc200846c8b07) (q (w 0x11b6039819c88df 0xc022c2c17f0842 0x131c27b4587865a 0x162e25e854a8b13) (w 0x163601e803f0005 0x93c24581530391 0x11bc10c8221025a 0xd2c20183508b1f))) (q (q (w 0xd461d684748697 0x102c24445918932 0x165626385548b27 0x117c23b85978a92) (w 0x824036819c8b33 0x16760f4843a8b37 0x15dc2cfc4a70add 0x168e19b835a8b43)) (q (w 0x4b22d2c4bd0a09 0x12bc28b41398272 0x169e224846a8a2f 0x16722d4c423086d) (w 0x10da2cec4270716 0x15dc1bf85ab893a 0x13ba2d6c5730af2 0xe2c21e44ef897e)))) (q (q (q (w 0x16c607f83688b5f 0x13b22d9c28b06d1 0x66413085b58b4a 0x16e614583048b6f) (w 0x11a22ddc4270871 0xa3418344698892 0x10e22dfc3310b7b 0x8bc23b45c1893a)) (q (w 0x171617780088b87 0xa022e3c303051a 0x172614e829b056a 0x140a2e5c4c70a05) (w 0x13bc0d145cd8b12 0x16dc13083eb0a0e 0x13de27b81b28b6f 0x68e0d183eb0331))) (q (q (w 0x14b40ccc4c70a71 0x17462e682668b9f 0x146a267c4c3099d 0x49415084e7096e) (w 0x175614680088ba7 0x4922ebc28d0609 0xa72257c4af09c6 0x13b2271c29b056a)) (q (w 0x10b41b145d9897a 0x926124812c86c7 0x99c2e5c5cb0aa9 0x17762da82688bb7) (w 0x147a2d5c4230b55 0x104c182451f8986 0x11be1c6846e8bbf 0x7122f0c4c70a59))))) (q (q (q (q (w 0xc5415445e38826 0x139e27381248bcb 0xf2a2aac1990aa9 0x1224246819982aa) (w 0x101c23345e7889e 0x1734132458f8b1e 0x17ae277854c8bd3 0x34c0b385dd0345)) (q (w 0x17b62da819c8bbb 0x4ac185847f08a9 0x17be11781b288ff 0x10bc11785e90365) (w 0x16962d2854a8bd3 0x12fc28345f184ca 0x114c20a45f389b6 0x17de11982668beb))) (q (q (w 0x13ea244c4490911 0x6cc27dc559097e 0x12cc25845f988ee 0x136e25f84da8bf7) (w 0xa8400185fb0a31 0x17f60bf819a8bf7 0xc322ffc3f30681 0xd1a18ac0a9062a)) (q (w 0x5fc0d94601874e 0x10bc302c1cd0c07 0x864110812c8c0f 0x179618b85e48433) (w 0x1a225dc4bb0971 0x4ec09644b98316 0x15fc0d581a9048e 0x1d400446098312)))) (q (q (q (w 0x34c088460b80ee 0x181a307c3750c1b 0x112c20a4607845e 0x17c62f8845e8c23) (w 0x184e0ce85b504c9 0x1172228c4510259 0x107413486158b4a 0x139409246178416)) (q (w 0xc25884b309cb 0x12cc25880028c33 0x13de26384f68c37 0x17d230ec425068d) (w 0x3922fac2a905da 0xe341f1461f804a 0x188e212843a8c43 0x137a0d3c189034d))) (q (q (w 0x131428044df898a 0x17ba312c1b30a03 0x5fc0cf45ef83aa 0x13d2313c07303a2) (w 0xfec0d94629898a 0x18b61f9833e8c57 0x4b228cc5190541 0x119210ec21d042e)) (q (w 0x78421d42178b4a 0x14fe260853e8c5f 0x183a318c2090b09 0x840d4460f82ce) (w 0x18ce211843a8043 0x67a09dc13b0351 0x17ba31ac42100e6 0x1746217822f0ba2)))))) (q (q (q (q (q (w 0x69a186c30d0551 0x12c42c641a783c2 0x7842bf44b18966 0x11de1fb84768b1b) (w 0x130426e45ef8bde 0x18de121848a89bb 0x6c2245c4490915 0x220dcc1b907e2)) (q (w 0xfac2f841b1804a 0x17a621f85e9045e 0xfae20384330385 0x17c60ce83f708bd) (w 0x13b625e84ed0a96 0x17c202fc17900bd 0x154620e855109e6 0xaa230fc61f068d))) (q (q (w 0x131c26b45f185da 0x5e61c7845a898f 0x7f60fe81fb0829 0x7ee1cb821108b9) (w 0x145e15085170a41 0xc0a290c16504d1 0x15541eb454b880a 0x17340dc463988e6)) (q (w 0x137c08845cd84ce 0x18f620583028c77 0x15a2317c4270c5d 0x18bc2b4463f80e6) (w 0x190e1fd83408c83 0x13d42938645833e 0x154c2a684c5097e 0xfec17c819e89eb)))) (q (q (q (w 0x148c22d8341068a 0x34c20e854909d6 0x11ca323c38f06ea 0x12fc2ac4473875a) (w 0xde419c83688c93 0x8f411f812c8c97 0x62401081a68c9b 0x22c17783048043)) (q (w 0x194604580088c9f 0x85610a821b0259 0x174a10dc2cf0799 0xd6a329c3b70772) (w 0xd9a2e7c3d70b9e 0xdfc21d46558672 0x14f232cc4270caf 0xd7429883d7097e))) (q (q (w 0x19762c183d68cb7 0x9b4137823f0429 0x8fe1f9835a84db 0x14c2293c4bf0a4d) (w 0x130429946498c92 0x14b232fc35f0a67 0xe3c22e452d898e 0x14a62608528898f)) (q (w 0x10f2260c3790c45 0x8f4096466186fa 0x90e12181c0847b 0xcdc331c2710685) (w 0x53e0a781388ccb 0xa09cc03506d1 0x100431b44bb8976 0x9560fa82548c6f))))) (q (q (q (q (w 0x117a127c24f0491 0x54c0e042498626 0x15fc0a881c48ccf 0xcdc1ae46698312) (w 0x15fc33482548cd7 0x4ee09d81aa84ab 0x19b60748225038d 0x952285c4c50a15)) (q (w 0x6240d486690c12 0x10fc24b845e84ab 0x194604986508c13 0x17202dc05b05a9) (w 0x2201bc033006e 0x14c2043c087011a 0xce41b244bf897e 0x23621f84748a63))) (q (q (w 0x123c24683c108a1 0x4b4125848c891f 0x4f4073445188a2 0x109c0d3401f803e) (w 0x16160e88584834f 0x189a2dfc08f0b7d 0x78401046278842 0x164621685908043)) (q (w 0x183a2e1c42f0b85 0x107c27a460f83b2 0x17460ea85d089eb 0x17e22eec1d90bb9) (w 0x125c2f445f9885e 0x163e224858e8bd3 0x49225ac4b50005 0x1454150412589c2)))) (q (q (q (w 0x146e28d82a08a2b 0xffa28ec51d0541 0x151c1ff45438a86 0xffe2a283fe8a8f) (w 0x133225ec4bd0a85 0x12b409244cd8986 0x12b62568514824b 0x144226ac4b309a9)) (q (w 0x12dc26444b38966 0x143625b850c8993 0x12d2289c4b70a25 0x12dc28d44b5896e) (w 0x8621380208a37 0x1862322c0d30c89 0xd0225bc1830302 0x9f414f45118a4a))) (q (q (w 0x9a427685048a2b 0x108410483130936 0x190c0cd44c380da 0x154c2a686290a4e) (w 0x34c1ba838f08ba 0x10642634643883a 0x4cc15885d2898f 0xd022a1c3410686)) (q (w 0x15161f984f10a52 0x107c1ba86430336 0x8f2150c38f01a6 0x9bc135817302ee) (w 0x190c1fb82a084df 0xbac17485fa8c87 0x3b407886188bf7 0x9ae224848c8543))))))) (q (q (q (q (q (w 0xd7230dc0810c35 0x8f619b83ad01de 0x19aa205c40b0609 0xbf420a417781de) (q (w 0x13860b3826885fb 0x112c19482ed0629 0xbbc04480688897 0x29e03a80a70316) (w 0x20604081870369 0x22120c2410385 0x9aa0c3c08f0112 0x127e24f8331048a))) (q (q (w 0xaa20c5c0ef06bd 0x10bc11e4315850e 0xaee15d846a847b 0xaa2001c2870b0d) (w 0x6ca09ec32f0652 0xeb41ad40e787ee 0x21430d424b866e 0x16f604785bc8c37)) (q (w 0xc021e0c38f067d 0x23c2eb42d5880a 0xcbe19783068baf 0x13160a2814708e9) (w 0x12b625685370739 0x5b60b6812509d1 0xd7a1cec1330739 0x50c335402d805a)))) (q (q (q (w 0xac0164147828e 0xae198848c805b 0xcfa0a1c44904a2 0xcb415444e9866e) (w 0x19c617183e28cdf 0xdf4339c28b06c9 0x8a413243bb8776 0x19de316845c8ceb)) (q (w 0x45a00ac0150225 0x72201fc0d5007e 0xc7c18346798122 0x61c183467b8506) (w 0x11162228474830f 0x19d233ec083036d 0x40c1b346758406 0x17cc08a43bf877e))) (q (q (w 0x102424845f384ce 0xa3404983048813 0x1a06123812c8cff 0x11ee23d83ed08f1) (w 0x11ea23cc2670b96 0xfdc2e146838c92 0x1a162c48595036a 0xd7a343c43102ed)) (q (w 0xcdc1b88177058e 0xc1a0bbc0ef0862 0xb7415446898506 0x7842dd468b85b2) (w 0x1a3e28085348d1b 0x992129c253091d 0x13dc26b46158c2a 0x123e1be843689ef))))) (q (q (q (q (w 0x10bc2c485950bdd 0x13fc26680a28bdf 0x1a4624e846889ff 0x10e2349c49d04d5) (w 0x6aa34ac42703ce 0xd41834697881a 0x62e218818a8d33 0x2be0d6801f015d)) (q (w 0x7e28185890369 0xa7a342c42f0d09 0x9a213dc2df04f6 0x85e1068397042e) (w 0xaa414382db0539 0x1a1611786848d37 0x1a7617180490539 0xda41b28153020d))) (q (q (w 0x9ee024827a820f 0x1a7e02282e30539 0xa5a350c2cb0539 0xa5a351c29d003a) (w 0x140c13346a58502 0x1aa607785cc8d4f 0x12222f9c0ef0be5 0x1a42135c26b0332)) (q (w 0x1a3c0dc42bb8576 0x19ac08783d68333 0xc1a355c53f0682 0x22356c28d0126) (w 0x11e234ec69d0d3e 0x128421b469f8466 0x1ac6141829c8d5f 0xf32359c4a70871)))) (q (q (q (w 0x8b40da46b5859a 0xbc14246b78106 0x186c07a81b68d73 0x1aee27384e5096a) (w 0xc020b0c16104d1 0x8b40dc46bd864e 0x10c435d46bf8106 0x1b06105845c8d77)) (q (w 0xc7618e82a50635 0x18e218dc4a90879 0x10b41d68495087e 0x1b0e0c481c48c73) (w 0x4e210ac1730429 0x128c21c41398066 0x1ace21186b282e7 0x188a14ac2950609))) (q (q (w 0xeb423d4623870a 0x1b1e127848a8d8b 0x1b261bc83390c39 0x16602c814d00b9) (w 0xf2a333c1550ccd 0x10b423946cb85a2 0xcdc20c83c088e7 0xc6615183188783)) (q (w 0xf52366c28b052d 0x15561d684730aaa 0x1662367c4a30919 0x108421f83130426) (w 0x192632484748b33 0x1b4619b836f0681 0x1b4e21283390829 0xd9236ac20b0c85)))))) (q (q (q (q (q (w 0x1b661e186d78512 0xcba36dc3390ce5 0xa6a197c2a9062a 0x1a8c35246dd8516) (w 0x18ee31d852a8d4b 0x10da36fc6290a55 0xa1c18246e1870a 0x1b8e1c486ae850f)) (q (w 0x20c372c1d10369 0xdfc21b46e782fe 0x7e00f82648dd3 0x1bae145837f09c5) (w 0x1bb621f84970b85 0x10da370c4250dc1 0x9f41a646ef86f2 0x8ec37346f181c6))) (q (q (w 0x1bce10585848dcf 0xc1418382cb0be1 0xcc01c829d09c6 0x160c1ea45f186d2) (w 0x10943774583867e 0x109409c85c88ddf 0xdfc14784370806 0xe0c21b46f5800a)) (q (w 0x1be619c834c8def 0x6d237dc49b09c1 0x103c18041b5845e 0x1bfe1c0843a8dfb) (w 0xd7a380c16707b1 0x17c408347038bc2 0xce42f8c37f0516 0xb8402b80608e0b)))) (q (q (q (w 0x186176830285c3 0xcca2e0c4230b81 0x121418142a5854a 0x1b5624d86d48667) (w 0xc1c181828f0b89 0xacc184851c8b8b 0xb6e16d805a8567 0x12ee03580710975)) (q (w 0x119c0a081f50259 0x12dc0ce446b88d6 0x1af617686bc896f 0xf2a233c21108bd) (w 0xd020abc15705a6 0x40c32a42d3871e 0x7d6299835c8cab 0xd7202dc4130355))) (q (q (w 0x13ec23a46838d06 0xc2618f84728a3b 0xda2288c51109b1 0x10ea383c101051e) (w 0x7fc237470983ca 0x1ace0f186b288df 0x197a385c6290a69 0xeea32fc4fd0506)) (q (w 0xc9c337470d8806 0x1afe0ea86be8cdf 0x8f2319c37f0c65 0xdbc125423d86e6) (w 0x19d624b86748497 0xaea35bc1d50d6d 0x8bc2f742bb8892 0x191620f86448bdf))))) (q (q (q (q (w 0x85a33bc4190ced 0x1c03e421782c6 0xdc4343407980f2 0x92e216824a8d0f) (w 0x85a15dc49d0575 0x10b434142178936 0x34c20f83428d07 0xb430c407d866e)) (q (w 0x66c0a281f100c6 0x180c0db8111033e 0x5fc28084df0c52 0x66a0a2c0ef0862) (w 0x18a40a281110262 0x516077817f09be 0x51c0a584f70221 0x1a1c077843106e2))) (q (q (w 0xb403184b4828f 0x67c1a181b7002e 0x135c2ec85250b12 0xcdc0bf841f09b2) (w 0x3bc1b880d30862 0x514006819e802f 0x151a0a2c17f0c52 0xe7425a844105d6)) (q (w 0x150c00882b107a6 0x51429583430682 0x5c08981110052 0x107c27381250a6e) (w 0x3bc1b8835f02ee 0x5fc0a383370862 0x151a0a3c68701a6 0xac425684430bf6)))) (q (q (q (w 0x111c17485468563 0xf4c09981470562 0x51429583430682 0x4443438177083e) (w 0xdc41af81130052 0x51619b843101de 0xe242d4c4a50b51 0x67c36f8342894b)) (q (w 0x7cc0d946df883e 0x18ac1ae41f183e2 0x6ce01380f68c57 0x12222ffc5ff098d) (w 0x14943224489893a 0xf4e106845e8687 0x1a620b0c0c502c1 0x60423646998062))) (q (q (w 0x16a61be85a888db 0x1c2223bc3f108ed 0x7642b34387870e 0x1b6e1bc86da8563) (w 0x1bfa384c38b0e11 0x1cc309444783ca 0xf3c1f142e983b6 0x139426a80f6879f)) (q (w 0x15e424c857481ef 0x8e428e86028a8f 0xc0a28ec0f30772 0x67a256c2ef0116) (w 0xb041ea45fb81a6 0x49c09582228a6f 0x166e210859a8257 0x6e2111c0ef0c05)))))))) (q (q (q (q (q (q (w 0xd4200bc0ef0106 0x1a241b04351887e 0x8d409b81468d13 0x10b40bf82230336) (q (w 0x135c2f085890bb2 0x34c26c85250682 0xd020a3c371066e 0x51c088463b8c76) (w 0x187e30f83488a87 0x98a2f1c5e30605 0x12ec159439d8b6a 0x117430480f5076e))) (q (q (w 0x181423a85c3033a 0x16242ca85d90b16 0x5fc13185030a0a 0x1084216822f039a) (w 0x702302c20b087e 0x107c2a145c3880e 0x150e1b880ef01a6 0x12ee0c081830541)) (q (w 0xace220830f08b5 0x46601981190211 0x19aa031c3b10ba5 0x1aaa296c60d0a5a) (w 0x15342a785e10a4e 0x16422a6c3370a92 0x156c26383d704b2 0x1784299858b0a72)))) (q (q (q (w 0xeb41c7849b0a5e 0xe442e94259887e 0x107c0cd43918726 0x8bc2f946ab81a6) (w 0xcdc06982d28be7 0x186c27242d3883a 0x52e18785d28a4f 0x117227bc16704c5)) (q (w 0x11ca098c443040a 0x58c1314619887e 0x1c4611f85908e1f 0x6e2389c0e906c1) (w 0xfcc1ae471581d2 0x1c661d684730e2f 0xf6201ec03d0229 0x1592164c2c90582))) (q (q (w 0x10408b471b8182 0x110e221845c8e3b 0x1c7e06982090345 0x1c8610380d70345) (w 0x110a087c10f0cd5 0x4141b447238406 0x193632681c2820b 0xf5200ac00d0029)) (q (w 0x68a15fc2bf058e 0xd32163c0cd040e 0x1a02392c33906f2 0xe0c1a5424d849a) (w 0x1234365848a8d03 0x56c272448b8892 0xc3c28c46cb82be 0xe7c34045198622))))) (q (q (q (q (w 0x604150835c873f 0x3bc1b046818306 0x1c9e0c4856886c3 0xd02394c22b09cd) (w 0x82c232472b866e 0xdee1bd86f88e5b 0x1be6100820709cd 0x1721a2c38f0689)) (q (w 0x2cc05a821902de 0x157a058c0530162 0xed423a40b3818a 0x8662628262816b) (w 0x36a1dac3b507ad 0x1bc2b140db826a 0x4ec326825480df 0x55c05d42558312))) (q (q (w 0x169e24e85a68177 0x5e211fc3ad047d 0xcd41af462d8c5a 0xed626283b48c9b) (w 0xd72097c12f07ad 0x1b3a09ac3b101e6 0xb0c1eb46cf848a 0x55423542c387b6)) (q (w 0x11ae22486930912 0x15d2228c25308a1 0x9e41a542538936 0x12542ba42458742) (w 0x7ac2d7405d8aee 0x86611882188e5f 0x2f605e81570921 0xe1a29ec4ef0a79)))) (q (q (q (w 0x19243354387884a 0x52e188814a89df 0x10f20abc2dd07cd 0x7340da47318702) (w 0x89c39441b582fe 0x1cce2f081448e53 0x1cca39ac159022d 0xd04295852309be)) (q (w 0x148e0bf833701a6 0x159a399c1530c95 0x1a542b4473783ba 0x68c23786448d2b) (w 0xf2e0a983ca88df 0xdea01cc03906d1 0x1c6206fc27d01be 0x16121bdc5e10b2a))) (q (q (w 0x180206dc62701b6 0xef436b460184f2 0x1cae1b8872a8daf 0x11da2dbc2250b6d) (w 0x30c2b145cb8b96 0x177606185dc88ef 0x18a32ec65d0da1 0x15c15e4063875e)) (q (w 0xe9c13c831705be 0x15e066819a874f 0x4622e5c5cb0c25 0x108c15d414d829a) (w 0x9161c182448577 0xb1a03ec37100f9 0x125430c42c783b2 0x6d621781b48c33)))))) (q (q (q (q (q (w 0x1b5a378c42b0de1 0x107423346d786fa 0x11b6210846c88cf 0xd4212cc36f04b1) (w 0x75c00b4351885a 0x88e2188222802f 0xd822a1c1cf0a85 0x10740fd43618862)) (q (w 0xb4e1b782d283f7 0x1b021a2c4190689 0x107439646c1883a 0x5e620c81788e5b) (w 0x51a09ac4310269 0x10bc28e4147839e 0xdee216837a8a3b 0x14b2302c4970c09))) (q (q (w 0x1084174452d86e2 0x1c66216871885d3 0x1972291c3710a45 0x34c0a2465d86de) (w 0x15361b9854c828b 0xd422f9c1d30be5 0x76436a4351892a 0x88e0e782228dab)) (q (w 0x148a0a3c41f028d 0x73c0a24523883e 0x2c606380b0828b 0x189208cc2bb0551) (w 0x1b14341855d07f6 0x1c0c2754683875a 0x178426e81448e07 0x191628182608c4b)))) (q (q (q (w 0x442206c40d0391 0x172c132473986e6 0x3bc0cc823c8b97 0x8f636b82a88333) (w 0x1cee1c683ab0cb5 0x11ba39ec07f0369 0x11be06985d90a4a 0x1c840d180d9096d)) (q (w 0x17641a14721883e 0x134c01380f88687 0x8041038149095e 0x134e1bc83648293) (w 0x1c82058c04d0161 0x96c39040f98df2 0x8cc2e542318462 0x17ee20f85fa84b7))) (q (q (w 0x16b2013c17f0d6d 0x3ac30145ad8846 0xe7435540eb8472 0x18a400a85fa8d57) (w 0x148c395852b09be 0x5fc20f837101a6 0xe0c357452381de 0x6e434786868d5f)) (q (w 0x1a4c24482250756 0xb6414e448981de 0x16240ff864485b3 0x1a3e077837a8c8b) (w 0x1ca239ac03b0e69 0x996134826502c6 0x1b42269c33909a5 0x5a438e4197832e))))) (q (q (q (q (w 0xa2c1c0836882d3 0x185610586148e3b 0xfaa00ac1e302e5 0x11ea1f5c4050666) (w 0x71c2f18225063e 0xef61de85308bc7 0x185606082330c29 0x173a120c1e30481)) (q (w 0xd922e7c16706e6 0x78c18d453186fe 0xcce1c686c08637 0xd221cec06d0c25) (w 0x4441ae80cb066a 0x13ba088c4dd0a66 0x8e6217823901e6 0x13a2373c42f0dcd))) (q (q (w 0x1bf41a644ef8a4a 0xfa423246fd8852 0x43c1a0446188c2 0x155c2ac8525097e) (w 0xcdc30c83ad0c72 0xef231cc38f0832 0x84402b43bd8512 0xa6014835e80af)) (q (w 0xbbc0c7808b00d1 0x1486062852080d3 0x32c1fb83330695 0xcce10581a3033a) (w 0xad615182b5079d 0xf3e105849b04c5 0xc92087c49d0915 0xdc431c45178a2e)))) (q (q (q (w 0xd7435c835a8c73 0x13ac31284f08d73 0x34425d462582fe 0x5ac0628268864b) (w 0x117e187845e88cb 0x12de0bf820b003d 0xf3239fc2c50509 0xd961b4836502a6)) (q (w 0x60c0c084b10d95 0x34c2fd860d0226 0x1a3e1b9868e8c1b 0x1404299855d0e31) (w 0x5fc37244b189fa 0x1b2e1bf81068dcb 0x30c23085a50df5 0xa2435245a5841e))) (q (q (w 0xcdc31d474186fe 0x59c39c474381de 0x1d1619480608e73 0x131a1e7c167079d) (w 0x153c0cd874787ee 0x1b4429585290c52 0xc1a0cdc41d071e 0x41a168c2cf05a2)) (q (w 0xcdc36f40398072 0x1b410981a28e93 0x1d2606987488e97 0x682392c4250e49) (w 0x14a4314854f0e8e 0xe3c20e86d10a56 0xaa418a82d88a9f 0x734061839c85b3))))))) (q (q (q (q (q (w 0x17042bb439d82fe 0x55e1d281568343 0xd9415182cd0e81 0x165c1a843658a62) (q (w 0x179e15385e68b2f 0x1a1a175c2eb0979 0x52a324c42d0c92 0x177c0e443b38766) (w 0xd741ad80e90506 0x10bc07386488bbf 0x1a1c29a850101de 0xf5c07683908d0f))) (q (q (w 0x165429f866b088a 0x142419083230bc2 0x8cc13384790a06 0xc860b3842d0182) (w 0x74c11780ef0d05 0x18aa341c373085a 0x7b2315c501097e 0x1c3424743238122)) (q (w 0x17de06085f6891f 0x13a2398c1eb0e61 0xdfc36644e986de 0x354288803e8d9b) (w 0x1bde25486f681ab 0x17c2288c3350be1 0x18ac2ac470d8806 0x18ae21784750aba)))) (q (q (q (w 0x902330c4a90cc1 0x85413742418122 0x2ec248426d84da 0x164e2c985868177) (w 0xeb42f085950e21 0x161e18a83068e23 0xfe4180828306b5 0xa2c39942e785ce)) (q (w 0x19ba399c3c7079a 0xa8c15243f9862e 0xef61bb83bc854b 0xdde0c7808b0389) (w 0x1c62277c4ef0a75 0x196a336c6c50cda 0x12641d6862b07e6 0x19da38cc431045e))) (q (q (w 0xf3233bc5250b16 0x754133426f82aa 0x13bc1eb4215845e 0xa4439244ef86de) (w 0xe1408d811d06d2 0x1c4c33c43918672 0xc0c18384130506 0xa3c08247138122)) (q (w 0xd240a081a6820b 0x6fc25c467981c2 0x72225cc1890352 0x1956081865502aa) (w 0xd2415c823d0751 0x22c0e4423d869a 0x624177841503f2 0x8f21d4c42b0672))))) (q (q (q (q (w 0x12e4032857f034a 0x7dc22981f90752 0xbbc20a81fd089a 0x10ac0c483390252) (w 0x40c33c812c83fb 0x40e0fe842b0672 0x121c1a483a304dd 0x71420a812d034a)) (q (w 0x19403386550392 0xb3c0fe842b0312 0xce4081836706d2 0xd240a081ac80cf) (w 0x199a070c42b01c2 0x19c070812d03c2 0xce40fe810306ce 0x41400441898312))) (q (q (w 0xde419c81890de2 0x184617686108313 0x10ac071827f069d 0xd3e16e829e8857) (w 0x834131813308b9 0x123e250848e84c7 0x148a300c4290c01 0x10740984523839e)) (q (w 0x1bde21286f68263 0x3aa159c41b0565 0x76438f40eb839e 0x14860ef85208e3f) (w 0x1a0a02bc41d00ad 0xcb42c946838932 0x5160bf81448b27 0x1d2215ac2b90569)))) (q (q (q (w 0x10b4388474986e2 0x1aae0ec86aa8e23 0x16923a1c3710e85 0xfbc17345a58936) (w 0x185620e861485cf 0xc8212ec25d0461 0x1254263432183be 0x1f42b94231887e)) (q (w 0x10740ce43ef8ae2 0x5e2099c17f03a2 0x16ca0bcc43f092a 0x1b7a2d9c33906f2) (w 0x44c3128011001a 0x5fc07781470bfa 0x1b722fec0d3066e 0x19403d80230032))) (q (q (w 0x3140b5821480cb 0xe34088407b8932 0x3bc21781670e32 0x51238cc373075a) (w 0x13e42ec85fb00e2 0x51627e853309ba 0x7842b44111836e 0x6624c85f68047)) (q (w 0xa0c19a838d0b9d 0x189613a86248b9f 0x113e22780a90175 0x3e2346c68d0ad1) (w 0x100434b40f9896a 0x16e202805a8d2f 0xab615682b30ba5 0x12d61018185003d)))))) (q (q (q (q (q (w 0xa5c08e82b70695 0xaa214bc27909c6 0x1094357411d8d7a 0x17e02a805e8d5f) (w 0x1a8a206c40d0921 0x1032337c66f05ba 0xd6c1af83ab01d2 0xade1158124881b)) (q (w 0x195a11fc23f08e5 0xc9c2f3470d8e1a 0x17ec31287488bcf 0x1040b6462582fe) (w 0x7c409b811301d6 0x17f40a38543028a 0x3bc08845fd8a46 0x34c1b885fc8223))) (q (q (w 0x17f6077817f085a 0x18920a3c4f508b5 0x15b62b6857d00e6 0x119a367c3310d9d) (w 0x159202bc0570bd6 0x5142b6867d0d9e 0x105c20082570bfa 0x5fc1c484a9086e)) (q (w 0x15cc2b8843101de 0x10dc20185f10e6e 0x1bdc2b583890952 0x1cbc1c4831b0ace) (w 0x15d425486950952 0x74421881108e5f 0xbac35d411182fe 0x1b9c27d858085d7)))) (q (q (q (w 0xc5416885928b03 0xc6e19380608b27 0x1a8e1be828b0d45 0x12a625484a30799) (w 0x1ccc17786a10601 0x130400483910516 0x1c1e1bc83390e0e 0x1b72185c30b08a9)) (q (w 0x6342fa44558036 0xe8630f812d0742 0x6c40c782ef0da5 0x4161bc8339020a) (w 0x392369c1e30981 0x1b24392813f08aa 0x1942364c18906f2 0x86a392c6c904fa))) (q (q (w 0x414093840b08fa 0xce421283490c3e 0x187e377818906f2 0xc7c2b280c10d3d) (w 0xc6c03087450af2 0x15d42b781670552 0x124c30f82b90ace 0x1b6c1d586ef05a2)) (q (w 0x15a439b86c90e4a 0x1b4e2b586d30312 0x185a364c3f70d81 0xc2c2e24725892e) (w 0xd2401281050ca2 0x109409483a30c3a 0xe8419c83bb06f2 0xde41df8189077a))))) (q (q (q (q (w 0x1b4c21285a90672 0xe1e2b583870ad6 0xb3c2d7848304dd 0x100c2e185b106ce) (w 0x3fc0f28381088e 0x111e0f486588703 0xd921c0c3810ad5 0x1b240ce45c38516)) (q (w 0x15162a284628d93 0x99c3078149022d 0x34c28284d909c2 0x170a307c16706ea) (w 0xa9417245c386fe 0x2404880490596 0x1b74366864f0602 0xdfc145867f0b72))) (q (q (w 0x12740a146dd881e 0x46619381188287 0x60410082290d55 0x14942c585fe8d57) (w 0x15122ffc38f0832 0x107c109874b0626 0x5e417a83448e97 0xdd406984f50af2)) (q (w 0xeca1a2c571071e 0x7041128475016a 0x18340be83f101d2 0xd1429586290c6a) (w 0x15e4108843f02f2 0x124c25186430262 0x1d2c2b180c904da 0x13642ab81690abe)))) (q (q (q (w 0x18fc39b834309ea 0xdd436a838f0ade 0x15c432c856901a6 0x18cc2bb46598ace) (w 0xe042b585750cb2 0x1b42ee4659870e 0x103c2dc45dd8412 0xc8c0a185c30c67)) (q (w 0x78c2b780c10aca 0x16b42bb432383c2 0x1b7429286628b5b 0x12641b2860f066a) (w 0x16b41bf828b08e2 0x107c36a85770646 0x78c2b4856f01a6 0xdd432c81cb03c2))) (q (q (w 0x15ac2ba85710ace 0xe061c383530702 0x1414290869d0abd 0x193c10581a30bb2) (w 0x1cc252828b0aee 0x43415880d306fa 0xe042b583870ae2 0x16d62da81a2870f)) (q (w 0x43415880730a42 0x19860f186608563 0x15ac1c083870ade 0x14862528576870f) (w 0x15bc2478579092e 0x15ac1c083870cc2 0x195c201871c870f 0x159c2b581e501fe))))))))) (q (q (q (q (q (q (q (w 0xdf43174387870e 0xe042b583870ad2 0xe1e04885648703 0x96a10cc4970431) (q (w 0xf7435a425b8182 0x1b2c0a98033053a 0xce41c081af0c96 0xaae155851a8673) (w 0x18b228dc1eb0dfd 0xe3c20c85250b16 0x192e10581328c5b 0x6d225ac2270969))) (q (q (w 0xc7c03f847b09f6 0x11ee1178301060a 0xe04145836b0756 0x1c360f6870c89f7) (w 0xc141b5807f0e29 0x6bc31985f08e2b 0x127423546338702 0x2dc30580ae88d7)) (q (w 0x8542b280bf0bae 0x1a140b385030bee 0x72c249859f0aea 0x16a421386e90876) (w 0x1c141bf85ab0af2 0xc7c319807f0822 0x6bc2f8840f0602 0x87c14584470702)))) (q (q (q (w 0x1a9a05bc4470ace 0x8bc34281670186 0x159c2cf85750ac6 0x1fc180831f016e) (w 0x17c41458633081e 0x124c2238381035e 0x109c374843b0396 0xdfc2d585790b52)) (q (w 0xdfc19c84d2816f 0x1a8a269c37f0d4a 0xca425580090d16 0x23e198808f0112) (w 0x15741ee85010e29 0x12ac15286ed09a6 0x15dc18f837f0af2 0xc040478565045a))) (q (q (w 0xa2c0d785f1081e 0x134e1c0856f0c66 0xdac0b380e90b99 0x134c24784810aea) (w 0x23c2b2822d0182 0x124c1bf856f0ace 0x103c180863300fe 0xa2c1c081af0be2)) (q (w 0x72c3748447016e 0x109c1bf843b03ce 0x4e414d44478ad2 0x1204152428f851e) (w 0xfe26f803e854b 0xcfc1ffc52907fd 0xb4601c82d0867f 0xe72129c2530add))))) (q (q (q (q (w 0x1794058439d8412 0x1c16582e5012a 0x46c27185c9053a 0x13ec18080650202) (w 0x16a42e1840f0b72 0xdfc21d81ed0b56 0x158c14584a7035e 0x6442d6822f073a)) (q (w 0x115c2d0842106a6 0x111c21186e90926 0x1c1c36d44578702 0x129c0f6845701be) (w 0xdfc374843b0b56 0xe040d784230b52 0x1ad22d4c4470322 0xa741ee82cd023a))) (q (q (w 0x16cc14b839101fa 0x6bc14587050db6 0x1bbc260837f0702 0x6bc28d85f08ddf) (w 0xa2c35e45f18702 0x14c41ee86a48983 0x12ac14583dd86fe 0x1bbc2d482a90982)) (q (w 0xb422f8c5f10dd2 0xa2425585310a36 0x1ba42f886d70db2 0xdfc2d48381035e) (w 0x1cc437a81068be3 0x54c1c081af0952 0x12a6298837f06d2 0x160028281051d)))) (q (q (q (w 0x13421e83dd05c9 0x1a9416683690236 0x1bbc00281070a62 0x41e1bf8381035e) (w 0x25224bc4970add 0xaa42dc83010652 0xb3408385c9000e 0xe040d785310d4a)) (q (w 0x1bbc2f88005080a 0x123c12945f186fe 0x17c2247c4970af2 0x16042b245f18516) (w 0xaa435e83290af2 0x16a422383810aee 0xc0435282cb063e 0x103c377837f0516))) (q (q (w 0x17c420186e90926 0x1a962d485768be3 0x1baa240c4810af1 0x120238ec71d0236) (w 0x15bc20282d508f6 0x1bfc21e83ab091e 0xa2c38e86730952 0xa8c1bf84470702)) (q (w 0xdaa151c6a50be2 0xc0408d808f054a 0x16a414586eb0b72 0x10ec374840f0be2) (w 0xa8c201851b06fe 0xe040d7870c8547 0x1c3615184470322 0x13c429485110681)))))) (q (q (q (q (q (w 0x1cbc1c783750c4e 0x15c42b380d30e1a 0x10743778381035e 0xa8e15184470d4a) (w 0x107422e85eb0265 0x1074109824888bb 0x7a60f485688493 0xab22cec59d0ad1)) (q (w 0x15542748131057e 0xeb41c7824b0472 0x14fc2ac84bf0a4a 0x10fc0fd841d0ab6) (w 0x18642ab858b092a 0xbe4230461986de 0x17642c58677033a 0xafc2d14677883a))) (q (q (w 0xacc188814b00c6 0xdbc1c784610e46 0xf6c157806288c3 0x10fc39243db87ae) (w 0x145e16285168e4b 0xe3c2c587470ced 0x1cf639e83028e8f 0x8ec280855d06a1)) (q (w 0x8bc30946e78dce 0x35c32e423b82fe 0x1ce20b1c1630726 0x6440f6473981de) (w 0xade11382b683db 0x15a22a5c54b086d 0xdbc1e041e783ce 0x9d406c86de8783)))) (q (q (q (w 0xe4c097834084eb 0x18861d586208727 0x13b2228c33108a1 0xcb42c344ed883a) (w 0x15a22c3c31b0552 0x1d14197458d8b1a 0x860108568865f 0x15a20d5c1ab0ad1)) (q (w 0x1dc2b441a98352 0x1d603a856880ef 0x15a2213c4270ad1 0x64407240e381c6) (w 0x87e10f856881cb 0x15a20d3c1a70ad1 0x16ec2b4421d843a 0x4ee09d85688b77))) (q (q (w 0x15a2334c6690ad1 0x182c2b440a7814e 0x1e60c880788c17 0x15a2095c1910255) (w 0x1bc42b4425584aa 0x10ae21585688de3 0x15a2361c6c30ad1 0x16c2b446978d2e)) (q (w 0x6dc07585268ad3 0x744301823502fe 0x1742066c0d1019a 0x1412079c0f302ba) (w 0x13b624d86fb09da 0xb1c0ce83250229 0x136c1b980410562 0x141c2bd85610bb2))))) (q (q (q (q (w 0x126c27086d50a0a 0x18b2270c0730416 0xacc0a585d304e6 0x11822e9c38f0b16) (w 0xfdc1f6819d0bd6 0x14ec297819b01ae 0xfde105836f0e8e 0x135405181b30051)) (q (w 0x1c841f884e5005a 0x154c314819d08da 0x5741fb845d0d82 0xcdc039838f04d2) (w 0x132c282819b01ae 0x82c1b787470a5e 0xfb61f687168997 0x84610880d70335))) (q (q (w 0x1b222f4c0ef0bd1 0x1b2620e85d90b16 0x8ea0cdc2850315 0x108c2d3423b839a) (w 0xeb424c86868b4f 0x165c3604687845e 0x7140e38727044a 0x10fc12c866b01d2)) (q (w 0x126c1c7842d075a 0x18ac29983ec84b3 0xeb424c862b89fa 0xa02335c22f0c0e) (w 0x18ac11142b5856a 0xbc07b462b81de 0xfcc28786b8805f 0x10b42228475095e)))) (q (q (q (w 0xd1c0d88348888b 0xfd418482e6868f 0xc6423542e7875a 0x12742f3842304d6) (w 0x17ac12445e78546 0xbec1fe83f50b36 0x122a2a8c5510a3e 0x1b1c12783c50786)) (q (w 0x16541f685908d8f 0x117a1f6c3ad0bc2 0xfb426b445f8882 0xba611782e887db) (w 0x159a036c06d0aa1 0x188c2b841238246 0xcdc0bb819a8aa3 0x1594128858c82ef))) (q (q (w 0x30606083870182 0x952128c0910e35 0x53c01b4255884e 0x87402a8009034e) (w 0x934123807700ea 0x163412a81c50cd2 0x1c6c06080bf0e4e 0x702060c0c50abe)) (q (w 0x93410e801b00b2 0x4ec0d481ab00a6 0x304043842700ee 0x1c9c38d80c50abe) (w 0x3160118477017e 0xc5409e82db0551 0x159a225c44b074e 0x16742b347098e12))))))) (q (q (q (q (q (w 0x43e151810e8b3b 0x117a318c1cd0c61 0x10b431c445f8836 0x18960e786248c73) (q (w 0x1ce21e7c1d9079d 0x74c343473983a6 0x8e61dc82388d0f 0x5122d2c1df0b49) (w 0x107c0b14145839e 0x9d6038827482c7 0x1b22335c1cd0cd5 0x10fc30a46c98416))) (q (q (w 0xcae195844e8c2b 0x8fa10cc43f0431 0x73425b423f885a 0x73e0e7862a896f) (w 0x3ca2f4c1d30bd1 0x76427644998932 0x1c660e9871889db 0x96212dc1db04b5)) (q (w 0x84c036425986de 0xcce20e833280db 0x51a190c3ad0641 0x5d42b341478832) (w 0xe2e1c5856682eb 0x159a0f2c1e50acd 0x5ec2b341eb83d6 0x5c60b8856682f7)))) (q (q (q (w 0x159a0b7c16f0acd 0x11c2b3404d809a 0x3ee07d8566808f 0x159a025c04b0acd) (w 0x4842b341e983d2 0x47e08f85668243 0x392084c10d0211 0x43402740e5821a)) (q (w 0x43608681ec809f 0x132a1fbc41b07ed 0x4fc07244cb8936 0xe0c212861d069a) (w 0x4fe0f4843a8c3b 0x5c60ba81710259 0x1cb41ca838f04ed 0x18a439485530a1a))) (q (q (w 0x5fc32582170c26 0x184e20e820b039a 0x7360e685ed04c9 0x67a387c2070e1d) (w 0x442035c06b0306 0x175c2b585650106 0x74c35445d78cfe 0x4d41fb845c8d53)) (q (w 0x1d1c128852f0ad6 0x82c1c784cb06de 0x1cc2b7857503b6 0x128c2508427066e) (w 0x10ec2b8841b0926 0xa8c2b98623087a 0xfde1c585ab0aee 0x1b94112832b0d35))))) (q (q (q (q (w 0x13ac004858904f6 0x4cc2df8089009a 0x2fc04e871b0166 0x15bc0f4820b00fe) (w 0xe2c2d5857703d6 0xfdc0f2856b0862 0x10a099c2a30ae6 0x6dc051846501ea)) (q (w 0x13242c484cd0a0a 0x73427584f30bb2 0x2400580730de6 0x8b42b285bf0112) (w 0x12842ba8133003e 0x10740e5807f0926 0x15dc0f5856f0416 0x15cc218838b0b56))) (q (q (w 0x7942b5817f0546 0xaa099c3f703d2 0x9c3728565044a 0x100437984eb0b12) (w 0x15ac2188133086e 0x7ac0f281e90ade 0xe2c2d5857707ee 0xfde03f82a30ae6)) (q (w 0x15cc088810d0aa1 0x12422a8c1af0546 0x16fc198860b0d2e 0x1a5e112822d0aca) (w 0x169c2b883f90911 0x126c0ff86e10aee 0x28435482610926 0x162426e8503022a)))) (q (q (q (w 0x3bc0eb81b909fa 0x59c151857306e6 0x154421386e30aea 0x9861fb807f04ae) (w 0x1364297803d02ed 0xebc39485d30a26 0xe3c3a1865b019e 0x3bc0eb8431066e)) (q (w 0x89c115816706e6 0x1022113c49b0836 0x1bc41a583350e76 0x15c41c2827d01c6) (w 0x1a4c2bb849b044e 0x16fc19880890012 0x984112822d0aca 0x1b8c2ba837302ce))) (q (q (w 0x1fc12b8551084e 0xa8c2b980ef0862 0x44434a426187ee 0x15bc25186e10ae2) (w 0x1fc151857304c2 0xc1e5426187ee 0x101420386370486 0x5425181e307a2)) (q (w 0x15d200ac2a30e5e 0x10f42bb83890daa 0x18de37085710b82 0x108c22482fd0d25) (w 0x123417f866e8893 0x15d437183890802 0x6ec22485770daa 0x15c419d8637037a)))))) (q (q (q (q (q (w 0x15bc15186e10d1a 0x1cc19941bd802a 0x141413e85d90b16 0x82c36a86fb0ae2) (w 0x124c0ef8023086a 0x32c2ff85048667 0x182c0ff81ab0df6 0x1b5439384270042)) (q (w 0xdcc19986230ae2 0x127425085770aea 0x77c12881bd0926 0x24c00480150ade) (w 0xfdc130856b0116 0x4221fbc2a30ae6 0x163433484850d5a 0x1b0e15186d50d86))) (q (q (w 0x1b0c1c583eb0875 0x188c2b884a10aea 0x542b785c10aee 0x10f431b838a8d87) (w 0x15bc361868d0c6f 0x18dc2dd46c3802a 0x132c198871a8c6f 0x10ec20284270606)) (q (w 0x106415185730716 0x17042bb86230ae2 0x15d4361856b03aa 0x1aa21f5c6370942) (w 0x19a62b2871b0106 0xcc430585690605 0xeac34b86690b7e 0x3bc3a1865b0196)))) (q (q (q (w 0xe3c1f581670daa 0x124c250857506de 0x106419b81d50c6e 0x17042bb86230ae2) (w 0x15cc361856b0862 0x148c1c543eb8546 0x128c1c785bb087a 0x15ac1f5856f0e5e)) (q (w 0x17042b885770d86 0x170615185730c46 0xe3c2b2849f0aed 0x3bc0a285230cfa) (w 0x15ac0bf85710862 0x7ac0f181e70dc2 0xa8c2b9872f0946 0x1b1c2f241458396))) (q (q (w 0x11a6234858f0442 0x45c035809f01f1 0x3c407684df0c52 0x354368863b0a56) (w 0x15dc2118469071a 0xcdc069841f0daa 0xdcc1e886e10ae2 0x107e0b382a30ae6)) (q (w 0xd5c1aa83590819 0x1c6c1128331022a 0x1bec1eb80a1079e 0x141426c852f0a76) (w 0x82c0b383730d92 0x12b42078346879f 0xd1e2df83310606 0x60418780630d01))))) (q (q (q (q (w 0x67406883f107f6 0x14142f085d90346 0x1c6c37d84ed0a06 0xe341ca8397068e) (w 0x1b542b88073079e 0x10d42bb841d0416 0x107c249849d0866 0x72c151857306e6)) (q (w 0x17040a2810d0ade 0x1cd41f3441f87ee 0x1cac138838d053e 0x13c426e852907de) (w 0x1cc15481a305ba 0xc105837101a6 0x101420b85770ae2 0x12941c484a10d5e))) (q (q (w 0x15cc20f85750dc6 0x15bc0e5831b0546 0x107e1fb85c1028a 0x1a46213821f0d21) (w 0xcc405ec63d0179 0x13dc2b280bf044a 0x162428486bf0df6 0x15cc07784d709ba)) (q (w 0x13762ba849b0546 0x28426882b70d51 0x45400780dd0136 0x59c1b980ef0e72) (w 0x103c21583148e73 0x29c18183070012 0x1afc2b285bf0662 0x15c439c84d70b12)))) (q (q (q (w 0x15dc24d838f072e 0x72c18d838d0d22 0x1b8c2ba81450ade 0x8c2b580ef084e) (w 0x15cc1fb85c1083e 0xacc15546918546 0xcc42738307062a 0xf5c16185650762)) (q (w 0x1504101820d0d7e 0x137c26e858b0b12 0x3bc18d84d909ae 0x59c151857306e6) (w 0x2f226fc5750936 0x8b42b28331018e 0x2842af86a9044a 0x137c08a80410136))) (q (q (w 0x15ac07781cb0936 0xa8c2b983730046 0x109c371857502ce 0x17040a2856f083e) (w 0x1792348c69107ee 0x12742d382bb0b26 0x107c3488577043e 0x2220fc3f70636)) (q (w 0x138c177804b008e 0x141423244e3860a 0x1bcc13d85d90abe 0x126c10582ef0012) (w 0x20c11684b684f7 0xc0c19885650e36 0x16ac2bb849b04f6 0x161c15185730862)))))))) (q (q (q (q (q (q (w 0x13ac2c4802684f7 0x152c19886f30aca 0xa3413d85750942 0x15dc218858709c6) (q (w 0x7940f485ab0ad6 0x5142b7841f0716 0x15cc1fb85c10396 0x79c2b743f78546) (w 0x126e249849b0872 0x3bc04184ff0d7d 0x33c1ed44ff83be 0x17fc2d284430882))) (q (q (w 0xdcc20c838f098e 0x14fc282858b02ce 0x83c06186fb0a12 0x79c0b9450983be) (w 0x124c284838a82e7 0x18dc0d0843b0ae2 0x15bc15185730c46 0x109c371857502e6)) (q (w 0x8b432286be8343 0xcc419685650232 0x8b62b180c30bce 0x142428384db0e71) (w 0x126c10786fb042e 0x8b42bb841b0626 0x7a42b5816701de 0x30c0d081cb0046)))) (q (q (q (w 0x5cc371856f0aea 0x15cc1fb8563084e 0x16dc08741738546 0x4642b8812b01a6) (w 0x179c24e832d0dc2 0x95c0b384c30aee 0x130e2ba85630412 0x133c30980130159)) (q (w 0xc4c104863109e6 0x10ec0f2856a8c27 0x124c189806d0c26 0xe2c2d584370aee) (w 0x158c37185750986 0x1b5426546e38842 0x161c34582bc8997 0x1a400481bd0636))) (q (q (w 0x9c41c68051014a 0x1f439580ad0156 0x13c42798529099e 0x434069871f0bae) (w 0x30c12b82a30ae6 0x1c7e25086370412 0xcc40ba81570619 0x2ac2b280a508a2)) (q (w 0x13cc2c484cf0d6e 0x18c40bf843109d6 0x18dc38f81e50ad6 0x132c2ba84a10712) (w 0x15dc18e85710626 0x101421184250006 0x76c10486e30802 0x15cc03785630186))))) (q (q (q (q (w 0x1e621080790546 0x15ac1c586250ae1 0x540a2843d0dc2 0x5cc03c856f0946) (w 0xfdc03782a30ae6 0x131429b814a87ef 0x4c40a385950a76 0x84432385250cba)) (q (w 0x18e4169838f0a9a 0x1acc2bb805d087e 0xf4406986250ad6 0xfdc2bc842d075a) (w 0xa8c2b983730842 0x1a3c28b836087a3 0x145e1b983ad0bc2 0x3341ea82c10961))) (q (q (w 0x161431a814b08b2 0x1524275853903f6 0x10b4188830f0a2e 0x1474373817f01de) (w 0x73c11a81dd087e 0x7d2373c373075a 0x3341a484fd066a 0x116c31a838d0196)) (q (w 0x1084216854909d6 0x5fc077843f03ba 0xd84042873e8a93 0x16242f0868f036e) (w 0x15c27284b30a92 0x73c28e82350dce 0x15ac21f80ef02fe 0x10940f184930b42)))) (q (q (q (w 0x15c41c286230dc2 0xeb41b981dd07a2 0x15cc216856f0e5e 0x1cc1fb85790546) (w 0x14bc28082ea83bb 0xb54141824b0a6a 0x84413a831f040a 0x5fc30c823908ba)) (q (w 0x1084039842d03a2 0xdbc19b838f087e 0x12f417983c083a3 0xba25ec3370a4a) (w 0xd741a883b5046e 0x14bc29d855706b6 0xd6e21f842d075a 0x14943a381970979))) (q (q (w 0x1084216821106b6 0xdbc19b838f087e 0x6540c9854e8423 0xb9c1ff8392832b) (w 0x14bc29d855706b6 0x15941088195097a 0xdbc0e8856b0482 0x15c421f838f066e)) (q (w 0x188c20384930b42 0xe2c0f5843b087a 0xeb4039842103ba 0x15cc216856f0e5e) (w 0x7761fb85790546 0x56c16081f30295 0x13bc2c1833f02be 0x5e411882f505e2)))))) (q (q (q (q (q (w 0x18e41c783370a9a 0xe2c2b8841b087e 0x188c24985a106da 0x109c0f384390876) (w 0x15cc1d6842d03ba 0xfdc2bc82a30e5e 0x3a4344456f8ade 0x165433685e3063e)) (q (w 0xd3a336c3ad0bc2 0x1c421a7c2790706 0x19ee2ca86c50cf6 0xa6a1c1c4d70229) (w 0xd8c14185c9004a 0x1726090812301d2 0x158c23b820f0bd1 0x17a62b783f70af2))) (q (q (w 0x163433682250d4d 0x8c062842d0122 0x1a34249864106da 0x15d419081670aca) (w 0xe24249857103be 0x8c311836d0716 0xfdc2bc86410d1a 0x190615185730ade)) (q (w 0x62a346c1670d51 0x157c29982e30d62 0x1aa40dc816509fa 0x10ec0f480ef06e2) (w 0x8bc0ea84270712 0xfdc2bc86410ad6 0xa8c2b983370ade 0x1a340f484388d63)))) (q (q (q (w 0x95c35885750956 0x8bc1518573084e 0xfdc2bc86410ad6 0x6642ba46b18ade) (w 0xa8c2b9838b0712 0x6e432f829c8333 0x12ac077837105c6 0x66421d843703d2)) (q (w 0x95c19b86b10166 0xa8c2b9842d084e 0x19042b5822f03aa 0x1ac62b783f70af2) (w 0x29c17185150ba9 0x19c228ac71b0166 0x59422d855f071a 0x12d4354814b02b2))) (q (q (w 0xee418f83010a2a 0x23437683ab076e 0x162c281855d04c6 0xbb427c85890a02) (w 0x3bc16c81b90836 0xe1425581e9069e 0x1ac42b886e10c46 0x10b412b8577087e)) (q (w 0x8bc0ea82a30ae6 0xfdc2bc86410ad6 0x13f40dc46b18ade 0xe140f480ef0e32) (w 0x7a611784270c46 0x15c40cc8687027d 0x1ac4252857503d2 0x7541518573084e))))) (q (q (q (q (w 0x15e4320856b045e 0xb820eac56f07ee 0xe242af82d9018e 0x17cc2ba815902ca) (w 0xfdc2bc868706e2 0x1a1e15185730ade 0x17ca1a7c34f05b1 0xd3c2ba816706e6)) (q (w 0x1d143438571070a 0x26c04c80830aca 0xfdc2bc81d500fe 0x15ac15185730ade) (w 0x151a0eac59d0c82 0xfdc2bc84970a42 0x17a224bc56f04ae 0x158c15185730626))) (q (q (w 0xdcc04d85f28bd3 0x12942ba868d02ce 0x75423b85e90aee 0x15ac117859d092e) (w 0x15e415185730c82 0x15e20eac56f07ee 0x5fc2b783f705d2 0x32c08f42e983aa)) (q (w 0x181c31a80e90d1b 0x15740ac85010c52 0x1a0c36284790716 0xeb40bf822f03b6) (w 0x3a41c5868c8d07 0x181c111863502b2 0x142c2808629042a 0x181e0bf822f03b6)))) (q (q (q (w 0x1fc00585c7030d 0x6d404086bb0aca 0x8bc21781db004e 0x5fc2b783f70af2) (w 0x9e151857303aa 0xb1406d80010509 0x3a4335836306de 0x95c21d810d023e)) (q (w 0x18d406583ad035e 0xe2a31ac17f03b6 0x8540ac863502ce 0x13e42c485d90a06) (w 0x15742c883f3004e 0x1a0c18f86070a6a 0x1be4092851309a2 0x108c25285750932))) (q (q (w 0x82c10382010aee 0x15e4117849705d2 0x7540bf856f07ee 0x15c2174c2a30ae6) (w 0x54c1b782078896 0x15e4074810b0cd6 0x15cc0d7856f07ee 0xb2409a8444835f)) (q (w 0xf24225857106de 0x32c0d7811f02de 0x6740cf85bd04be 0x1b141f483f3063e) (w 0x15d41d6870f0b22 0x15743258577094a 0x1764299853f0a06 0x13e427e85890a02))))))) (q (q (q (q (q (q (w 0x11dc2a886e50716 0x26404e871b0166 0x95c151857305d2 0x8bc217849703b6) (w 0x5fc2b783f70af2 0x1b842b8442f83aa 0xfdc2ba84ab0996 0x10742b781db04ae)) (q (w 0xa8c2b981d50aee 0x14a4332829e8997 0x68c2af84f105c6 0x76c06983710562) (w 0x13c60ea80730ade 0x48c07d80250569 0x117c32940fb8242 0xa0c2f0858b0b46))) (q (q (w 0xe641cd85030a0a 0x185c134829d03de 0x10fc0ac83e102e2 0x1c0a0b8c42d0416) (w 0x32c14d81a30506 0x48409180fb01d2 0xcdc216820b02e2 0x18241db814a82e3)) (q (w 0x172410c867502c2 0x17842ca85050aa6 0x68c27585d90c52 0xf842af81230196) (w 0x15e421681db05c6 0x13c419b807307ee 0x15bc105841d0ae2 0xcf42da43e183aa)))) (q (q (q (w 0x3ec0ac861704d2 0x10f40b883e1053e 0x76c2b884f103ca 0xfdc2bc843f092e) (w 0x15cc20e856f0416 0xe240ea80730546 0x15dc217856b0996 0xc7c12d8564887b)) (q (w 0x2432884ad0e8a 0x15bc1fb857904fa 0xbb433f849703aa 0xac2176c42f0ad6) (w 0xf7c2af834b0196 0x794176829f05c6 0x10f43708623069e 0x107403984cb0712))) (q (q (w 0x7542b785770416 0x132e217856b092e 0xb2c1908387060d 0xaa414d82990716) (w 0x15bc1fb8579062a 0xdbc217856b092e 0x177a18ac2a30ae6 0x99c2b282250122)) (q (w 0x14e428585e10032 0x157c0b583d90a82 0x7540ed82d705be 0xeb421684970ade) (w 0x15d41b783f70af2 0xa8c2b98337094a 0x15c4217856b0996 0x156c21a85e285bf))))) (q (q (q (q (w 0x14cc048831708de 0x15942b180e90a5e 0x59c2ee852d0496 0xa641c582830642) (w 0x15bc0ed82df053e 0x10b40ea8073092e 0xdbc1fb8579075a 0x10bc2b582a30ae6)) (q (w 0x132c25285750ae2 0x17ec385824a85bf 0xa641c582830497 0x14f43804299853e) (w 0x5f414c82d70bf6 0x76c16f83150c22 0x75403984970ade 0xfdc2bc83ad0676))) (q (q (w 0x15c4151857306de 0x108c38484a50aea 0xcee217856b0996 0x1d24295803f0975) (w 0x14b419d827100fa 0xdbc0b1870902ce 0x108c2b9842d075a 0x15e42b880730546)) (q (w 0x15bc0ea81db07ee 0x15d4217856b092e 0x11d21b7c4cb094a 0x194419745db8bb6) (w 0x1c4a13cc27904fa 0x8fc1128565063e 0x17842ca87110032 0x1c042a085390a16)))) (q (q (q (w 0xa6c14f828305ae 0x15ac24b81d503b6 0xdcc2b78167085e 0xfdc2bc83ad085a) (w 0x17dc33d85028537 0x9e432885650466 0x59c1b9829b04fa 0xa8c1c287090ae6)) (q (w 0x7540ed83f70af2 0x10bc2b584970ade 0xdbc21484a50aea 0x79412c44cb8996) (w 0x12ac37085710daa 0x95c1fb85790aee 0x15d415185730ade 0x176412e867a8dab))) (q (q (w 0x3c408b84d909ae 0xeb4216852d01a6 0xa6a078c37302ce 0x3c42b88279070a) (w 0x15d436a84230e12 0x7540ed83f70af2 0x1c6c04e80a1092e 0x15ac2b784cb04a2)) (q (w 0x2761518573085e 0x107417084f102f5 0x15dc16c85710416 0x2742528389069e) (w 0x9443a282a30ae6 0x2fc38d80b308ee 0x125c217856b0996 0x7a0eac1d50ade)))))) (q (q (q (q (q (w 0x5fc117823b012e 0x15dc25285748477 0x172c23c820b075a 0x7240398421044a) (w 0xcc1fb85790c82 0xa8c2b98699063e 0xc1420980b303be 0x157c0b280350062)) (q (w 0x15bc0ea8047008a 0x8542f78502806b 0x59401a856b01de 0x1142b9855f0166) (w 0xfdc2bc82a3008e 0x75434c831f0ade 0x70c0a881088d33 0xdde0c7808b06ee))) (q (q (w 0xcd419b861d0ae1 0x17841bd835f0aea 0x75401d811509ae 0x15e41518573085a) (w 0x18542b244d787ee 0xe7c1c6813d0aee 0x15c42ba834b048a 0xfdc2bc837106e6)) (q (w 0x15bc0ef82a30ae6 0x1054297864c86e3 0x11fc219838d0d92 0x12941f283e30aee) (w 0xdc426b81670aea 0x424093815301ca 0x10b40ea80e9029a 0xfdc2bc82a30ae6)))) (q (q (q (w 0xbbc039856f03be 0x53618f86990012 0x2fc12680b900bd 0x96c2e585630aca) (w 0x12942bb820b0b32 0xa8c2b9842d0ade 0x108403983f70af2 0x1666112831f0c82)) (q (w 0x1c6c23b80f1040d 0xf1c0b383ad08f2 0x8942cc85750daa 0xa4c1bb814d0392) (w 0xa1c18f82830522 0x12b4327818f052a 0x2402782ef0116 0x75401d83f70af2))) (q (q (w 0x77c15185730d32 0x13e32080730ade 0x1044300824b0ae1 0xdec1c1417d82fa) (w 0xa0c0be437b86e6 0x7242098305052a 0x4f436a837b01d2 0x89411985650122)) (q (w 0x15e42ba83ad08f2 0xa8c2b9803b07ee 0x2cc320807303be 0x13c024855f02ca) (w 0x8ce18f856f03aa 0xe34069834b0ae1 0x15dc10587250562 0xfdc2bc84a50712))))) (q (q (q (q (w 0x7400d864103be 0x1242af81650166 0x1c962b781d5009e 0x15dc25586e109c1) (w 0x77c151825707ee 0x15bc2af81650842 0x173c37e42578aea 0x108c1c2834d0696)) (q (w 0x13642ec806a870b 0x14b40b181170542 0xe142b880d30d56 0x8cc1d6837304ae) (w 0x2cc0b287250aea 0x6c00e80490abe 0x1904210804f0016 0x15cc21681d50076))) (q (q (w 0x77c1fb85790546 0xfb408a46418ade 0xf4a0b3c16706e6 0xedc2c584e50a32) (w 0x141430d81850772 0x8542e685d10bb6 0x2400580490166 0x1a643348605014e)) (q (w 0x106c2f4843f085a 0x59c2ba84a50aee 0x19042b5822f01de 0xec151857303be) (w 0xfdc2bc856f03aa 0x116c310808c8cd3 0x140417b858b0aba 0x1c6c00b84ff09f2)))) (q (q (q (w 0x15d41c4842d0aca 0x77c11780ef02ce 0x75401d82a30ae6 0xfdc2bc843f0ade) (w 0xc7c2fc441b8836 0x224053830302fe 0xb8c00482ef0836 0x5640b2855f0092)) (q (w 0x15dc21f85e90cd2 0x3bc0b38575094a 0x77c320856b045e 0xec2b783f70af2) (w 0xa8c2b9869903aa 0x70c11285ca8077 0x22c256818f063e 0x10b411d856b03ca))) (q (q (w 0xfdc2bc82a30ae6 0x2cc34c804b0012 0x15bc0ed81d5009a 0xec2ce842100e6) (w 0x162418f873c8843 0x1ec117850308f2 0x15d42b5816b075a 0x15dc21184a50e12)) (q (w 0x76c17784210416 0x1674004855f0166 0x15cc01d804b009a 0xfdc2bc86990546) (w 0x24b81d50ade 0x0 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2599544 : (runProg 6 (evenMask 217) (s2599544,get4 s2599544 0) p2599544).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Zaa:= m.pinC 0 0 (by decide)
  have Zba:= m.pinC 0 1 (by decide)
  have Zca:= m.sepC 19 (by decide)
  have Zda:= m.pinC 20 0 (by decide)
  have Zea:= m.pinC 20 1 (by decide)
  have Zfa:= m.pinC 36 0 (by decide)
  have Zga:= m.pinC 36 1 (by decide)
  have Zha:= m.pinC 56 0 (by decide)
  have Zia:= m.pinC 56 1 (by decide)
  have Zja:= m.unitC 4 0 (by decide)
  have Zka:= m.unitC 4 1 (by decide)
  have Zla:= m.pairC 16 0 62 0 (by decide)
  have Zma:= m.pairC 16 1 62 0 (by decide)
  have Zna:= m.pairC 31 0 62 0 (by decide)
  have Zoa:= m.pairC 32 0 62 0 (by decide)
  have Zpa:= m.pairC 32 1 62 0 (by decide)
  have Zqa:= m.pairC 49 0 62 0 (by decide)
  have Zra:= m.pairC 52 0 62 0 (by decide)
  have Zsa:= m.pairC 52 1 62 0 (by decide)
  have Zta:= m.pairC 59 0 62 0 (by decide)
  have Zua:= m.upC 27 0 [31,19,59] (by decide)
  have Zva:= m.upC 51 0 [49,59,19] (by decide)
  have Zwa:= m.upC 57 0 [56,59,49] (by decide)
  have Zxa:= m.upC 0 0 [1,2] (by decide)
  have Zya:= m.upC 0 0 [2,8] (by decide)
  have Zza:= m.lowC 0 0 [1,2,4,8,16,32] (by decide)
  have ZAa:= m.upC 0 1 [1,2] (by decide)
  have ZBa:= m.upC 0 1 [1,8] (by decide)
  have ZCa:= m.upC 0 1 [2,8] (by decide)
  have ZDa:= m.lowC 0 1 [1,2,4,8,16,32] (by decide)
  have ZEa:= m.sepC 1 (by decide)
  have ZFa:= m.upC 1 0 [0,3,9] (by decide)
  have ZGa:= m.upC 1 0 [0,3,17] (by decide)
  have ZHa:= m.upC 1 0 [0,3,33] (by decide)
  have ZIa:= m.upC 1 0 [0,9,17] (by decide)
  have ZJa:= m.upC 1 0 [0,9,33] (by decide)
  have ZKa:= m.upC 1 0 [0,17,33] (by decide)
  have ZLa:= m.upC 1 1 [0,3,5] (by decide)
  have ZMa:= m.upC 1 1 [0,3,9] (by decide)
  have ZNa:= m.upC 1 1 [0,3,17] (by decide)
  have ZOa:= m.upC 1 1 [0,3,33] (by decide)
  have ZPa:= m.upC 1 1 [0,5,9] (by decide)
  have ZQa:= m.upC 1 1 [0,5,17] (by decide)
  have ZRa:= m.upC 1 1 [0,9,17] (by decide)
  have ZSa:= m.upC 1 1 [0,9,33] (by decide)
  have ZTa:= m.upC 1 1 [0,17,33] (by decide)
  have ZUa:= m.lowC 1 1 [3,5,9,17,33] (by decide)
  have ZVa:= m.sepC 2 (by decide)
  have ZWa:= m.upC 2 0 [3,0,10] (by decide)
  have ZXa:= m.upC 2 0 [3,0,18] (by decide)
  have ZYa:= m.upC 2 0 [3,0,34] (by decide)
  have ZZa:= m.upC 2 0 [0,10,18] (by decide)
  have Zab:= m.upC 2 0 [0,10,34] (by decide)
  have Zbb:= m.upC 2 0 [0,18,34] (by decide)
  have Zcb:= m.upC 2 1 [3,0,6] (by decide)
  have Zdb:= m.upC 2 1 [3,0,10] (by decide)
  have Zeb:= m.upC 2 1 [3,0,18] (by decide)
  have Zfb:= m.upC 2 1 [3,0,34] (by decide)
  have Zgb:= m.upC 2 1 [0,6,18] (by decide)
  have Zhb:= m.upC 2 1 [0,6,34] (by decide)
  have Zib:= m.upC 2 1 [0,10,18] (by decide)
  have Zjb:= m.upC 2 1 [0,10,34] (by decide)
  have Zkb:= m.upC 2 1 [0,18,34] (by decide)
  have Zlb:= m.sepC 3 (by decide)
  have Zmb:= m.upC 3 0 [2,11,19] (by decide)
  have Znb:= m.upC 3 0 [2,11,35] (by decide)
  have Zob:= m.upC 3 0 [2,19,35] (by decide)
  have Zpb:= m.upC 3 0 [1,11,19] (by decide)
  have Zqb:= m.upC 3 0 [1,11,35] (by decide)
  have Zrb:= m.upC 3 0 [1,19,35] (by decide)
  have Zsb:= m.upC 3 0 [7,11,19] (by decide)
  have Ztb:= m.upC 3 0 [7,11,35] (by decide)
  have Zub:= m.upC 3 0 [7,19,35] (by decide)
  have Zvb:= m.upC 3 0 [11,19,35] (by decide)
  have Zwb:= m.lowC 3 0 [2,1,7,11,35] (by decide)
  have Zxb:= m.upC 3 1 [2,7,11] (by decide)
  have Zyb:= m.upC 3 1 [2,7,35] (by decide)
  have Zzb:= m.upC 3 1 [2,11,35] (by decide)
  have ZAb:= m.upC 3 1 [1,7,11] (by decide)
  have ZBb:= m.upC 3 1 [1,7,35] (by decide)
  have ZCb:= m.upC 3 1 [1,11,35] (by decide)
  have ZDb:= m.upC 3 1 [7,11,35] (by decide)
  have ZEb:= m.lowC 3 1 [2,1,7,19,35] (by decide)
  have ZFb:= m.lowC 3 1 [2,1,11,19,35] (by decide)
  have ZGb:= m.sepC 5 (by decide)
  have ZHb:= m.upC 5 0 [7,13,21] (by decide)
  have ZIb:= m.lowC 5 0 [4,7,1,21,37] (by decide)
  have ZJb:= m.lowC 5 0 [4,1,13,21,37] (by decide)
  have ZKb:= m.upC 5 1 [7,1,13] (by decide)
  have ZLb:= m.upC 5 1 [7,1,37] (by decide)
  have ZMb:= m.upC 5 1 [7,13,21] (by decide)
  have ZNb:= m.upC 5 1 [7,13,37] (by decide)
  have ZOb:= m.lowC 5 1 [4,7,1,13,21] (by decide)
  have ZPb:= m.lowC 5 1 [4,1,13,21,37] (by decide)
  have ZQb:= m.upC 6 0 [7,14,22] (by decide)
  have ZRb:= m.lowC 6 0 [7,4,2,22,38] (by decide)
  have ZSb:= m.upC 6 1 [7,2,14] (by decide)
  have ZTb:= m.upC 6 1 [7,2,22] (by decide)
  have ZUb:= m.upC 6 1 [7,2,38] (by decide)
  have ZVb:= m.upC 6 1 [7,14,22] (by decide)
  have ZWb:= m.upC 6 1 [7,14,38] (by decide)
  have ZXb:= m.upC 6 1 [7,22,38] (by decide)
  have ZYb:= m.upC 6 1 [2,14,38] (by decide)
  have ZZb:= m.upC 6 1 [14,22,38] (by decide)
  have Zac:= m.lowC 6 1 [7,4,2,14,22] (by decide)
  have Zbc:= m.lowC 6 1 [7,4,2,22,38] (by decide)
  have Zcc:= m.lowC 6 1 [4,2,14,22,38] (by decide)
  have Zdc:= m.sepC 7 (by decide)
  have Zec:= m.lowC 7 0 [6,5,15,23,39] (by decide)
  have Zfc:= m.lowC 7 0 [6,3,15,23,39] (by decide)
  have Zgc:= m.lowC 7 0 [5,3,15,23,39] (by decide)
  have Zhc:= m.upC 7 1 [3,15,23] (by decide)
  have Zic:= m.lowC 7 1 [6,5,3,15,23] (by decide)
  have Zjc:= m.lowC 7 1 [6,5,3,15,39] (by decide)
  have Zkc:= m.lowC 7 1 [6,5,15,23,39] (by decide)
  have Zlc:= m.lowC 7 1 [6,3,15,23,39] (by decide)
  have Zmc:= m.lowC 7 1 [5,3,15,23,39] (by decide)
  have Znc:= m.sepC 8 (by decide)
  have Zoc:= m.upC 8 0 [9,10,0] (by decide)
  have Zpc:= m.upC 8 0 [9,12,0] (by decide)
  have Zqc:= m.upC 8 0 [9,0,24] (by decide)
  have Zrc:= m.upC 8 0 [9,0,40] (by decide)
  have Zsc:= m.upC 8 0 [10,12,0] (by decide)
  have Ztc:= m.upC 8 0 [10,0,24] (by decide)
  have Zuc:= m.upC 8 0 [10,0,40] (by decide)
  have Zvc:= m.upC 8 1 [9,10,0] (by decide)
  have Zwc:= m.upC 8 1 [9,12,0] (by decide)
  have Zxc:= m.upC 8 1 [10,12,0] (by decide)
  have Zyc:= m.lowC 8 1 [9,10,12,24,40] (by decide)
  have Zzc:= m.sepC 9 (by decide)
  have ZAc:= m.upC 9 0 [8,11,13] (by decide)
  have ZBc:= m.upC 9 0 [8,11,41] (by decide)
  have ZCc:= m.upC 9 0 [8,13,41] (by decide)
  have ZDc:= m.upC 9 0 [8,25,41] (by decide)
  have ZEc:= m.upC 9 0 [11,13,1] (by decide)
  have ZFc:= m.upC 9 0 [11,13,25] (by decide)
  have ZGc:= m.upC 9 0 [11,13,41] (by decide)
  have ZHc:= m.upC 9 0 [11,1,25] (by decide)
  have ZIc:= m.upC 9 0 [11,1,41] (by decide)
  have ZJc:= m.upC 9 0 [11,25,41] (by decide)
  have ZKc:= m.upC 9 0 [13,1,41] (by decide)
  have ZLc:= m.upC 9 0 [13,25,41] (by decide)
  have ZMc:= m.upC 9 0 [1,25,41] (by decide)
  have ZNc:= m.lowC 9 0 [8,11,13,1,25] (by decide)
  have ZOc:= m.upC 9 1 [8,11,13] (by decide)
  have ZPc:= m.upC 9 1 [8,11,25] (by decide)
  have ZQc:= m.upC 9 1 [8,13,25] (by decide)
  have ZRc:= m.upC 9 1 [11,13,1] (by decide)
  have ZSc:= m.upC 9 1 [11,13,25] (by decide)
  have ZTc:= m.upC 9 1 [11,1,25] (by decide)
  have ZUc:= m.upC 9 1 [13,1,25] (by decide)
  have ZVc:= m.lowC 9 1 [8,11,13,1,41] (by decide)
  have ZWc:= m.lowC 9 1 [8,13,1,25,41] (by decide)
  have ZXc:= m.sepC 10 (by decide)
  have ZYc:= m.upC 10 0 [11,8,14] (by decide)
  have ZZc:= m.upC 10 0 [11,8,26] (by decide)
  have Zad:= m.upC 10 0 [11,8,42] (by decide)
  have Zbd:= m.upC 10 0 [11,14,2] (by decide)
  have Zcd:= m.upC 10 0 [11,14,26] (by decide)
  have Zdd:= m.upC 10 0 [11,14,42] (by decide)
  have Zed:= m.upC 10 0 [11,2,26] (by decide)
  have Zfd:= m.upC 10 0 [11,2,42] (by decide)
  have Zgd:= m.upC 10 0 [11,26,42] (by decide)
  have Zhd:= m.upC 10 0 [8,14,26] (by decide)
  have Zid:= m.upC 10 0 [8,14,42] (by decide)
  have Zjd:= m.upC 10 0 [8,26,42] (by decide)
  have Zkd:= m.upC 10 0 [14,2,26] (by decide)
  have Zld:= m.upC 10 0 [14,2,42] (by decide)
  have Zmd:= m.upC 10 0 [14,26,42] (by decide)
  have Znd:= m.upC 10 0 [2,26,42] (by decide)
  have Zod:= m.lowC 10 0 [11,8,14,2,26] (by decide)
  have Zpd:= m.lowC 10 0 [11,8,14,2,42] (by decide)
  have Zqd:= m.lowC 10 0 [8,14,2,26,42] (by decide)
  have Zrd:= m.upC 10 1 [11,8,26] (by decide)
  have Zsd:= m.upC 10 1 [11,8,42] (by decide)
  have Ztd:= m.upC 10 1 [11,14,2] (by decide)
  have Zud:= m.upC 10 1 [11,14,26] (by decide)
  have Zvd:= m.upC 10 1 [11,14,42] (by decide)
  have Zwd:= m.upC 10 1 [11,2,26] (by decide)
  have Zxd:= m.upC 10 1 [11,2,42] (by decide)
  have Zyd:= m.upC 10 1 [11,26,42] (by decide)
  have Zzd:= m.upC 10 1 [8,14,26] (by decide)
  have ZAd:= m.upC 10 1 [8,14,42] (by decide)
  have ZBd:= m.upC 10 1 [8,26,42] (by decide)
  have ZCd:= m.upC 10 1 [14,2,26] (by decide)
  have ZDd:= m.upC 10 1 [14,2,42] (by decide)
  have ZEd:= m.upC 10 1 [14,26,42] (by decide)
  have ZFd:= m.upC 10 1 [2,26,42] (by decide)
  have ZGd:= m.lowC 10 1 [11,8,14,2,26] (by decide)
  have ZHd:= m.sepC 11 (by decide)
  have ZId:= m.upC 11 0 [10,9,15] (by decide)
  have ZJd:= m.upC 11 0 [10,9,3] (by decide)
  have ZKd:= m.upC 11 0 [10,15,3] (by decide)
  have ZLd:= m.upC 11 0 [9,15,3] (by decide)
  have ZMd:= m.lowC 11 0 [10,9,15,27,43] (by decide)
  have ZNd:= m.lowC 11 0 [10,9,3,27,43] (by decide)
  have ZOd:= m.lowC 11 0 [10,15,3,27,43] (by decide)
  have ZPd:= m.lowC 11 0 [9,15,3,27,43] (by decide)
  have ZQd:= m.upC 11 1 [10,9,15] (by decide)
  have ZRd:= m.upC 11 1 [10,15,3] (by decide)
  have ZSd:= m.upC 11 1 [10,15,27] (by decide)
  have ZTd:= m.upC 11 1 [10,27,43] (by decide)
  have ZUd:= m.upC 11 1 [9,3,27] (by decide)
  have ZVd:= m.upC 11 1 [3,27,43] (by decide)
  have ZWd:= m.lowC 11 1 [10,9,15,3,27] (by decide)
  have ZXd:= m.lowC 11 1 [10,9,15,3,43] (by decide)
  have ZYd:= m.lowC 11 1 [10,9,15,27,43] (by decide)
  have ZZd:= m.lowC 11 1 [10,9,3,27,43] (by decide)
  have Zae:= m.lowC 11 1 [10,15,3,27,43] (by decide)
  have Zbe:= m.lowC 11 1 [9,15,3,27,43] (by decide)
  have Zce:= m.upC 12 0 [13,14,28] (by decide)
  have Zde:= m.lowC 12 0 [13,14,8,4,44] (by decide)
  have Zee:= m.upC 12 1 [13,14,8] (by decide)
  have Zfe:= m.upC 12 1 [13,14,28] (by decide)
  have Zge:= m.upC 12 1 [13,14,44] (by decide)
  have Zhe:= m.upC 12 1 [13,8,28] (by decide)
  have Zie:= m.upC 12 1 [13,8,44] (by decide)
  have Zje:= m.upC 12 1 [13,28,44] (by decide)
  have Zke:= m.upC 12 1 [14,28,44] (by decide)
  have Zle:= m.lowC 12 1 [13,14,8,4,28] (by decide)
  have Zme:= m.lowC 12 1 [13,14,4,28,44] (by decide)
  have Zne:= m.lowC 12 1 [13,8,4,28,44] (by decide)
  have Zoe:= m.lowC 12 1 [14,8,4,28,44] (by decide)
  have Zpe:= m.sepC 13 (by decide)
  have Zqe:= m.upC 13 0 [12,15,9] (by decide)
  have Zre:= m.upC 13 0 [12,9,29] (by decide)
  have Zse:= m.upC 13 0 [12,9,45] (by decide)
  have Zte:= m.upC 13 0 [15,9,29] (by decide)
  have Zue:= m.upC 13 0 [15,9,45] (by decide)
  have Zve:= m.upC 13 0 [9,5,45] (by decide)
  have Zwe:= m.upC 13 0 [9,29,45] (by decide)
  have Zxe:= m.lowC 13 0 [12,15,9,5,29] (by decide)
  have Zye:= m.lowC 13 0 [12,15,5,29,45] (by decide)
  have Zze:= m.upC 13 1 [12,15,9] (by decide)
  have ZAe:= m.upC 13 1 [12,15,29] (by decide)
  have ZBe:= m.upC 13 1 [12,9,29] (by decide)
  have ZCe:= m.upC 13 1 [12,9,45] (by decide)
  have ZDe:= m.upC 13 1 [12,5,29] (by decide)
  have ZEe:= m.upC 13 1 [12,5,45] (by decide)
  have ZFe:= m.upC 13 1 [12,29,45] (by decide)
  have ZGe:= m.upC 13 1 [9,5,45] (by decide)
  have ZHe:= m.lowC 13 1 [12,15,9,5,45] (by decide)
  have ZIe:= m.lowC 13 1 [12,15,9,29,45] (by decide)
  have ZJe:= m.lowC 13 1 [12,9,5,29,45] (by decide)
  have ZKe:= m.lowC 13 1 [15,9,5,29,45] (by decide)
  have ZLe:= m.sepC 14 (by decide)
  have ZMe:= m.upC 14 0 [15,12,46] (by decide)
  have ZNe:= m.upC 14 0 [15,6,46] (by decide)
  have ZOe:= m.upC 14 0 [15,30,46] (by decide)
  have ZPe:= m.upC 14 0 [12,10,30] (by decide)
  have ZQe:= m.lowC 14 0 [15,12,10,6,30] (by decide)
  have ZRe:= m.lowC 14 0 [15,12,6,30,46] (by decide)
  have ZSe:= m.upC 14 1 [15,12,10] (by decide)
  have ZTe:= m.upC 14 1 [15,12,6] (by decide)
  have ZUe:= m.upC 14 1 [15,12,30] (by decide)
  have ZVe:= m.upC 14 1 [12,6,46] (by decide)
  have ZWe:= m.lowC 14 1 [15,12,10,6,30] (by decide)
  have ZXe:= m.lowC 14 1 [15,12,10,6,46] (by decide)
  have ZYe:= m.lowC 14 1 [15,12,10,30,46] (by decide)
  have ZZe:= m.lowC 14 1 [15,12,6,30,46] (by decide)
  have Zaf:= m.lowC 14 1 [15,10,6,30,46] (by decide)
  have Zbf:= m.lowC 14 1 [12,10,6,30,46] (by decide)
  have Zcf:= m.sepC 15 (by decide)
  have Zdf:= m.upC 15 0 [14,13,31] (by decide)
  have Zef:= m.upC 15 0 [14,11,31] (by decide)
  have Zff:= m.upC 15 0 [14,11,47] (by decide)
  have Zgf:= m.upC 15 0 [14,7,31] (by decide)
  have Zhf:= m.upC 15 0 [14,31,47] (by decide)
  have Zif:= m.upC 15 0 [13,11,31] (by decide)
  have Zjf:= m.upC 15 0 [13,7,31] (by decide)
  have Zkf:= m.upC 15 0 [13,31,47] (by decide)
  have Zlf:= m.upC 15 0 [11,7,31] (by decide)
  have Zmf:= m.upC 15 0 [11,31,47] (by decide)
  have Znf:= m.upC 15 0 [7,31,47] (by decide)
  have Zof:= m.lowC 15 0 [14,13,11,7,47] (by decide)
  have Zpf:= m.upC 15 1 [14,13,11] (by decide)
  have Zqf:= m.upC 15 1 [14,13,7] (by decide)
  have Zrf:= m.upC 15 1 [14,13,47] (by decide)
  have Zsf:= m.upC 15 1 [14,11,7] (by decide)
  have Ztf:= m.upC 15 1 [14,11,47] (by decide)
  have Zuf:= m.upC 15 1 [14,7,47] (by decide)
  have Zvf:= m.upC 15 1 [13,11,7] (by decide)
  have Zwf:= m.upC 15 1 [13,11,47] (by decide)
  have Zxf:= m.upC 15 1 [13,7,47] (by decide)
  have Zyf:= m.upC 15 1 [11,7,47] (by decide)
  have Zzf:= m.lowC 15 1 [14,13,11,7,31] (by decide)
  have ZAf:= m.sepC 17 (by decide)
  have ZBf:= m.upC 17 0 [19,21,25] (by decide)
  have ZCf:= m.upC 17 0 [19,21,49] (by decide)
  have ZDf:= m.upC 17 0 [19,25,1] (by decide)
  have ZEf:= m.upC 17 0 [19,25,49] (by decide)
  have ZFf:= m.upC 17 0 [19,1,49] (by decide)
  have ZGf:= m.upC 17 1 [21,25,1] (by decide)
  have ZHf:= m.lowC 17 1 [16,19,21,1,49] (by decide)
  have ZIf:= m.sepC 18 (by decide)
  have ZJf:= m.upC 18 0 [19,22,26] (by decide)
  have ZKf:= m.upC 18 0 [19,22,2] (by decide)
  have ZLf:= m.upC 18 0 [19,22,50] (by decide)
  have ZMf:= m.upC 18 0 [19,26,2] (by decide)
  have ZNf:= m.upC 18 0 [19,26,50] (by decide)
  have ZOf:= m.upC 18 0 [19,2,50] (by decide)
  have ZPf:= m.upC 18 0 [22,26,50] (by decide)
  have ZQf:= m.upC 18 0 [26,2,50] (by decide)
  have ZRf:= m.lowC 18 0 [16,22,26,2,50] (by decide)
  have ZSf:= m.upC 18 1 [22,26,2] (by decide)
  have ZTf:= m.upC 18 1 [22,26,50] (by decide)
  have ZUf:= m.upC 18 1 [26,2,50] (by decide)
  have ZVf:= m.lowC 18 1 [19,16,22,26,2] (by decide)
  have ZWf:= m.lowC 18 1 [19,16,22,2,50] (by decide)
  have ZXf:= m.upC 19 0 [18,17,23] (by decide)
  have ZYf:= m.upC 19 0 [18,17,3] (by decide)
  have ZZf:= m.upC 19 0 [18,23,3] (by decide)
  have Zag:= m.upC 19 0 [17,23,3] (by decide)
  have Zbg:= m.lowC 19 0 [18,17,23,27,51] (by decide)
  have Zcg:= m.lowC 19 0 [18,17,27,3,51] (by decide)
  have Zdg:= m.lowC 19 0 [18,23,27,3,51] (by decide)
  have Zeg:= m.lowC 19 0 [17,23,27,3,51] (by decide)
  have Zfg:= m.upC 20 0 [21,22] (by decide)
  have Zgg:= m.upC 20 0 [21,28] (by decide)
  have Zhg:= m.upC 20 0 [22,28] (by decide)
  have Zig:= m.lowC 20 0 [21,22,16,28,4,52] (by decide)
  have Zjg:= m.upC 20 1 [21,22] (by decide)
  have Zkg:= m.upC 20 1 [21,28] (by decide)
  have Zlg:= m.upC 20 1 [22,28] (by decide)
  have Zmg:= m.lowC 20 1 [21,22,16,28,4,52] (by decide)
  have Zng:= m.sepC 21 (by decide)
  have Zog:= m.upC 21 0 [20,23,17] (by decide)
  have Zpg:= m.upC 21 0 [20,23,29] (by decide)
  have Zqg:= m.upC 21 0 [20,23,53] (by decide)
  have Zrg:= m.upC 21 0 [20,17,29] (by decide)
  have Zsg:= m.upC 21 0 [20,17,53] (by decide)
  have Ztg:= m.upC 21 0 [20,29,53] (by decide)
  have Zug:= m.lowC 21 0 [23,17,29,5,53] (by decide)
  have Zvg:= m.upC 21 1 [20,23,17] (by decide)
  have Zwg:= m.upC 21 1 [20,23,29] (by decide)
  have Zxg:= m.upC 21 1 [20,23,5] (by decide)
  have Zyg:= m.upC 21 1 [20,23,53] (by decide)
  have Zzg:= m.upC 21 1 [20,17,29] (by decide)
  have ZAg:= m.upC 21 1 [20,17,5] (by decide)
  have ZBg:= m.upC 21 1 [20,17,53] (by decide)
  have ZCg:= m.upC 21 1 [20,29,53] (by decide)
  have ZDg:= m.upC 21 1 [20,5,53] (by decide)
  have ZEg:= m.upC 22 0 [23,20,18] (by decide)
  have ZFg:= m.upC 22 0 [23,20,30] (by decide)
  have ZGg:= m.upC 22 0 [23,20,54] (by decide)
  have ZHg:= m.upC 22 0 [20,18,30] (by decide)
  have ZIg:= m.upC 22 0 [20,18,6] (by decide)
  have ZJg:= m.upC 22 0 [20,18,54] (by decide)
  have ZKg:= m.upC 22 0 [20,30,6] (by decide)
  have ZLg:= m.upC 22 0 [20,30,54] (by decide)
  have ZMg:= m.lowC 22 0 [23,18,30,6,54] (by decide)
  have ZNg:= m.upC 22 1 [23,20,18] (by decide)
  have ZOg:= m.upC 22 1 [23,20,30] (by decide)
  have ZPg:= m.upC 22 1 [23,20,6] (by decide)
  have ZQg:= m.upC 22 1 [20,18,30] (by decide)
  have ZRg:= m.upC 22 1 [20,18,6] (by decide)
  have ZSg:= m.upC 22 1 [20,30,6] (by decide)
  have ZTg:= m.upC 22 1 [20,30,54] (by decide)
  have ZUg:= m.upC 22 1 [20,6,54] (by decide)
  have ZVg:= m.lowC 22 1 [23,18,30,6,54] (by decide)
  have ZWg:= m.sepC 23 (by decide)
  have ZXg:= m.upC 23 0 [22,19,31] (by decide)
  have ZYg:= m.upC 23 0 [22,19,7] (by decide)
  have ZZg:= m.upC 23 0 [22,19,55] (by decide)
  have Zah:= m.upC 23 0 [21,19,31] (by decide)
  have Zbh:= m.upC 23 0 [21,19,7] (by decide)
  have Zch:= m.upC 23 0 [21,19,55] (by decide)
  have Zdh:= m.upC 23 0 [19,31,7] (by decide)
  have Zeh:= m.upC 23 0 [19,31,55] (by decide)
  have Zfh:= m.upC 23 0 [19,7,55] (by decide)
  have Zgh:= m.upC 23 1 [22,7,55] (by decide)
  have Zhh:= m.upC 23 1 [21,7,55] (by decide)
  have Zih:= m.lowC 23 1 [22,21,19,31,7] (by decide)
  have Zjh:= m.lowC 23 1 [22,21,19,31,55] (by decide)
  have Zkh:= m.upC 24 0 [25,26,56] (by decide)
  have Zlh:= m.upC 24 0 [25,28,56] (by decide)
  have Zmh:= m.upC 24 0 [25,8,56] (by decide)
  have Znh:= m.upC 24 0 [26,28,56] (by decide)
  have Zoh:= m.upC 24 0 [26,8,56] (by decide)
  have Zph:= m.upC 24 0 [28,8,56] (by decide)
  have Zqh:= m.lowC 24 0 [25,26,28,16,8] (by decide)
  have Zrh:= m.upC 24 1 [25,26,56] (by decide)
  have Zsh:= m.upC 24 1 [25,28,56] (by decide)
  have Zth:= m.upC 24 1 [25,8,56] (by decide)
  have Zuh:= m.upC 24 1 [26,28,56] (by decide)
  have Zvh:= m.upC 24 1 [26,8,56] (by decide)
  have Zwh:= m.upC 24 1 [28,8,56] (by decide)
  have Zxh:= m.sepC 25 (by decide)
  have Zyh:= m.upC 25 0 [24,29,9] (by decide)
  have Zzh:= m.upC 25 0 [29,17,9] (by decide)
  have ZAh:= m.lowC 25 0 [24,27,29,17,57] (by decide)
  have ZBh:= m.lowC 25 0 [24,27,29,9,57] (by decide)
  have ZCh:= m.lowC 25 0 [24,27,17,9,57] (by decide)
  have ZDh:= m.lowC 25 0 [27,29,17,9,57] (by decide)
  have ZEh:= m.upC 25 1 [27,29,9] (by decide)
  have ZFh:= m.lowC 25 1 [24,27,29,17,9] (by decide)
  have ZGh:= m.lowC 25 1 [24,27,29,17,57] (by decide)
  have ZHh:= m.lowC 25 1 [24,27,29,9,57] (by decide)
  have ZIh:= m.lowC 25 1 [24,27,17,9,57] (by decide)
  have ZJh:= m.lowC 25 1 [24,29,17,9,57] (by decide)
  have ZKh:= m.lowC 25 1 [27,29,17,9,57] (by decide)
  have ZLh:= m.sepC 26 (by decide)
  have ZMh:= m.upC 26 0 [24,30,10] (by decide)
  have ZNh:= m.upC 26 0 [24,18,10] (by decide)
  have ZOh:= m.upC 26 0 [30,18,10] (by decide)
  have ZPh:= m.lowC 26 0 [27,24,30,18,10] (by decide)
  have ZQh:= m.lowC 26 0 [27,24,30,18,58] (by decide)
  have ZRh:= m.lowC 26 0 [27,24,30,10,58] (by decide)
  have ZSh:= m.lowC 26 0 [27,24,18,10,58] (by decide)
  have ZTh:= m.lowC 26 0 [27,30,18,10,58] (by decide)
  have ZUh:= m.upC 26 1 [27,30,10] (by decide)
  have ZVh:= m.upC 26 1 [27,18,10] (by decide)
  have ZWh:= m.lowC 26 1 [27,24,30,18,10] (by decide)
  have ZXh:= m.lowC 26 1 [27,24,30,10,58] (by decide)
  have ZYh:= m.lowC 26 1 [27,24,18,10,58] (by decide)
  have ZZh:= m.lowC 26 1 [27,30,18,10,58] (by decide)
  have Zai:= m.lowC 26 1 [24,30,18,10,58] (by decide)
  have Zbi:= m.upC 27 1 [26,25,11] (by decide)
  have Zci:= m.lowC 27 1 [26,25,31,19,59] (by decide)
  have Zdi:= m.lowC 27 1 [26,31,19,11,59] (by decide)
  have Zei:= m.lowC 27 1 [25,31,19,11,59] (by decide)
  have Zfi:= m.upC 28 0 [29,30,20] (by decide)
  have Zgi:= m.upC 28 0 [29,24,20] (by decide)
  have Zhi:= m.upC 28 0 [29,20,12] (by decide)
  have Zii:= m.upC 28 0 [29,20,60] (by decide)
  have Zji:= m.upC 28 0 [30,24,20] (by decide)
  have Zki:= m.upC 28 0 [30,20,12] (by decide)
  have Zli:= m.upC 28 0 [30,20,60] (by decide)
  have Zmi:= m.upC 28 0 [24,20,12] (by decide)
  have Zni:= m.lowC 28 0 [29,30,24,12,60] (by decide)
  have Zoi:= m.upC 28 1 [29,30,20] (by decide)
  have Zpi:= m.upC 28 1 [29,20,12] (by decide)
  have Zqi:= m.upC 28 1 [30,20,12] (by decide)
  have Zri:= m.sepC 29 (by decide)
  have Zsi:= m.upC 29 0 [28,31,25] (by decide)
  have Zti:= m.upC 29 0 [28,31,13] (by decide)
  have Zui:= m.upC 29 0 [28,31,61] (by decide)
  have Zvi:= m.upC 29 0 [28,25,61] (by decide)
  have Zwi:= m.upC 29 0 [28,13,61] (by decide)
  have Zxi:= m.upC 29 0 [31,25,21] (by decide)
  have Zyi:= m.upC 29 0 [31,25,13] (by decide)
  have Zzi:= m.upC 29 0 [31,25,61] (by decide)
  have ZAi:= m.upC 29 0 [31,21,13] (by decide)
  have ZBi:= m.upC 29 0 [31,21,61] (by decide)
  have ZCi:= m.upC 29 0 [31,13,61] (by decide)
  have ZDi:= m.upC 29 0 [25,21,61] (by decide)
  have ZEi:= m.upC 29 0 [25,13,61] (by decide)
  have ZFi:= m.upC 29 0 [21,13,61] (by decide)
  have ZGi:= m.lowC 29 0 [28,25,21,13,61] (by decide)
  have ZHi:= m.upC 29 1 [28,25,13] (by decide)
  have ZIi:= m.upC 29 1 [28,25,61] (by decide)
  have ZJi:= m.upC 29 1 [28,13,61] (by decide)
  have ZKi:= m.upC 29 1 [25,21,13] (by decide)
  have ZLi:= m.upC 29 1 [25,21,61] (by decide)
  have ZMi:= m.upC 29 1 [25,13,61] (by decide)
  have ZNi:= m.upC 29 1 [21,13,61] (by decide)
  have ZOi:= m.lowC 29 1 [28,31,25,21,13] (by decide)
  have ZPi:= m.lowC 29 1 [28,31,25,21,61] (by decide)
  have ZQi:= m.sepC 30 (by decide)
  have ZRi:= m.upC 30 0 [31,28,26] (by decide)
  have ZSi:= m.upC 30 0 [31,28,14] (by decide)
  have ZTi:= m.upC 30 0 [31,26,22] (by decide)
  have ZUi:= m.upC 30 0 [31,26,14] (by decide)
  have ZVi:= m.upC 30 0 [31,22,14] (by decide)
  have ZWi:= m.upC 30 0 [28,26,14] (by decide)
  have ZXi:= m.lowC 30 0 [28,26,22,14,62] (by decide)
  have ZYi:= m.upC 30 1 [28,26,14] (by decide)
  have ZZi:= m.upC 30 1 [26,22,14] (by decide)
  have Zaj:= m.lowC 30 1 [31,28,26,22,62] (by decide)
  have Zbj:= m.lowC 30 1 [31,28,22,14,62] (by decide)
  have Zcj:= m.upC 31 0 [30,29,23] (by decide)
  have Zdj:= m.upC 31 0 [30,23,15] (by decide)
  have Zej:= m.upC 31 0 [30,23,63] (by decide)
  have Zfj:= m.upC 31 0 [29,23,15] (by decide)
  have Zgj:= m.upC 31 0 [29,23,63] (by decide)
  have Zhj:= m.upC 31 0 [29,15,63] (by decide)
  have Zij:= m.upC 31 0 [23,15,63] (by decide)
  have Zjj:= m.lowC 31 0 [30,29,27,23,15] (by decide)
  have Zkj:= m.lowC 31 0 [30,29,27,23,63] (by decide)
  have Zlj:= m.lowC 31 0 [30,29,27,15,63] (by decide)
  have Zmj:= m.lowC 31 0 [30,27,23,15,63] (by decide)
  have Znj:= m.lowC 31 0 [29,27,23,15,63] (by decide)
  have Zoj:= m.sepC 33 (by decide)
  have Zpj:= m.upC 33 0 [35,37,41] (by decide)
  have Zqj:= m.upC 33 0 [35,41,49] (by decide)
  have Zrj:= m.upC 33 0 [35,41,1] (by decide)
  have Zsj:= m.upC 33 0 [37,41,49] (by decide)
  have Ztj:= m.upC 33 0 [37,41,1] (by decide)
  have Zuj:= m.upC 33 0 [41,49,1] (by decide)
  have Zvj:= m.upC 33 1 [35,37,1] (by decide)
  have Zwj:= m.lowC 33 1 [32,37,41,49,1] (by decide)
  have Zxj:= m.sepC 34 (by decide)
  have Zyj:= m.upC 34 0 [35,38,42] (by decide)
  have Zzj:= m.upC 34 0 [35,38,50] (by decide)
  have ZAj:= m.upC 34 0 [35,42,50] (by decide)
  have ZBj:= m.upC 34 0 [35,42,2] (by decide)
  have ZCj:= m.upC 34 0 [35,50,2] (by decide)
  have ZDj:= m.upC 34 0 [38,42,50] (by decide)
  have ZEj:= m.upC 34 0 [38,50,2] (by decide)
  have ZFj:= m.upC 34 0 [42,50,2] (by decide)
  have ZGj:= m.lowC 34 0 [35,32,38,42,2] (by decide)
  have ZHj:= m.lowC 34 0 [35,32,38,50,2] (by decide)
  have ZIj:= m.lowC 34 0 [32,38,42,50,2] (by decide)
  have ZJj:= m.upC 34 1 [35,38,42] (by decide)
  have ZKj:= m.upC 34 1 [35,38,50] (by decide)
  have ZLj:= m.upC 34 1 [35,42,50] (by decide)
  have ZMj:= m.upC 34 1 [35,42,2] (by decide)
  have ZNj:= m.upC 34 1 [35,50,2] (by decide)
  have ZOj:= m.upC 34 1 [38,42,50] (by decide)
  have ZPj:= m.upC 34 1 [38,42,2] (by decide)
  have ZQj:= m.upC 34 1 [42,50,2] (by decide)
  have ZRj:= m.lowC 34 1 [35,32,38,50,2] (by decide)
  have ZSj:= m.sepC 35 (by decide)
  have ZTj:= m.upC 35 0 [34,33,3] (by decide)
  have ZUj:= m.upC 35 0 [34,39,3] (by decide)
  have ZVj:= m.lowC 35 0 [34,33,39,43,51] (by decide)
  have ZWj:= m.lowC 35 0 [34,33,43,51,3] (by decide)
  have ZXj:= m.lowC 35 0 [34,39,43,51,3] (by decide)
  have ZYj:= m.lowC 35 0 [33,39,43,51,3] (by decide)
  have ZZj:= m.upC 35 1 [34,33,39] (by decide)
  have Zak:= m.upC 35 1 [34,33,51] (by decide)
  have Zbk:= m.upC 35 1 [34,39,51] (by decide)
  have Zck:= m.upC 35 1 [34,39,3] (by decide)
  have Zdk:= m.lowC 35 1 [34,33,39,43,51] (by decide)
  have Zek:= m.lowC 35 1 [34,33,39,43,3] (by decide)
  have Zfk:= m.lowC 35 1 [34,33,39,51,3] (by decide)
  have Zgk:= m.lowC 35 1 [34,33,43,51,3] (by decide)
  have Zhk:= m.lowC 35 1 [34,39,43,51,3] (by decide)
  have Zik:= m.lowC 35 1 [33,39,43,51,3] (by decide)
  have Zjk:= m.upC 36 0 [37,38] (by decide)
  have Zkk:= m.upC 36 0 [38,44] (by decide)
  have Zlk:= m.lowC 36 0 [37,38,32,44,52,4] (by decide)
  have Zmk:= m.upC 36 1 [37,38] (by decide)
  have Znk:= m.upC 36 1 [37,44] (by decide)
  have Zok:= m.upC 36 1 [38,44] (by decide)
  have Zpk:= m.lowC 36 1 [37,38,32,44,52,4] (by decide)
  have Zqk:= m.sepC 37 (by decide)
  have Zrk:= m.upC 37 0 [36,39,33] (by decide)
  have Zsk:= m.upC 37 0 [36,39,45] (by decide)
  have Ztk:= m.upC 37 0 [36,39,53] (by decide)
  have Zuk:= m.upC 37 0 [36,33,45] (by decide)
  have Zvk:= m.upC 37 0 [36,33,53] (by decide)
  have Zwk:= m.upC 37 0 [36,45,53] (by decide)
  have Zxk:= m.upC 37 0 [36,45,5] (by decide)
  have Zyk:= m.upC 37 1 [36,39,53] (by decide)
  have Zzk:= m.upC 37 1 [36,33,45] (by decide)
  have ZAk:= m.upC 37 1 [36,33,53] (by decide)
  have ZBk:= m.upC 37 1 [36,45,53] (by decide)
  have ZCk:= m.upC 37 1 [36,45,5] (by decide)
  have ZDk:= m.upC 37 1 [36,53,5] (by decide)
  have ZEk:= m.lowC 37 1 [39,33,45,53,5] (by decide)
  have ZFk:= m.sepC 38 (by decide)
  have ZGk:= m.upC 38 0 [39,36,34] (by decide)
  have ZHk:= m.upC 38 0 [39,36,46] (by decide)
  have ZIk:= m.upC 38 0 [39,36,54] (by decide)
  have ZJk:= m.upC 38 0 [39,36,6] (by decide)
  have ZKk:= m.upC 38 0 [36,34,46] (by decide)
  have ZLk:= m.upC 38 0 [36,34,54] (by decide)
  have ZMk:= m.upC 38 0 [36,34,6] (by decide)
  have ZNk:= m.upC 38 0 [36,46,54] (by decide)
  have ZOk:= m.upC 38 0 [36,46,6] (by decide)
  have ZPk:= m.upC 38 1 [39,36,34] (by decide)
  have ZQk:= m.upC 38 1 [39,36,46] (by decide)
  have ZRk:= m.upC 38 1 [36,34,46] (by decide)
  have ZSk:= m.upC 38 1 [36,34,54] (by decide)
  have ZTk:= m.upC 38 1 [36,34,6] (by decide)
  have ZUk:= m.upC 38 1 [36,54,6] (by decide)
  have ZVk:= m.lowC 38 1 [39,34,46,54,6] (by decide)
  have ZWk:= m.sepC 39 (by decide)
  have ZXk:= m.upC 39 0 [38,35,47] (by decide)
  have ZYk:= m.upC 39 0 [38,35,55] (by decide)
  have ZZk:= m.upC 39 0 [38,47,55] (by decide)
  have Zal:= m.upC 39 0 [38,47,7] (by decide)
  have Zbl:= m.upC 39 0 [37,35,47] (by decide)
  have Zcl:= m.upC 39 0 [37,47,55] (by decide)
  have Zdl:= m.upC 39 0 [35,47,55] (by decide)
  have Zel:= m.upC 39 0 [35,47,7] (by decide)
  have Zfl:= m.upC 39 0 [35,55,7] (by decide)
  have Zgl:= m.upC 39 0 [47,55,7] (by decide)
  have Zhl:= m.lowC 39 0 [38,37,35,55,7] (by decide)
  have Zil:= m.lowC 39 0 [38,37,47,55,7] (by decide)
  have Zjl:= m.upC 39 1 [38,35,47] (by decide)
  have Zkl:= m.upC 39 1 [38,47,55] (by decide)
  have Zll:= m.upC 39 1 [38,47,7] (by decide)
  have Zml:= m.upC 39 1 [38,55,7] (by decide)
  have Znl:= m.upC 39 1 [37,35,47] (by decide)
  have Zol:= m.upC 39 1 [37,35,7] (by decide)
  have Zpl:= m.upC 39 1 [37,47,55] (by decide)
  have Zql:= m.upC 39 1 [37,47,7] (by decide)
  have Zrl:= m.upC 39 1 [37,55,7] (by decide)
  have Zsl:= m.upC 39 1 [35,47,55] (by decide)
  have Ztl:= m.upC 39 1 [35,47,7] (by decide)
  have Zul:= m.upC 39 1 [35,55,7] (by decide)
  have Zvl:= m.upC 39 1 [47,55,7] (by decide)
  have Zwl:= m.lowC 39 1 [38,37,35,55,7] (by decide)
  have Zxl:= m.sepC 40 (by decide)
  have Zyl:= m.upC 40 0 [41,42,56] (by decide)
  have Zzl:= m.upC 40 0 [41,44,56] (by decide)
  have ZAl:= m.upC 40 0 [41,56,8] (by decide)
  have ZBl:= m.upC 40 1 [42,44,56] (by decide)
  have ZCl:= m.upC 40 1 [42,56,8] (by decide)
  have ZDl:= m.upC 40 1 [44,56,8] (by decide)
  have ZEl:= m.upC 41 0 [43,45,9] (by decide)
  have ZFl:= m.upC 41 0 [45,33,9] (by decide)
  have ZGl:= m.lowC 41 0 [40,43,45,33,57] (by decide)
  have ZHl:= m.lowC 41 0 [40,43,45,57,9] (by decide)
  have ZIl:= m.lowC 41 0 [40,43,33,57,9] (by decide)
  have ZJl:= m.lowC 41 0 [40,45,33,57,9] (by decide)
  have ZKl:= m.lowC 41 0 [43,45,33,57,9] (by decide)
  have ZLl:= m.sepC 42 (by decide)
  have ZMl:= m.upC 42 0 [46,34,10] (by decide)
  have ZNl:= m.lowC 42 0 [43,40,46,34,58] (by decide)
  have ZOl:= m.lowC 42 0 [43,40,46,58,10] (by decide)
  have ZPl:= m.lowC 42 0 [43,40,34,58,10] (by decide)
  have ZQl:= m.upC 42 1 [40,46,34] (by decide)
  have ZRl:= m.lowC 42 1 [43,40,46,34,58] (by decide)
  have ZSl:= m.lowC 42 1 [43,40,46,34,10] (by decide)
  have ZTl:= m.lowC 42 1 [43,40,46,58,10] (by decide)
  have ZUl:= m.lowC 42 1 [43,40,34,58,10] (by decide)
  have ZVl:= m.lowC 42 1 [43,46,34,58,10] (by decide)
  have ZWl:= m.lowC 42 1 [40,46,34,58,10] (by decide)
  have ZXl:= m.sepC 43 (by decide)
  have ZYl:= m.upC 43 0 [42,41,47] (by decide)
  have ZZl:= m.upC 43 0 [42,41,35] (by decide)
  have Zam:= m.upC 43 0 [42,41,59] (by decide)
  have Zbm:= m.upC 43 0 [42,41,11] (by decide)
  have Zcm:= m.upC 43 0 [41,47,35] (by decide)
  have Zdm:= m.upC 43 0 [41,47,59] (by decide)
  have Zem:= m.upC 43 0 [41,47,11] (by decide)
  have Zfm:= m.upC 43 0 [41,35,59] (by decide)
  have Zgm:= m.upC 43 0 [41,35,11] (by decide)
  have Zhm:= m.upC 43 0 [41,59,11] (by decide)
  have Zim:= m.upC 43 1 [42,47,35] (by decide)
  have Zjm:= m.upC 43 1 [42,47,11] (by decide)
  have Zkm:= m.upC 43 1 [42,35,11] (by decide)
  have Zlm:= m.upC 43 1 [47,35,11] (by decide)
  have Zmm:= m.lowC 43 1 [42,41,47,35,59] (by decide)
  have Znm:= m.lowC 43 1 [42,41,47,59,11] (by decide)
  have Zom:= m.lowC 43 1 [42,41,35,59,11] (by decide)
  have Zpm:= m.lowC 43 1 [41,47,35,59,11] (by decide)
  have Zqm:= m.sepC 44 (by decide)
  have Zrm:= m.upC 44 0 [45,46,36] (by decide)
  have Zsm:= m.upC 44 0 [45,36,60] (by decide)
  have Ztm:= m.upC 44 0 [45,36,12] (by decide)
  have Zum:= m.upC 44 0 [46,40,36] (by decide)
  have Zvm:= m.upC 44 0 [46,36,60] (by decide)
  have Zwm:= m.lowC 44 0 [45,46,40,60,12] (by decide)
  have Zxm:= m.upC 44 1 [46,40,36] (by decide)
  have Zym:= m.upC 44 1 [46,36,12] (by decide)
  have Zzm:= m.lowC 44 1 [45,46,40,60,12] (by decide)
  have ZAm:= m.sepC 45 (by decide)
  have ZBm:= m.upC 45 0 [44,47,41] (by decide)
  have ZCm:= m.upC 45 0 [44,41,61] (by decide)
  have ZDm:= m.upC 45 0 [44,41,13] (by decide)
  have ZEm:= m.upC 45 0 [47,41,37] (by decide)
  have ZFm:= m.upC 45 0 [47,41,61] (by decide)
  have ZGm:= m.upC 45 0 [47,41,13] (by decide)
  have ZHm:= m.upC 45 0 [47,37,13] (by decide)
  have ZIm:= m.upC 45 0 [41,37,61] (by decide)
  have ZJm:= m.upC 45 0 [41,37,13] (by decide)
  have ZKm:= m.upC 45 0 [41,61,13] (by decide)
  have ZLm:= m.lowC 45 0 [44,47,37,61,13] (by decide)
  have ZMm:= m.upC 45 1 [44,47,61] (by decide)
  have ZNm:= m.upC 45 1 [44,47,13] (by decide)
  have ZOm:= m.upC 45 1 [44,61,13] (by decide)
  have ZPm:= m.upC 45 1 [47,37,61] (by decide)
  have ZQm:= m.upC 45 1 [47,37,13] (by decide)
  have ZRm:= m.upC 45 1 [47,61,13] (by decide)
  have ZSm:= m.upC 45 1 [37,61,13] (by decide)
  have ZTm:= m.sepC 46 (by decide)
  have ZUm:= m.upC 46 0 [47,44,42] (by decide)
  have ZVm:= m.upC 46 0 [47,44,14] (by decide)
  have ZWm:= m.upC 46 0 [47,42,38] (by decide)
  have ZXm:= m.upC 46 0 [47,42,14] (by decide)
  have ZYm:= m.upC 46 0 [47,38,14] (by decide)
  have ZZm:= m.upC 46 0 [44,42,14] (by decide)
  have Zan:= m.upC 46 0 [42,38,14] (by decide)
  have Zbn:= m.lowC 46 0 [47,44,38,62,14] (by decide)
  have Zcn:= m.lowC 46 0 [44,42,38,62,14] (by decide)
  have Zdn:= m.upC 46 1 [47,44,42] (by decide)
  have Zen:= m.upC 46 1 [47,44,14] (by decide)
  have Zfn:= m.upC 46 1 [47,42,38] (by decide)
  have Zgn:= m.upC 46 1 [47,42,14] (by decide)
  have Zhn:= m.upC 46 1 [47,38,14] (by decide)
  have Zin:= m.upC 46 1 [44,42,14] (by decide)
  have Zjn:= m.upC 46 1 [42,38,14] (by decide)
  have Zkn:= m.lowC 46 1 [47,44,38,62,14] (by decide)
  have Zln:= m.sepC 47 (by decide)
  have Zmn:= m.upC 47 0 [46,45,39] (by decide)
  have Znn:= m.upC 47 0 [46,45,15] (by decide)
  have Zon:= m.lowC 47 0 [46,45,43,39,63] (by decide)
  have Zpn:= m.lowC 47 0 [46,45,43,63,15] (by decide)
  have Zqn:= m.lowC 47 0 [46,43,39,63,15] (by decide)
  have Zrn:= m.lowC 47 0 [45,43,39,63,15] (by decide)
  have Zsn:= m.upC 47 1 [46,45,15] (by decide)
  have Ztn:= m.upC 47 1 [46,63,15] (by decide)
  have Zun:= m.lowC 47 1 [46,45,43,39,63] (by decide)
  have Zvn:= m.lowC 47 1 [46,45,43,39,15] (by decide)
  have Zwn:= m.lowC 47 1 [46,45,43,63,15] (by decide)
  have Zxn:= m.lowC 47 1 [46,45,39,63,15] (by decide)
  have Zyn:= m.lowC 47 1 [46,43,39,63,15] (by decide)
  have Zzn:= m.lowC 47 1 [45,43,39,63,15] (by decide)
  have ZAn:= m.upC 48 0 [49,50,56] (by decide)
  have ZBn:= m.lowC 48 1 [49,50,52,32,16] (by decide)
  have ZCn:= m.upC 49 0 [48,53,33] (by decide)
  have ZDn:= m.upC 49 0 [48,53,17] (by decide)
  have ZEn:= m.upC 49 0 [48,33,17] (by decide)
  have ZFn:= m.upC 49 0 [53,33,17] (by decide)
  have ZGn:= m.lowC 49 0 [48,51,53,57,33] (by decide)
  have ZHn:= m.lowC 49 0 [48,51,53,57,17] (by decide)
  have ZIn:= m.lowC 49 0 [48,51,57,33,17] (by decide)
  have ZJn:= m.lowC 49 0 [51,53,57,33,17] (by decide)
  have ZKn:= m.sepC 50 (by decide)
  have ZLn:= m.upC 50 0 [48,34,18] (by decide)
  have ZMn:= m.lowC 50 0 [51,48,54,58,34] (by decide)
  have ZNn:= m.lowC 50 0 [51,48,54,58,18] (by decide)
  have ZOn:= m.lowC 50 0 [51,48,58,34,18] (by decide)
  have ZPn:= m.lowC 50 0 [51,54,58,34,18] (by decide)
  have ZQn:= m.upC 50 1 [51,54,58] (by decide)
  have ZRn:= m.upC 50 1 [51,54,18] (by decide)
  have ZSn:= m.lowC 50 1 [51,48,54,58,34] (by decide)
  have ZTn:= m.lowC 50 1 [51,48,54,58,18] (by decide)
  have ZUn:= m.lowC 50 1 [51,48,58,34,18] (by decide)
  have ZVn:= m.lowC 50 1 [48,54,58,34,18] (by decide)
  have ZWn:= m.upC 51 1 [50,55,35] (by decide)
  have ZXn:= m.lowC 51 1 [50,49,55,59,19] (by decide)
  have ZYn:= m.lowC 51 1 [50,49,59,35,19] (by decide)
  have ZZn:= m.sepC 53 (by decide)
  have Zao:= m.upC 53 0 [55,49,61] (by decide)
  have Zbo:= m.upC 53 0 [55,49,37] (by decide)
  have Zco:= m.upC 53 0 [55,49,21] (by decide)
  have Zdo:= m.upC 53 0 [55,61,37] (by decide)
  have Zeo:= m.upC 53 0 [55,61,21] (by decide)
  have Zfo:= m.upC 53 0 [49,61,37] (by decide)
  have Zgo:= m.upC 53 0 [49,61,21] (by decide)
  have Zho:= m.lowC 53 0 [52,55,61,37,21] (by decide)
  have Zio:= m.upC 53 1 [55,61,37] (by decide)
  have Zjo:= m.upC 53 1 [55,61,21] (by decide)
  have Zko:= m.upC 53 1 [61,37,21] (by decide)
  have Zlo:= m.lowC 53 1 [52,55,49,37,21] (by decide)
  have Zmo:= m.sepC 54 (by decide)
  have Zno:= m.upC 54 0 [55,50,38] (by decide)
  have Zoo:= m.upC 54 0 [55,50,22] (by decide)
  have Zpo:= m.lowC 54 0 [55,52,50,62,38] (by decide)
  have Zqo:= m.lowC 54 0 [55,52,62,38,22] (by decide)
  have Zro:= m.lowC 54 0 [52,50,62,38,22] (by decide)
  have Zso:= m.upC 54 1 [55,50,38] (by decide)
  have Zto:= m.upC 54 1 [55,50,22] (by decide)
  have Zuo:= m.upC 54 1 [55,38,22] (by decide)
  have Zvo:= m.lowC 54 1 [55,52,62,38,22] (by decide)
  have Zwo:= m.lowC 54 1 [52,50,62,38,22] (by decide)
  have Zxo:= m.sepC 55 (by decide)
  have Zyo:= m.upC 55 0 [54,53,23] (by decide)
  have Zzo:= m.lowC 55 0 [54,53,51,63,39] (by decide)
  have ZAo:= m.lowC 55 0 [54,53,51,63,23] (by decide)
  have ZBo:= m.lowC 55 0 [54,51,63,39,23] (by decide)
  have ZCo:= m.lowC 55 0 [53,51,63,39,23] (by decide)
  have ZDo:= m.upC 55 1 [54,53,39] (by decide)
  have ZEo:= m.upC 55 1 [53,51,39] (by decide)
  have ZFo:= m.upC 55 1 [53,39,23] (by decide)
  have ZGo:= m.upC 55 1 [51,63,23] (by decide)
  have ZHo:= m.lowC 55 1 [54,53,51,63,39] (by decide)
  have ZIo:= m.lowC 55 1 [54,53,63,39,23] (by decide)
  have ZJo:= m.lowC 55 1 [54,51,63,39,23] (by decide)
  have ZKo:= m.lowC 55 1 [53,51,63,39,23] (by decide)
  have ZLo:= m.upC 56 0 [58,60] (by decide)
  have ZMo:= m.upC 56 0 [58,48] (by decide)
  have ZNo:= m.upC 56 0 [58,40] (by decide)
  have ZOo:= m.upC 56 0 [58,24] (by decide)
  have ZPo:= m.upC 56 0 [60,48] (by decide)
  have ZQo:= m.upC 56 0 [60,40] (by decide)
  have ZRo:= m.upC 56 0 [60,24] (by decide)
  have ZSo:= m.upC 56 0 [48,40] (by decide)
  have ZTo:= m.upC 56 0 [48,24] (by decide)
  have ZUo:= m.upC 56 0 [40,24] (by decide)
  have ZVo:= m.lowC 56 0 [57,58,60,48,40,24] (by decide)
  have ZWo:= m.upC 56 1 [57,58] (by decide)
  have ZXo:= m.upC 56 1 [57,60] (by decide)
  have ZYo:= m.upC 56 1 [57,48] (by decide)
  have ZZo:= m.upC 56 1 [57,40] (by decide)
  have Zap:= m.upC 56 1 [57,24] (by decide)
  have Zbp:= m.upC 56 1 [58,60] (by decide)
  have Zcp:= m.upC 56 1 [58,40] (by decide)
  have Zdp:= m.upC 56 1 [58,24] (by decide)
  have Zep:= m.upC 56 1 [60,48] (by decide)
  have Zfp:= m.upC 56 1 [60,40] (by decide)
  have Zgp:= m.upC 56 1 [60,24] (by decide)
  have Zhp:= m.upC 56 1 [48,40] (by decide)
  have Zip:= m.upC 56 1 [40,24] (by decide)
  have Zjp:= m.lowC 56 1 [57,58,60,48,40,24] (by decide)
  have Zkp:= m.upC 57 1 [56,61,25] (by decide)
  have Zlp:= m.sepC 58 (by decide)
  have Zmp:= m.upC 58 0 [59,56,50] (by decide)
  have Znp:= m.upC 58 0 [59,56,42] (by decide)
  have Zop:= m.upC 58 0 [59,56,26] (by decide)
  have Zpp:= m.upC 58 0 [56,50,42] (by decide)
  have Zqp:= m.upC 58 0 [56,50,26] (by decide)
  have Zrp:= m.upC 58 0 [56,42,26] (by decide)
  have Zsp:= m.upC 58 1 [56,50,42] (by decide)
  have Ztp:= m.upC 58 1 [56,50,26] (by decide)
  have Zup:= m.upC 58 1 [56,42,26] (by decide)
  have Zvp:= m.lowC 59 0 [58,57,63,51,43] (by decide)
  have Zwp:= m.lowC 59 0 [58,57,63,51,27] (by decide)
  have Zxp:= m.lowC 59 0 [58,57,51,43,27] (by decide)
  have Zyp:= m.lowC 59 0 [57,63,51,43,27] (by decide)
  have Zzp:= m.upC 60 0 [61,56,44] (by decide)
  have ZAp:= m.upC 60 0 [61,56,28] (by decide)
  have ZBp:= m.upC 60 0 [56,44,28] (by decide)
  have ZCp:= m.lowC 60 0 [61,62,52,44,28] (by decide)
  have ZDp:= m.upC 60 1 [61,56,44] (by decide)
  have ZEp:= m.upC 60 1 [61,56,28] (by decide)
  have ZFp:= m.sepC 61 (by decide)
  have ZGp:= m.upC 61 0 [60,63,45] (by decide)
  have ZHp:= m.upC 61 0 [60,53,45] (by decide)
  have ZIp:= m.upC 61 0 [60,45,29] (by decide)
  have ZJp:= m.upC 61 0 [63,45,29] (by decide)
  have ZKp:= m.upC 61 0 [53,45,29] (by decide)
  have ZLp:= m.lowC 61 0 [60,63,57,53,45] (by decide)
  have ZMp:= m.lowC 61 0 [60,63,57,53,29] (by decide)
  have ZNp:= m.lowC 61 0 [60,63,57,45,29] (by decide)
  have ZOp:= m.lowC 61 0 [60,57,53,45,29] (by decide)
  have ZPp:= m.lowC 61 0 [63,57,53,45,29] (by decide)
  have ZQp:= m.upC 61 1 [63,53,29] (by decide)
  have ZRp:= m.lowC 61 1 [60,63,57,53,45] (by decide)
  have ZSp:= m.lowC 61 1 [60,63,57,53,29] (by decide)
  have ZTp:= m.lowC 61 1 [60,63,57,45,29] (by decide)
  have ZUp:= m.lowC 61 1 [60,63,53,45,29] (by decide)
  have ZVp:= m.lowC 61 1 [60,57,53,45,29] (by decide)
  have ZWp:= m.lowC 61 1 [63,57,53,45,29] (by decide)
  have ZXp:= m.sepC 63 (by decide)
  have ZYp:= m.upC 63 0 [61,59,55] (by decide)
  have ZZp:= m.upC 63 0 [61,59,47] (by decide)
  have Zaq:= m.upC 63 0 [61,59,31] (by decide)
  have Zbq:= m.upC 63 0 [59,55,47] (by decide)
  have Zcq:= m.upC 63 0 [59,55,31] (by decide)
  have Zdq:= m.upC 63 0 [59,47,31] (by decide)
  have Zeq:= m.upC 63 1 [61,55,47] (by decide)
  have Zfq:= m.lowC 63 1 [62,61,59,55,31] (by decide)
  have Zgq:= m.lowC 63 1 [62,59,55,47,31] (by decide)
  have Zhq:= m.bitC 0 0 (by decide)
  have Ziq:= m.conC 0 (by decide)
  have Zjq:= m.bitC 0 1 (by decide)
  have Zkq:= m.conC 1 (by decide)
  have Zlq:= m.bitC 0 2 (by decide)
  have Zmq:= m.conC 2 (by decide)
  have Znq:= m.bitC 0 3 (by decide)
  have Zoq:= m.conC 3 (by decide)
  have Zpq:= m.bitC 0 4 (by decide)
  have Zqq:= m.conC 4 (by decide)
  have Zrq:= m.bitC 0 5 (by decide)
  have Zsq:= m.conC 5 (by decide)
  have Ztq:= m.conC 7 (by decide)
  have Zuq:= m.conC 8 (by decide)
  have Zvq:= m.conC 9 (by decide)
  have Zwq:= m.conC 10 (by decide)
  have Zxq:= m.conC 11 (by decide)
  have Zyq:= m.conC 6 (by decide)
  have Zzq:= m.bitC 3 0 (by decide)
  have ZAq:= m.bitC 3 1 (by decide)
  have ZBq:= m.bitC 3 2 (by decide)
  have ZCq:= m.bitC 3 4 (by decide)
  have ZDq:= m.bitC 3 5 (by decide)
  have ZEq:= m.bitC 5 0 (by decide)
  have ZFq:= m.bitC 5 2 (by decide)
  have ZGq:= m.bitC 5 4 (by decide)
  have ZHq:= m.bitC 6 4 (by decide)
  have ZIq:= m.bitC 6 5 (by decide)
  have ZJq:= m.bitC 7 5 (by decide)
  have ZKq:= m.bitC 9 0 (by decide)
  have ZLq:= m.bitC 9 2 (by decide)
  have ZMq:= m.bitC 9 4 (by decide)
  have ZNq:= m.bitC 9 5 (by decide)
  have ZOq:= m.bitC 10 1 (by decide)
  have ZPq:= m.bitC 10 3 (by decide)
  have ZQq:= m.bitC 10 4 (by decide)
  have ZRq:= m.bitC 11 1 (by decide)
  have ZSq:= m.bitC 11 5 (by decide)
  have ZTq:= m.bitC 12 0 (by decide)
  have ZUq:= m.bitC 12 1 (by decide)
  have ZVq:= m.bitC 12 2 (by decide)
  have ZWq:= m.bitC 13 5 (by decide)
  have ZXq:= m.bitC 14 5 (by decide)
  have ZYq:= m.bitC 15 1 (by decide)
  have ZZq:= m.bitC 15 2 (by decide)
  have Zar:= m.bitC 15 4 (by decide)
  have Zbr:= m.bitC 18 0 (by decide)
  have Zcr:= m.bitC 18 1 (by decide)
  have Zdr:= m.bitC 18 2 (by decide)
  have Zer:= m.bitC 18 3 (by decide)
  have Zfr:= m.bitC 18 4 (by decide)
  have Zgr:= m.bitC 18 5 (by decide)
  have Zhr:= m.bitC 19 0 (by decide)
  have Zir:= m.bitC 19 1 (by decide)
  have Zjr:= m.bitC 19 2 (by decide)
  have Zkr:= m.bitC 19 3 (by decide)
  have Zlr:= m.bitC 19 5 (by decide)
  have Zmr:= m.bitC 20 0 (by decide)
  have Znr:= m.bitC 20 1 (by decide)
  have Zor:= m.bitC 20 2 (by decide)
  have Zpr:= m.bitC 20 3 (by decide)
  have Zqr:= m.bitC 20 4 (by decide)
  have Zrr:= m.bitC 20 5 (by decide)
  have Zsr:= m.bitC 21 1 (by decide)
  have Ztr:= m.bitC 22 5 (by decide)
  have Zur:= m.bitC 24 2 (by decide)
  have Zvr:= m.bitC 24 4 (by decide)
  have Zwr:= m.bitC 25 1 (by decide)
  have Zxr:= m.bitC 25 2 (by decide)
  have Zyr:= m.bitC 25 3 (by decide)
  have Zzr:= m.bitC 25 4 (by decide)
  have ZAr:= m.bitC 25 5 (by decide)
  have ZBr:= m.bitC 26 0 (by decide)
  have ZCr:= m.bitC 26 1 (by decide)
  have ZDr:= m.bitC 26 3 (by decide)
  have ZEr:= m.bitC 26 5 (by decide)
  have ZFr:= m.bitC 28 0 (by decide)
  have ZGr:= m.bitC 28 1 (by decide)
  have ZHr:= m.bitC 29 0 (by decide)
  have ZIr:= m.bitC 29 1 (by decide)
  have ZJr:= m.bitC 29 2 (by decide)
  have ZKr:= m.bitC 29 3 (by decide)
  have ZLr:= m.bitC 29 4 (by decide)
  have ZMr:= m.bitC 29 5 (by decide)
  have ZNr:= m.bitC 30 1 (by decide)
  have ZOr:= m.bitC 30 3 (by decide)
  have ZPr:= m.bitC 30 5 (by decide)
  have ZQr:= m.bitC 31 1 (by decide)
  have ZRr:= m.bitC 31 2 (by decide)
  have ZSr:= m.bitC 31 5 (by decide)
  have ZTr:= m.bitC 34 1 (by decide)
  have ZUr:= m.bitC 34 2 (by decide)
  have ZVr:= m.bitC 34 4 (by decide)
  have ZWr:= m.bitC 34 5 (by decide)
  have ZXr:= m.bitC 35 3 (by decide)
  have ZYr:= m.bitC 35 4 (by decide)
  have ZZr:= m.bitC 36 0 (by decide)
  have Zas:= m.bitC 36 1 (by decide)
  have Zbs:= m.bitC 36 2 (by decide)
  have Zcs:= m.bitC 36 3 (by decide)
  have Zds:= m.bitC 36 4 (by decide)
  have Zes:= m.bitC 36 5 (by decide)
  have Zfs:= m.bitC 39 1 (by decide)
  have Zgs:= m.bitC 39 2 (by decide)
  have Zhs:= m.bitC 39 4 (by decide)
  have Zis:= m.bitC 39 5 (by decide)
  have Zjs:= m.bitC 41 1 (by decide)
  have Zks:= m.bitC 41 2 (by decide)
  have Zls:= m.bitC 41 3 (by decide)
  have Zms:= m.bitC 41 4 (by decide)
  have Zns:= m.bitC 41 5 (by decide)
  have Zos:= m.bitC 42 0 (by decide)
  have Zps:= m.bitC 44 0 (by decide)
  have Zqs:= m.bitC 44 1 (by decide)
  have Zrs:= m.bitC 45 0 (by decide)
  have Zss:= m.bitC 45 3 (by decide)
  have Zts:= m.bitC 45 4 (by decide)
  have Zus:= m.bitC 45 5 (by decide)
  have Zvs:= m.bitC 46 0 (by decide)
  have Zws:= m.bitC 46 1 (by decide)
  have Zxs:= m.bitC 47 1 (by decide)
  have Zys:= m.bitC 47 2 (by decide)
  have Zzs:= m.bitC 47 4 (by decide)
  have ZAs:= m.bitC 49 1 (by decide)
  have ZBs:= m.bitC 49 3 (by decide)
  have ZCs:= m.bitC 49 5 (by decide)
  have ZDs:= m.bitC 50 0 (by decide)
  have ZEs:= m.bitC 50 2 (by decide)
  have ZFs:= m.bitC 50 3 (by decide)
  have ZGs:= m.bitC 53 0 (by decide)
  have ZHs:= m.bitC 53 4 (by decide)
  have ZIs:= m.bitC 53 5 (by decide)
  have ZJs:= m.bitC 54 1 (by decide)
  have ZKs:= m.bitC 54 2 (by decide)
  have ZLs:= m.bitC 54 4 (by decide)
  have ZMs:= m.bitC 54 5 (by decide)
  have ZNs:= m.bitC 55 2 (by decide)
  have ZOs:= m.bitC 55 3 (by decide)
  have ZPs:= m.bitC 56 0 (by decide)
  have ZQs:= m.bitC 56 1 (by decide)
  have ZRs:= m.bitC 56 5 (by decide)
  have ZSs:= m.bitC 59 0 (by decide)
  have ZTs:= m.bitC 59 1 (by decide)
  have ZUs:= m.bitC 59 2 (by decide)
  have ZVs:= m.bitC 59 3 (by decide)
  have ZWs:= m.bitC 59 4 (by decide)
  have ZXs:= m.bitC 59 5 (by decide)
  have ZYs:= m.bitC 60 2 (by decide)
  have ZZs:= m.bitC 60 4 (by decide)
  have Zat:= m.bitC 61 1 (by decide)
  have Zbt:= m.bitC 61 2 (by decide)
  have Zct:= m.bitC 61 4 (by decide)
  have Zdt:= m.pairC 7 0 11 0 (by decide)
  have Zet:= m.pairC 7 0 13 0 (by decide)
  have Zft:= m.pairC 7 0 14 0 (by decide)
  have Zgt:= m.pairC 7 0 25 0 (by decide)
  have Zht:= m.pairC 7 0 35 0 (by decide)
  have Zit:= m.pairC 7 0 42 0 (by decide)
  have Zjt:= m.pairC 7 0 47 0 (by decide)
  have Zkt:= m.pairC 7 0 55 0 (by decide)
  have Zlt:= m.pairC 7 0 61 0 (by decide)
  have Zmt:= m.pairC 7 0 62 0 (by decide)
  have Znt:= m.pairC 11 0 25 0 (by decide)
  have Zot:= m.pairC 11 0 35 0 (by decide)
  have Zpt:= m.pairC 11 0 42 0 (by decide)
  have Zqt:= m.pairC 11 0 55 0 (by decide)
  have Zrt:= m.pairC 11 0 62 0 (by decide)
  have Zst:= m.pairC 13 0 14 0 (by decide)
  have Ztt:= m.pairC 13 0 25 0 (by decide)
  have Zut:= m.pairC 13 0 35 0 (by decide)
  have Zvt:= m.pairC 13 0 42 0 (by decide)
  have Zwt:= m.pairC 13 0 47 0 (by decide)
  have Zxt:= m.pairC 13 0 55 0 (by decide)
  have Zyt:= m.pairC 13 0 62 0 (by decide)
  have Zzt:= m.pairC 14 0 42 0 (by decide)
  have ZAt:= m.pairC 14 0 50 0 (by decide)
  have ZBt:= m.pairC 14 0 55 0 (by decide)
  have ZCt:= m.pairC 14 0 62 0 (by decide)
  have ZDt:= m.pairC 25 0 35 0 (by decide)
  have ZEt:= m.pairC 25 0 42 0 (by decide)
  have ZFt:= m.pairC 25 0 47 0 (by decide)
  have ZGt:= m.pairC 25 0 62 0 (by decide)
  have ZHt:= m.pairC 26 0 35 0 (by decide)
  have ZIt:= m.pairC 26 0 50 0 (by decide)
  have ZJt:= m.pairC 26 0 55 0 (by decide)
  have ZKt:= m.pairC 26 0 62 0 (by decide)
  have ZLt:= m.pairC 35 0 42 0 (by decide)
  have ZMt:= m.pairC 35 0 47 0 (by decide)
  have ZNt:= m.pairC 35 0 50 0 (by decide)
  have ZOt:= m.pairC 35 0 61 0 (by decide)
  have ZPt:= m.pairC 35 0 62 0 (by decide)
  have ZQt:= m.pairC 42 0 47 0 (by decide)
  have ZRt:= m.pairC 42 0 50 0 (by decide)
  have ZSt:= m.pairC 42 0 55 0 (by decide)
  have ZTt:= m.pairC 42 0 62 0 (by decide)
  have ZUt:= m.pairC 47 0 55 0 (by decide)
  have ZVt:= m.pairC 47 0 62 0 (by decide)
  have ZWt:= m.pairC 50 0 62 0 (by decide)
  have ZXt:= m.pairC 55 0 61 0 (by decide)
  have ZYt:= m.pairC 55 0 62 0 (by decide)
  have ZZt:= m.pairC 61 0 62 0 (by decide)
  have Zau:= m.lowC 51 1 [50,49,55,35,19] (by decide)
  have Zbu:= m.upC 43 1 [47,35,59] (by decide)
  have Zcu:= m.upC 58 1 [59,56,62] (by decide)
  have Zdu:= m.lowC 59 1 [58,57,63,43,27] (by decide)
  have Zeu:= m.upC 63 1 [62,59,47] (by decide)
  have Zfu:= m.upC 58 1 [59,56,42] (by decide)
  have Zgu:= m.upC 57 0 [56,61,49] (by decide)
  have Zhu:= m.upC 57 0 [56,61,41] (by decide)
  have Ziu:= m.pairC 41 0 49 0 (by decide)
  have Zju:= m.sepC 41 (by decide)
  have Zku:= m.pairC 16 0 47 0 (by decide)
  have Zlu:= m.pairC 16 1 47 0 (by decide)
  have Zmu:= m.pairC 32 0 47 0 (by decide)
  have Znu:= m.pairC 32 1 47 0 (by decide)
  have Zou:= m.pairC 47 0 52 0 (by decide)
  have Zpu:= m.pairC 47 0 52 1 (by decide)
  have Zqu:= m.pairC 47 0 59 0 (by decide)
  have Zru:= m.upC 62 1 [63,54,46] (by decide)
  have Zsu:= m.upC 18 1 [19,2,50] (by decide)
  have Ztu:= m.upC 51 1 [50,59,19] (by decide)
  have Zuu:= m.upC 57 0 [56,41,25] (by decide)
  have Zvu:= m.upC 11 0 [15,3,43] (by decide)
  have Zwu:= m.upC 63 1 [62,59,55] (by decide)
  have Zxu:= m.lowC 19 1 [18,23,27,3,51] (by decide)
  have Zyu:= m.upC 46 0 [44,62,14] (by decide)
  have Zzu:= m.lowC 25 0 [24,29,17,9,57] (by decide)
  have ZAu:= m.upC 53 1 [55,49,37] (by decide)
  have ZBu:= m.upC 30 1 [31,26,14] (by decide)
  have ZCu:= m.bitC 55 5 (by decide)
  have ZDu:= m.lowC 26 1 [27,24,30,18,58] (by decide)
  have ZEu:= m.upC 54 1 [55,62,22] (by decide)
  have ZFu:= m.lowC 61 0 [60,63,53,45,29] (by decide)
  have ZGu:= m.upC 17 1 [21,25,49] (by decide)
  have ZHu:= m.upC 23 0 [21,31,7] (by decide)
  have ZIu:= m.pairC 7 0 49 0 (by decide)
  have ZJu:= m.upC 27 1 [26,25,59] (by decide)
  have ZKu:= m.upC 55 1 [63,39,23] (by decide)
  have ZLu:= m.lowC 62 1 [63,60,58,54,46] (by decide)
  have ZMu:= m.bitC 31 3 (by decide)
  have ZNu:= m.upC 51 1 [55,59,35] (by decide)
  have ZOu:= m.upC 30 0 [31,28,62] (by decide)
  have ZPu:= m.upC 57 1 [56,61,49] (by decide)
  have ZQu:= m.upC 63 1 [59,55,31] (by decide)
  have ZRu:= m.lowC 53 1 [52,55,61,37,21] (by decide)
  have ZSu:= m.upC 30 1 [28,26,62] (by decide)
  have ZTu:= m.upC 60 1 [61,62,56] (by decide)
  have ZUu:= m.upC 15 1 [13,7,31] (by decide)
  have ZVu:= m.lowC 49 1 [48,51,53,57,17] (by decide)
  have ZWu:= m.bitC 61 0 (by decide)
  have ZXu:= m.lowC 54 1 [55,52,50,62,22] (by decide)
  have ZYu:= m.bitC 23 0 (by decide)
  have ZZu:= m.upC 27 1 [25,19,59] (by decide)
  have Zav:= m.upC 56 0 [57,60] (by decide)
  have Zbv:= m.upC 56 1 [48,24] (by decide)
  have Zcv:= m.upC 35 1 [34,33,3] (by decide)
  have Zdv:= m.lowC 62 1 [60,58,54,46,30] (by decide)
  have Zev:= m.upC 30 0 [31,22,62] (by decide)
  have Zfv:= m.upC 46 1 [42,62,14] (by decide)
  have Zgv:= m.upC 30 1 [26,14,62] (by decide)
  have Zhv:= m.upC 60 1 [62,56,28] (by decide)
  have Ziv:= m.upC 38 1 [36,46,54] (by decide)
  have Zjv:= m.bitC 17 0 (by decide)
  have Zkv:= m.lowC 49 1 [51,53,57,33,17] (by decide)
  have Zlv:= m.upC 27 0 [26,25,11] (by decide)
  have Zmv:= m.sepC 62 (by decide)
  have Znv:= m.upC 41 0 [40,43,45] (by decide)
  have Zov:= m.upC 23 1 [22,19,55] (by decide)
  have Zpv:= m.upC 51 0 [50,49,19] (by decide)
  have Zqv:= m.pairC 47 0 49 0 (by decide)
  have Zrv:= m.upC 11 0 [10,15,43] (by decide)
  have Zsv:= m.upC 63 0 [62,55,31] (by decide)
  have Ztv:= m.upC 19 1 [18,23,3] (by decide)
  have Zuv:= m.lowC 45 1 [44,47,41,37,13] (by decide)
  have Zvv:= m.lowC 25 0 [24,27,29,17,9] (by decide)
  have Zwv:= m.upC 30 0 [26,22,62] (by decide)
  have Zxv:= m.upC 14 1 [6,30,46] (by decide)
  have Zyv:= m.upC 48 1 [49,50,56] (by decide)
  have Zzv:= m.bitC 55 0 (by decide)
  have ZAv:= m.upC 54 0 [50,62,22] (by decide)
  have ZBv:= m.upC 17 0 [25,1,49] (by decide)
  have ZCv:= m.upC 39 1 [38,35,55] (by decide)
  have ZDv:= m.upC 50 0 [54,34,18] (by decide)
  have ZEv:= m.bitC 62 2 (by decide)
  have ZFv:= m.upC 27 0 [25,31,19] (by decide)
  have ZGv:= m.lowC 9 1 [8,11,13,25,41] (by decide)
  have ZHv:= m.upC 33 1 [35,37,49] (by decide)
  have ZIv:= m.lowC 62 0 [63,60,54,46,30] (by decide)
  have ZJv:= m.upC 51 1 [50,49,59] (by decide)
  have ZKv:= m.upC 28 1 [30,20,60] (by decide)
  have ZLv:= m.upC 62 1 [63,54,30] (by decide)
  have ZMv:= m.bitC 31 0 (by decide)
  have ZNv:= m.upC 51 1 [49,55,59] (by decide)
  have ZOv:= m.upC 57 1 [56,59,61] (by decide)
  have ZPv:= m.lowC 11 0 [10,9,15,3,27] (by decide)
  have ZQv:= m.upC 63 1 [62,59,31] (by decide)
  have ZRv:= m.lowC 19 1 [17,23,27,3,51] (by decide)
  have ZSv:= m.upC 46 0 [38,62,14] (by decide)
  have ZTv:= m.bitC 49 0 (by decide)
  have ZUv:= m.upC 53 1 [55,49,21] (by decide)
  have ZVv:= m.lowC 3 0 [2,1,7,19,35] (by decide)
  have ZWv:= m.upC 30 1 [31,26,62] (by decide)
  have ZXv:= m.upC 54 1 [50,62,38] (by decide)
  have ZYv:= m.upC 17 1 [25,1,49] (by decide)
  have ZZv:= m.upC 23 0 [21,31,55] (by decide)
  have Zaw:= m.lowC 50 0 [48,54,58,34,18] (by decide)
  have Zbw:= m.upC 27 1 [26,31,59] (by decide)
  have Zcw:= m.lowC 55 1 [54,53,51,39,23] (by decide)
  have Zdw:= m.lowC 62 1 [63,60,58,54,30] (by decide)
  have Zew:= m.lowC 18 1 [16,22,26,2,50] (by decide)
  have Zfw:= m.upC 44 1 [46,36,60] (by decide)
  have Zgw:= m.upC 51 1 [59,35,19] (by decide)
  have Zhw:= m.upC 57 1 [56,49,25] (by decide)
  have Ziw:= m.lowC 13 0 [12,15,9,29,45] (by decide)
  have Zjw:= m.lowC 63 1 [62,61,55,47,31] (by decide)
  have Zkw:= m.upC 46 1 [44,62,14] (by decide)
  have Zlw:= m.upC 3 1 [1,19,35] (by decide)
  have Zmw:= m.upC 30 1 [28,14,62] (by decide)
  have Znw:= m.lowC 49 1 [48,51,53,33,17] (by decide)
  have Zow:= m.sepC 27 (by decide)
  have Zpw:= m.lowC 54 1 [55,52,50,38,22] (by decide)
  have Zqw:= m.upC 9 0 [8,11,25] (by decide)
  have Zrw:= m.lowC 31 1 [30,29,27,15,63] (by decide)
  have Zsw:= m.bitC 25 0 (by decide)
  have Ztw:= m.upC 23 0 [31,7,55] (by decide)
  have Zuw:= m.lowC 50 1 [51,54,58,34,18] (by decide)
  have Zvw:= m.pairC 26 0 47 0 (by decide)
  have Zww:= m.upC 27 1 [31,19,59] (by decide)
  have Zxw:= m.upC 56 0 [57,24] (by decide)
  have Zyw:= m.upC 1 0 [0,5,33] (by decide)
  have Zzw:= m.upC 25 0 [24,27,29] (by decide)
  have ZAw:= m.upC 30 0 [31,14,62] (by decide)
  have ZBw:= m.upC 59 1 [57,63,27] (by decide)
  have ZCw:= m.upC 54 0 [55,62,38] (by decide)
  have ZDw:= m.upC 30 1 [22,14,62] (by decide)
  have ZEw:= m.upC 60 1 [56,44,28] (by decide)
  have ZFw:= m.upC 22 1 [20,18,54] (by decide)
  have ZGw:= m.bitC 61 5 (by decide)
  have ZHw:= m.upC 27 0 [26,31,19] (by decide)
  have ZIw:= m.lowC 62 0 [63,60,58,54,46] (by decide)
  have ZJw:= m.upC 41 0 [40,43,33] (by decide)
  have ZKw:= m.upC 23 1 [22,31,7] (by decide)
  have ZLw:= m.upC 51 0 [50,55,19] (by decide)
  have ZMw:= m.pairC 47 0 50 0 (by decide)
  have ZNw:= m.upC 29 1 [31,21,13] (by decide)
  have ZOw:= m.upC 11 0 [10,3,43] (by decide)
  have ZPw:= m.upC 63 0 [61,55,31] (by decide)
  have ZQw:= m.upC 19 1 [18,27,3] (by decide)
  have ZRw:= m.lowC 45 1 [44,47,41,61,13] (by decide)
  have ZSw:= m.upC 30 0 [26,14,62] (by decide)
  have ZTw:= m.lowC 59 1 [58,57,51,43,27] (by decide)
  have ZUw:= m.bitC 55 1 (by decide)
  have ZVw:= m.upC 26 1 [27,24,10] (by decide)
  have ZWw:= m.upC 54 1 [55,50,62] (by decide)
  have ZXw:= m.upC 31 0 [30,29,15] (by decide)
  have ZYw:= m.lowC 17 0 [16,19,21,1,49] (by decide)
  have ZZw:= m.upC 39 1 [38,35,7] (by decide)
  have Zax:= m.bitC 62 3 (by decide)
  have Zbx:= m.upC 27 0 [25,31,11] (by decide)
  have Zcx:= m.lowC 9 1 [8,11,1,25,41] (by decide)
  have Zdx:= m.lowC 62 0 [63,58,54,46,30] (by decide)
  have Zex:= m.upC 18 1 [19,22,26] (by decide)
  have Zfx:= m.bitC 26 2 (by decide)
  have Zgx:= m.upC 23 1 [19,7,55] (by decide)
  have Zhx:= m.upC 51 1 [50,49,19] (by decide)
  have Zix:= m.pairC 49 0 50 0 (by decide)
  have Zjx:= m.upC 28 1 [24,20,12] (by decide)
  have Zkx:= m.upC 62 1 [63,46,30] (by decide)
  have Zlx:= m.upC 51 1 [49,59,35] (by decide)
  have Zmx:= m.upC 57 1 [56,59,49] (by decide)
  have Znx:= m.sepC 12 (by decide)
  have Zox:= m.upC 63 1 [61,59,55] (by decide)
  have Zpx:= m.lowC 46 0 [47,44,42,38,14] (by decide)
  have Zqx:= m.upC 25 1 [27,17,9] (by decide)
  have Zrx:= m.upC 53 1 [55,37,21] (by decide)
  have Zsx:= m.upC 30 1 [31,14,62] (by decide)
  have Ztx:= m.upC 60 0 [62,56,28] (by decide)
  have Zux:= m.bitC 56 3 (by decide)
  have Zvx:= m.upC 54 1 [62,38,22] (by decide)
  have Zwx:= m.lowC 17 1 [16,19,21,25,1] (by decide)
  have Zxx:= m.lowC 39 1 [38,37,47,55,7] (by decide)
  have Zyx:= m.pairC 14 0 47 0 (by decide)
  have Zzx:= m.upC 27 1 [26,19,59] (by decide)
  have ZAx:= m.lowC 62 1 [63,60,58,46,30] (by decide)
  have ZBx:= m.bitC 33 4 (by decide)
  have ZCx:= m.upC 58 0 [56,62,50] (by decide)
  have ZDx:= m.lowC 13 0 [15,9,5,29,45] (by decide)
  have ZEx:= m.upC 46 1 [42,38,62] (by decide)
  have ZFx:= m.upC 54 0 [55,50,62] (by decide)
  have ZGx:= m.upC 3 1 [7,19,35] (by decide)
  have ZHx:= m.upC 38 1 [39,36,54] (by decide)
  have ZIx:= m.bitC 11 4 (by decide)
  have ZJx:= m.lowC 49 1 [48,51,57,33,17] (by decide)
  have ZKx:= m.upC 27 0 [26,25,31] (by decide)
  have ZLx:= m.lowC 31 1 [30,27,23,15,63] (by decide)
  have ZMx:= m.lowC 23 0 [22,21,31,7,55] (by decide)
  have ZNx:= m.sepC 51 (by decide)
  have ZOx:= m.lowC 27 1 [26,25,31,19,11] (by decide)
  have ZPx:= m.upC 29 1 [28,31,13] (by decide)
  have ZQx:= m.upC 35 1 [34,51,3] (by decide)
  have ZRx:= m.upC 63 0 [62,61,55] (by decide)
  have ZSx:= m.upC 25 0 [24,27,17] (by decide)
  have ZTx:= m.upC 30 0 [28,26,62] (by decide)
  have ZUx:= m.upC 59 1 [63,51,27] (by decide)
  have ZVx:= m.upC 14 1 [12,10,6] (by decide)
  have ZWx:= m.upC 37 1 [36,39,33] (by decide)
  have ZXx:= m.sepC 48 (by decide)
  have ZYx:= m.bitC 50 5 (by decide)
  have ZZx:= m.upC 54 0 [55,62,22] (by decide)
  have Zay:= m.lowC 60 1 [61,62,52,44,28] (by decide)
  have Zby:= m.upC 50 0 [48,54,18] (by decide)
  have Zcy:= m.bitC 62 0 (by decide)
  have Zdy:= m.upC 27 0 [26,31,11] (by decide)
  have Zey:= m.lowC 62 0 [63,60,58,54,30] (by decide)
  have Zfy:= m.upC 41 0 [43,45,33] (by decide)
  have Zgy:= m.upC 23 1 [21,19,55] (by decide)
  have Zhy:= m.upC 51 0 [49,55,19] (by decide)
  have Ziy:= m.upC 57 0 [56,61,25] (by decide)
  have Zjy:= m.upC 11 0 [9,15,43] (by decide)
  have Zky:= m.upC 63 1 [62,61,59] (by decide)
  have Zly:= m.upC 19 1 [17,27,3] (by decide)
  have Zmy:= m.lowC 45 1 [47,41,37,61,13] (by decide)
  have Zny:= m.upC 30 1 [31,28,26] (by decide)
  have Zoy:= m.lowC 59 1 [58,63,51,43,27] (by decide)
  have Zpy:= m.upC 49 0 [51,53,17] (by decide)
  have Zqy:= m.upC 31 0 [30,27,15] (by decide)
  have Zry:= m.lowC 17 0 [16,21,25,1,49] (by decide)
  have Zsy:= m.upC 39 1 [37,35,55] (by decide)
  have Zty:= m.upC 23 0 [22,31,55] (by decide)
  have Zuy:= m.bitC 62 5 (by decide)
  have Zvy:= m.upC 27 0 [25,19,11] (by decide)
  have Zwy:= m.upC 55 1 [54,63,39] (by decide)
  have Zxy:= m.lowC 9 1 [11,13,1,25,41] (by decide)
  have Zyy:= m.upC 33 1 [35,49,1] (by decide)
  have Zzy:= m.upC 62 1 [63,60,54] (by decide)
  have ZAy:= m.upC 18 1 [19,22,50] (by decide)
  have ZBy:= m.upC 42 1 [40,46,10] (by decide)
  have ZCy:= m.sepC 24 (by decide)
  have ZDy:= m.upC 51 1 [50,55,59] (by decide)
  have ZEy:= m.upC 28 1 [20,12,60] (by decide)
  have ZFy:= m.upC 62 1 [60,54,30] (by decide)
  have ZGy:= m.upC 51 1 [49,59,19] (by decide)
  have ZHy:= m.upC 57 1 [56,59,25] (by decide)
  have ZIy:= m.upC 63 1 [61,59,31] (by decide)
  have ZJy:= m.upC 46 1 [44,42,62] (by decide)
  have ZKy:= m.bitC 49 2 (by decide)
  have ZLy:= m.upC 53 1 [49,61,37] (by decide)
  have ZMy:= m.upC 3 1 [2,19,35] (by decide)
  have ZNy:= m.lowC 49 1 [48,51,53,57,33] (by decide)
  have ZOy:= m.lowC 54 1 [55,52,50,62,38] (by decide)
  have ZPy:= m.upC 8 1 [9,0,40] (by decide)
  have ZQy:= m.pairC 19 0 47 0 (by decide)
  have ZRy:= m.upC 27 1 [25,31,59] (by decide)
  have ZSy:= m.lowC 62 1 [63,58,54,46,30] (by decide)
  have ZTy:= m.upC 30 0 [31,26,62] (by decide)
  have ZUy:= m.upC 58 0 [56,62,26] (by decide)
  have ZVy:= m.lowC 13 1 [12,15,9,5,29] (by decide)
  have ZWy:= m.bitC 50 1 (by decide)
  have ZXy:= m.lowC 3 1 [2,1,7,11,19] (by decide)
  have ZYy:= m.upC 30 1 [26,22,62] (by decide)
  have ZZy:= m.upC 60 1 [62,56,44] (by decide)
  have Zaz:= m.bitC 13 4 (by decide)
  have Zbz:= m.lowC 49 1 [48,53,57,33,17] (by decide)
  have Zcz:= m.bitC 61 3 (by decide)
  have Zdz:= m.upC 27 0 [26,25,19] (by decide)
  have Zez:= m.lowC 31 1 [29,27,23,15,63] (by decide)
  have Zfz:= m.upC 23 1 [22,19,7] (by decide)
  have Zgz:= m.upC 51 0 [50,49,55] (by decide)
  have Zhz:= m.pairC 31 0 47 0 (by decide)
  have Ziz:= m.sepC 28 (by decide)
  have Zjz:= m.sepC 57 (by decide)
  have Zkz:= m.upC 11 0 [10,9,43] (by decide)
  have Zlz:= m.upC 63 0 [62,61,31] (by decide)
  have Zmz:= m.upC 25 0 [24,29,17] (by decide)
  have Znz:= m.upC 30 0 [28,14,62] (by decide)
  have Zoz:= m.lowC 59 1 [58,57,63,51,43] (by decide)
  have Zpz:= m.upC 14 1 [12,10,46] (by decide)
  have Zqz:= m.upC 54 0 [50,62,38] (by decide)
  have Zrz:= m.sepC 31 (by decide)
  have Zsz:= m.upC 17 0 [21,25,49] (by decide)
  have Ztz:= m.upC 50 0 [54,58,18] (by decide)
  have Zuz:= m.bitC 62 1 (by decide)
  have Zvz:= m.upC 27 0 [26,19,11] (by decide)
  have Zwz:= m.lowC 33 0 [32,35,37,49,1] (by decide)
  have Zxz:= m.lowC 62 0 [63,60,58,46,30] (by decide)
  have Zyz:= m.lowC 18 0 [19,16,22,26,2] (by decide)
  have Zzz:= m.upC 23 1 [21,31,7] (by decide)
  have ZAz:= m.upC 51 1 [50,49,55] (by decide)
  have ZBz:= m.pairC 47 0 61 0 (by decide)
  have ZCz:= m.upC 28 1 [29,20,60] (by decide)
  have ZDz:= m.upC 57 0 [56,49,25] (by decide)
  have ZEz:= m.upC 11 0 [9,3,43] (by decide)
  have ZFz:= m.upC 63 1 [62,61,31] (by decide)
  have ZGz:= m.lowC 19 1 [18,17,23,3,51] (by decide)
  have ZHz:= m.upC 53 1 [55,49,61] (by decide)
  have ZIz:= m.upC 30 1 [31,26,22] (by decide)
  have ZJz:= m.upC 60 0 [61,62,56] (by decide)
  have ZKz:= m.upC 17 1 [19,1,49] (by decide)
  have ZLz:= m.upC 27 0 [31,19,11] (by decide)
  have ZMz:= m.upC 55 1 [53,63,39] (by decide)
  have ZNz:= m.upC 33 1 [37,49,1] (by decide)
  have ZOz:= m.upC 62 1 [63,60,46] (by decide)
  have ZPz:= m.upC 18 1 [19,26,50] (by decide)
  have ZQz:= m.upC 42 1 [46,34,10] (by decide)
  have ZRz:= m.bitC 26 4 (by decide)
  have ZSz:= m.upC 51 1 [50,59,35] (by decide)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro h20 h42 h63 h96 h106 h114 h124 h127
    have u20:= posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
    have u42:= posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
    have u63:= negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
    have u96:= negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
    have u106:= negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
    have u114:= negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
    have u124:= negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
    have u127:= negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
    have u1:= Zaa
    have u65:= Zba
    have u84:= (R u20 Zca 20)
    have u21:= Zda
    have u85:= Zea
    have u37:= Zfa
    have u101:= Zga
    have u57:= Zha
    have u121:= Zia
    have u5:= Zja
    have u69:= Zka
    have u17:= (R (R Zla u63 63) u127 127)
    have u81:= (R (R Zma u63 63) u127 127)
    have u32:= (R (R (R Zna u96 96) u63 63) u127 127)
    have u33:= (R (R Zoa u63 63) u127 127)
    have u97:= (R (R Zpa u63 63) u127 127)
    have u50:= (R (R (R Zqa u114 114) u63 63) u127 127)
    have u53:= (R (R Zra u63 63) u127 127)
    have u117:= (R (R Zsa u63 63) u127 127)
    have u60:= (R (R (R Zta u124 124) u63 63) u127 127)
    have u28:= (R u60 (R u20 (R u32 Zua 32) 20) 60)
    have u52:= (R u20 (R u60 (R u50 Zva 50) 60) 20)
    have u58:= (R u50 (R u60 (R u57 Zwa 57) 60) 50)
    have Tba:= R u1 Zya 1
    have Tca:= R (R (R (R u1 Zza 1) u5 5) u17 17) u33 33
    have Tda:= R u65 ZAa 65
    have Tea:= R u65 ZBa 65
    have Tfa:= R u65 ZCa 65
    have Tga:= R (R (R (R u65 ZDa 65) u69 69) u81 81) u97 97
    have Tia:= R u1 ZFa 1
    have Tja:= R u1 ZGa 1
    have Tka:= R u1 ZHa 1
    have Tla:= R u1 ZIa 1
    have Tma:= R u1 ZJa 1
    have Toa:= R u65 ZLa 65
    have Tpa:= R u65 ZMa 65
    have Tqa:= R u65 ZNa 65
    have Tsa:= R u65 ZPa 65
    have Tta:= R u65 ZQa 65
    have Tua:= R u65 ZRa 65
    have Tza:= R u1 ZWa 1
    have TAa:= R u1 ZXa 1
    have TBa:= R u1 ZYa 1
    have TCa:= R u1 ZZa 1
    have TDa:= R u1 Zab 1
    have TEa:= R u1 Zbb 1
    have TGa:= R u65 Zdb 65
    have THa:= R u65 Zeb 65
    have TIa:= R u65 Zfb 65
    have TJa:= R u65 Zgb 65
    have TKa:= R u65 Zhb 65
    have TMa:= R u65 Zjb 65
    have TNa:= R u65 Zkb 65
    have TPa:= R u20 Zmb 20
    have TRa:= R u20 Zob 20
    have TSa:= R u20 Zpb 20
    have TUa:= R u20 Zrb 20
    have TVa:= R u20 Zsb 20
    have TXa:= R u20 Zub 20
    have TYa:= R u20 Zvb 20
    have Tlb:= R ZIb u5 5
    have Tmb:= R ZJb u5 5
    have Tub:= R ZRb u5 5
    have TEb:= R Zbc u69 69
    have TFb:= R Zcc u69 69
    have TRb:= R u1 Zoc 1
    have TTb:= R u1 Zqc 1
    have TWb:= R u1 Ztc 1
    have TXb:= R u1 Zuc 1
    have Tac:= R u65 Zxc 65
    have Tec:= R u42 ZBc 42
    have Tfc:= R u42 ZCc 42
    have Tgc:= R u42 ZDc 42
    have Tjc:= R u42 ZGc 42
    have Tlc:= R u42 ZIc 42
    have Tmc:= R u42 ZJc 42
    have Tnc:= R u42 ZKc 42
    have Toc:= R u42 ZLc 42
    have Tpc:= R u42 ZMc 42
    have Tzc:= R ZWc u106 106
    have Tpd:= R ZMd u28 28
    have Tqd:= R ZNd u28 28
    have Trd:= R ZOd u28 28
    have Tsd:= R ZPd u28 28
    have TGd:= R Zde u5 5
    have TOd:= R Zle u69 69
    have TPd:= R Zme u69 69
    have TRd:= R Zoe u69 69
    have TGe:= R u32 Zdf 32
    have THe:= R u32 Zef 32
    have TJe:= R u32 Zgf 32
    have TKe:= R u32 Zhf 32
    have TLe:= R u32 Zif 32
    have TMe:= R u32 Zjf 32
    have TNe:= R u32 Zkf 32
    have TOe:= R u32 Zlf 32
    have TPe:= R u32 Zmf 32
    have TQe:= R u32 Znf 32
    have Tcf:= R Zzf u96 96
    have Tef:= R u20 ZBf 20
    have Tff:= R u50 (R u20 ZCf 20) 50
    have Tgf:= R u20 ZDf 20
    have Thf:= R u50 (R u20 ZEf 20) 50
    have Tif:= R u50 (R u20 ZFf 20) 50
    have Tkf:= R (R (R ZHf u81 81) u84 84) u114 114
    have Tmf:= R u20 ZJf 20
    have Tof:= R u20 ZLf 20
    have Tpf:= R u20 ZMf 20
    have Tqf:= R u20 ZNf 20
    have Trf:= R u20 ZOf 20
    have Tuf:= R ZRf u17 17
    have Tzf:= R (R ZWf u84 84) u81 81
    have TAf:= R u20 ZXf 20
    have TBf:= R u20 ZYf 20
    have TCf:= R u20 ZZf 20
    have TDf:= R u20 Zag 20
    have TEf:= R (R (R u20 Zbg 20) u28 28) u52 52
    have TFf:= R (R (R u20 Zcg 20) u28 28) u52 52
    have TGf:= R (R (R u20 Zdg 20) u28 28) u52 52
    have THf:= R (R (R u20 Zeg 20) u28 28) u52 52
    have TIf:= R u21 Zfg 21
    have TJf:= R u21 Zgg 21
    have TKf:= R u21 Zhg 21
    have TLf:= R (R (R (R u21 Zig 21) u17 17) u5 5) u53 53
    have TMf:= R u85 Zjg 85
    have TNf:= R u85 Zkg 85
    have TOf:= R u85 Zlg 85
    have TPf:= R (R (R (R u85 Zmg 85) u81 81) u69 69) u117 117
    have TSf:= R u21 Zpg 21
    have TTf:= R u21 Zqg 21
    have TUf:= R u21 Zrg 21
    have TWf:= R u21 Ztg 21
    have TYf:= R u85 Zvg 85
    have TZf:= R u85 Zwg 85
    have Tcg:= R u85 Zzg 85
    have Tdg:= R u85 ZAg 85
    have Teg:= R u85 ZBg 85
    have Tfg:= R u85 ZCg 85
    have Tgg:= R u85 ZDg 85
    have Thg:= R u21 ZEg 21
    have Tig:= R u21 ZFg 21
    have Tjg:= R u21 ZGg 21
    have Tkg:= R u21 ZHg 21
    have Tlg:= R u21 ZIg 21
    have Tmg:= R u21 ZJg 21
    have Tog:= R u21 ZLg 21
    have Tqg:= R u85 ZNg 85
    have Trg:= R u85 ZOg 85
    have Ttg:= R u85 ZQg 85
    have Tug:= R u85 ZRg 85
    have TAg:= R u32 (R u20 ZXg 20) 32
    have TBg:= R u20 ZYg 20
    have TCg:= R u20 ZZg 20
    have TDg:= R u32 (R u20 Zah 20) 32
    have TFg:= R u20 Zch 20
    have TGg:= R u32 (R u20 Zdh 20) 32
    have THg:= R u32 (R u20 Zeh 20) 32
    have TIg:= R u20 Zfh 20
    have TMg:= R (R Zjh u84 84) u96 96
    have TNg:= R u57 Zkh 57
    have TOg:= R u57 Zlh 57
    have TPg:= R u57 Zmh 57
    have TQg:= R u57 Znh 57
    have TRg:= R u57 Zoh 57
    have TSg:= R u57 Zph 57
    have TTg:= R Zqh u17 17
    have TUg:= R u121 Zrh 121
    have TWg:= R u121 Zth 121
    have TXg:= R u121 Zuh 121
    have TYg:= R u121 Zvh 121
    have Tdh:= R (R ZAh u28 28) u58 58
    have Teh:= R (R ZBh u28 28) u58 58
    have Tfh:= R (R ZCh u28 28) u58 58
    have Tgh:= R (R ZDh u28 28) u58 58
    have Tth:= R ZQh u28 28
    have Tuh:= R ZRh u28 28
    have Tvh:= R ZSh u28 28
    have Twh:= R ZTh u28 28
    have TGh:= R (R (R Zdi u96 96) u84 84) u124 124
    have TIh:= R u21 Zfi 21
    have TJh:= R u21 Zgi 21
    have TKh:= R u21 Zhi 21
    have TLh:= R u21 Zii 21
    have TMh:= R u21 Zji 21
    have TOh:= R u21 Zli 21
    have TRh:= R u85 Zoi 85
    have TSh:= R u85 Zpi 85
    have TTh:= R u85 Zqi 85
    have TVh:= R u32 Zsi 32
    have TWh:= R u32 Zti 32
    have TXh:= R u32 Zui 32
    have Tai:= R u32 Zxi 32
    have Tbi:= R u32 Zyi 32
    have Tci:= R u32 Zzi 32
    have Tdi:= R u32 ZAi 32
    have Tei:= R u32 ZBi 32
    have Tfi:= R u32 ZCi 32
    have Tsi:= R ZPi u96 96
    have Tui:= R u32 ZRi 32
    have Tvi:= R u32 ZSi 32
    have Twi:= R u32 ZTi 32
    have Txi:= R u32 ZUi 32
    have Tyi:= R u32 ZVi 32
    have TAi:= R ZXi u63 63
    have TDi:= R (R Zaj u96 96) u127 127
    have TEi:= R (R Zbj u96 96) u127 127
    have TFi:= R u32 Zcj 32
    have TGi:= R u32 Zdj 32
    have TIi:= R u32 Zfj 32
    have TJi:= R u32 Zgj 32
    have TMi:= R (R u32 Zjj 32) u28 28
    have TNi:= R (R u32 Zkj 32) u28 28
    have TOi:= R (R u32 Zlj 32) u28 28
    have TPi:= R (R u32 Zmj 32) u28 28
    have TQi:= R (R u32 Znj 32) u28 28
    have TSi:= R u42 Zpj 42
    have TTi:= R u50 (R u42 Zqj 42) 50
    have TUi:= R u42 Zrj 42
    have TVi:= R u50 (R u42 Zsj 42) 50
    have TXi:= R u50 (R u42 Zuj 42) 50
    have TZi:= R (R (R Zwj u97 97) u106 106) u114 114
    have Tjj:= R ZGj u33 33
    have Tkj:= R ZHj u33 33
    have Tuj:= R ZRj u97 97
    have Tyj:= R ZVj u52 52
    have Tzj:= R ZWj u52 52
    have TAj:= R ZXj u52 52
    have TBj:= R ZYj u52 52
    have TMj:= R u37 Zjk 37
    have TNj:= R u37 Zkk 37
    have TOj:= R (R (R (R u37 Zlk 37) u33 33) u53 53) u5 5
    have TQj:= R u101 Znk 101
    have TRj:= R u101 Zok 101
    have TSj:= R (R (R (R u101 Zpk 101) u97 97) u117 117) u69 69
    have TUj:= R u37 Zrk 37
    have TVj:= R u37 Zsk 37
    have TWj:= R u37 Ztk 37
    have TXj:= R u37 Zuk 37
    have TYj:= R u37 Zvk 37
    have TZj:= R u37 Zwk 37
    have Tbk:= R u101 Zyk 101
    have Tdk:= R u101 ZAk 101
    have Tgk:= R u101 ZDk 101
    have Tjk:= R u37 ZGk 37
    have Tkk:= R u37 ZHk 37
    have Tlk:= R u37 ZIk 37
    have Tnk:= R u37 ZKk 37
    have Tok:= R u37 ZLk 37
    have Tqk:= R u37 ZNk 37
    have Trk:= R u37 ZOk 37
    have Twk:= R u101 ZTk 101
    have Tbl:= R u57 (R u42 Zyl 42) 57
    have Tcl:= R u57 (R u42 Zzl 42) 57
    have Tdl:= R u57 (R u42 ZAl 42) 57
    have Tel:= R u121 ZBl 121
    have Tfl:= R u121 ZCl 121
    have Til:= R u42 ZFl 42
    have Tjl:= R (R u42 ZGl 42) u58 58
    have Tkl:= R (R u42 ZHl 42) u58 58
    have Tll:= R (R u42 ZIl 42) u58 58
    have Tnl:= R (R u42 ZKl 42) u58 58
    have TBl:= R u42 ZYl 42
    have TDl:= R u60 (R u42 Zam 42) 60
    have TEl:= R u42 Zbm 42
    have TFl:= R u42 Zcm 42
    have TGl:= R u60 (R u42 Zdm 42) 60
    have THl:= R u42 Zem 42
    have TIl:= R u60 (R u42 Zfm 42) 60
    have TJl:= R u42 Zgm 42
    have TKl:= R u60 (R u42 Zhm 42) 60
    have TQl:= R (R Znm u106 106) u124 124
    have TRl:= R (R Zom u106 106) u124 124
    have TSl:= R (R Zpm u106 106) u124 124
    have TUl:= R u37 Zrm 37
    have TVl:= R u37 Zsm 37
    have TWl:= R u37 Ztm 37
    have TYl:= R u37 Zvm 37
    have Tem:= R u42 ZBm 42
    have Tfm:= R u42 ZCm 42
    have Tgm:= R u42 ZDm 42
    have Thm:= R u42 ZEm 42
    have Tim:= R u42 ZFm 42
    have Tjm:= R u42 ZGm 42
    have Tlm:= R u42 ZIm 42
    have Tmm:= R u42 ZJm 42
    have Tnm:= R u42 ZKm 42
    have TEm:= R Zbn u63 63
    have TNm:= R Zkn u127 127
    have Tdn:= R u57 (R u50 ZAn 50) 57
    have Ten:= R (R (R (R ZBn u114 114) u117 117) u97 97) u81 81
    have Tfn:= R u50 ZCn 50
    have Tgn:= R u50 ZDn 50
    have Thn:= R u50 ZEn 50
    have Tin:= R u50 ZFn 50
    have Tjn:= R (R (R u50 ZGn 50) u52 52) u58 58
    have Tkn:= R (R (R u50 ZHn 50) u52 52) u58 58
    have Tln:= R (R (R u50 ZIn 50) u52 52) u58 58
    have Tmn:= R (R (R u50 ZJn 50) u52 52) u58 58
    have Tpn:= R ZMn u52 52
    have Tqn:= R ZNn u52 52
    have Trn:= R ZOn u52 52
    have Tsn:= R ZPn u52 52
    have TAn:= R (R (R ZXn u114 114) u124 124) u84 84
    have TBn:= R (R (R ZYn u114 114) u124 124) u84 84
    have TDn:= R u50 Zao 50
    have TFn:= R u50 Zco 50
    have TIn:= R u50 Zfo 50
    have TJn:= R u50 Zgo 50
    have TKn:= R Zho u53 53
    have TOn:= R (R Zlo u117 117) u114 114
    have TTn:= R (R Zqo u53 53) u63 63
    have TUn:= R (R Zro u53 53) u63 63
    have TYn:= R (R Zvo u117 117) u127 127
    have Tco:= R Zzo u52 52
    have Tdo:= R ZAo u52 52
    have Teo:= R ZBo u52 52
    have Tfo:= R ZCo u52 52
    have Too:= R u57 ZLo 57
    have Tqo:= R u57 ZNo 57
    have Tro:= R u57 ZOo 57
    have Tso:= R u57 ZPo 57
    have Tto:= R u57 ZQo 57
    have Tuo:= R u57 ZRo 57
    have Tvo:= R u57 ZSo 57
    have Two:= R u57 ZTo 57
    have Txo:= R u57 ZUo 57
    have Tyo:= R (R u57 ZVo 57) u58 58
    have Tzo:= R u121 ZWo 121
    have TAo:= R u121 ZXo 121
    have TBo:= R u121 ZYo 121
    have TCo:= R u121 ZZo 121
    have TDo:= R u121 Zap 121
    have TEo:= R u121 Zbp 121
    have TFo:= R u121 Zcp 121
    have TGo:= R u121 Zdp 121
    have TIo:= R u121 Zfp 121
    have TJo:= R u121 Zgp 121
    have TKo:= R u121 Zhp 121
    have TLo:= R u121 Zip 121
    have TNo:= R u121 Zkp 121
    have TPo:= R u57 (R u60 Zmp 60) 57
    have TQo:= R u57 (R u60 Znp 60) 57
    have TRo:= R u57 (R u60 Zop 60) 57
    have TSo:= R u57 Zpp 57
    have TTo:= R u57 Zqp 57
    have TUo:= R u57 Zrp 57
    have TVo:= R u121 Zsp 121
    have TWo:= R u121 Ztp 121
    have TXo:= R u121 Zup 121
    have TYo:= R (R (R u60 Zvp 60) u58 58) u52 52
    have TZo:= R (R (R (R u60 Zwp 60) u58 58) u52 52) u28 28
    have Tap:= R (R (R (R u60 Zxp 60) u58 58) u52 52) u28 28
    have Tbp:= R (R (R (R u60 Zyp 60) u58 58) u52 52) u28 28
    have Tcp:= R u57 Zzp 57
    have Tdp:= R u57 ZAp 57
    have Tep:= R u57 ZBp 57
    have Tfp:= R (R ZCp u63 63) u53 53
    have Tgp:= R u121 ZDp 121
    have Thp:= R u121 ZEp 121
    have Top:= R ZLp u58 58
    have Tpp:= R ZMp u58 58
    have Tqp:= R ZNp u58 58
    have Trp:= R ZOp u58 58
    have Tsp:= R ZPp u58 58
    have TBp:= R u60 ZYp 60
    have TCp:= R u60 ZZp 60
    have TDp:= R u32 (R u60 Zaq 60) 32
    have TEp:= R u60 Zbq 60
    have TFp:= R u32 (R u60 Zcq 60) 32
    have TGp:= R u32 (R u60 Zdq 60) 32
    have TIp:= R (R (R Zfq u127 127) u124 124) u96 96
    have TJp:= R (R (R Zgq u127 127) u124 124) u96 96
    have TPs:= R (R Zmt u63 63) u127 127
    have TUs:= R (R Zrt u63 63) u127 127
    have Tbt:= R (R Zyt u63 63) u127 127
    have Tft:= R (R ZCt u63 63) u127 127
    have Tjt:= R (R ZGt u63 63) u127 127
    have Tnt:= R (R ZKt u63 63) u127 127
    have Tst:= R (R ZPt u63 63) u127 127
    have Twt:= R (R ZTt u63 63) u127 127
    have Tyt:= R (R ZVt u63 63) u127 127
    have Tzt:= R (R ZWt u63 63) u127 127
    have TBt:= R (R ZYt u63 63) u127 127
    have TCt:= R (R ZZt u63 63) u127 127
    have TEt:= R (R TOi Txi 31) TGe 16
    have TKt:= R ZWh (R ZZh TGo 123) 89
    have TMt:= R ZFh (R ZKh TDo 122) 89
    have TQt:= R ZXh TUg 89
    have TRt:= R ZOl Tbl 41
    have TTt:= R Top (R Tjl Tto 41) 61
    have TWt:= R ZAs Ztq 207
    have TYt:= R ZWp (R ZUp TAo 125) 122
    have TZt:= R Zos Zyq 205
    have Tcu:= R ZBr Zyq 205
    have Tdu:= R Zat Ztq 207
    have Tju:= R Tuh TNg 25
    have Tpu:= R ZSl (R ZVl TFo 123) 105
    have Tsu:= R Zer Zoq 199
    have Ttu:= R Tpn Tdn 49
    have Txu:= R (R Tyo ZPs 185) Zyq 205
    have TAu:= R (R TLf Zpr 149) Zoq 199
    have TFu:= R (R Zqn TBl 44) TGp 64
    have THu:= R Znr Zkq 195
    have TMu:= R (R ZMt (R ZQt Zkm 107) 100) (R (R ZLt Zlm 100) Zjm 107) 112
    have TPu:= R Zjs Ztq 207
    have TRu:= R Tqn Tdn 49
    have TTu:= R (R TYo ZUs 188) Zuq 209
    have TWu:= R Zzs Zwq 213
    have TXu:= R Zwr (R ZQr Ztq 208) 207
    have Tjv:= R Tst (R Tyt Zlm 112) 100
    have Tpv:= R Zjs (R (R TYo ZTs 188) Ztq 208) 207
    have Tuv:= R Tjt ZSc 90
    have Tvv:= R Tfh TNg 25
    have Tyv:= R (R TOj Zas 165) Zkq 195
    have TEv:= R TLf (R TOj (R Zqr (R Zds Zqq 201) 202) 165) 149
    have TGv:= R Tga ZMj 67
    have TIv:= R TLf (R Zrr Zsq 203) 149
    have TLv:= R Zwr (R ZTs Ztq 208) 207
    have TOv:= R (R Tvv (R TYo TLv 188) 154) TRo 59
    have TQv:= R (R ZTp TNo 122) ZMi 94
    have TRv:= R TPf Thp 93
    have TTv:= R (R TLf Znr 149) Zkq 195
    have TUv:= R Zwr Ztq 207
    have TVv:= R TYt Zio 118
    have TWv:= R TVv ZSm 110
    have Taw:= R Tln (R Tll (R ZBs (R Zls Zvq 212) 211) 170) 178
    have Tbw:= R Tga Zee 73
    have Tfw:= R Zms Zwq 213
    have Thw:= R ZRr (R (R TZo ZUs 188) Zuq 209) 210
    have Tjw:= R TYt ZZn 118
    have Tkw:= R ZUs Zuq 209
    have Tlw:= R ZRr Tkw 210
    have Tow:= R ZDs Zyq 205
    have Tqw:= R (R ZYh TLo 89) TFo 123
    have Ttw:= R Tll Txo 41
    have Tuw:= R TLf Zqr 149
    have TBw:= R (R Tga Zsd 73) Zxd 67
    have TOw:= R ZXd ZDb 68
    have TQw:= R Tgh Thf 18
    have TRw:= R TEf Thf 18
    have TTw:= R (R Tga ZOc 73) ZRc 66
    have Tcx:= R (R TPf ZLi 86) ZIi 93
    have Tfx:= R TOj (R Tca (R Zbs (R Zlq Zmq 197) 198) 129) 165
    have Tix:= R Tjl TTi 34
    have Tlx:= R Tth TNg 25
    have Tnx:= R (R TPf ZNi 86) ZJi 93
    have Ttx:= R Tjn Tvo 49
    have Txx:= R (R (R (R Tjl Ttx 41) ZAs 178) Zjs 170) Ztq 207
    have TFx:= R (R Tga ZQc 73) ZUc 66
    have TLx:= R Tmn Thf 18
    have TPx:= R TQi THg 24
    have TQx:= R ZYr Zwq 213
    have TRx:= R ZSq Zxq 215
    have Tay:= R Zxr (R Zzr (R (R (R (R (R Tqp (R Tkl Tto 41) 61) Zms 170) Zbt 190) Zwq 213) Zuq 210) 214) 209
    have Tby:= R TLf Zor 149
    have Tey:= R Tca (R Zlq (R Tby Zmq 198) 197) 129
    have Tgy:= R (R Tca Zlq 129) Zmq 197
    have Toy:= R Tst TTi 36
    have Tpy:= R Tfh Thf 18
    have Tsy:= R Tzj TTi 34
    have Tuy:= R Tzj TYa 4
    have Tzy:= R Zlr Zxq 215
    have TAy:= R ZEr Zxq 215
    have TDy:= R ZAr Zxq 215
    have TEy:= R Teh Tay 154
    have TMy:= R TOj Zbs 165
    have TOy:= R (R TPf ZHi 93) ZKi 86
    have TPy:= R Tqp Tto 61
    have TQy:= R Tjl TPy 41
    have TUy:= R ZOs Zvq 211
    have TWy:= R TRw THg 24
    have Tfz:= R ZRq TPu 208
    have Tiz:= R (R Tca Zhq 129) Ziq 193
    have Tmz:= R Zkr Zvq 211
    have Tvz:= R Twh (R (R ZPh u28 28) Tro 25) 59
    have TIz:= R Teh (R Tqp Tuo 61) 25
    have TbA:= R (R Zcn u63 63) (R TOj (R Zws (R Zas Zkq 195) 196) 165) 175
    have TgA:= R Tll TTi 34
    have TnA:= R TGf TYa 4
    have TrA:= R Tkl Tnm 46
    have TxA:= R (R TEi TNf 93) TMf 87
    have TEA:= R (R (R ZUl Tfl 105) ZBd 75) TXo 123
    have THA:= R TSj Zql 102
    have TIA:= R THA Zll 103
    have TMA:= R (R ZYh TNa 83) TMa 75
    have TZA:= R ZIh (R ZHh (R (R Tkf Tcg 86) Tqa 66) 94) 82
    have TcB:= R (R Zzn Znl 104) ZPm 110
    have TgB:= R (R Zyn Zfn 111) Zkl 104
    have TjB:= R ZBs Zvq 211
    have TlB:= R Zae (R ZYd Tpa 74) 68
    have TwB:= R TYo (R Tqp (R ZUs (R Zbt Zuq 210) 209) 190) 188
    have TxB:= R ZSs TZt 206
    have TKB:= R (R (R (R TYo (R ZOl TxB 171) 188) Tbl 41) TDl 44) TQo 59
    have TNB:= R Tca (R Zrq Zsq 203) 129
    have TSB:= R TBt (R TPs TIg 8) 56
    have TYB:= R (R TQt (R ZYh Ttg 83) 95) TUg 89
    have TaC:= R ZZd TZA 68
    have ThC:= R ZUs (R ZNs Zuq 210) 209
    have TjC:= R ZSr Zxq 215
    have TpC:= R (R Tga ZBd 73) ZFd 67
    have TrC:= R (R Zhk ZWn 116) Zsl 104
    have TyC:= R ZXq Zxq 215
    have TAC:= R TPi Tlw 160
    have TBC:= R TYo TAC 188
    have TCC:= R TBt TFp 56
    have THC:= R (R Tkf Tdg 86) Tta 66
    have TKC:= R (R (R Tpu ZJj 99) Zfn 111) Zim 108
    have TMC:= R (R (R Twh Txi 31) TUo 59) Zmd 11
    have TWC:= R TTg Zvr 153
    have TcD:= R TOj Zes 165
    have TgD:= R Tyo ZRs 185
    have ThD:= R Tfp ZZs 189
    have TjD:= R (R Zni ZFr 157) Zyq 205
    have TkD:= R (R Zwm Zps 173) Zyq 205
    have ToD:= R (R Tyo ZQs 185) Ztq 207
    have TpD:= R ZWq Zxq 215
    have TqD:= R ZJq Zxq 215
    have TrD:= R (R ZMg Ztr 151) Zxq 215
    have TsD:= R Zbr Ziq 193
    have TuD:= R (R TLf Zmr 149) Ziq 193
    have TvD:= R (R TOj ZZr 165) Ziq 193
    have TxD:= R (R Tca Zjq 129) Zkq 195
    have TyD:= R ZBq Zmq 197
    have TzD:= R ZLq Zmq 197
    have TAD:= R Zdr Zmq 197
    have TBD:= R ZUr Zmq 197
    have TCD:= R (R TTg Zur 153) Zmq 197
    have TDD:= R (R Tca Znq 129) Zoq 199
    have TLD:= R Zhs Zqq 201
    have TND:= R (R Tca Zpq 129) Zqq 201
    have TOD:= R (R TOj Zds 165) Zqq 201
    have TRD:= R Zgr Zsq 203
    have TSD:= R ZDq Zsq 203
    have TTD:= R ZNq Zsq 203
    have TXD:= R (R Tfh (R Tkn Two 49) 25) Thf 18
    have TYD:= R TQi Thw 160
    have TfE:= R (R (R (R Tdh (R Tln Two 49) 25) Thf 18) TWt 178) TUv 154
    have TgE:= R Tuh Zmd 11
    have TtE:= R Tkn (R Tln (R (R TEv TYj 38) TTf 22) 34) 54
    have TuE:= R Tnt Txi 27
    have TwE:= R (R (R TPi Thw 160) TIg 24) TFp 64
    have TyE:= R TCt TDp 62
    have TAE:= R (R TRt TDl 44) TQo 59
    have TBE:= R ZRp (R TOn (R ZTp Tfg 94) 86) 118
    have TOE:= R (R Tfx Tcl 45) Tdl 9
    have TQE:= R TBj Zdl 40
    have TYE:= R Tnl (R Tjl (R (R (R TMt (R Tln ZAf 18) 82) Tvo 49) Zzc 74) 41) 10
    have ThF:= R (R TYE TWt 178) TPu 170
    have TnF:= R (R Tey Trf 3) Tof 23
    have TBF:= R (R TcD Zcl 38) ZZk 39
    have TCF:= R TGd (R u1 Zsc 1) 9
    have TEF:= R TRu Tqf 19
    have TJF:= R (R (R (R (R Zzm ZOm 110) Zge 77) Tel 105) Zin 111) Tgp 125
    have TOF:= R (R (R (R (R Zyc ZAd 75) Tfl 105) TWg 89) Zee 77) ZQc 74
    have TRF:= R ZPq TDD 200
    have TSF:= R Zqd TRF 139
    have TaG:= R (R (R Tsd (R Trd (R TGf (R (R (R TSF TCa 3) Tec 9) Tlc 2) 19) 11) 10) TRx 140) Tzy 148
    have TgG:= R (R (R (R Tsd (R Tkl (R (R TOE TPa 3) TSa 2) 41) 4) Tjc 10) Tjm 46) THl 44
    have TIG:= R (R Tpd Tec 10) ZZc 11
    have TNG:= R Tuh TRg 25
    have TOG:= R TNG ZZc 11
    have TWG:= R ZVs Tmz 212
    have TaH:= R Tjw ZAm 110
    have TdH:= R (R Zpn ZVm 47) Tem 46
    have TeH:= R Tpd ZYc 11
    have TfH:= R TeH Tec 10
    have TNI:= R ZGi (R ZKr TAu 200) 158
    have TQI:= R Trn Tqf 19
    have TRI:= R TQI Tdn 49
    have TSI:= R TSj ZJj 103
    have TYI:= R Tbp (R ZXs (R TQi TjC 160) 216) 188
    have TkJ:= R (R Trd Zbd 11) TPa 4
    have TUJ:= R (R (R (R (R Tbp (R ZVs (R (R ZXs (R ZTs (R ZWs (R (R (R TCt (R (R (R (R (R (R (R (R (R Tkn (R Top Tso 61) 49) Tdu 190) TWt 178) Tim 46) TDn 54) (R (R (R Tdo (R TPi (R (R Tsp (R Top (R Zrn (R (R (R TBF TIv 204) TLh 29) Tcp 45) 40) 61) 30) Tog 23) 31) 55) Tff 22) TDn 54) 18) Tdu 190) Tim 46) TPe 16) 62) TjC 160) TWu 176) 214) 208) 216) TUy 184) 212) 188) TEp 64) THl 44) THg 24) (R (R (R (R (R (R (R Tbp (R ZXs (R ZTs (R ZWs (R ZVs (R (R (R (R (R (R (R (R (R (R Zrn (R Tfo TaH 54) 46) (R (R (R (R (R (R (R (R TaG (R (R (R (R (R TPs (R Tbt (R Tnt (R Tft (R TPi (R (R (R (R (R (R (R Zmc (R Zlc (R (R (R (R (R (R ZJh (R (R (R ZVp (R Tga (R (R TSj ZUb 103) Tgp 109) 67) 125) ZQc 73) ZGe 110) 74) (R (R (R TPf (R Tga ZTb 67) 87) TWg 73) (R u121 Zsh 121) 93) 89) TOn 118) ZMb 86) ZNb 102) ZKb 66) 71) 70) (R (R (R THf (R Zmc Zlb 68) 4) THC 70) ZAf 18) 82) TNo 122) (R (R (R (R (R TYt (R ZTp (R TRv (R u85 Zyg 85) 86) 125) 118) (R ZJh (R (R Tkl Zzc 10) ZAm 46) 74) 110) (R TMg TYf 86) 82) TNo 122) (R Twt (R (R (R Zai Tqg 83) ZEd 75) TXo 123) 107) 87) 88) ZQi 95) TUg 89) Zqf 80) 31) 79) 91) 78) 72) TOE 41) TPa 3) TSa 2) Zlb 68) 4) (R (R (R (R (R (R TMy (R TBF (R (R (R Tsd (R Trd (R TaG (R (R (R TNB Zbd 3) Tec 9) Tlc 2) 15) 11) 10) TRx 140) (R (R (R Tgy TfH 9) TPa 3) TSa 2) 4) 204) 198) TdH 45) THl 44) TRx 140) ZZk 39) Zcl 38) 15) TgG 14) (R (R (R (R (R (R (R (R (R (R (R (R (R (R TBF (R (R (R (R Tkl (R TPs (R Tbt (R Tft (R (R (R TMt (R ZHh (R (R (R ZKe (R ZSp (R (R TOn Teg 86) ZSm 102) 118) 110) TJo 125) THC 70) 89) 82) Zqf 80) Zzc 74) 79) 78) 72) 10) TdH 15) Tcl 41) Tem 46) 45) (R (R (R Tsd (R Trd (R (R (R TNB Zed 3) Tec 9) Tlc 2) 11) 10) (R (R TNB TPa 3) TSa 2) 4) TIG 9) 204) TgG 14) TGh 92) ZLh 91) ZHd 76) TNo 122) THl 44) TJp 128) Zln 112) Zxo 120) Zgl 8) ZZk 39) Zcl 38) 27) Zcl 38) ZZk 39) Zgl 8) ZWk 104) 40) TPe 16) TJp 128) TUy 184) TWu 176) TPu 170) Tzy 148) TRx 140) TjC 160) 212) 214) 208) 216) 188) TEp 64) Zln 112) Zxo 120) THl 44) (R (R (R (R TYI THl 44) Zri 30) TEp 64) TPe 16) 94) THg 24) 126
    have TXJ:= R Tqp Tdp 61
    have TYJ:= R TXJ Zwi 30
    have TsK:= R Zrn (R Zpn (R (R (R TKn (R ZGs (R ZHs (R TvD (R (R (R Zhl (R Tkl (R Tjl (R (R (R (R (R Trd (R TFf (R Tiz TCa 3) 19) 11) Tin 18) Tec 9) Tlc 2) TVa 4) 34) 10) 8) Tcl 41) TLD 168) 45) 202) 194) 182) Tkk 39) TWj 38) 47) 40
    have TEK:= R (R (R Tbp (R ZWs (R (R ZTs (R (R ZXs (R (R (R (R TsK TPe 16) TTf 22) TRx 140) Tzy 148) 216) TPu 170) 208) TWu 176) 214) 188) THl 44) ZSj 36
    have TFK:= R Zfs Tyv 196
    have TGK:= R Zhl TGg 8
    have TKK:= R TMt (R ZJh (R TGh TUg 91) 89) 92
    have TPK:= R (R (R (R Trd (R TFf TCa 19) 11) TPa 4) TRx 140) Tzy 148
    have TOL:= R (R TKn ZGs 182) TvD 194
    have TmM:= R TOL TTf 22
    have ToM:= R TKn TTf 22
    have TqM:= R ZWr TNB 204
    have TxM:= R (R Tsp TSf 30) TJn 54
    have TzM:= R (R Txx TVi 34) TIn 54
    have TJM:= R TXJ TXh 30
    have TdN:= R TKK ZAf 82
    have TlN:= R (R TRu Thg 19) Tjg 55
    have TnN:= R (R Tsd Tlc 10) TSa 4
    have TsN:= R (R (R Tap (R Tkn (R ZVs TjB 212) 178) 188) Tdn 49) TPo 59
    have TvN:= R Tkl (R Tnl (R TOE TVi 38) 34) 41
    have TwN:= R Tfx Tec 9
    have TEN:= R (R (R Tbp (R ZWs (R (R (R Zpn TPe 16) (R (R (R (R (R (R Tbp (R ZTs (R ZXs (R (R (R (R ZWs (R (R (R Txx Toy 34) (R Zrn (R Zpn (R (R (R (R (R TOL TWj 38) TTf 22) (R TsK (R Tix Tcl 41) 36) 45) TTf 22) Tkk 39) 47) 40) 54) TWu 176) 214) TPu 170) Tzy 148) TRx 140) 216) 208) 188) THl 44) TPe 16) (R TCt (R (R Tbp (R ZTs (R (R (R Txx (R (R (R ZWs (R (R ZXs (R (R (R Zrn (R Zpn (R (R (R Tbt TgG 14) (R (R Tbp (R ZWs (R (R (R (R Zrn (R Zpn (R (R (R ZTs (R (R Txx (R (R (R (R (R ZXs (R (R (R (R TGK TFK 168) (R (R Tkl (R (R (R TKK (R (R (R (R TGK Zis 168) TNB 204) TPK 3) ZAf 18) 82) Tec 9) Zzc 74) 10) Tcl 41) 45) ZMi 94) ZHd 76) 216) TPu 170) ZSj 36) TVi 38) TXi 2) 34) TEK 54) 208) TNo 122) Tkk 39) 47) 40) TPe 16) TUJ 56) TWu 176) 214) 188) THl 44) 78) Tkk 39) 47) 40) TPe 16) TRx 140) 216) TWu 176) 214) TPu 170) TVi 38) 34) TEK 54) TUJ 56) 208) 188) THl 44) 126) 100) TUJ 56) (R (R (R (R (R Tbp (R ZTs (R (R ZWs (R (R (R (R (R (R (R Zrn (R (R (R (R TbA (R (R Tqp (R TbA Tcp 45) 61) (R (R (R Tjl (R Tuw (R (R Zhl TLD 168) TTi 36) 202) 34) TXh 29) Tcl 41) 30) 45) Tkk 39) (R TEv TdH 45) 15) Tkk 39) 40) TJM 29) TAg 23) TPu 170) TxM 22) Tdu 190) TWu 176) 214) TzM 38) 208) 188) THl 44) TGg 8) TPe 16) TUJ 56) 62) 47) TWu 176) 214) 188) THl 44) TGp 64
    have TFN:= R (R Trn TDa 35) TCa 19
    have TGN:= R ZXs TRx 216
    have TIN:= R (R Tmn Tma 34) Tif 18
    have TON:= R (R Tmn TZj 54) TXj 34
    have TcO:= R (R TcD Thm 38) Tem 45
    have TdO:= R Tbp TGN 188
    have TeO:= R (R ZJh (R ZTp TJo 125) 89) TNo 122
    have TYO:= R (R Tbp (R ZTs (R (R (R ZXs (R (R (R (R Trd (R Tpd (R (R (R Tmn (R ToM (R (R ZGs (R ZIs (R Tiz (R (R TFf TSa 4) (R (R (R Tsd (R Trd (R TNB TRb 9) 11) 10) Tif 2) TDf 4) 18) 2) 204) 194) Tec 9) 182) 54) Til 34) TCf 19) 10) 4) TRx 140) Tzy 148) TPK 3) 216) TON 38) TWt 178) 208) 188) THl 44
    have TaP:= R Tuf TsN 51
    have TrP:= R TBt (R Tst (R Tzt (R TPs (R (R (R Zfk Zul 104) ZLj 99) ZWn 116) 72) 115) 100) 120
    have TtP:= R Tll (R TrP Zoj 98) 34
    have TuP:= R (R Trn Tdn 49) TPo 59
    have TRR:= R (R Txu Tgn 49) ZHp 61
    have TSR:= R Tpp (R Tjn Tso 49) 61
    have TWR:= R TEN (R (R (R (R Tbp (R ZTs (R (R ZXs (R (R (R (R (R TEN (R (R (R (R (R (R Tbp (R ZTs (R (R ZXs (R (R (R (R (R TEN (R (R (R (R (R (R (R (R (R (R TYO (R (R Tbp (R ZTs (R (R (R ZXs (R (R ZWs (R (R ZSs (R (R (R (R (R (R (R (R (R TFf (R Tsd (R (R (R (R (R (R TaP ToM 54) Zcr 147) ZIs 182) TxD 196) TNB 204) TRb 9) 10) 19) (R (R (R (R (R (R (R Zqn (R (R Zhl (R Zfs (R Tyv Tem 45) 196) 168) TON 38) 40) (R (R (R TbA (R TcD (R (R TNB TeH 9) TwN 10) 204) 15) TUl 45) TON 38) 47) (R (R Zqn (R (R (R (R (R TSF (R (R (R Tby (R (R TOi (R ZRe TKh 13) 30) Tvi 31) 29) Tgy 198) TkJ 3) 15) (R TtP TXb 41) 9) TuP 51) (R u37 ZJk 37) 7) Tjk 35) 40) (R (R Tbp (R ZSs (R (R ZTs (R (R (R (R TSF (R (R TtP TuP 51) TXb 41) 9) Tnk 35) ZYm 15) TPu 170) 208) Tow 179) 206) 188) TGp 64) 47) 39) ZJd 10) TCf 19) TYa 36) Zlb 68) 4) TDg 22) TjC 160) TRx 140) Tzy 148) TyC 143) TPu 170) Tow 179) 206) TWu 176) 214) TPK 3) 216) TON 38) TWt 178) 208) 188) THl 44) 11) TAg 23) TGg 8) TPe 16) TGp 64) (R (R (R TFf (R Tmn (R Tln (R ToM (R (R ZGs (R Tuf TsD 147) 194) Tdn 51) 182) 49) 54) 19) (R (R Tsd Tma 10) TSa 4) 34) TSa 4) 2) TON 38) TPK 3) (R (R (R (R Tbp (R ZXs (R (R (R Tsd (R (R TEN (R Tnt (R (R (R TCt (R (R (R ZJh (R Tbt ZMi 78) 94) TNo 122) Tjm 14) 126) Zzc 74) TUg 89) 91) 46) ZAf 82) 10) TDf 4) TRx 140) 216) 188) TGp 64) TPe 16) THl 44) 18) TUJ 56) 46) TPe 16) TAg 23) TRx 140) Tzy 148) 216) TWt 178) 208) 188) TGp 64) THl 44) (R (R (R (R (R (R TYO (R (R (R (R (R (R (R (R (R (R Tmn (R Tkn (R (R Tuw (R (R Tth (R (R Tsd Til 10) TCf 4) 19) Tui 31) 29) Two 25) 49) 34) ToM 54) ZIs 182) TND 202) TNB 204) TAg 23) TDg 22) TON 38) TnN 2) ZZc 9) 11) TPK 3) (R (R (R (R (R (R Trd (R Tsd (R (R (R (R (R TMt (R (R TOi (R Tby Tui 29) 31) Zri 30) 94) Tgy 198) Zzc 74) Zed 3) ZZc 9) 10) 11) Tif 2) TDf 4) ZAf 82) TAg 23) TDg 22) 18) TGh 92) TRo 59) ZLh 91) 27) ZHd 76) TUJ 56) 46) TPe 16) TjC 160) TAy 155) TRx 140) 216) TWt 178) 208) 188) TGp 64) THl 44) Tim 62) 46
    have TXR:= R (R Trd Zed 11) TPa 4
    have TlS:= R (R THf TSa 4) Tif 18
    have TmS:= R TRu TPo 59
    have TdU:= R (R (R (R (R (R Tbp (R ZXs (R ZTs (R (R (R (R (R TQi (R TPi (R (R (R (R (R (R (R (R (R (R (R (R Tbp (R ZXs (R (R (R (R TQi (R TPi (R (R ZSs (R (R ZTs (R (R (R (R (R (R (R (R Tbp (R ZXs (R (R (R (R ZTs (R (R (R (R TNI (R (R (R TEf (R Tmn (R (R (R Tpd (R (R Tuf (R Zcr (R TxD (R TAi ZYc 15) 9) 196) 147) TPK 3) 11) Til 10) TsN 51) 34) 19) TWf 54) Tff 18) 22) (R (R ZNr (R ZOr (R TTv (R (R (R (R TEf (R TaP TPK 3) 19) TWf 54) Tff 18) Tsu 147) 22) 200) 196) Tzy 148) 159) TRx 140) TWt 178) 208) TIh 29) TlS 2) Tzy 148) 216) 188) THl 44) Tim 62) Tjm 14) Zxh 26) (R (R (R (R (R ZGi (R TaG (R (R ZHr (R (R (R (R (R Tiz (R (R TtP Tdl 41) Tec 10) 9) TVa 8) TPa 3) TYa 36) Zlb 68) 194) TmS 51) 4) 158) Tkg 19) Tyi 15) Tog 55) TIf 22) 23) Zxh 26) TPu 170) 208) Tow 179) 206) TIh 29) 31) 30) TjC 160) TlS 2) Tzy 148) 216) 188) TGp 64) THl 44) Tim 62) Tjm 14) TWR 24) TUJ 56) (R (R (R (R (R ZGi (R (R (R TEf (R Tmn (R (R Tpd Til 10) ZOh 11) 34) 19) TWf 54) Tff 18) 22) ZKr 158) TDD 200) TXR 3) TIG 9) 27) Tjm 14) Tim 62) TlS 2) TIh 29) 31) 30) TWt 178) Tzy 148) TRx 140) TjC 160) 208) 216) 188) TGp 64) Zxh 26) THl 44) TWR 24) TPe 16
    have TfU:= R TYI TGp 64
    have TtU:= R (R (R TvN (R Zhl (R (R Zgs Tgy 198) Tec 9) 168) 10) TVa 8) TPa 3
    have TvU:= R (R Txx TWj 54) TUj 34
    have TBW:= R (R Tuw TDg 22) TAg 23
    have TFW:= R TEF TRo 59
    have TLW:= R (R (R ZUl ZFd 75) ZMj 99) TXo 123
    have TQW:= R Tjl Tcl 41
    have TTW:= R TBW TND 202
    have TaX:= R (R (R (R TEF (R Trn Tok 35) 55) Tdn 49) TTo 59) Tqf 19
    have TdX:= R Zhk ZLj 99
    have ThX:= R (R (R Tgy TnN 2) TfH 9) TkJ 3
    have TkX:= R (R Tjl Tem 46) Tcl 41
    have TsX:= R Zhk (R Zdk (R u65 ZOa 65) 98) 68
    have TEX:= R (R Tpu ZFd 75) ZMj 99
    have TTX:= R (R Tpn (R TmS (R Tjj TEa 3) 19) 35) TTn 55
    have TmY:= R Zrn (R Zys (R Tbp Tkw 188) 210) 176
    have TwY:= R (R Zod ZPq 139) TDD 200
    have TAY:= R Zyn Zjl 104
    have TEY:= R ZYe (R ZXe (R TEb (R u85 ZSg 85) 87) 71) 95
    have TXY:= R (R ZYh ZUf 83) TWo 123
    have TiZ:= R TAE Zmd 11
    have TjZ:= R Zrn (R Zys TTu 210) 176
    have TlZ:= R ZYd (R Zbe TGa 68) 75
    have TpZ:= R (R TEv Zdo 38) Zeo 22
    have TvZ:= R TRt TSo 59
    have TzZ:= R (R TNB Zfd 3) Zad 9
    have TFZ:= R (R Tnl TTi 34) TFl 44
    have TGZ:= R Tkn Tdn 49
    have TLZ:= R (R Tkl (R u37 Zum 37) 41) TUl 46
    have TQZ:= R (R Zun Zim 108) Zsl 104
    have TTZ:= R (R TSj Zjl 103) Znl 102
    have TVZ:= R Tap TRo 59
    have TYZ:= R (R ZUl ZLj 99) TVo 123
    have TZZ:= R Tap TKl 44
    have Taab:= R (R Zdk TZi 98) TsX 66
    have Thab:= R (R ZKe (R ZXd Toa 68) 70) ZRc 74
    have Tnab:= R TPi TGg 24
    have Tpab:= R ZRl (R ZTl TMa 75) 99
    have Tqab:= R Tpu ZPj 99
    have Ttab:= R (R TPi TKe 16) Txi 31
    have Tyab:= R (R (R (R Zci u96 96) u84 84) u124 124) Zxh 90
    have TEab:= R TQi (R ZRr TTu 210) 160
    have TFab:= R Tqab Zxd 75
    have TMab:= R Teo THg 24
    have TPab:= R Tsd TdO 140
    have TXab:= R Zai ZQi 95
    have TYab:= R ZTl Tel 105
    have Tbbb:= R Zae Zzb 68
    have Tcbb:= R Tbbb Zwd 75
    have Tebb:= R Zai TXo 123
    have Tgbb:= R TSj Zio 102
    have Tybb:= R (R Tpu (R ZTl (R (R Tga Tfl 73) ZQj 67) 105) 99) TVo 123
    have TGbb:= R (R TcD TUl 45) TZj 38
    have TMbb:= R (R TNB Tpc 2) Tgc 9
    have TNbb:= R (R (R (R TQy Zat 190) Zjs 170) Ztq 207) Tim 46
    have TPbb:= R (R (R (R Zzm Tgp 125) Zdn 111) Tel 105) ZMm 110
    have TQbb:= R (R Zne u69 69) TTh 93
    have TSbb:= R (R Zpn TBl 44) TGp 64
    have TUbb:= R ZXe TQbb 77
    have TZbb:= R (R Tpu Zjm 108) Zyd 75
    have Tjcb:= R Tkj Tjk 39
    have Tmcb:= R Tpd (R Tap TGN 188) 140
    have Tscb:= R Tmcb TKl 44
    have Ttcb:= R TOi (R Tbp Tlw 188) 160
    have Tucb:= R Tsd TGN 140
    have Tvcb:= R TYo Tucb 188
    have TDcb:= R (R Zzn Zsl 104) Zlm 108
    have TIcb:= R TaH Zri 94
    have TKcb:= R Tap TPo 59
    have TPcb:= R (R TSj ZMm 109) ZPm 102
    have TUcb:= R (R (R (R Tpu ZMj 99) ZDd 75) Zgn 111) Zim 108
    have TVcb:= R (R (R TYZ Tfl 105) Zsd 75) Zkm 108
    have TXcb:= R (R Tap TDl 44) TQo 59
    have TYcb:= R (R TgE Txi 31) TUo 59
    have TZcb:= R (R (R (R (R TTt TVi 34) TIn 54) TPu 170) Tdu 190) Tlm 46
    have Tadb:= R (R (R TPi Tyi 31) TBg 24) TJe 16
    have Tbdb:= R (R ZPl Zgd 11) TUo 59
    have Tcdb:= R (R (R TZo (R Teh TLv 154) 188) TNg 25) TRo 59
    have Tddb:= R (R (R (R TYo (R Tkl (R ZTs TPu 208) 170) 188) Tbl 41) TDl 44) TQo 59
    have Tedb:= R (R TYt (R ZTp (R (R ZGh (R ZHh (R (R Tkf Teg 86) Tua 66) 74) 82) TJo 89) 125) 118) TNo 122
    have Thdb:= R (R (R ZXs (R ZSs (R (R (R Tvh (R ZPl TEa 35) 19) TZt 171) TAy 155) 206) 216) Znd 11) TUo 59
    have Tidb:= R (R TEt Thw 160) TRo 59
    have Tldb:= R (R (R TBj TTi 34) TYa 4) TJl 44
    have Tmdb:= R TzM Tlm 46
    have Tndb:= R TvU TVj 46
    have Todb:= R (R (R (R ZPl (R TYo TxB 188) 171) Tbl 41) TQo 59) TDl 44
    have Tqdb:= R (R Tln Thf 18) Tdn 49
    have Trdb:= R (R TND ZAc 9) ZEc 2
    have Tyeb:= R (R (R (R (R (R (R (R (R (R (R (R (R (R (R Tlx (R Tvh (R TEf (R Tfh (R Tdh (R (R (R (R Tey TFN 3) TRb 9) TIh 29) Tig 23) 30) 10) 24) 11) 31) TDy 154) Tzy 148) TAy 155) TNg 25) TTo 59) Tqf 19) (R TEf (R Tdh TSf 30) 24) 22) TDy 154) Tzy 148) TNg 25) Tqf 19) (R Tfh Tia 10) 2) TDy 154) TNg 25
    have TIfb:= R (R TQv ZOm 110) Tgp 125
    have TUfb:= R Tqd Zgd 11
    have Tcgb:= R TvZ (R ZNl (R (R Tfx ZDj 39) Zad 9) 35) 11
    have Tegb:= R (R TEm Zws 175) Tyv 196
    have Tjgb:= R (R Tvh TRg 25) Zjd 11
    have Tkgb:= R TUn Tmg 23
    have Tmgb:= R (R ZNc ZKq 138) Tiz 194
    have Tvgb:= R TAE (R TXcb TxB 188) 171
    have Twgb:= R Tnt TRo 27
    have Tzgb:= R (R (R Tmgb Znd 3) Zjd 9) Zgd 12
    have TAgb:= R ZVp ZRm 110
    have TCgb:= R (R Teo Tmg 55) Thg 24
    have TMgb:= R Tuh (R Tth (R Zpd TCa 3) 19) 11
    have TSgb:= R (R Tkj ZWr 163) TNB 204
    have Tzhb:= R Zqn (R Zpn TVj 46) 40
    have TGhb:= R (R (R Tqdb (R Tkn (R TKn TYj 38) 54) 34) Tdn 49) Thf 18
    have TUhb:= R TOi (R TQi (R TBW Tui 29) 24) 31
    have Tdib:= R (R (R ZTl ZBd 75) TXo 123) Tfl 105
    have Teib:= R Tpy TNg 25
    have Tfib:= R Tbp TGp 64
    have Tgib:= R (R ZRp TDo 122) TJo 125
    have Thib:= R Tzt TPo 51
    have Tkib:= R TYB Zbi 92
    have Tmib:= R (R ZXd (R (R Tpu TIa 99) TGa 75) 68) Zxd 75
    have Tnib:= R TRt TEl 44
    have Tsib:= R TOw Zkm 108
    have Ttib:= R Tmgb TRb 9
    have Tvib:= R (R TMy ZUm 45) ZWm 39
    have Tyib:= R (R Teh Toc 10) Tbi 30
    have TAib:= R TMy (R Tkj TBD 163) 198
    have TDib:= R TVZ (R ZXs (R TEf Tzy 148) 216) 188
    have TJib:= R TGf Tqf 19
    have TOib:= R (R Zae THa 68) (R u65 Zib 65) 75
    have TPib:= R Zyc (R (R TEi Zhe 93) Zee 79) 77
    have TWib:= R Zwb (R Zzq Tiz 194) 132
    have Tpjb:= R Tuj TNa 67
    have TAjb:= R (R TQW Tfm 46) TTi 34
    have TCjb:= R (R THf TDg 24) Tff 18
    have TEjb:= R Tqd Tec 10
    have TFjb:= R TEjb Zad 11
    have THjb:= R (R Tln TXi 34) Tif 18
    have TJjb:= R (R TuP ZFj 35) Trf 19
    have TLjb:= R (R Zvn Zgn 111) Zim 108
    have TNjb:= R Tby (R Tgy Tpf 3) 198
    have TXjb:= R (R (R (R Tvh (R Tbdb Txo 41) 25) TAa 19) TBa 35) Zgd 11
    have Tpkb:= R (R Tln Tvo 49) TTi 34
    have Tqkb:= R (R Zyc Zee 77) TYg 89
    have Trkb:= R Tnab TQe 16
    have Twkb:= R Teo Tok 55
    have TFkb:= R (R Tnib (R ZNl (R (R (R (R (R (R Tkj Twkb 39) Tjcb 40) ZTr 163) TxD 196) Zfd 3) Zad 9) 35) 11) Tbl 41
    have TIkb:= R TGf TEa 19
    have TKkb:= R Tkj (R TIkb TBa 4) 3
    have TPkb:= R (R TcD (R (R (R ZPl TKkb 35) TzZ 11) ZTr 163) 204) Tyv 196
    have TRkb:= R (R Teo Tkk 40) Tqk 55
    have TGlb:= R (R (R (R ZPl (R TKkb ZWr 163) 35) TNB 204) ZJd 11) TPa 3
    have Tqmb:= R Ttib TDa 3
    have Tymb:= R TXcb (R ZSs (R (R (R (R (R Tvgb (R ZNl Tqmb 35) 11) TQo 59) Tbl 41) TDl 44) TZt 171) 206) 188
    have TKmb:= R (R THf Tif 18) Tia 4
    have TRmb:= R (R Tkl (R Tll (R (R TFkb (R (R TPkb TRkb 39) TLZ 45) 47) TXj 38) 34) 46) Tbl 41
    have TEnb:= R TBC (R TNi Zte 30) 16
    have TFnb:= R ZPl Tnk 35
    have THnb:= R (R (R Tmcb Zdd 11) THe 16) TQo 59
    have TJnb:= R (R TXcb (R ZTs (R (R (R (R Tll (R ZVs (R (R (R (R ZXs (R (R ZSs (R (R (R TUs TRmb 12) TXi 2) TZt 171) 206) Tzy 148) 216) TQo 59) THg 24) TUy 184) 212) 34) TDl 44) Tbl 41) TPu 170) 208) 188) ZKn 51
    have TPnb:= R (R TBt (R (R (R Tnt (R TBt (R (R (R (R TXcb (R ZTs (R (R (R Tll (R (R (R TXcb (R ZXs (R (R ZVs (R (R ZTs (R (R (R (R Tkl (R Tll (R (R ZSs (R (R (R (R (R TXcb (R ZVs (R (R ZSs (R (R (R (R TUs TFkb 12) TQo 59) TDl 44) TZt 171) 206) TUy 184) 212) 188) (R (R (R TUs TPkb 12) TRkb 39) TLZ 45) 47) TQo 59) Tzy 148) TZt 171) 206) TXj 38) 34) 46) TDl 44) Tbl 41) TPu 170) 208) TUy 184) 212) THg 24) 216) 188) ZSj 36) TXi 2) 34) Tbl 41) TPu 170) 208) 188) TDl 44) (R (R TUs (R (R (R TXcb (R ZVs (R (R ZSs (R (R ZXs (R (R (R (R (R (R (R (R TFkb (R (R (R (R (R (R TGf (R THf (R (R (R Zai (R (R TBC (R TNi (R (R (R ZPl (R ZJh (R (R ZVn TBo 113) Zxj 99) 122) 35) Zri 94) ZId 11) 30) 16) ZQi 31) 95) ZAf 82) ZIf 83) 18) 19) TQo 59) TWo 123) TUg 89) TGlb 4) TRkb 39) 47) Tec 9) TlS 2) TQo 59) Tbl 41) TDl 44) TjC 160) Tzy 148) 216) TZt 171) 206) TUy 184) 212) 188) ZKn 51) THg 24) 12) ZSj 36) 10) ZKn 51) 56) 91) (R TJnb Zzc 10) 74) ZSj 36) 56) TCC 64
    have Tppb:= R (R TPnb (R (R (R (R TXcb (R ZXs (R (R (R (R (R (R ZUt (R Zqt (R ZJt (R (R Zai (R (R (R Zxt (R (R (R (R Tmcb (R TBC (R TOi (R (R (R TTW TWh 29) Zfd 3) Zad 9) 30) 24) 11) TnN 2) TLe 16) Tjc 10) 14) (R (R (R (R TBC (R TSB (R (R (R Zlc (R TYn (R u101 ZUk 101) 103) 71) Zxf 80) Ztl 104) 72) 24) (R (R (R (R ZBt (R Zkt (R (R (R Zmc (R TPf ZMb 86) 70) Ztl 104) ZYi 93) 72) 79) TOe 8) THe 15) Zcf 80) 16) ZQi 31) (R u85 ZTg 85) 87) 78) ZQi 31) 95) TUg 89) 91) 12) 112) (R Tnt (R (R (R (R Zai (R (R (R TXcb (R ZVs (R (R (R Teo (R TJnb (R (R (R (R TBC (R TUs (R TXcb (R ZSs (R (R ZXs (R (R (R (R (R (R (R (R (R TGf (R ZPl (R (R Tjcb TqM 163) TEa 3) 35) 19) ZId 11) Tec 9) Tlc 2) ZLd 4) TQo 59) Tbl 41) TDl 44) Tzy 148) 216) TZt 171) 206) 188) 12) 16) TDl 44) TQo 59) THg 24) 10) 40) THg 24) TUy 184) 212) 188) ZKn 51) ZQi 31) 95) TUg 89) ZSj 36) Zmo 55) 91) 56) TQo 59) TDl 44) TjC 160) TRx 140) 216) 188) TCC 64) ZQn 123) ZRn 83) 119) ZWn 120
    have TBpb:= R (R (R Tbdb (R (R (R Tnib (R (R TKkb (R (R ZTr (R TGf (R TxD Tpf 3) 19) 196) TGlb 4) 163) Tnk 39) 47) Tec 9) Tlc 2) 35) Zgd 11) Tbl 41
    have TMpb:= R TMt TOy 94
    have Tyrb:= R (R (R (R (R TBC (R TYD (R TGf (R THf (R (R (R (R Tuw TUf 22) TIh 29) Tkg 23) TND 202) 18) 19) 30) 31) Zfd 3) ZJd 4) ZId 16) TQo 59
    have TBrb:= R (R TNB (R ZPl ZFj 35) 3) TzZ 11
    have TNrb:= R TWC (R (R TNi TJh 30) TMh 31) 29
    have TAsb:= R (R (R (R (R TXcb (R ZSs (R (R ZXs (R (R (R (R (R (R (R (R (R Txu (R (R (R TXcb (R ZSs (R (R ZTs (R (R (R ZXs (R (R (R (R (R (R Tnib (R ZPl (R (R (R TMy (R (R Tjl (R Tjn TGbb 54) 46) TVi 34) 38) TYl 45) Tnk 39) 35) 47) Tyrb 11) TQo 59) Tbl 41) TDl 44) Tzy 148) 216) TPu 170) TWt 178) 208) TZt 171) 206) 188) Tlc 2) Tec 9) 61) TNrb 25) Tgy 198) TND 202) TBrb 204) TQo 59) Tbl 41) TDl 44) TjC 160) 216) TZt 171) 206) 188) Tlc 2) Tec 9) (R TXcb (R ZXs (R (R (R (R TGf (R Todb Tza 11) 4) ZFj 35) Trf 19) Tzy 148) 216) 188) 3) Tdn 49
    have TQsb:= R (R Tjl (R Tjn TZj 54) 46) TVi 34
    have TYsb:= R (R (R (R TvZ (R (R (R TGf (R TnF (R (R (R (R (R (R (R (R Tcgb (R (R (R Tjn (R Txu (R (R TkD (R u21 Zmi 21) 13) Til 46) 25) 34) Tep 61) TKn 54) 45) Tdn 49) ZIs 182) TBrb 204) Tlc 2) Tec 9) TZt 171) Tbl 41) 29) 19) TCjb 22) ZJd 4) 11) TZt 171) Tlc 2) Tec 9
    have Tdub:= R (R (R (R (R TsN (R (R TRu (R TuP (R TTn Tok 39) 35) 55) TAf 19) 18) ToM 54) ZMs 183) ZIs 182) TlN 23
    have Tfub:= R (R Tdub TBrb 204) TQo 59
    have Tsub:= R (R (R TXcb (R ZTs (R (R (R (R (R (R (R ZSs (R (R Tfub TZt 171) Tow 179) 206) Tlc 2) Tec 9) TQsb 38) Tdn 49) TWt 178) TPu 170) 208) 188) TDl 44) Tbl 41
    have TLub:= R (R (R (R (R (R (R (R (R (R (R Tuw (R TJM (R (R (R Tln (R TMy (R Tcgb (R (R TRu Tqk 55) TAf 19) 47) 39) 18) Tfm 45) Til 34) 46) 29) Tbl 41) TDg 22) TAg 23) Tdn 49) TND 202) Tgy 198) Tlc 2) Tec 9) TZt 171) Tow 179
    have Tbvb:= R (R (R TeO ZMi 94) ZRm 110) Zeq 128
    have Trvb:= R (R (R (R (R (R (R Tuw (R (R TJM (R (R Txu (R (R (R TMy (R TOi (R (R Tnib TFnb 47) ZId 11) 16) 39) TMh 31) Tfm 45) 25) TXh 30) 46) Tdp 61) 29) Tgy 198) TND 202) Tbl 41) TZt 171) Tlc 2) Tec 9
    have Tzvb:= R (R (R Zxn (R TyE (R (R (R Tft (R TSj Zhn 103) 79) TWv 102) ZMi 94) 126) 111) Zsl 104) ZXp 128
    have Txwb:= R (R (R (R (R (R ZLm (R Txu TVl 61) 45) TNrb 25) Zus 174) TND 202) TBrb 204) TZt 171
    have Tywb:= R ZLm (R Zss (R (R TOj Zcs 165) Zoq 199) 200) 174
    have Taxb:= R TcD (R Tcgb (R (R Tpn Tqk 55) ZDj 35) 47) 39
    have Texb:= R (R (R (R Taxb TBrb 204) Tbl 41) TZt 171) Tow 179
    have Ttxb:= R TXcb (R ZSs (R (R (R (R (R (R (R (R (R Texb (R (R Tnib (R ZPl (R Tegb Tnk 39) 35) 47) Zad 11) 9) Tfm 45) TQo 59) Tbl 41) TDl 44) TZt 171) Tdn 49) TJjb 3) Tow 179) 206) 188
    have TTyb:= R (R (R TXcb (R ZTs (R (R (R Tll (R (R Tkl (R (R ZSs (R (R (R (R ZXs (R (R (R (R (R (R (R TXcb (R ZTs (R (R (R Tll (R (R Tkl (R (R ZSs (R (R (R ZXs (R (R (R Tfub (R (R TFjb (R Tnib (R ZPl (R (R (R (R TsN TmM 54) Tnk 39) TLZ 45) TDf 18) 35) 47) 4) Zad 11) 9) TQo 59) TRx 140) 216) TZt 171) Tow 179) 206) TXj 38) 46) TXi 2) 34) Tbl 41) TPu 170) 208) 188) TDl 44) (R (R Texb (R (R TFjb (R Tnib (R ZPl (R (R (R TsN (R TtE (R (R Txu TSg 25) ZHp 61) 29) 54) Tnk 39) TDf 18) 35) 47) 4) Zad 11) 9) Tfm 45) 62) TJjb 3) Tdn 49) TQo 59) TRx 140) 216) TWt 178) TZt 171) Tow 179) 206) TXj 38) 46) TXi 2) 34) Tbl 41) TPu 170) 208) 188) TDl 44) TAg 23
    have TzAb:= R ZTs (R (R (R Tkl (R Tll (R (R ZSs (R (R ZPl (R ZNl (R (R (R ZLm Zus 174) TLZ 45) TzZ 204) 47) 11) TZt 171) 206) TXj 38) 34) 46) Tbl 41) TPu 170) 208
    have TCAb:= R Zgk (R Zfk (R TQl Zsl 112) 104) 108
    have TFAb:= R (R Zwn (R Zxn (R TRl Zsl 100) 104) 108) (R Tft (R TPs Zuf 72) 79) 80
    have TnBb:= R ZLm TNj 45
    have TCDb:= R ZLm (R Tkj TNj 39) 45
    have TREb:= R (R (R (R (R Tqd (R Tsd (R (R (R (R (R (R Tuw (R (R (R TFf (R Tpp Tin 54) 18) Tdp 61) Tuf 19) 29) Zcr 147) TND 202) TxD 196) TIi 30) Zfd 3) 16) 11) TFjb 9) TXi 2) TDg 22) TAg 23
    have TFGb:= R Tll Toy 34
    have TaIb:= R (R TXcb (R ZTs (R (R (R Tll (R (R (R Tkl (R ZVs (R (R ZSs (R (R ZXs (R (R (R (R (R Tmcb (R (R (R (R TXcb (R ZTs (R (R (R Tll (R (R (R (R Tmcb (R (R (R (R (R (R (R (R (R (R ZXs (R Tkl (R (R (R (R (R (R ZWs (R (R ZSs (R (R (R (R (R (R (R TPi TPe 16) (R TfU (R (R ZGi (R TAi TIf 23) 22) TIh 29) 30) 31) TGp 64) TPe 16) (R (R (R TFu (R ZNl Tjcb 35) 40) Tvib 47) TTyb 51) 24) TjC 160) TZt 171) 206) TWu 176) 214) THnb 15) TXj 38) TTi 36) Tim 62) Tjm 14) 46) 216) Tgy 198) ZWr 163) TzZ 204) ZNr 159) TxD 196) ZLr 158) TND 202) Zad 9) Zfd 3) 11) TPe 16) TQo 59) TXi 2) 34) Tbl 41) TPu 170) 208) 188) TDl 44) (R (R TRmb (R TcO (R (R (R ZNl ZWm 47) ZDj 35) TSo 59) 39) 51) THg 24) 56) TzZ 204) 11) TPe 16) TGp 64) TQo 59) Tzy 148) 216) TZt 171) 206) TUy 184) 212) 46) TTi 36) TXi 2) 34) Tbl 41) TPu 170) 208) 188) TDl 44
    have TbIb:= R TvD Tnk 39
    have TbJb:= R (R TXcb (R ZTs (R (R (R Tll (R (R Tkl (R (R ZSs (R (R ZXs (R (R (R (R (R (R (R (R TXcb (R ZTs (R (R TFGb Tbl 41) TPu 170) 208) 188) TDl 44) (R (R TXcb (R ZTs (R (R (R Tll (R (R (R (R (R (R ZXs (R (R (R (R (R (R (R Tzt (R (R TXcb (R ZTs (R (R (R Tll (R (R Tkl (R (R (R (R ZVs (R (R ZSs (R (R (R ZXs (R (R (R (R (R (R (R (R (R (R TXcb (R ZSs (R (R ZXs (R (R (R (R ZUt (R (R TXcb (R ZXs (R (R ZSs (R (R (R (R (R Texb (R (R Txwb TCC 64) Tgm 14) 45) TQo 59) Tbl 41) TDl 44) Zxh 26) 206) TjC 160) 216) 188) (R TFjb (R (R (R (R TFjb (R ZPl (R (R (R Zkt (R Zfk Ztl 104) 72) Zxj 99) TVa 8) 35) 4) Zad 11) Tbl 41) Zlb 68) 4) 9) 112) TQo 59) TDl 44) TRx 140) 216) TZt 171) 206) 188) (R (R (R (R Texb (R Txwb Tgm 14) 45) Tbl 41) (R (R Tnib (R Tmcb (R (R (R Tywb TLe 14) TLZ 45) TRkb 39) 16) 47) Zad 11) 9) TFp 64) 56) TAn 116) (R (R TXcb (R ZTs (R (R (R Tll (R (R Tkl (R (R (R ZSs (R (R (R (R (R (R (R (R TXcb (R ZSs (R (R (R (R (R ZTs (R (R (R Tll (R (R Tkl (R (R (R (R ZXs (R (R (R (R Txwb (R (R Tnib (R ZPl (R (R Tywb Tnk 39) TLZ 45) 35) 47) Zad 11) 9) (R (R TXcb (R ZTs (R (R (R Tll (R (R Tkl (R (R (R ZSs (R (R ZXs (R (R (R (R (R (R (R (R (R (R (R (R ZLm (R (R (R Txu (R TWC (R (R (R TMi (R (R Tbt (R Tyt Tzvb 112) 78) Zcf 80) 16) TJh 30) TMh 31) 29) 25) TVl 61) Zqm 109) 45) Zus 174) TND 202) TBrb 204) TQo 59) TZt 171) Zxh 26) ZAm 110) Tdn 49) (R (R Tnib (R ZPl (R (R (R ZLm (R TEm (R Zrs (R Zvs Ziq 193) 194) 175) 174) Tnk 39) TLZ 45) 35) 47) Zad 11) 9) TQo 59) TjC 160) 216) TZt 171) 206) THnb 15) TXj 38) 46) TXi 2) 34) Tbl 41) TPu 170) 208) 188) TDl 44) 64) TQo 59) TjC 160) 216) TZt 171) Zxh 26) TXj 38) 46) TXi 2) 34) Tbl 41) TPu 170) 208) TDl 44) Tdn 49) TJjb 3) Tow 179) 206) 188) (R (R (R Tmcb (R Taxb TzZ 204) 11) Tgm 45) TLe 16) 14) Ttxb 62) TJjb 3) Tdn 49) TQo 59) TZt 171) Tow 179) 206) THnb 15) TXj 38) 46) TXi 2) 34) Tbl 41) TPu 170) 208) 188) TDl 44) 120) Ttxb 62) TJjb 3) Tdn 49) TQo 59) Zxh 26) TjC 160) 216) TZt 171) Tow 179) 206) TUy 184) 212) THnb 15) Zoj 98) TXj 38) 46) TXi 2) 34) Tbl 41) TPu 170) 208) 188) TDl 44) 51) (R (R Tzt TTyb 51) THg 56) 24) (R (R (R (R (R TXcb (R ZTs (R (R (R Tll (R (R (R (R (R (R (R (R TXcb (R ZXs (R (R ZTs (R (R ZSs (R (R ZVs (R (R TBt TRmb 56) TUy 184) 212) TZt 171) 206) TPu 170) 208) Tzy 148) 216) 188) TDl 44) TQo 59) TCC 64) (R (R (R TXcb (R ZTs (R (R (R Tll (R (R (R (R Tkl (R ZSs (R (R ZXs (R (R (R (R (R (R (R (R (R (R TXcb (R ZTs (R (R (R (R Tkl (R Tll (R (R ZXs (R (R (R (R (R (R (R TXcb (R ZTs (R (R (R Tll (R (R Tkl (R (R (R ZSs (R (R ZXs (R (R (R (R (R TCAb (R (R ZNl (R TzAb (R (R (R Tsd (R (R (R (R Zjt (R Zik Zul 104) 72) TQl 108) (R (R TFAb (R TCt Zeq 126) 128) ZLl 107) 112) TVa 8) 4) TLe 16) ZTm 111) 14) 47) Zxj 35) 99) ZLl 107) TQo 59) ZHd 76) TRx 140) 216) TZt 171) 206) THnb 15) ZAm 110) 46) Zoj 98) 34) Tbl 41) TPu 170) 208) 188) TDl 44) ZWn 116) (R (R Tqd (R Tsd (R (R (R (R (R TzAb (R TKkb TnBb 39) 35) Zus 174) ZWr 163) TLe 14) TzZ 204) 16) 11) Zlb 4) 68) TQo 59) TRx 140) Tzy 148) 216) TXj 38) 34) 46) TDl 44) Tbl 41) TPu 170) 208) 188) ZKn 51) (R (R (R (R (R (R Tqd (R TGf (R THf (R (R (R (R (R (R (R Tuf (R Txu (R (R TNi ZIp 30) Tkg 31) 61) 23) TNrb 25) Zcr 147) TND 202) TxD 196) Thn 49) Zfd 3) 18) 19) 11) TFjb 9) Tbl 41) TXi 2) (R (R (R TCAb (R (R ZPl (R (R (R (R TBC (R TYD (R (R (R (R (R Txu (R (R Tuw (R TEf Tkg 19) 23) Thn 18) 49) Tei 22) ZIp 61) TIh 29) TNrb 25) 30) 31) TND 202) ZKd 16) Zad 9) 11) Zxj 35) 99) TPa 3) Zlb 68) 4) TDp 64) 62) ZWn 116) ZLl 107) TQo 59) ZHd 76) TjC 160) TRx 140) Tzy 148) 216) TZt 171) 206) 46) Zoj 98) TTi 36) TXi 2) 34) Tbl 41) TPu 170) 208) 188) TDl 44) ZKn 51) 120) Zxh 26) TTi 36) TXi 2) 34) Tbl 41) TPu 170) 208) 188) TDl 44) ZKn 51) (R (R (R (R TSB (R (R ZUt (R ZBt (R (R (R (R (R TPnb (R Zfk (R Zlc (R (R TYn (R u101 ZSk 101) 103) (R u85 ZUg 85) 87) 71) 99) 119) (R (R (R Tppb (R (R (R (R TXcb (R ZSs (R (R ZTs (R (R ZXs (R (R (R (R (R (R (R (R ZUt (R Zqt (R (R Tbdb (R Tnib (R (R (R ZBt (R (R Tkl (R Tll (R TUfb (R (R (R TAib TXjb 3) TXj 38) TLZ 45) 4) 34) 46) (R (R (R (R TBpb (R Zxt (R TSB (R (R (R Zmc (R Zlc (R (R TMpb ZVb 87) THC 82) 71) 70) Ztl 104) Zrf 80) 72) 78) 24) Tjc 14) Zzc 74) ZSj 36) 10) 79) (R (R (R TXcb (R Tvgb (R ZXs (R ZTs (R ZSs (R (R (R (R (R (R Tbdb (R (R (R Trd (R Tpd (R (R TSgb Tlc 2) TBa 3) 10) 4) TfH 9) (R (R Tvz (R (R (R Tkj (R ZTr (R Tyv (R TxD (R (R Tll (R u42 Ztj 42) 34) Tlc 10) 2) 38) 196) 163) TEa 3) TOG 9) 19) ZOe 31) 16) 35) TZt 171) TPu 170) TRx 140) TAy 155) ZZm 45) 206) 208) 216) 47) 188) Tbl 41) Zdd 11) 15) Tnk 39) 47) 35) Zgd 11) 12) 112) ZSj 36) TQo 59) Tbl 41) TDl 44) TAy 155) TRx 140) Tzy 148) 216) TPu 170) 208) TZt 171) 206) 188) (R (R Tppb (R (R (R (R TXcb (R ZTs (R (R (R (R Tkl (R Tll (R (R ZVs (R (R ZXs (R (R (R (R (R Tvgb (R (R TXcb (R ZVs (R (R ZSs (R (R ZXs (R (R (R (R (R Tvgb (R ZNl (R (R (R (R TKkb (R Twkb Tjcb 40) 39) ZWr 163) TNB 204) TDa 3) 35) 11) TQo 59) Tbl 41) TDl 44) Tzy 148) 216) TZt 171) 206) TUy 184) 212) 188) Zjd 9) 11) (R (R (R TcD (R TMy (R (R (R Todb (R (R TNB Znd 3) Zjd 9) 11) TKkb 35) TBD 163) 198) 204) TRkb 39) TLZ 45) 47) TXi 2) THg 24) Tzy 148) 216) TUy 184) 212) TXj 38) 34) 46) TDl 44) Tbl 41) TPu 170) 208) 188) (R (R TXcb (R ZSs (R (R (R ZXs (R (R (R (R (R TUs TBpb 12) THg 24) TQo 59) TDl 44) Tzy 148) 216) ZKn 51) TZt 171) 206) 188) ZSj 36) 10) ZSj 36) ZKn 51) 27) TFp 64) 56) TGh 92) ZLh 91) 27) ZWn 120) ZKn 51) 116) (R (R (R ZTs (R (R (R Tkl (R Tll (R (R ZXs (R (R Tqd (R Tsd (R (R (R (R (R (R TzAb TCDb 35) Zus 174) ZWr 163) TLe 14) TzZ 204) Zfd 3) 16) 11) TRx 140) 216) TXj 38) 34) 46) Tbl 41) TPu 170) 208) TREb 62) Zlb 4) 68) Zuf 80) Ztl 104) 79) 112) TCC 64) 72) (R (R (R (R (R TXcb (R ZTs (R (R (R Tll (R (R (R ZSs (R (R (R ZXs (R (R (R (R (R (R (R (R (R (R (R (R (R (R TXcb (R ZTs (R (R (R Tll (R (R (R Tkl (R (R (R (R (R ZSs (R (R ZXs (R (R (R (R (R (R ZPl (R TzAb (R (R (R (R (R (R (R (R Tuw (R (R Ttcb (R Zxe (R u21 Zki 21) 13) 31) TWh 30) 29) Tlb 6) ZEq 134) Tiz 194) TND 202) TLe 16) Zfd 3) Zad 9) 14) 11) (R (R (R (R TCAb (R (R Tqd (R Tsd (R (R (R (R (R TCDb Zus 174) ZWr 163) TLe 14) TzZ 204) Zfd 3) 16) 11) Zlb 4) 68) Zxj 99) ZLl 107) ZHd 76) 35) (R (R (R (R (R (R Tsd (R (R TCAb (R (R ZNl (R (R Tyt (R TFAb ZXp 128) 112) ZTm 111) 47) Zxj 35) 99) Zlb 68) 4) (R u32 Zij 32) 16) ZLl 107) TQo 59) ZHd 76) ZWn 116) 64) TQo 59) TRx 140) TpD 142) 216) TZt 171) 206) THnb 15) ZAm 110) Zoj 98) TXj 38) 46) TTi 36) TXi 2) 34) Tbl 41) TPu 170) 208) 188) TDl 44) ZKn 51) TGg 8) TDg 22) TAg 23) ZWn 116) (R (R TREb (R (R (R TCAb (R (R ZPl (R (R (R (R Tuw (R (R (R Tpp (R Ttcb (R (R Txu TMh 25) Tfn 49) 31) 54) TXh 30) Tdp 61) 29) TND 202) ZKd 16) Zad 9) 11) Zxj 35) 99) TPa 3) Zlb 68) 4) TDp 64) 62) ZWn 116) ZLl 107) TQo 59) ZHd 76) TRx 140) Tzy 148) 216) Tdu 190) TZt 171) 206) Zoj 98) TXi 2) 34) Tbl 41) TPu 170) 208) 188) TDl 44) ZKn 51) TDg 22) TAg 23) 120) THg 56) ZWg 88) 24) ZKn 51) 115) TQo 59) ZHd 76) TRx 140) Tzy 148) 216) Tdu 190) THnb 15) Zoj 98) TTi 36) TXi 2) 34) Tbl 41) TPu 170) 208) 188) TDl 44) 100) (R (R Tnib (R ZPl (R Tqd (R Tmcb (R (R (R (R (R (R (R (R TXcb (R ZTs (R (R (R (R (R Tll (R (R (R Tkl (R (R (R ZSs (R (R ZXs (R (R (R (R (R ZLm (R TPkb Ttxb 51) 62) Zrs 174) TbIb 194) TQo 59) Tzy 148) 216) TZt 171) 206) THnb 15) TXj 38) 46) TTi 36) TXi 2) 34) Tbl 41) TaIb 48) TLZ 45) TPu 170) 208) 188) TDl 44) Tnk 39) (R (R TAib TTyb 51) THg 56) 24) TLe 14) TPa 3) Tnk 39) TLZ 45) 16) 4) 35) 47) ZXc 11) 75) TaIb 48) TQo 59) Zxh 26) TRx 140) 216) TZt 171) 206) TXj 38) 46) TTi 36) 34) Tbl 41) TPu 170) 208) 188) TDl 44
    have THKb:= R TbJb (R (R (R TXcb (R ZSs (R (R (R ZTs (R (R (R (R ZXs (R (R (R (R (R (R (R (R (R (R (R TAsb (R (R (R (R Tfub Trvb 62) TAg 23) TDg 22) THg 56) 24) TCC 64) (R (R TXcb (R ZWs (R (R (R TbJb (R (R (R (R (R TXcb (R ZSs (R (R (R (R (R ZTs (R (R (R (R TbJb (R (R (R (R (R TAsb (R (R Texb (R (R (R (R (R (R ZXs (R (R TYsb (R (R (R Tjl (R Txu (R TWC (R (R (R TsN (R (R (R (R TbJb (R (R (R (R Tbt (R ZMt (R (R ZOt TTi 36) Tbvb 126) 112) 78) (R (R (R (R Tzt (R TXcb (R ZSs (R (R (R (R (R (R (R (R ZTs (R (R (R (R (R (R ZXs (R (R (R (R TYsb (R (R (R Txu (R Tyt (R (R (R (R TWC (R (R (R TMi (R (R Zxn (R TyE (R Tbt ZRm 78) 126) 110) Zcf 80) 16) TJh 30) TMh 31) 29) TjC 160) ZXp 128) Zsl 104) 112) 25) (R (R (R Tfp ZYs 189) (R (R (R TMy (R TMi (R (R (R (R (R (R (R ZPl (R Tpn Tvo 49) 41) Tow 179) TZt 171) TSo 59) ZId 11) Tqk 55) ZDj 35) 16) 39) TLh 30) TOh 31) 29) TYl 45) 61) ZTm 111) 47) TQo 59) TjC 160) Tzy 148) 216) Zxh 26) TQsb 38) Tdn 49) TWt 178) TPu 170) 208) TDl 44) Tbl 41) TND 202) Tgy 198) Tlc 2) TJjb 3) Tow 179) 206) 188) 51) TDp 62) Tjc 14) Tec 9) 100) Zzc 74) Tjc 14) 10) Zxo 56) TDp 62) ZAf 82) 18) TKn 54) TJf 22) 29) 25) 34) TYl 61) TUl 46) 47) Tzy 148) 216) ZKn 115) Zxo 56) TND 202) ZIs 182) TBrb 204) 45) TDp 62) 64) Tec 9) TJjb 3) Tow 179) Tlc 2) 10) TQsb 38) TWt 178) TPu 170) 208) Tdn 49) Zxh 26) TDl 44) TZt 171) 206) 188) TQo 59) Tbl 41) (R (R TXcb (R ZSs (R (R ZTs (R (R (R (R (R (R (R (R (R (R Tsub TLub 62) TQsb 38) TJjb 3) Tdn 49) TQo 59) Tbl 41) TDl 44) TPu 170) TWt 178) Tdu 190) 208) Tow 179) 206) 188) (R Tsub TDp 62) 64) 24) Zxo 56) 10) (R (R Tsy ZAj 35) TYa 4) 36) TQx 164) 214) 188) TDl 44) 120) TQsb 38) TJjb 3) Tdn 49) TQo 59) Tbl 41) TDl 44) Zxh 26) TjC 160) 216) TPu 170) TWt 178) Tdu 190) 208) TZt 171) Tow 179) 206) 188) Tlc 2) Tec 9) 10
    have TLKb:= R (R TNB (R ZPl (R TIkb TPa 4) 35) 3) TzZ 11
    have TTKb:= R (R (R (R TGf (R Tuf (R (R (R TMi ZGi 30) Tkg 31) TKf 29) 23) 19) TCjb 22) ZJd 4) ZId 16
    have TVKb:= R ZPl (R Tkj Tnk 39) 35
    have TCLb:= R (R (R TXcb (R ZSs (R (R ZXs (R (R (R (R (R (R (R (R (R (R Tnib (R ZPl (R TKkb Tnk 39) 35) 47) Tbl 41) (R (R (R (R (R (R (R (R (R (R (R (R (R (R Tnib TVKb 47) TTKb 11) Zcr 147) ZJr 158) TxD 196) Tgy 198) Tjc 14) ZWr 163) TLKb 204) Tec 9) Tlc 2) Tbl 41) (R Tyrb TDp 64) 62) Zfd 3) 11) ZWr 163) TLKb 204) TQo 59) Tbl 41) TDl 44) TjC 160) Tzy 148) 216) TZt 171) 206) 188) Tlc 2) Tec 9
    have TkMb:= R (R (R (R TXcb (R ZWs (R (R ZSs (R (R ZTs (R (R ZXs (R (R (R (R (R (R (R (R TCLb (R Tldb (R (R Tix (R (R Tuy (R (R (R (R (R TcD (R (R (R (R (R (R TRt (R u42 ZZl 42) 44) TTKb 11) TUl 47) Tfm 62) Zcr 147) ZJr 158) 45) TxD 196) Tgy 198) Zyj 39) ZBj 3) 35) Tndb 38) 46) TTi 34) 40) 36) TLKb 204) TQo 59) Tbl 41) TDl 44) Zxh 26) TjC 160) Tzy 148) 216) TPu 170) 208) TZt 171) 206) TQx 164) 214) 188) Tjc 14) Tlc 2) Tec 9
    have TpMb:= R TFf (R (R Tyt (R TCt (R Tbt Tbvb 78) 126) 112) ZAf 82) 18
    have TqMb:= R TpMb ZJd 4
    have TwNb:= R (R (R (R (R (R (R (R (R (R (R Trvb (R Tby (R TFf (R (R (R Tpp TXh 30) Tgn 54) Tso 61) 18) 29) 49) Tuf 19) Zcr 147) TxD 196) Tgy 198) Zfd 3) ZJd 4) Tlc 2) Tec 9) TDg 22) TAg 23
    have TDNb:= R (R (R (R TwB Tcp 61) Tfm 46) TQo 59) TDl 44
    have TINb:= R (R (R Trd (R (R Tegb TDNb 45) TIi 30) 16) (R (R Trd THe 16) Zdd 11) 15) TPa 4
    have TyOb:= R TkMb (R (R (R (R (R TXcb (R ZWs (R (R ZTs (R (R (R TkMb (R (R (R TXcb (R ZSs (R (R ZTs (R (R ZXs (R (R (R (R (R (R (R (R TkMb (R (R (R TXcb (R ZSs (R (R ZXs (R (R (R (R (R (R (R (R (R (R TXcb (R ZSs (R (R ZXs (R (R (R (R (R (R (R (R (R (R (R (R (R TXcb (R ZXs (R (R Tvgb TqMb 11) Tzy 148) 216) 188) Zzc 74) Tjc 14) (R TVKb (R TqMb Zzc 74) 11) 47) Tuf 19) Zcr 147) ZWr 163) TxD 196) TNB 204) TQo 59) Tbl 41) TDl 44) Tzy 148) 216) TZt 171) 206) 188) Tjc 14) Tlc 2) Tec 9) TAg 23) (R (R (R ZPl (R TpMb TEa 19) 35) TPa 4) Zfd 11) 3) TQo 59) Tbl 41) TDl 44) Tzy 148) 216) TZt 171) 206) 188) Zzc 74) Tjc 14) 24) (R (R (R (R Tnib (R ZPl (R (R TSgb TINb 3) Tnk 39) 35) 47) TwNb 11) Tmdb 38) TDp 64) 62) TQo 59) Tbl 41) TDl 44) TjC 160) TRx 140) Tzy 148) 216) Tdu 190) 208) TZt 171) 206) 188) Tlc 2) Tec 9) 24) (R Tldb (R (R (R Tuy (R (R (R (R Zil Zis 168) TNB 204) Zyj 39) ZBj 3) 35) Tndb 38) TTi 34) 40) 36) TDl 44) 208) TQx 164) 214) 188) Tlc 2) Tec 9) Zxo 56) TGg 8) 24
    have TzOb:= R TBt THg 56
    have THOb:= R (R (R TXcb (R ZXs (R (R (R Tvgb (R Tyrb TzOb 24) 11) TDl 44) Tzy 148) 216) 188) Tlc 2) Tec 9
    have TZOb:= R (R (R ZWs (R (R ZTs (R (R (R Tldb (R Tix (R (R (R TwN TUl 45) Tndb 38) ZBj 3) 46) 40) Tbl 41) TPu 170) 208) TQx 164) 214) Tlc 2) Tnk 39
    have TpRb:= R (R (R (R (R TFu (R ZNl (R (R TSbb (R (R TMy Tem 45) Tjk 39) 46) Tzhb 38) 35) 40) TQo 59) Tbl 41) TDl 44) TGp 64
    have ThSb:= R (R Tfx Tjgb 9) Tqf 19
    have TtTb:= R (R TbJb (R (R (R (R (R (R TbJb (R (R (R (R THOb (R (R (R TXcb (R ZSs (R (R ZTs (R (R ZXs (R (R (R (R (R (R (R TbJb (R (R (R (R (R THOb (R (R (R (R TXcb (R ZSs (R (R ZXs (R (R (R (R (R (R (R (R ZPl (R (R (R TCLb (R TSgb (R (R (R (R Zxt (R ZXt (R TFf (R (R TdN ZMi 94) TNo 122) 18) 126) 78) TEa 19) TPa 4) THg 56) 3) 24) TZOb 36) Tnk 39) 35) (R (R (R (R (R (R TTKb TzOb 24) Zcr 147) ZJr 158) TxD 196) Tgy 198) Zfd 3) 11) TQo 59) Tbl 41) TDl 44) ZHd 76) TjC 160) Tzy 148) 216) TZt 171) 206) 188) Zzc 74) Tlc 2) Tec 9) 47) TCC 64) Tjc 14) TyOb 120) THKb 51) 10) Zxh 26) (R (R (R ZPl (R (R (R TXcb (R ZTs (R (R (R (R (R ZSs (R (R (R ZXs (R (R (R (R TCLb (R (R TcD TAjb 45) TLKb 204) 36) TQo 59) Tbl 41) Tzy 148) 216) TPu 170) TZt 171) 206) Tlc 2) Tec 9) Tmdb 38) TDl 44) 208) 188) (R (R (R (R TMy (R Tby (R TJM Tfm 46) 29) 45) (R Tgy TINb 3) 198) TAg 23) TDg 22) 24) Tnk 39) 35) (R TXcb (R ZTs (R (R (R (R (R (R ZXs (R (R (R ZSs (R (R Tyrb TwNb 24) TQo 59) 206) TjC 160) Tzy 148) 216) Tdu 190) Tlc 2) Tec 9) Tmdb 38) TDl 44) 208) 188) 11) Tmdb 38) 62) TQo 59) Tbl 41) TDl 44) TRx 140) 216) Tdu 190) 208) TZt 171) 206) 188) Tlc 2) Tec 9) 47) TCC 64) TyOb 120) THKb 51) 10) Zxh 26) (R (R (R TXcb (R ZWs (R (R ZSs (R (R ZXs (R (R ZTs (R (R (R (R (R Tnib (R ZPl (R Trd (R (R (R TSgb TYa 36) TPa 3) ZWm 39) 4) 35) 47) (R (R (R (R (R (R (R (R (R TpRb (R (R Tvib (R (R TjZ Tndb 40) TcO 46) 38) ZWm 39) 47) Tgy 198) TzZ 204) Zfd 3) TQo 59) TDl 44) TZt 171) TGp 64) TPe 16) 11) TQo 59) Tbl 41) TDl 44) 208) TRx 140) 216) TZt 171) 206) TWu 176) 214) 188) TPe 16) (R (R (R (R TXcb (R ZSs (R (R (R ZTs (R (R (R (R (R (R (R (R (R TAsb (R (R (R Tfub TLub 62) THg 56) TQsb 38) 24) TJjb 3) Tdn 49) TQo 59) Tbl 41) TDl 44) TPu 170) TWt 178) Tdu 190) 208) TZt 171) Tow 179) 206) 188) Tlc 2) Tec 9) TGp 64) 51) 48) Zxh 26) Tlc 2) Tec 9) 10) (R (R TXcb (R ZSs (R (R (R Tnib (R (R (R Tbdb (R (R ZXs (R (R (R (R (R (R TXcb (R ZSs (R (R (R Tnib (R (R (R Tbdb (R (R ZTs (R (R ZXs (R (R (R Tkl (R Tll (R TUfb (R (R (R (R (R (R TAib ThSb 51) TXjb 3) TXi 2) TTi 36) TXj 38) TLZ 45) 4) 34) 46) TAy 155) TRx 140) 216) TPu 170) 208) Tnk 39) 35) Tbl 41) TDl 44) 47) Zgd 11) TZt 171) 206) 188) TQo 59) (R (R (R (R (R (R (R (R TSgb TZOb 36) Tnk 39) Tlc 2) Tec 9) (R TXR (R (R (R Tvz (R TGf TGi 24) 31) TPa 4) Tpf 19) 16) 3) (R ZSs (R (R (R (R ZSs (R (R ZXs (R (R (R (R (R (R (R TVZ (R ZSs (R (R (R (R Tvh (R (R ZOl Txo 41) Tro 59) 25) TUo 59) TZt 171) Tcu 155) 206) 188) Zgd 11) TEl 44) Tqf 19) (R TuP (R Tvz ZMl 11) 35) 47) Tqf 19) TAy 155) 216) Tow 179) 206) (R TFW (R (R (R (R (R Tby (R TsN Tff 18) 22) (R (R Tby (R TTn TFn 56) 22) ZKs 183) 54) Twi 23) Tui 29) Tgy 198) 55) 31) TJjb 3) Tow 179) 206) 51) Tec 9) Tlc 2) 10) TAy 155) TRx 140) Tzy 148) 216) Tnk 39) 35) Tbl 41) TDl 44) 47) Zgd 11) TZt 171) 206) 188) TQo 59) 27
    have TuTb:= R TWC TMh 29
    have TyTb:= R TFf (R THf (R Tuf Thg 23) 24) 19
    have TzTb:= R TSj ZQm 102
    have TATb:= R TzTb ZNm 109
    have TWTb:= R Tqd TPa 4
    have TYTb:= R (R TNB TWTb 3) TzZ 11
    have TaUb:= R Tpp Tdp 61
    have TJUb:= R (R ZLm (R (R (R TSgb (R (R Txu (R Tjt (R (R Tgh (R (R (R (R Tgh (R TGhb Tai 22) 30) Thf 18) (R (R TWy TnF 19) Tai 22) 56) TOg 29) 30) Thf 18) 26) 25) Tdn 49) 51) TVl 61) TNj 39) 45) TQo 59
    have TMUb:= R (R (R (R Tap (R ZXs (R ZTs (R (R TXD TWt 178) TDy 154) 208) 216) 188) Tmc 10) TKl 44) (R (R Tgh ZKp 30) Thf 18) 54
    have TNUb:= R Tjt TMUb 26
    have TcWb:= R Tbt TLe 14
    have TkWb:= R Tjt Tmc 26
    have TPXb:= R (R (R (R (R TXcb (R ZTs (R (R (R (R (R TXcb (R ZTs (R (R (R (R Tll (R (R (R TXcb (R ZTs (R (R (R (R Tkl (R ZXs (R (R (R (R (R TXcb (R ZTs (R (R (R Tll (R (R ZXs (R (R Tvgb (R (R ZSs (R (R (R ZNl (R (R (R (R (R Tkl (R (R (R (R (R TJUb (R Tjt (R TQw Tbi 30) 26) 14) Tzy 148) TDy 154) TWt 178) TXj 38) 46) Zfd 3) Zus 174) ZIs 182) TYTb 204) 35) TQo 59) TZt 171) 206) Zad 9) 11) TRx 140) 216) TTi 36) 34) Tbl 41) TPu 170) 208) 188) TDl 44) (R (R Ztt TMUb 26) (R (R TrA Tbl 41) TDl 44) 14) 62) TQo 59) TDy 154) 216) 46) TDl 44) Tbl 41) TPu 170) 208) 188) (R (R (R TXcb (R ZXs (R (R Tvgb (R (R ZSs (R (R (R (R ZNl (R (R (R (R ZTs (R (R Tkl (R Tll (R (R (R (R (R (R (R TJUb TNUb 62) TTi 36) Tzy 148) TDy 154) TWt 178) Zfd 3) TXj 38) 34) 46) TPu 170) 208) Zus 174) ZIs 182) TYTb 204) 35) TQo 59) Tbl 41) TZt 171) 206) Zad 9) 11) TRx 140) 216) 188) TDl 44) Zpe 14) 78) TXi 2) 34) Tbl 41) TDl 44) TPu 170) 208) 188) TkWb 10) TtTb 90) (R (R Tjt (R TXcb (R (R ZXs (R (R (R (R Tgh (R (R ZTs (R (R (R Tkl (R Tll (R (R (R ZLm (R TzAb (R Zrs TbIb 194) 35) 174) TLZ 45) TXj 38) 34) 46) Tbl 41) TPu 170) 208) Tbi 14) 30) Thf 18) TQo 59) TDy 154) 216) TDl 44) 188) 26) (R (R (R Tkl (R ZXs (R (R TNUb TQo 59) TDy 154) 216) 46) TDl 44) Tbl 41) 62) 47) TPu 170) 208) 188) TtTb 90) (R TkWb TtTb 90) 10) (R TXcb (R (R ZTs (R (R (R (R Tll TXi 34) Tlc 10) Tbl 41) TPu 170) 208) TDl 44) 188) 2) (R (R (R Tvgb (R TXcb (R ZSs (R (R ZWs (R (R (R (R (R Tvgb (R TaIb Zgd 27) 11) (R (R (R TpRb ZId 16) Tgy 198) Tlc 2) 10) Zfd 3) Zad 9) TWu 176) 214) TZt 171) 206) 188) 11) (R TXcb (R ZTs (R (R (R (R (R Tkl (R (R (R Tll (R ZSs (R (R (R ZNl (R Tvgb (R (R (R (R ZWs (R (R ZXs (R (R (R (R (R (R TcO (R (R (R (R TyTb (R TFu ZKd 16) 4) Tjk 40) Tcgb 51) Zcr 147) 39) TxD 196) TzZ 204) Thf 18) TXi 2) Tzy 148) 216) TWu 176) 214) Zgd 27) Zad 9) Zfd 3) 11) 35) TQo 59) TZt 171) 206) 34) Tem 45) Thm 38) 46) Tmc 10) TDl 44) Tbl 41) TPu 170) 208) 188) 26) (R (R Tjt TtTb 90) (R (R (R TXcb (R ZTs (R (R (R Tll (R Tkl (R ZXs (R (R (R TXcb (R ZTs (R (R (R (R Tkl (R (R (R (R Tmcb (R TcO TzZ 204) 11) ZWm 39) Znn 16) TQo 59) 46) TDl 44) Tbl 41) TPu 170) 208) 188) (R (R Tsd Tka 4) Znn 16) 2) TRx 140) 216) 46) 34) Tbl 41) TPu 170) 208) 188) TDl 44) Tmc 10) 26) 47) 48
    have TRXb:= R (R Tgh Tef 18) Tai 30
    have TbYb:= R TDcb Zeq 128
    have TeYb:= R Zut (R ZOt (R Tbvb ZSc 74) 126) 78
    have Toac:= R (R (R TXcb (R ZXs (R (R (R ZSs (R Tvgb (R (R (R (R (R (R (R (R (R Tjt (R TUs (R (R (R ZNl (R (R (R (R (R (R (R ZNl (R (R (R (R TSgb (R Tkj (R (R ZTr (R ZWr (R Txu (R (R (R (R (R TyTb (R Zwb (R (R TEf (R Tuf (R (R (R (R TNi ZGi 30) Tkg 31) TIf 22) TKf 29) 23) 19) TGg 24) 8) 4) Thn 18) TSD 132) TRD 147) (R ZIr Zkq 195) 158) 49) 204) 196) TWb 25) 163) 9) (R (R (R Txu (R (R (R (R TNrb (R Tdub THg 56) 24) TNB 204) TND 202) TWb 9) 25) Tdn 49) Tow 179) 51) TDa 3) (R Tyt (R TUs (R (R (R ZNl (R (R (R (R (R (R TCC (R (R TSgb (R (R Tbt (R (R Tst Tzvb 100) Zwf 80) 78) Zid 15) 9) (R (R (R Txu (R (R (R (R (R (R TWC (R (R (R (R TMi (R (R (R TsN (R (R TeYb ZAf 82) TDcb 100) 18) Zcf 80) TKn 54) 16) TJh 30) TJf 22) Tdub 24) 29) TuTb 31) ZHs 182) TNB 204) TND 202) TWb 9) 25) Tdn 49) Tow 179) 51) 120) TFp 56) ZXp 128) ZAm 110) TXj 38) TDa 3) 35) TZt 171) TQo 59) 76) 112) 64) 35) TZt 171) TQo 59) TXj 38) (R (R (R TSgb (R (R (R (R Txu (R (R (R (R TEf (R (R (R (R TNi (R TMi (R (R TCC (R (R Tyt (R TeYb TDcb 100) 112) Zcf 80) 120) ZXp 128) 16) 64) ZGi 30) Tff 22) ZAf 82) 18) TBW 24) TQg 29) ZMh 31) 25) Tqf 19) Tdn 49) ZLr 158) 51) TND 202) Zjd 9) 27) ZAm 110) TDa 3) 35) TZt 171) TQo 59) 76) 90) Tfm 62) Tgm 14) TVl 61) Zqm 109) TNj 39) Tbl 41) TDl 44) TPXb 12) 11) 206) TjC 160) Tzy 148) 216) 188) TXi 2) TTi 36
    have Tpac:= R TUs TPXb 12
    have TDac:= R (R (R (R TsN (R TRu TAf 19) 18) TTn 55) TmM 54) THg 56
    have Tybc:= R Tnt (R Tzt (R (R (R (R Tedb Tcx 94) Tkib 87) TWo 123) Zbi 92) 115) 91
    have TDbc:= R Tybc (R TBt Zeq 120) 128
    have TSbc:= R Toy (R Tft (R (R (R (R TBt TMab 56) TCC 64) TbYb 120) Ztf 80) 79) 100
    have Tucc:= R TMab TFp 64
    have TUcc:= R (R (R (R Toy (R Tzt (R TBt (R (R Zdk Zsl 104) ZWn 116) 120) 115) 100) Tjv 108) Zoj 98) TTi 36
    have TYdc:= R TaUb TXh 30
    have Tcec:= R (R TEv Tof 23) ZDj 39
    have Tkec:= R Tbt (R Tnt (R (R (R (R (R ZHh ZMi 94) TNo 122) TUg 89) Zbi 92) ZSc 74) 91) 78
    have THec:= R (R (R (R TGf (R THf (R (R (R (R (R Tuw (R TNi (R Txu TLh 61) 30) 29) Thn 49) ZNh 25) ZOh 31) Tmf 23) 18) 19) (R TBW (R (R (R (R TjD (R Tth (R (R Tkn TAf 18) Tso 49) 19) 61) TQg 25) TIi 30) TGi 31) 29) 24) TKn 54) TCjb 22
    have TIfc:= R (R (R TXcb (R ZTs (R (R Tkl (R Tll (R (R (R (R TXcb (R ZTs (R (R Tll (R Tkl (R Tpac (R (R Tjt (R Tyt (R (R (R (R TXcb (R ZSs (R (R ZNl (R Tvgb (R ZTs (R (R Tkl (R Tll (R (R Tpac (R (R (R (R TXcb (R ZTs (R (R Tll (R (R (R (R Tkl (R (R (R ZSs (R (R ZXs (R (R (R TcD (R TMy (R (R (R TNB (R (R (R (R (R (R Tkj (R ZLm (R TCt (R (R Txu (R (R (R ToD (R TvN (R (R ThD TOD 202) TVl 45) 46) 61) TPu 170) (R (R (R (R (R (R TNi (R Tyt (R Tst (R (R TCC (R (R (R TbYb (R TRu (R TsN (R (R TMi TAf 24) Zcf 16) 18) 19) 80) TKn 54) TTn 55) 120) TFp 56) 100) 112) 64) TDac 24) TOh 31) TWh 30) TKf 23) TJf 22) 29) 61) Tdn 49) 126) 14) 51) TWb 25) ZJs 183) ZGs 182) Zrs 174) TBD 163) 9) Tyv 196) TvD 194) 198) 204) TQo 59) TjC 160) 216) Tow 179) 206) ZAm 110) TXj 38) 46) TDa 3) TXi 2) TTi 36) 34) TPu 170) 208) 188) Tbl 41) TDl 44) (R (R (R (R (R ZVs (R (R (R Tvgb (R TXcb (R (R ZVs (R (R (R TCt (R (R TDbc TMab 56) (R Tybc ZXp 128) 64) 126) ZXc 75) TUy 184) 212) ZAm 110) 188) 11) (R (R TCt TSbc 126) TiZ 15) 27) TUy 184) 212) ZAm 110) Tjk 40) Tok 55) ZDj 51) 39) 76) Toac 45) 34) 46) TPu 170) 208) 11) 35) TZt 171) 206) 188) TDl 44) TQo 59) Tbl 41) 112) 90) (R Tyt (R (R (R Tvgb (R (R (R (R TXcb (R ZSs (R (R ZNl (R (R (R (R ZVs (R (R (R (R (R (R (R (R TXcb (R ZVs (R (R ZXs (R (R ZSs (R (R (R (R (R TAib (R (R (R TUcc TMab 56) Tok 55) Tjk 40) 39) TDp 64) (R (R (R (R (R TcD (R (R (R TNB (R (R (R Txu (R (R (R (R (R TNi (R TAi (R (R TRu Tog 55) Tof 19) 23) 31) TBW 24) ZIp 30) Tdp 29) ZGp 64) 61) Zid 15) TWb 25) 9) (R ZPr Zsq 203) 159) TOD 202) 204) ZDj 39) Tdn 49) Tow 179) TDa 3) 51) TQo 59) Tbl 41) 206) TjC 160) 216) TUy 184) 212) 188) TXj 38) Zxj 99) TDa 3) TXi 2) TTi 36) (R (R (R TcD (R (R (R (R TUcc (R (R Tco TFp 64) TDn 54) 56) ZDj 51) Tok 55) Tjk 40) 39) TNB 204) Zjd 9) 27) TUy 184) 212) TXj 38) Zxj 99) TDa 3) 35) TZt 171) 206) 188) TDl 44) TQo 59) Tbl 41) 11) TXi 2) Toac 45) 112) 62) 76) 46) 34) TPu 170) 208) 188) Tbl 41) TDl 44) (R (R Tpac (R Tjt (R (R (R (R (R (R Tvgb (R (R (R (R TXcb (R ZSs (R (R ZNl (R (R (R ZVs (R (R ZWs (R (R ZTs (R (R ZXs (R (R (R (R (R TCt Tkec 126) (R (R (R (R (R (R (R TcO (R (R (R (R (R (R TpRb (R (R (R THec TWib 4) TQe 8) TMab 56) 16) TGp 64) TCF 13) Tok 55) Tjk 40) ZVq 141) 39) ZIs 182) TND 202) Tgy 198) TNB 204) Zjd 9) TiZ 15) 27) TjC 160) TAy 155) Tzy 148) 216) TWt 178) 208) TWu 176) 214) TUy 184) 212) TXj 38) TDa 3) 35) TZt 171) 206) 188) TDl 44) TQo 59) Tbl 41) 11) Tem 45) Tim 62) Tjm 14) TXi 2) TTi 36) 90) 76) TPXb 12) 48) 34) 46) TPu 170) 208) 188) Tbl 41) TDl 44
    have TPfc:= R (R (R Tfx Tmm 38) Tgm 45) Tnc 2
    have TQfc:= R (R TFf Tla 18) Tia 4
    have TRfc:= R TUs Tkec 76
    have TXfc:= R TBj (R Zil TFK 168) 40
    have TYfc:= R TXfc Zyj 39
    have Tbhc:= R Tvgb (R (R (R (R TXcb (R ZSs (R (R ZNl (R (R ZXs (R (R (R (R (R (R (R (R (R TXcb (R ZSs (R (R ZNl (R ZTs (R (R ZXs (R (R Tvgb (R (R Tymb (R (R (R TFf (R TUs (R Tnt (R (R (R (R (R ZYh (R Tzt TWo 115) 123) (R THjb ZLn 49) 51) TUg 89) Zbi 92) ZIf 83) 91) 76) 19) Tla 18) Tia 4) 2) ZXc 75) 11) Tzy 148) 216) TWt 178) 208) 35) TZt 171) 206) 188) TDl 44) TQo 59) Tbl 41) (R (R (R (R (R TwY (R (R (R (R (R TPfc (R (R (R (R (R ZRe (R (R (R (R (R TGf (R Zwb Zec 8) 4) TBW 24) Tuf 19) Tvi 29) Tyi 23) 31) ZDj 51) Zyj 36) (R u37 ZMk 37) 7) Tjk 40) 39) Zcr 147) ZAq 132) TND 202) TxD 196) 15) Zse 13) Zve 6) Zue 16) Tnc 2) 14) TRb 9) Tzy 148) TyC 143) TqD 136) 216) TDa 3) 35) TZt 171) 206) 188) TDl 44) TQo 59) Tbl 41) 11
    have Tghc:= R Tyt (R Tbt (R TBt (R (R (R TYt (R TeO (R (R Tmn ZAf 18) ZZn 54) 82) 118) Zeq 128) ZMi 94) 120) 78) 112
    have TJic:= R Tpy TPg 25
    have TKic:= R (R TPf ZYi 93) ZZi 87
    have TLic:= R TKn TWf 22
    have TOic:= R (R TXD (R Tgh TLic 30) 54) Thf 18
    have TVic:= R TyTb TAD 147
    have TVjc:= R (R TwY (R (R (R (R Tby (R (R (R (R (R THf TWib 4) (R (R TyTb ZAj 51) ZTj 4) 36) Tadb 8) TBW 24) Zcr 147) 23) TND 202) TxD 196) Tgy 198) 15) TDa 3
    have TPkc:= R (R TIfc (R TXcb (R ZXs (R (R (R (R Tvgb (R (R (R (R TXcb (R ZSs (R (R ZNl (R ZTs (R (R Tkl (R Tll (R ZXs (R (R (R (R (R (R (R (R (R Tfh (R Tgh (R (R TVjc (R (R TFf (R THf (R (R TBW (R (R (R (R (R TFf (R Tby (R TVic Tcec 51) 198) 19) (R (R (R (R (R Zod (R ZRe Tub 7) 15) TWl 13) TNj 39) (R ZQq Zqq 201) 139) (R ZHq Zqq 201) 135) 45) TIi 16) TFi 31) TGg 8) 202) Thg 23) 24) 19) Tka 4) 2) TOg 29) 30) 25) Thf 18) TRXb 22) TXj 38) TDa 3) TjC 160) Tzy 148) TyC 143) TDy 154) 216) 34) 46) TPu 170) 208) 35) TZt 171) 206) 188) TDl 44) TQo 59) Tbl 41) 11) (R TXcb (R ZXs (R (R (R (R (R ZTs (R (R Tll (R (R (R Tvgb (R (R (R (R TXcb (R ZSs (R (R ZNl (R (R ZTs (R (R Tkl (R Tll (R (R (R ZXs (R (R (R (R (R Tgh (R (R TOic TFp 56) ZJp 62) 30) Thf 18) ZIs 182) TNB 204) TDy 154) 216) TWt 178) TXj 38) 34) 46) TPu 170) 208) TDa 3) 35) TZt 171) 206) 188) TDl 44) TQo 59) Tbl 41) 11) (R (R (R Tgh (R THf TJi 24) 30) Tka 4) Tgf 18) 2) TJic 9) 34) TPu 170) 208) TDl 44) Tbl 41) TDy 154) Tzy 148) 216) 188) 64) TJic 9) TDy 154) 216) 188) 26) TPXb 12
    have Tolc:= R (R TMy Tfm 45) Tlm 38
    have TSmc:= R TPkc (R (R (R (R TXcb (R ZTs (R (R Tvgb (R (R ZSs (R (R ZNl (R (R Tjl (R (R (R (R (R (R (R (R (R (R ZXs (R (R (R (R (R (R (R (R (R (R (R Tdh (R (R (R (R (R THf (R TEf (R (R (R Tby (R TWib (R (R Zec Tlg 7) Tjcb 40) 8) 23) Tmb 6) TGhb 51) 19) 4) TVh 29) Tai 22) (R u32 Zhj 32) 16) TJi 24) 30) (R ZTs (R (R (R (R (R (R (R (R TwY (R ZXs (R (R (R (R (R (R (R Tkn (R (R TKn (R THf (R TEf (R (R TWib (R Tuf (R (R (R TMi (R TcD (R (R (R Zwm Zqs 173) Ztq 207) ZPe 13) 45) 31) ZDj 39) TJe 16) 51) 8) TIf 23) 19) 4) 22) TBW 24) 54) Zyh 30) TOg 29) Two 49) Tuo 61) TjC 160) Tzy 148) 216) 15) TND 202) ZIs 182) Zcr 147) TxD 196) TDa 3) Thf 18) TWt 178) 208) 25) TVi 38) TTi 36) Thf 18) TFp 56) TDp 62) Toc 14) Tzy 148) TDy 154) TqD 136) 216) TWt 178) ZWr 163) ZIs 182) TMbb 204) ZFq 134) Tgy 198) TDa 3) Tgc 9) Tpc 2) 34) (R (R (R (R (R (R (R TXcb (R ZTs (R (R (R (R Tmn (R TfE TLic 30) 54) TON 38) Thf 18) TWt 178) 208) 188) ZIs 182) TMbb 204) TDa 3) Til 34) TDp 62) TFp 56) 46) 35) TZt 171) 206) TQo 59) 11) TPu 170) 208) 188) Tbl 41) TDl 44) TPXb 12) 10
    have TXmc:= R (R Tby (R (R (R TFf TWib 4) Thg 19) (R (R Tby TBg 23) (R u20 Zbh 20) 22) 8) 23) Tgy 198
    have TZmc:= R Tjt (R TIfc (R (R Tbhc (R (R TXcb (R ZSs (R (R Tbhc (R (R (R (R (R ZNl (R ZWs (R (R ZTs (R (R ZXs (R (R Tvgb (R (R (R (R (R Tymb (R (R TKmb (R (R (R (R TUs (R TCt (R TPs (R Tft (R (R (R (R (R Tst (R TOw Zsf 80) 100) Tjv 108) TYfc 36) Tfm 45) Tlm 38) 79) 72) 62) 76) Tghc 126) THg 56) TGg 8) 24) Tia 4) 2) Zzc 74) ZAm 110) Til 34) ZXc 75) 11) Tzy 148) 216) TWt 178) 208) TQx 164) 214) 35) TDl 44) TQo 59) Tbl 41) TiZ 15) 27) TZt 171) 206) 188) (R (R TCt (R (R Tvgb (R TXcb (R ZSs (R ZXs (R (R (R (R (R ZNl (R (R (R (R TUs (R (R (R (R (R (R Tyt (R Tft (R TPfc (R TUhb (R (R (R TCC (R Tst TbYb 100) 120) Zyj 36) Ztf 80) 64) 39) 79) 112) ZAm 110) Zue 16) Zwe 30) TND 202) Tnc 2) 76) TiZ 15) TRb 9) TDa 3) 35) TZt 171) TDl 44) Tbl 41) TjC 160) 216) 206) 188) 11) TQo 59) 126) Tnm 62) 14) 27) TPXb 12) 10) 90
    have Tdnc:= R (R Tby Tyi 23) Tvi 29
    have Tonc:= R (R (R (R TMi (R (R (R Tby (R ZRe (R (R (R TGf TWib 4) Tlg 19) ZQb 8) 7) 23) Zre 13) TWh 29) 30) TGe 16) Tdnc 31) Tgy 198
    have TSoc:= R (R TPkc (R (R (R (R (R (R (R TXcb (R Tvgb (R ZXs (R ZTs (R ZSs (R (R (R (R (R (R (R (R (R ZNl (R (R (R (R Tjl (R (R (R (R Ttib (R TwY (R (R (R (R (R (R (R THf (R Tonc (R TWib (R (R (R TMi (R Zye ZPe 13) 31) ZHb 6) Tdi 30) 8) 22) 4) TRb 9) TGe 16) (R (R (R TyTb TWib 4) Tdub 51) TGg 8) 24) Zcr 147) TxD 196) TNB 204) 15) 14) TVi 38) Tma 2) Tix 36) 34) (R TZmc TSmc 26) 46) (R Tvgb (R (R (R (R TXcb (R ZSs (R (R ZNl (R (R ZTs (R (R ZXs (R (R (R (R (R TPkc (R (R (R (R (R (R Ttib (R TwY (R (R (R (R (R (R Tjl (R (R (R Tonc (R (R TBW (R (R (R Zye Tlb 6) Zce 13) TGg 8) 29) TJi 30) 24) TVi 38) Tix 36) 34) TZmc 46) ZFq 134) TGe 16) TND 202) Tgy 198) 15) 14) Tff 22) Tla 2) TPXb 12) TSmc 26) TRb 9) 10) TjC 160) Tzy 148) TyC 143) TpD 142) 216) TPu 170) 208) TDa 3) 35) TZt 171) 206) 188) TDl 44) TQo 59) Tbl 41) 11) 18) TDa 3) 35) Tow 179) TZt 171) TPu 170) TpD 142) TyC 143) Tzy 148) TjC 160) TRb 9) 206) 208) 216) 11) 188) TFp 56) TDp 62) TQo 59) Tbl 41) TDl 44) TPXb 12) 10) TSmc 26
    have Tbpc:= R TnBb TMj 38
    have Tipc:= R THf (R TEf (R TWib (R (R (R Txu (R TYD Zyh 30) 25) TJe 16) ZLn 49) 8) 19) 4
    have TXqc:= R (R TEf TXmc 24) TnF 19
    have Tzrc:= R TOi TWh 30
    have TIsc:= R (R (R TKB (R (R (R (R TYo (R ZSs (R (R ZNl (R (R ZWs (R (R ZTs (R (R ZXs (R (R TPkc (R (R (R (R (R (R (R TKB (R (R (R (R TYo (R ZSs (R (R ZNl (R (R ZXs (R (R (R (R (R Tymb (R TwY (R (R (R (R (R (R Tonc (R (R TBW Tzrc 29) Tdnc 31) 24) Tgy 198) TND 202) TGe 16) (R (R TYD Tdi 30) TDg 24) 22) TGe 16) 15) 14) TRb 9) TjC 160) Tzy 148) TyC 143) 216) TDa 3) 35) TZt 171) 206) 188) TDl 44) TQo 59) Tbl 41) 11) (R (R TKmb (R Tjl (R (R (R ZFt (R Znt (R ZDt (R Zgt (R (R TOw Zyf 80) Zlm 108) 72) 100) 76) 112) Tbhc 90) TGg 8) 46) 24) Tma 34) 2) (R (R (R (R (R (R Tjl (R (R Tymb (R (R (R TKmb (R TBj (R TyTb (R (R (R (R Zil (R Zfr TLD 202) 168) TVj 38) THg 56) TGg 8) 147) 40) 24) Tla 18) Tia 4) 2) TPfc 14) 46) TTi 34) ZAj 51) Zyj 39) Tbl 41) TDl 44) 36) TPXb 12) Zzc 74) ZXc 75) TRb 9) 10) Tzy 148) 216) TPu 170) 208) TQx 164) 214) TDa 3) 35) TZt 171) 206) 188) TDl 44) TQo 59) Tbl 41) 11) TSoc 64) (R (R (R (R (R TYo (R (R TPkc (R TKB (R ZSs (R (R ZNl (R (R (R (R (R (R (R TwY (R (R (R TYo (R ZTs (R (R ZXs (R (R (R (R ZSs (R (R (R Tjl (R (R (R (R Tdh (R (R (R (R (R (R (R TEf (R TNi (R Tuf Tyi 23) 31) 19) TBW 24) Zyh 30) TOg 29) (R Tipc TBW 24) 51) TOg 29) Tuo 61) 25) (R (R TVjc TVh 29) Tai 22) 30) Tix 36) Thf 18) 34) (R (R (R (R (R (R (R (R (R (R TwY (R (R (R (R TYo (R ZVs (R (R ZTs (R (R ZXs (R (R (R (R ZSs (R (R (R (R TLx (R (R TfE (R (R TyTb (R (R (R (R (R (R TSgb (R (R (R ZLm (R (R (R (R Tdh (R (R (R (R TEf TnF 19) TBW 24) TVh 29) Tai 22) 30) (R (R (R (R (R (R (R (R (R (R Tby (R TGf (R (R TWib (R TMi TJe 16) 8) Tyi 31) 4) 23) TBW 24) Tgy 198) TND 202) TnF 19) (R (R Zug Zsr 150) Ztq 207) 22) TBW 24) Zyh 30) TOg 29) TND 202) 25) TZj 54) (R u37 Zxk 37) 6) 38) (R (R (R (R (R Tipc (R (R TBW (R (R (R TjD TOg 25) TVh 30) Tdnc 31) 29) TDg 22) 24) TWl 13) TVl 61) Tgy 198) TND 202) 45) TND 202) 51) Tbpc 39) (R TKn (R Tby (R (R TWy TCgb 19) ZUj 40) 23) 56) 36) TVh 29) Tai 22) Tci 62) 4) TON 38) 30) Tqdb 51) 54) Thf 18) Til 34) Tbl 41) 206) TjC 160) Tzy 148) TDy 154) 216) TWt 178) 208) TUy 184) 212) 188) TDl 44) TQo 59) Toc 14) 15) Tgy 198) Zus 174) ZIs 182) TMbb 204) Zcr 147) TxD 196) Tpc 2) TDa 3) TRb 9) 46) Tbl 41) 206) TjC 160) Tzy 148) TDy 154) 216) TPu 170) 208) 188) TDl 44) TQo 59) 15) TND 202) Zcr 147) TxD 196) Tpc 2) TDa 3) TRb 9) 35) TZt 171) 206) 11) 10) TPXb 12) 188) TSoc 64) TQo 59) Tbl 41) TDl 44) 26
    have TLsc:= R (R (R Tjl TPfc 46) TTi 34) Zyj 39
    have TUsc:= R (R Tvv Tgf 18) Tpc 10
    have TZsc:= R (R Tdh (R (R (R (R TEf (R Tby Tmf 23) 19) TBW 24) TVh 29) Tai 22) 30) TNg 25
    have Tjtc:= R TXcb (R (R (R ZXs (R (R (R (R (R (R TZsc Thf 18) Tzy 148) Tgy 198) TND 202) TUsc 2) TDy 154) 216) Znd 3) Zjd 9) 188
    have TAtc:= R TIsc (R Tvgb (R (R (R (R TXcb (R ZSs (R (R ZNl (R (R TIfc (R (R Tymb (R ZTs (R (R (R TLsc Zjd 9) Znd 3) TPu 170) 208) 14) TPXb 12) 10) Tjtc 26) 35) TZt 171) 206) 188) TDl 44) TQo 59) Tbl 41) 11) 27
    have TZtc:= R Tyt (R (R (R (R ZNl (R (R (R TUs TUcc 76) Zxj 99) ZDj 51) 35) TDl 44) TQo 59) Tbl 41) 112
    have Tovc:= R (R TIsc (R Tvgb (R (R (R (R (R (R (R (R TIsc (R TXcb (R ZTs (R (R (R (R Tvgb (R ZSs (R (R ZNl (R (R TIfc (R Tymb (R ZXs (R (R (R (R Tjl (R (R (R (R (R (R (R (R (R TSgb (R (R (R TJib (R TDib (R (R TWib (R (R (R TcD (R (R (R Tth (R (R Tvh (R (R Tey TRb 9) Tui 29) 11) (R (R (R Tth ZPf 19) Twi 31) TTo 59) 23) 31) Tqf 19) (R (R (R (R TkD (R TMi Zre 30) 13) ZMh 31) Tuo 61) TMe 16) 25) 45) TPfc 46) Tff 22) 8) TQsb 38) 18) 4) Tdn 49) Tqf 19) 51) TNB 204) TZtc 39) TAtc 36) TWt 178) TAy 155) Znd 3) Zjd 9) TFp 56) 34) (R (R (R (R (R (R (R TMi (R (R (R (R TEf (R (R TLf Tff 22) Zor 149) 18) ZOh 19) Twi 23) Tui 29) 31) Zue 16) Zwe 30) Tgy 198) Tnc 2) TRb 9) TDa 3) 46) Tzy 148) TjC 160) 216) 14) 10) Tjtc 26) 35) TZt 171) 206) 11) TPXb 12) TQo 59) TPu 170) 208) 188) 27) Tbl 41) TDl 44) (R (R (R (R (R (R (R TXcb (R ZSs (R (R ZNl (R (R ZTs (R (R ZXs (R (R (R (R (R (R (R (R TSgb (R TFW TTn 55) 51) ZMs 183) TNB 204) (R (R (R TBW (R (R Tth (R (R Tmn TZtc 34) TAf 18) 19) TQg 25) 29) ToM 54) TMj 38) 39) TAg 23) (R u32 Zej 32) 31) TFp 56) TAy 155) 216) TWt 178) 208) Tow 179) 35) TZt 171) 206) 188) TDl 44) TQo 59) Tbl 41) TND 202) ZIs 182) TAtc 36) 24) TNB 204) Znd 3) TPXb 12) Zjd 9) 11) 27) TDp 62
    have Tzvc:= R (R ZXs (R (R TEnb (R (R (R (R Tby (R TDib Tff 18) 22) Tui 29) Twi 23) ZOh 19) 31) TjC 160) 216) Tgy 198
    have TBxc:= R (R (R TIsc (R TXcb (R ZTs (R (R Tvgb (R (R TIfc (R (R TIsc (R Tvgb (R TXcb (R (R TIfc (R ZTs (R (R (R (R (R Tymb (R (R (R (R (R (R TIsc (R Tvgb (R (R (R TXcb (R ZTs (R (R (R (R TIfc (R Tymb (R (R (R ZXs (R (R (R Tjl (R (R TUhb Zue 16) Zwe 30) 46) (R (R (R (R TIsc (R Tvgb (R (R (R TXcb (R (R (R TIfc (R Tymb (R Tzvc Tovc 64) 14) 10) Tjtc 26) TQo 59) 188) Znd 3) Zjd 9) 11) 27) TPXb 12) TDl 44) (R (R (R TIsc (R Tvgb (R (R (R TXcb (R ZTs (R (R (R (R (R ZSs (R (R ZNl (R (R TIfc (R Tymb (R (R (R ZXs (R (R (R (R (R (R (R (R (R (R TBW (R (R (R (R TOi (R THec Zqe 13) 16) TWh 30) Tui 31) TWib 4) 29) THg 56) TGg 8) TND 202) ZIs 182) TNB 204) TVi 38) TjC 160) TAy 155) Tzy 148) 216) Tovc 64) (R TLsc Tbl 41) 36) 14) 10) Tjtc 26) 35) TZt 171) 206) TQo 59) Tbl 41) TWt 178) TPu 170) 208) 188) Znd 3) Zjd 9) 11) 27) TPXb 12) TDl 44) 24) 34) TjC 160) 216) TND 202) Tovc 64) 14) 10) Tjtc 26) Tbl 41) TPu 170) 208) 188) Znd 3) Zjd 9) 11) 27) TPXb 12) TDl 44) (R (R (R (R (R (R TXcb (R Tymb (R Tvgb (R (R Tzvc Znd 3) Zjd 9) 11) 14) 188) TDl 44) TQo 59) TBW 24) TYJ 29) Tnm 46) 62) Tovc 64) TND 202) 14) TPXb 12) Zjd 9) Znd 3) Tdu 190) 208) 10) Tjtc 26) 188) 11) 27) (R (R Tjl TZmc 46) Tma 34) 2) 10) Tjtc 26) 11) TPu 170) 208) 188) 27) Tbl 41) TDl 44
    have TCxc:= R Tjt TRfc 90
    have Tozc:= R (R (R TXcb (R ZTs (R (R (R TBxc (R (R (R ZXs (R (R (R ZVs (R (R (R ZSs (R (R ZNl (R Tvgb (R (R (R (R Tkl (R Tll (R TXD (R Tfh (R Tgh (R (R (R (R (R (R (R (R (R (R (R Tuw (R (R (R (R TRw (R (R TOic (R TCgb TFp 64) 56) Tjcb 40) 19) ZIs 182) ZWr 163) TXmc 24) 23) TXqc 51) TND 202) TNB 204) TOg 29) TPg 9) TWf 22) TTi 36) TXi 2) Tim 62) Thm 38) 30) 25) 54) 34) 46) Thf 18) (R (R (R Tvgb (R (R (R (R TXcb (R ZSs (R (R ZNl (R (R (R (R ZWs (R (R ZXs (R (R (R (R TpRb (R TwY TKe 15) 16) TZsc 27) Tzy 148) TDy 154) 216) TWu 176) 214) Tgy 198) TND 202) TDa 3) 35) TZt 171) 206) 188) TDl 44) TQo 59) Tbl 41) 11) Tgc 9) Tpc 2) 10) TDa 3) 11) 35) TZt 171) 206) TQo 59) TUy 184) 212) TDy 154) Tzy 148) 216) TWt 178) Thf 18) 48) TPXb 12) TPu 170) 208) 188) Tbl 41) TDl 44
    have TPAc:= R (R TIfc (R TBxc (R (R (R (R (R TXcb (R Tvgb (R ZTs (R ZSs (R ZWs (R (R (R (R (R ZNl (R (R (R TBxc (R (R TIfc (R (R (R (R (R (R (R Tap TBl 44) TQo 59) (R ZTs (R ZWs (R (R (R Tjl (R TSbb (R (R Tymb TNe 14) Tma 2) 16) 34) TWu 176) TPu 170) 214) 208) 188) Tbl 41) TDl 44) TPXb 12) (R (R (R (R TXcb (R ZSs (R (R ZNl (R ZWs (R (R ZTs (R (R ZXs (R (R Tvgb (R (R TIfc (R TBxc (R (R (R (R (R Tymb (R (R (R TKmb (R THjb (R TIN (R TFf (R (R (R (R (R (R (R (R TmM (R ToM (R (R ToM (R ZIs TIv 204) 182) (R (R ZGs (R (R (R Tuf (R (R (R (R TjD (R TFu TIi 16) 30) TCF 13) ZOh 31) Zmd 15) 27) TsD 147) (R ZTq Ziq 193) 141) 194) Tjk 40) 29) 182) 39) TDa 3) Thg 23) TTf 22) THg 56) Tdn 51) Tso 61) Two 25) 19) 54) 49) 24) Tla 18) Tia 4) 2) Tjm 14) Thm 38) Tem 45) TPXb 12) 48) 10) Tozc 26) 11) Tzy 148) 216) TWt 178) 208) TWu 176) 214) 35) TZt 171) 206) 188) TDl 44) TQo 59) Tbl 41) 46) 10) Tozc 26) 48) (R (R (R (R Tjl (R (R (R (R (R TYo (R TKB (R ZTs (R ZSs (R (R (R Tjl (R ZNl (R Tqmb Tma 2) 35) 34) TZt 171) TPu 170) 206) 208) 11) 188) TQo 59) Tbl 41) TDl 44) (R Zon (R (R (R Tfx Tjk 39) (R (R (R TDNb (R (R TkD Zre 13) Tcp 61) 30) Tbl 41) Tnm 46) 45) TXi 2) 40) 14) 34) TZcb 38) TCp 64) Tim 46) 62) TDa 3) 35) TWu 176) TZt 171) TPu 170) TRb 9) 214) 206) 208) 11) 188) TQo 59) Tbl 41) TDl 44) TPXb 12) 48) 10) Tozc 26
    have TfBc:= R (R TDcb Zwf 80) ZRm 110
    have TgBc:= R (R TFf TEa 19) TBa 4
    have TnBc:= R (R (R (R TcD (R TMbb (R (R ZPl TgBc 35) Zld 11) 3) 204) ZZm 45) Zan 39) Tbl 41
    have TwBc:= R (R ZPl (R (R TFf Tza 4) TCa 19) 11) TgBc 35
    have TrCc:= R (R (R Tll (R Tfh (R (R (R Tkl (R Tll (R TXD (R Tfh (R (R TGbb (R TNB TPg 9) 204) TXi 2) 25) 54) 34) 46) Thf 18) (R (R (R (R (R ZPl TwY 11) Zan 15) Tnk 35) TPg 9) TXi 2) 39) 25) 34) Tbl 41) Thf 18
    have TsCc:= R TXqc TOg 29
    have TPDc:= R TXcb (R ZXs (R (R (R (R (R (R TXcb (R ZSs (R (R ZTs (R (R (R ZXs (R (R (R TPAc (R (R (R (R (R (R TXcb (R ZSs (R (R ZTs (R (R (R ZXs (R (R (R TPAc (R (R (R (R (R (R (R (R (R Tkl (R TXD (R (R (R Tgh (R (R TKn (R TOL (R (R ZHs (R (R Tbpc (R Zts Zqq 201) 174) ZWm 48) 202) Tbi 14) 39) 182) TON 38) 30) TRXb 22) TLZ 45) 54) 46) Tbl 41) Thf 18) (R (R (R (R TUs (R TCt (R TBt (R Tbt (R (R Tyt (R (R (R (R (R (R TcD (R Tjl TVi 34) 38) TcO 46) TNB 204) TwBc 3) ZUm 45) ZWm 39) 48) (R (R (R (R (R Tjl (R TLx (R TfE TIcb 30) 54) 46) TPu 170) TWt 178) (R Toy TfBc 100) 34) Zeq 128) 112) 78) 120) 126) 76) Tgc 9) Tpc 2) Toc 14) 10) Thf 18) TQo 59) Tbl 41) TDl 44) TPXb 12) 47) Tzy 148) TDy 154) 216) TPu 170) TWt 178) 208) TZt 171) 206) 188) (R (R (R TrCc (R (R (R (R (R (R (R (R Tjl (R (R (R ZLm Tvib 48) TUl 45) TON 38) 46) (R (R (R (R TXcb (R ZXs (R (R ZSs (R (R (R (R (R ZTs (R (R (R TrCc (R (R (R (R (R (R (R (R ZPl (R (R TSgb (R TcD (R (R TsN (R (R Txu (R TsCc TFn 22) 25) TYl 61) 54) Tdn 49) 45) 51) Tnk 39) 35) TwY 11) TnBc 15) TVi 38) TTi 36) Tpc 2) Tgc 9) TMbb 204) 10) TWt 178) TPu 170) 208) TDy 154) TwBc 3) Thf 18) TZt 171) 206) Tzy 148) 216) 188) TDl 44) Tbl 41) TQo 59) 34) Zus 174) Tgy 198) TMbb 204) Tgc 9) Tpc 2) Toc 14) 10) TwBc 3) Thf 18) 56) TQo 59) Tbl 41) TDl 44) TPXb 12) 47) Tzy 148) TDy 154) 216) TPu 170) TWt 178) 208) TZt 171) 206) 188) (R (R (R (R (R Tvv (R (R (R TZsc Tgy 198) TND 202) Tgc 9) 10) Thf 18) Thdb 3) TUsc 2) TNg 25) 27) Tbl 41) TDl 44) Tzy 148) TDy 154) 216) 188
    have TxFc:= R (R (R (R TXcb (R ZXs (R (R (R (R TPDc (R (R TPDc (R TXcb (R ZSs (R (R ZTs (R (R (R ZXs (R (R (R TPAc (R (R (R (R (R (R (R (R TrCc (R (R (R (R (R (R (R (R (R (R (R TcD (R (R (R (R ZPl Zod 11) Zan 15) Tnk 35) ZPq 139) 39) TDD 200) TMbb 204) Tbl 41) Tpc 2) Tgc 9) (R (R (R (R (R ZPl (R TSgb (R (R TsN (R Txu (R TsCc TJn 22) 25) 54) Tdn 49) 51) 35) TYl 61) TNj 39) Tix 36) TwY 11) 45) (R (R (R (R (R (R (R (R Tolc (R TFnb TwY 11) 39) TnBc 15) Tgy 198) TwBc 3) Tbl 41) Tpc 2) Tgc 9) Tlm 38) 46) TnBc 15) Tgc 9) Tpc 2) 10) TwBc 3) Tmdb 38) Thf 18) TQo 59) Tbl 41) TDl 44) TPXb 12) 47) Tzy 148) TDy 154) 216) TPu 170) TWt 178) 208) TZt 171) 206) 188) 62) (R (R (R (R (R Tvv (R Tdh (R (R (R (R (R Tuw (R (R TRw (R Tlx Tig 31) 24) Tmf 19) 23) TND 202) ZDi 22) Zvi 29) Tgc 9) 30) 10) Thf 18) Thdb 3) TUsc 2) TNg 25) 27) 62) TDy 154) Tzy 148) TAy 155) 216) 188) TQo 59) Tbl 41) TDl 44
    have TMFc:= R TNG Zjd 11
    have TdGc:= R (R Txu TQg 25) Tdp 61
    have ThGc:= R (R (R Tuw (R (R (R (R (R TOi TAi 31) Zof 16) ZOr 159) (R Zar Zqq 201) 144) TAu 200) 202) TGg 8) TAg 23
    have TmGc:= R (R TEf TlN 24) Tcec 19
    have TRGc:= R (R (R (R TYo (R ZTs (R (R Tjl (R (R (R ZSs (R (R (R (R (R ZXs (R (R (R (R TPAc (R (R Tqp (R Tsp (R (R (R (R (R (R ZPl (R (R TAib (R TEv TmGc 23) 51) Tnk 39) 35) Ttib 11) TwBc 3) TJn 22) Tin 18) Tdp 29) 54) 61) TDNb 45) 47) TxFc 26) TPXb 12) Tzy 148) 216) Tdu 190) Tmdb 38) TZt 171) Tow 179) 206) Tix 36) TXi 2) 34) TPu 170) 208) 188) TQo 59) Tbl 41) TDl 44
    have TpHc:= R (R (R Tkn (R (R (R Txu (R (R Tuw TmGc 23) TSg 29) 25) TJn 22) ZHp 61) 54) Tow 179) Tdn 49
    have TgIc:= R TXcb (R ZSs (R (R (R ZTs (R (R (R (R ZXs (R (R (R (R (R (R TPAc (R (R (R (R (R (R (R (R (R Tjl Tpv 170) TCp 64) Tim 46) (R (R (R Tddb TCp 64) Tim 46) (R Tvib (R TcD (R (R (R (R (R TRGc (R (R (R (R (R ZNc (R (R TXcb (R ZXs (R (R TcD (R TMy (R (R (R ZNc (R (R Todb TRb 11) TKkb 35) 9) TBD 163) TTD 138) 198) 204) Tzy 148) 216) 188) (R TIv (R (R (R TRu (R TGf (R (R Zwb Trkb 8) Tog 31) 4) 55) Tof 19) Tba 3) 23) 51) 9) Tei 22) TBW 24) TzD 138) TyD 132) 30) TXi 2) TJM 29) Tix 36) TOD 202) 204) 198) 10) 34) Tim 46) ZUm 45) ZWm 39) Tbl 41) TQo 59) 47) TxFc 26) TPXb 12) TDp 64) TjC 160) Tzy 148) 216) TPu 170) Tdu 190) Tmdb 38) 208) TDl 44) Tow 179) 206) 188
    have TiIc:= R (R TGf Zwb 4) Tadb 8
    have TDIc:= R ZNc (R Tmgb (R ZKq (R (R TvD (R TuD (R (R (R (R TGf (R ZPl Tza 11) 4) (R u20 ZKf 20) 19) Tnk 35) TBW 24) 23) 39) (R ZMq Zqq 201) 202) 194) 3) 138
    have TeJc:= R (R TXcb (R ZSs (R (R (R ZTs (R (R (R (R ZXs (R (R (R (R (R TPAc (R (R (R (R Tddb (R (R Tjl (R (R TRGc (R (R (R (R TDIc (R (R (R ZPl (R (R TAib (R (R TMy (R (R TEv (R Tegb (R (R TiIc TBW 24) TyD 132) 15) 23) TOD 202) 198) Tcec 19) 51) Tnk 39) 35) TRb 11) Tba 3) 9) (R (R (R (R (R Top TUl 46) Tcp 61) (R (R (R (R Txu (R Tmgb TTb 9) 25) TwBc 3) Tfn 49) Tin 18) 54) TYl 61) TZt 171) 45) Tei 22) TXi 2) 30) TJM 29) 34) Tix 36) 10) Tbl 41) TQo 59) TPXb 12) 47) TxFc 26) TDp 64) TjC 160) Tzy 148) 216) TPu 170) Tdu 190) Tmdb 38) 208) TDl 44) TZt 171) 206) 188) TgIc 48
    have TGJc:= R (R Tjt (R TUs (R Tbt (R (R (R TMt (R ZKe THC 70) 82) (R ZXd (R (R ZHt Zlm 100) Zbi 91) 108) 92) ZSc 74) 78) 76) 90) Zcf 80
    have TwLc:= R (R (R TMy (R (R Tegb (R (R Tgy (R (R (R TwBc (R ZPl (R (R TKkb (R TBW TYdc 29) 24) Tin 54) 35) 18) TJjb 51) Zld 11) 3) TBD 163) 15) TOD 202) 198) TQo 59) TDp 64
    have TgPc:= R TXcb (R ZSs (R (R ZTs (R (R (R ZXs (R (R (R (R (R (R (R (R (R TPAc (R TeJc (R (R (R TXcb (R ZVs (R (R ZWs (R (R ZSs (R (R (R (R ZTs (R (R (R (R (R ZXs (R (R (R (R (R (R (R (R (R Tll (R (R (R (R Tolc (R (R (R (R ZPl (R (R (R (R Tmgb (R Zod (R (R ZPq (R TyTb Tsu 147) 200) Tia 4) 139) 2) TwBc 3) (R (R (R Tmgb (R TDIc (R (R (R (R (R TGf (R TSR (R (R TRR (R (R TOi (R (R Tby TCD 198) TMh 29) 31) Zof 16) 25) TGg 8) 54) 24) TXh 30) TKf 23) Tza 4) TCa 19) 29) 3) Tff 22) Tla 2) 18) Ttu 51) 11) Zan 15) Tqk 55) Tnk 35) 39) ZZq 144) (R (R (R ZNc (R (R (R (R THjb (R TyTb Tdn 51) 49) Tla 18) Tia 4) (R u1 Zxa 1) 3) 2) TAD 147) TzD 138) 198) (R (R (R (R (R (R (R (R (R (R (R (R ZPl (R (R (R Tegb (R (R (R TAib (R (R (R (R TAib (R TcD (R (R TMy (R (R (R Tmn (R TyTb (R (R (R (R (R TEf (R TNi (R (R (R (R TcD (R Tuf TRD 147) 204) ZAj 51) Zyj 39) Tkg 23) 31) 19) (R (R (R TBW (R (R (R TOi (R ZQe TKh 13) 30) Tvi 31) Tub 7) 29) TAg 23) (R TBW (R TjD ZOe 31) 29) 16) 24) TXa 8) ZKp 30) ZHp 61) 4) 54) TOD 202) TAD 147) 198) (R ZIq Zsq 203) 135) 204) 36) Tnk 39) TUl 45) (R (R (R TSR (R (R TEv (R (R (R (R TBC (R (R (R TGf (R TYfc (R Tdo Tkgb 55) 56) 19) (R (R (R (R (R TrD TBf 19) TDf 24) (R (R (R Zpo u53 53) u63 63) (R TGf (R Tfo ZUj 40) 4) 56) 55) TBf 19) Tzy 148) 4) ZNe 7) 16) Tadb 8) Tyi 31) TBW 24) 23) TXh 29) 30) TRR 54) Tff 22) 18) 36) (R (R TpHc (R Tjn TRR 54) 18) Tdn 49) 51) ZLs 183) 15) TOD 202) Tnk 39) 35) (R u1 Zpc 1) 13) TTb 25) TRb 11) Tba 3) TQo 59) TDp 64) TjC 160) Tzy 148) TyC 143) TZt 171) TUl 45) 9) 10) (R TPAc (R TeJc (R (R (R TXcb (R ZSs (R (R (R (R ZTs (R (R (R ZXs (R (R (R (R (R (R (R (R (R (R (R TwLc (R (R (R ZPl (R TwY (R (R (R TwBc (R (R TGf (R (R (R (R (R ThGc TaUb 29) (R (R (R Tby (R Txu TCD 25) 198) ZIp 61) TXh 29) 30) TAg 23) Tin 54) Thn 49) 24) TCjb 22) 18) Tza 4) TCa 19) 3) 11) Zan 15) Tnk 35) 39) (R (R (R TeJc (R (R (R TXcb (R ZSs (R (R (R (R ZTs (R (R (R (R ZXs (R (R (R (R (R TPAc (R (R (R (R (R (R (R (R (R (R (R (R Tegb (R (R ZPl (R TAib (R TpHc (R (R (R (R TAib (R TMy (R (R (R (R TEv (R TiIc Tcec 19) 23) TBW 24) TOD 202) TyD 132) 198) 51) TYdc 29) Tin 54) Tff 22) 18) 51) 35) Zid 11) 15) TOD 202) TZt 171) TUl 45) Tba 3) (R (R (R (R (R (R ZPl (R Tyt (R (R (R (R (R (R (R (R (R Tkn (R (R Tpp (R (R (R (R (R (R (R Tuw (R TyTb (R TEf (R (R (R TBC TGJc 16) Tkg 31) Zlb 68) 19) 4) 23) TBW 24) Zfr 147) (R (R (R (R (R THf (R (R Zwb (R Zec TGJc 16) 8) Zlb 68) 4) (R (R (R Tby (R TVic Zwb 4) 198) TGg 8) TAg 23) 24) Tmb 6) (R ZGq Zqq 201) 134) (R ZCq Zqq 201) 132) 202) Tei 22) TXh 29) Zri 94) 30) Tso 61) 49) TDp 64) TXi 2) TTi 36) (R (R (R ToD (R (R (R (R TNi (R (R Tnt (R TUs (R Tjt (R (R (R ZXh (R (R ZAt (R ZNt (R (R (R (R Tga Tcbb 67) TlB 66) Zlm 108) Ztf 80) 100) 79) TWo 115) 123) TUg 89) Zbi 92) 90) 76) 91) ZQi 95) 31) ThGc 24) ZIp 30) Tdp 29) 61) Thn 49) Tff 22) 18) Ttu 51) (R (R Txu Tfn 49) ZHp 61) 54) TWb 25) ZXc 75) 112) 11) Zan 15) Tqk 55) Trk 7) Tkk 40) Tnk 35) 39) Tba 3) Znc 73) Tbl 41) TQo 59) TPXb 12) TxFc 26) 47) TDp 64) TjC 160) Tzy 148) TqD 136) 216) TWt 178) Tdu 190) Tmdb 38) 208) TDl 44) TZt 171) Tow 179) 206) 188) TgIc 48) ZAm 110) 46) TXi 2) TTi 36) 9) TTi 36) TXi 2) Tbl 41) TQo 59) TxFc 26) TPXb 12) TDp 64) TjC 160) Tzy 148) 216) Tdu 190) Tmdb 38) 208) TDl 44) TZt 171) Tow 179) 206) 188) TgIc 48) TUl 45) 46) 47) 34) Tbl 41) TQo 59) TxFc 26) TPXb 12) TDp 64) TjC 160) Tzy 148) 216) TPu 170) TWt 178) Tdu 190) Tmdb 38) 208) TDl 44) TZt 171) Tow 179) 206) TQx 164) 214) TUy 184) 212) 188) TgIc 48) TUl 45) 46) 47) (R (R (R (R (R (R (R (R TrA Tpv 170) TDl 44) Tbl 41) TQo 59) (R (R Tjl (R Tsp (R (R (R (R (R (R (R (R TEnb (R TEf (R Tby Tkg 23) 19) 31) Tgy 198) TXmc 24) TwBc 3) TJn 22) Tin 18) Tnc 2) Tfc 9) 54) 34) Tix 36) 10) TYJ 29) Tfi 30) Tnm 46) 14) Tbl 41) TQo 59) TDl 44) TPXb 12) TDp 64) TjC 160) Tzy 148) 216) TPu 170) Tdu 190) 208) TZt 171) 206) 188
    have TiPc:= R TEv (R Tegb ZWi 15) 29
    have TJPc:= R TPAc (R (R (R (R TgPc (R TVZ (R ZSs (R (R ZTs (R (R (R ZXs (R (R (R (R (R (R Tjgb (R TMFc (R ZPl (R (R (R (R TAib (R (R TiPc (R (R Tmn TJn 54) Tff 18) 22) TTi 34) 36) Tnk 39) Tqf 51) Tmf 23) 35) 31) 19) Zjd 11) Tba 3) Tbl 41) TQo 59) TAy 155) 216) TWt 178) Tmdb 38) 208) TZt 171) 206) 188) 27) TDl 44) Tim 48) TUl 45) 47
    have TXPc:= R (R Tby (R TDib Tmf 19) 23) TXmc 24
    have TfQc:= R (R TVZ (R ZXs (R (R ZSs (R (R (R TXPc TdGc 29) TJn 22) Tfn 49) 206) Tzy 148) 216) 188) Tgy 198
    have TjQc:= R (R TVZ (R ZXs (R TXPc Tzy 148) 216) 188) Tgy 198
    have TQQc:= R (R (R TgPc (R TVZ (R ZTs (R (R (R (R (R Tkl (R (R Tjl (R TeJc (R (R (R (R (R TVZ (R ZSs (R (R ZTs (R (R (R ZXs (R (R (R (R (R (R Tkn (R TjQc (R (R Trp ZFi 30) Tso 61) 22) 49) (R (R Trp Zwi 30) Tdp 61) 29) TfQc 54) TwBc 3) TQo 59) Tzy 148) 216) TWt 178) Tdu 190) 208) TZt 171) 206) 188) (R Tsp Tin 54) 18) Tfi 30) Tnc 2) Tfc 9) 14) 34) Tix 36) 10) Tbl 41) TPXb 12) TPu 170) Tdu 190) 208) 188) 27) TDl 44) TDp 64
    have TbSc:= R TQQc (R (R TPAc (R (R (R (R TgPc (R TVZ (R ZSs (R (R (R ZTs (R (R (R ZXs (R (R (R (R (R (R (R (R (R (R TVZ (R ZSs (R (R ZTs (R (R (R ZXs (R (R (R (R Tkn (R (R Tpp (R (R TjQc Tei 22) TXh 29) 30) Tso 61) 49) TwBc 3) TQo 59) Tzy 148) 216) TWt 178) Tdu 190) 208) TZt 171) 206) 188) TDp 64) (R (R (R (R (R (R (R Tolc (R Tby (R (R (R (R (R TrD Twi 31) Tmf 19) Tqk 55) Trk 7) TBW 24) 23) 39) TND 202) Tgy 198) (R (R ZPl (R TwLc Tnk 39) 35) Znd 11) 3) TdGc 29) Thn 49) Tff 22) 18) (R TVZ (R ZSs (R (R ZXs (R (R (R (R TfQc TwBc 3) Tin 18) TQo 59) Tzy 148) 216) TZt 171) 206) 188) 54) TTi 36) TXi 2) Tbl 41) TQo 59) TPXb 12) Tzy 148) 216) Tdu 190) Tmdb 38) 208) TZt 171) Tow 179) 206) 188) 27) TDl 44) Tim 48) TUl 45) 47) TJPc 9) 46
    have TYTc:= R (R (R TgPc (R TVZ (R ZSs (R (R ZTs (R (R (R (R (R ZXs (R (R (R TPAc (R (R (R (R TQQc (R (R (R (R (R Tll (R (R TSR (R (R (R TDIc Tei 22) TXh 29) TIN 2) 30) (R (R TgPc (R TVZ (R ZTs (R (R (R (R Tll (R TQQc (R (R (R TPAc (R (R ZSs (R (R (R ZXs (R (R (R (R (R (R (R TQQc (R (R (R (R (R TgPc (R TVZ (R ZTs (R (R (R (R Tll (R (R (R TPAc (R (R (R (R ZSs (R (R (R ZXs (R (R (R (R (R (R (R Tln (R (R (R Tmgb (R (R TKmb (R TQfc (R (R (R (R (R TgPc (R TVZ (R ZTs (R (R ZXs (R (R TPAc (R (R (R Tegb TgE 15) TiPc 31) TQo 59) 47) TAy 155) 216) Tmdb 38) 208) 188) 27) TDl 44) (R (R ZPl (R (R TOi (R Zof (R ZYq (R (R TTv (R TjD TGd 13) 29) (R ZUq Zkq 195) 141) 196) 144) 16) ZOh 31) 11) Tnk 35) 39) TGg 8) TAg 23) 19) 24) TYcb 15) 2) Two 25) TwBc 3) 49) TQo 59) TxFc 26) TPXb 12) TjC 160) TAy 155) Tzy 148) 216) TWt 178) TZt 171) 206) TDp 64) Tim 48) TUl 45) 47) Tnm 14) TJPc 9) 10) TbSc 34) Tbl 41) TPu 170) 208) 188) 27) TDl 44) ZHp 61) TJn 22) ZKp 30) 46) (R (R TRR (R TDIc TQg 29) 25) Tla 2) 18) TJn 22) TQo 59) TPXb 12) TxFc 26) Tzy 148) 216) Tmdb 38) TZt 171) 206) TUl 45) 47) Tnm 14) TJPc 9) 46) 10) TbSc 34) Tbl 41) TPu 170) 208) 188) 27) TDl 44) 54) 10) TbSc 34) TJPc 9) Tnm 14) TUl 45) 46) Tbl 41) TQo 59) TPXb 12) 47) TxFc 26) Tzy 148) 216) TPu 170) TWt 178) Tdu 190) Tmdb 38) 208) TZt 171) 206) 188) 27) TDl 44) TDp 64
    have TBUc:= R TVZ (R ZSs (R (R (R ZXs (R (R (R (R (R (R Tvib (R (R (R (R Tgy (R (R Thdb (R (R TwBc (R (R ZPl (R (R Tvz (R (R TKkb (R Tuw Tig 23) 24) Tff 22) 31) TQg 29) 35) TJjb 51) 18) Tpf 19) 25) Znd 11) 3) (R (R (R (R ZPl Tkj 35) ThSb 51) Zjd 11) Tba 3) 9) TBD 163) TOD 202) 198) ZUm 45) ZWm 39) TQo 59) TAy 155) Tzy 148) 216) TZt 171) Tow 179) 206) 188
    have TRUc:= R (R TVZ (R ZSs (R (R ZTs (R (R (R ZXs (R (R (R (R (R (R (R (R ThSb THjb 2) TQsb 38) TJjb 3) TaX 39) Tdn 49) Tbl 41) TQo 59) TAy 155) 216) TPu 170) TWt 178) 208) Tow 179) 206) 188) TDl 44
    have TXVc:= R (R (R (R TCt (R (R (R TPAc (R (R (R (R TXcb (R ZWs (R (R ZSs (R (R (R ZTs (R (R ZXs (R (R (R (R (R (R (R (R (R Tkl (R (R Tjl (R (R (R Tvib (R (R (R (R (R (R (R (R (R (R Tmgb (R (R (R TcD (R Zrn TUj 40) 38) TNe 16) TNB 204) 14) Tma 2) (R ZPl (R (R (R TAib (R (R ToD (R ThD (R (R TNi TOh 31) TLh 30) 29) 61) Tdn 49) 51) (R (R (R TAib (R TDac ZLs 183) 51) TOD 202) TAg 23) 24) TTb 25) 35) 9) (R TwY TRb 9) 11) TQo 59) TGp 64) TOD 202) (R (R TwBc (R ZNc (R (R (R (R Txu (R TCD (R Tzrc TuTb 31) 29) 25) (R ThD (R (R TOi TOh 31) TWh 30) 29) 61) TNe 16) Thn 49) 14) 18) Tba 9) 3) TzD 138) TOD 202) 198) TVi 38) TXi 2) 34) Tix 36) 10) Tbl 41) TQo 59) TDl 44) TxFc 26) TPXb 12) TYTc 62) TjC 160) Tzy 148) 216) TPu 170) 208) TZt 171) Tow 179) 206) TWu 176) 214) 188) ZXm 15) ZWm 39) ZUm 45) 47) TGp 64) (R TCxc Tjm 14) 46) 126) TPXb 12) TxFc 26) TYTc 62
    have TiWc:= R TXVc (R TXcb (R ZTs (R (R TPAc (R (R (R (R Tjl (R (R TBUc TVi 38) TXi 2) 34) Tix 36) Tbl 41) TDl 44) 47) TPu 170) 208) 188) 27
    have TqXc:= R TXcb (R ZVs (R (R ZWs (R (R ZTs (R (R (R ZXs (R (R (R (R (R (R (R TPAc (R (R (R (R (R (R (R TXVc (R (R TiWc (R (R (R (R (R TcO (R (R (R (R (R (R TUhb (R (R Tll (R (R (R ZNc TQfc 2) Tjgb 9) (R (R (R (R TBUc (R ZNc (R TBj (R TMFc (R (R (R Tmn (R ZGi TWf 22) 54) Tui 29) TBf 18) 31) 4) 9) 36) (R TKmb (R TIN ToM 54) 24) 2) Tucc 56) Tkgb 55) 19) 10) (R TiWc (R (R TXVc (R TPAc (R (R (R (R TBUc TTi 36) TXi 2) Tbl 41) TDl 44) 47) 27) Thm 38) 46) 34) 30) ZLs 183) ZHs 182) (R ZMr Zsq 203) 158) TTD 138) TOD 202) 204) Thm 38) Znn 16) Zmn 40) Tjm 14) 46) TRUc 51) 27) TGp 64) ZUm 45) ZWm 39) Tbl 41) TQo 59) TDl 44) 47) TxFc 26) TPXb 12) TYTc 62) TjC 160) TAy 155) Tzy 148) 216) TPu 170) TWt 178) 208) TQx 164) 214) TUy 184) 212) 188
    have TrXc:= R TCt TYTc 62
    have TpYc:= R (R TAib (R Zek (R Zgk (R (R TAn Zsl 120) ZKn 115) 116) 104) 51) Zxj 99
    have TOZc:= R (R Tjt (R (R TPAc (R (R (R (R Tjt (R TrXc (R (R (R TXcb (R ZTs (R (R Tjl (R (R (R Tkl (R (R (R (R ZSs (R (R ZXs (R (R TPAc (R (R (R (R (R (R Tyt (R Tst (R TUs (R (R Tnt (R Tft (R (R (R TaC Zud 75) Zbi 92) TUg 89) 79) 91) Zlm 108) 76) 100) 112) TNo 122) (R (R (R TMy (R TUs (R Tnt (R TRfc (R (R (R (R ZIh (R Tgy (R TwBc ZAf 18) 3) 82) Tfc 9) Zbi 92) TUg 89) 14) 91) 76) 198) ZZm 45) Zan 39) 15) TNo 122) TQo 59) TPXb 12) 47) Tzy 148) 216) TZt 171) 206) TqXc 48) Tix 36) Zzc 74) 10) TXi 2) TVi 38) 34) TPu 170) 208) 188) Tbl 41) TDl 44) 126) 90) TxFc 26) (R (R TUs (R (R TXcb (R ZVs (R (R ZSs (R (R (R ZTs (R (R ZXs (R (R (R (R (R TrXc (R (R Tyt (R Tnt (R (R (R (R (R (R TRfc (R Tegb Tmm 38) 14) TUl 45) (R Tkec (R (R (R Tll (R (R (R (R TMy (R (R Tst (R (R TaC (R ZIh (R (R (R (R ZPl (R TpYc TwBc 3) 35) ZAf 18) ZXc 11) TZA 68) 82) 75) (R (R (R Tga (R (R (R Tgy (R (R ZPl TpYc 35) Zid 11) 9) Zzb 68) ZVa 3) 67) ZTc 66) ZPc 73) 74) 100) Tjv 108) 198) TTi 36) TXi 2) Zoj 98) 34) (R TXcb (R ZSs (R (R ZXs (R (R (R (R (R (R (R TPfc Tfc 9) (R TwBc (R ZIh ZAf 82) 18) 3) Zzc 74) Tbl 41) TQo 59) TDl 44) Tzy 148) 216) TZt 171) 206) 188) 10) Tmm 38) 14) 15) (R (R (R (R (R ZPl (R (R (R TDbc ZXc 75) Ttu 51) Tucc 56) 11) Tqk 55) Tkk 40) Tnk 35) TQo 59) 39) Zbi 92) TUg 89) 91) 112) TNo 122) 126) Tbl 41) TQo 59) TDl 44) Tzy 148) 216) TPu 170) 208) TZt 171) Tow 179) 206) TUy 184) 212) 188) TUl 45) 76) ZAm 110) 46) TqXc 48) 47) TPXb 12) 90) TxFc 26
    have Tgad:= R TPAc (R (R (R (R TXcb (R ZTs (R (R Tjl (R (R (R TOZc (R (R ZXs (R (R (R Tegb (R TAib (R TMC Tpf 19) 3) 15) TRUc 51) TAy 155) 216) TqXc 48) 27) Tix 36) TVi 38) 34) TPu 170) 208) 188) Tbl 41) TDl 44) Tnk 39) 47
    have TJad:= R TPAc (R (R TOZc (R (R TXcb (R ZTs (R (R (R ZXs (R (R (R (R (R (R (R Tywb (R TON (R (R TQsb (R (R (R Tll (R (R (R (R Tuh (R TEm (R (R (R TLf (R Zws THu 196) 149) Tui 29) Twi 23) 175) 31) TYcb 15) Tzgb 11) Two 25) 10) Tff 22) Tif 2) 49) TVi 34) 18) 38) Tbl 41) TQo 59) TDl 44) TxFc 26) TYTc 62) TAy 155) 216) TPu 170) TWt 178) 208) 188) TqXc 48) 27) TUl 45) 47
    have TKad:= R Tyt TqXc 48
    have Tybd:= R Tft (R Tst (R TBt (R (R (R (R Zyn Zsl 104) Zlm 108) Zeq 128) Ztf 80) 120) 100) 79
    have Tadd:= R TOZc (R TXcb (R ZSs (R (R TPAc (R (R (R (R (R TXcb (R ZTs (R (R (R (R Tkl (R (R TKad (R Tpac (R (R (R TXcb (R ZTs (R (R Tjl (R (R (R Tkl (R TrXc (R TOZc (R (R ZSs (R (R TPAc (R (R (R (R (R ZPl (R Tgad (R (R (R Tft (R (R Tst (R Tbt (R (R (R Zvn TTZ 104) ZRm 110) Ztf 80) 78) 100) Tjv 108) 79) ZZm 15) Zqm 109) 45) 35) Tzgb 11) TQo 59) TxFc 26) ZTm 111) 47) TZt 171) 206) TqXc 48) 27) 126) 10) Tix 36) TXi 2) 34) TPu 170) 208) 188) Tbl 41) TDl 44) 76) 112) (R (R TKad (R Tpac (R Tjl (R (R (R (R TrXc (R TOZc (R (R ZSs (R (R ZXs (R (R (R TPAc (R (R (R TKad (R Tpac (R (R (R TXcb (R ZTs (R (R Tjl (R (R (R TrXc (R (R ZVs (R (R TPAc (R (R Tegb (R (R (R Tybd Tucc 56) Tqk 55) Tkk 40) 39) ZTm 111) 47) TUy 184) 212) TqXc 48) 126) Tix 36) TVi 38) 34) TPu 170) 208) 188) Tbl 41) TDl 44) 76) 112) (R (R (R Tft (R (R Tst (R Tybd (R (R (R (R TEnb (R (R (R (R Tzt (R (R Zvn (R (R TSj (R (R Zek (R (R (R TGf TNjb 19) TCjb 22) Zlb 4) 68) ZKj 99) 103) ZPm 102) 110) TTZ 104) 115) (R (R (R TDib (R Tey Tff 22) 18) TJjb 3) Tqf 19) 51) Tui 29) Twi 23) 31) TFp 64) THg 24) Ztf 80) 56) 100) Tjv 108) 79) TQo 59) Zqm 109) 45) ZTm 111) 47) TjC 160) Tzy 148) 216) Tow 179) 206) TqXc 48) 27) 126) Tix 36) Zoj 98) TXi 2) 34) 76) 112) Tfc 9) 14) 10) TDl 44) Tbl 41) TPu 170) 208) 188) (R (R (R ZPl Tgad 35) ZZm 45) Zmd 11) 15) Tbl 41) TQo 59) TDl 44) 47) TZt 171) 206) 188) 27
    have Txdd:= R TPAc (R Tadd (R (R TOZc (R TXcb (R ZSs (R (R ZTs (R (R ZXs (R (R (R (R (R (R (R TMC (R TJad (R (R (R (R (R Tll (R (R (R (R TMC (R TYcb (R ZPl (R (R (R TAib (R (R Tfx Zyj 39) TUi 2) 36) TRg 9) Tqf 51) 35) 25) 19) Zan 39) Zmd 11) Tbl 41) 34) TPfc 10) Tmm 38) Tpf 3) TMFc 9) 14) 19) Txi 31) Zan 39) Tbl 41) TQo 59) TDl 44) TAy 155) 216) TPu 170) 208) TZt 171) 206) 188) 27) TUl 45) 46) 47
    have Tued:= R (R Tjt (R (R TPAc (R (R TXcb (R TrXc (R Tadd (R (R (R (R ZVs (R (R (R Tyt (R TUs (R ZWs (R (R (R (R TPAc (R TrXc (R Tadd (R (R (R (R TXcb (R ZVs (R (R (R Tyt (R TUs (R ZTs (R (R TJad (R Tbt (R (R (R (R (R Tghc TSbc 34) Tucc 56) ZSc 74) Tqk 55) Tkk 40) 78) 39) TWt 178) 208) 76) 112) TqXc 48) TUy 184) 212) 188) TPXb 12) Txdd 15) ZAm 110) 46) 126) 47) (R (R Tegb (R (R (R (R (R (R Tybd Tyj 36) TSbc 34) Tucc 56) Tqk 55) Tkk 40) Tnk 35) 39) Tmm 38) 14) TDl 44) TQx 164) 214) 76) 112) TqXc 48) TUy 184) 212) Txdd 15) TUl 45) ZAm 110) 46) 126) 188) ZTm 111) 47) TPXb 12) 90) TxFc 26
    have TDed:= R (R Tuw Tai 22) TVh 29
    have TKed:= R (R Zst (R Zft Zvf 72) 78) (R (R Zet Zsf 72) Zpf 78) 79
    have TTed:= R Tbt Tjm 14
    have TWed:= R Tcbb Zlm 108
    have TYed:= R (R Zxn Zkl 104) Zeq 128
    have Tafd:= R (R TPf (R ZYe Zfe 77) 93) TKic 95
    have Tcfd:= R (R ZYd Ztf 80) Zud 75
    have Tdfd:= R Tbt (R TUs Tjc 12) 14
    have Tkfd:= R Zzn Zvl 104
    have Tlfd:= R Tkfd Zeq 128
    have Tvfd:= R (R TBE Znl 102) Zsl 120
    have TGfd:= R (R Tuw Twi 23) Tui 29
    have THfd:= R Tbt Toc 14
    have TJfd:= R (R TBj TXa 4) Zel 40
    have Tagd:= R (R Zlc ZVb 71) Zgh 88
    have TEgd:= R Tpd TLe 16
    have TFgd:= R ZXd ZAb 68
    have TYgd:= R Tpd TGN 140
    have Tahd:= R Tyt TGp 48
    have Tchd:= R (R (R ZTp TRv 125) Tcx 94) TNo 122
    have Tehd:= R (R ZTp TBo 122) (R u121 Zep 121) 125
    have Tihd:= R TPab TYa 4
    have Tkhd:= R Tyt Zeq 112
    have Tmhd:= R (R TAi ZOr 159) TAu 200
    have Tohd:= R (R Tuw Tdi 22) TWh 29
    have Trhd:= R (R Tgh (R TQi (R u21 Zog 21) 24) 18) Tai 30
    have Tshd:= R (R (R ZKe (R ZIe (R (R TPf Zfe 93) ZMb 86) 77) 70) Tnx 94) Zqf 80
    have Tthd:= R Zjc ZSb 71
    have TEhd:= R Tchd (R (R TYt ZLi 94) Zjo 118) 86
    have TPhd:= R (R TPi TAg 24) Twi 31
    have TQhd:= R (R TUhb Tohd 30) TPhd 23
    have TRhd:= R (R THf TGg 24) TXa 4
    have Taid:= R Tjt ZMi 90
    have Tfid:= R (R TQi (R TOi (R TGfd TFg 22) 31) 24) Tohd 30
    have Txid:= R (R (R (R Tfh (R Zyr (R Tln TjB 178) 212) 154) (R Taw Txo 41) 25) TTi 34) Thf 18
    have Tzid:= R Tap Tucb 188
    have TEid:= R TNjb Tmf 23
    have TMid:= R (R (R (R TOd ZAe 78) TSh 93) Tac 73) ZSe 79
    have Tcjd:= R (R (R (R ZTp (R TYt (R (R ZRl (R (R TOn (R (R (R Tga (R (R (R (R ZUa (R (R TOd (R u65 Zwc 65) 73) Zze 78) 74) Teg 82) Tgg 70) TNf 93) 66) Zck 68) ZZj 98) 86) Tpab 67) 99) Tzo 123) 118) 122) TMid 94) ZSe 79) Tac 73
    have TQjd:= R Twt TPbb 107
    have Tbkd:= R (R Zwn (R (R (R (R (R TQjd (R (R (R ZRp (R ZTp (R (R Zun (R Zwn (R (R (R (R (R (R (R (R (R (R Zwl (R (R (R Twt (R (R TYab (R Tpu (R (R (R TPf ZVg 87) Tpjb 83) TVo 115) 99) 123) TRj 103) 107) ZDo 119) ZFo 88) 120) (R (R (R Zun Tvfd 104) ZMm 110) Tgp 125) 100) ZTe 71) ZUe 95) ZSe 75) Zke 93) TRj 103) TQj 102) Tued 43) Zuf 72) 80) 104) Tfg 86) 94) 118) ZMm 110) Tgp 125) 77) Tued 43) (R (R (R Zzm (R (R Twt ZTl 107) ZSe 75) 77) TCo 105) Tzo 123) 122) Tued 43) Tgp 125) 80) ZMm 110
    have Thkd:= R TYab Tcjd 75
    have Tvld:= R Twt Tued 43
    have TEld:= R (R (R Zun (R TPs Ztl 72) 104) (R (R Zun (R Zwn (R (R (R Zun (R (R (R (R (R (R Zwn (R (R (R Tcf (R (R (R (R Zwn (R Zun (R (R Tcf (R (R (R (R (R (R TBE (R (R (R Zzm (R (R TYt (R (R (R Zpt (R ZSt (R (R (R (R TYo (R Tfo ThC 184) 188) TFp 64) TIg 24) TKl 44) 56) 12) Thkd 107) ZZn 54) 118) ZAe 94) 77) TCo 105) Tzo 123) 122) TQj 102) ZWk 40) Tued 43) Tgp 125) Zsl 120) 78) Ztl 72) 104) 80) ZMm 110) Tbkd 79) (R (R (R ZTp (R TYt (R (R (R Zzm (R (R Zpt (R ZSt (R (R (R (R Tfo (R Tbp ThC 188) 184) TFp 64) TIg 24) TKl 44) 56) 12) Thkd 107) 77) ZZn 54) TCo 105) 118) 122) (R TQjd ZAe 77) 94) Zlp 123) 59) 78) TQj 102) Tgp 125) 80) ZWk 40) Tbkd 79) Tued 43) Zsl 120) Ztl 72) 104) ZMm 110) (R (R (R (R ZSt (R (R Zvt (R (R (R (R (R ZRp (R TBE Tbk 102) 118) Tgp 125) (R (R (R (R ZEt (R (R (R (R (R Tgh (R TQi TXu 160) 154) THg 24) Thf 18) Tbi 30) Toc 10) 26) TNo 90) Tued 43) TFp 64) 122) ZMm 110) Zcf 16) 14) Zwf 78) 56) Tued 43) Zsl 120) (R (R Zun (R (R Zwn (R (R (R (R TPbb (R (R TYab (R Tvfd Tzo 122) 123) Tcjd 75) 77) Tel 105) TQj 102) Tgp 125) 80) Zsl 120) 104) ZMm 110) 107) 76) 80) 104) ZMm 110) 8) ZMm 110
    have TNld:= R (R ZTp (R (R (R ZRl Tuj 99) Tpab 67) Tzo 123) 122) (R (R (R TOd (R Tpu (R Tuj Tfa 67) 99) 73) TMid 75) TSh 93) 94
    have Tomd:= R (R Twt (R (R (R (R (R (R Zun (R Zwn (R (R Zwl (R (R (R (R TPbb (R TNld (R (R TYab (R (R (R (R TOd (R (R TYt (R (R (R (R ZTn (R ZSn (R (R (R ZVf u84 84) u81 81) TNa 67) 99) 83) ZDo 119) ZEo 116) TOf 87) 118) Tehd 113) 93) Zyd 91) TMid 94) Tac 73) 75) TVo 123) 115) 77) Tel 105) Tbkd 79) Zwf 78) 120) Zyf 72) 80) 104) TRj 103) Tgp 125) ZMm 110) TQj 102) TEld 100) 107) Tued 43
    have TWmd:= R (R Zot TIl 36) TKl 12
    have TBnd:= R (R Tjn Tdn 49) TTi 34
    have TInd:= R (R TAY Zfn 111) Zim 108
    have TMnd:= R (R Zyn Zll 104) Zfn 111
    have TNnd:= R (R ZRp TEo 125) Tzo 122
    have TOnd:= R (R (R (R Zwn (R (R Zun (R (R (R (R (R (R (R Zwl (R (R (R (R (R Zpt (R ZSt (R ZLt (R Zvt (R (R Tihd Tjc 10) TFp 64) 14) 36) 56) 12) Tued 43) TWmd 44) (R (R TPbb (R TNld (R (R TYab (R (R (R TOd (R TYt (R TOn TNf 86) 118) 93) TMid 94) Tac 73) 75) TVo 123) 115) 77) Tel 105) 107) Zxf 78) 72) (R (R Zun (R (R (R (R (R Zwn (R Tcf (R Tvld (R (R (R (R (R Zun (R Zwn (R (R (R TPbb (R (R (R (R ZTp (R TYt (R (R (R (R TYab (R ZRl (R (R ZGd (R Tuj (R TPf (R (R (R ZTn ZTf 83) Zto 119) TWo 123) 87) 115) 91) Tpab 67) 99) 75) ZEo 116) Zjo 86) Tzo 123) 118) 122) Tehd 113) ZAe 94) Zje 93) 77) Tel 105) TRj 103) 80) 104) Tbkd 79) (R (R Zzm Zie 77) (R u121 ZDl 121) 105) 73) Tgp 125) ZMm 110) 107) 78) 80) Tbkd 79) TEld 100) Tomd 76) Zvl 72) 104) ZMm 110) 120) Tomd 76) TEld 100) TRj 103) TQj 102) Tgp 125) 104) Zcf 16) 80) ZMm 110) Tbkd 79) Zdn 111
    have TPnd:= R (R ZRl TCo 105) Tzo 123
    have TTnd:= R (R ZUl TIo 105) TEo 123
    have TWnd:= R (R (R ZRp (R ZUl TCo 105) 122) TNnd 123) TTnd 125
    have Tzod:= R Tsy TIl 44
    have TJod:= R ZTs (R (R ZXs (R (R (R TGZ (R TEf TTf 24) 54) Tff 18) Tzy 148) 216) TWt 178) 208
    have TNod:= R (R Tyj Zzj 35) (R (R Tpn Tjk 35) Tlk 55) 40
    have TOod:= R (R Zvn Znl 104) ZQm 110
    have TTod:= R Tkl Tdl 41
    have TUod:= R TTod Tgc 10
    have TXod:= R Tpu (R TEY (R ZXe Twk 71) 103) 99
    have Tipd:= R Tihd TJl 44
    have Tkpd:= R (R Tsd TVa 4) TOe 16
    have Topd:= R (R (R Tpu Zgn 111) Zvd 75) Zjm 108
    have Tqpd:= R (R (R TTt Zdo 54) TSi 34) Tlm 46
    have Ttpd:= R (R (R (R (R (R (R Zaf TUbb 95) ZYb 71) Ztd 75) Tfa 73) TRj 109) Ztf 80) Zhn 111
    have TEpd:= R Tthd Zyb 68
    have TJpd:= R (R TQi TJe 16) TGg 24
    have TQpd:= R TYab Zin 111
    have TSpd:= R (R Tzid TJl 44) TYa 4
    have TVpd:= R Zrn (R Zpn (R Zhl Tkk 39) 47) 40
    have TWpd:= R TZo (R THf TWG 148) 188
    have TZpd:= R TYab Zdn 111
    have Taqd:= R Tyt TGl 48
    have Tcqd:= R Tnab TJe 16
    have Tgqd:= R Tkfd Zyf 80
    have Tmqd:= R (R (R (R TSj (R Zzn Zpl 104) 102) TPcb 110) TgB 103) TOnd 109
    have Tpqd:= R (R ZWl TXo 123) ZEd 75
    have TBqd:= R (R (R (R Tafd (R Zaf ZVb 71) 87) TKic 95) ZEd 75) Zqf 80
    have TCqd:= R (R ZUl TVo 123) ZQj 99
    have TGqd:= R (R Zqn ZYm 47) ZXk 40
    have TSqd:= R (R (R u121 Zjp 121) Tgp 125) Tel 105
    have Terd:= R Tap TIl 44
    have Tgrd:= R (R (R ZKe ZKb 70) ZRc 74) Zvf 80
    have Thrd:= R (R (R Zun Zjl 104) Zfn 111) Zim 108
    have Tird:= R (R Zai Zyd 75) TXo 123
    have Tlrd:= R (R Zai ZEd 75) TXo 123
    have Tord:= R (R (R (R Tjl Tpkb 41) TWt 178) TPu 170) TTi 34
    have Tsrd:= R (R Tfib TAC 188) TGp 64
    have TJrd:= R (R ZKe ZMi 94) ZRm 110
    have TKrd:= R (R (R (R (R (R TEy Toc 10) ZEi 30) Tnm 46) (R (R (R (R (R Tqp (R TrA (R Zbt (R Zks Zuq 209) 210) 170) 190) Txo 41) Tuo 61) Tnm 46) Toc 10) 25) ZEi 30) TIl 44
    have TNrd:= R (R TEpd Zol 104) ZNb 70
    have TWrd:= R (R Topd (R (R (R (R Zae (R (R (R (R Tpu Tuj 99) Tybb 115) Zgn 111) TIa 67) 68) TlB 66) Ztf 80) Zjm 108) 99) Zvd 75
    have Tisd:= R (R Zvn Zfn 111) Zll 104
    have Tnsd:= R (R ZXd ZRc 74) ZCb 68
    have Twsd:= R (R (R (R (R (R (R Txid (R TgA Tvo 41) 49) Tmc 10) TJl 44) (R Txid (R Zns (R (R (R Tfh Tmc 10) TDy 154) Two 25) 216) 49) 170) Thf 18) Tmc 10) TJl 44
    have TEsd:= R (R Tpu ZLj 99) Zkm 108
    have TVsd:= R (R (R TZo (R Tcqd Tlw 160) 188) TRo 59) Txi 31
    have Tgtd:= R Tdnc ThX 198
    have Thtd:= R (R TPf Zgh 87) Zhh 86
    have Tktd:= R (R Zkc Zhh 88) ZMb 70
    have Tmtd:= R (R TZbb Zfn 111) ZOj 99
    have Totd:= R TFgd ZRc 74
    have Tytd:= R (R Tfo TFg 24) Zeo 54
    have TEtd:= R (R Tuj TKa 67) Twk 103
    have TOtd:= R Tkl Tim 46
    have Teud:= R TUs TKl 12
    have Thud:= R Zvt Tued 43
    have Twud:= R Tjt (R Twt (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R Tbp (R (R (R (R Tbp (R ZXs (R ZTs (R ZWs (R (R (R Zrn (R Zpn (R (R (R (R (R (R (R (R (R (R (R Tsd (R THf (R TdN Zzc 74) 18) 10) Tzy 148) TRx 140) ZHd 76) (R TfU Zri 30) 94) (R TtU THl 44) 4) TnN 2) TRx 140) THl 44) TvU 38) Tkk 39) 47) 40) TWu 176) TPu 170) 214) 208) 216) 188) TUJ 56) THl 44) (R ZXs (R ZWs (R (R (R (R (R (R (R (R Trd (R Tzj (R Zpn (R (R (R Tpu ZTm 111) Zxj 99) ZXc 75) 47) 35) 11) TSl 108) TWu 176) TQx 164) TRx 140) TTi 34) TYa 4) ZSj 100) 214) 216) 36) 188) TGp 64) ZHd 76) Zln 112) THl 44) TWR 24) TdU 46) (R (R (R (R Tbp (R (R (R Tbp (R ZXs (R ZTs (R ZWs (R (R (R (R (R (R (R (R Zrn (R Zpn (R (R (R (R (R (R TfU (R TPi (R THf (R TGf (R (R (R TNI Tff 22) Tkg 23) TIh 29) 19) 18) 31) 30) TgG 14) TtU 4) (R (R (R (R Trd (R THf (R TGf (R (R (R (R (R TMy (R Tjl (R (R Top Tin 54) TYl 61) 34) 45) TOE 41) Tgy 198) TCa 3) (R (R Tkl TXb 41) Tec 10) 9) 19) 18) 11) TtU 4) TnN 2) Tkk 39) 62) Tkk 39) TvU 38) 47) 40) TnN 2) TWu 176) Tdu 190) TPu 170) Tzy 148) TRx 140) TjC 160) 214) 208) 216) 188) THl 44) (R ZXs (R ZWs (R (R (R (R (R (R Trd (R Zpn (R (R ZTl ZTm 111) ZXc 75) 47) 11) TSl 108) TWu 176) TRx 140) TYa 4) ZSj 100) 214) 216) 36) 188) TGp 64) TCo 105) Tzo 123) 122) ZHd 76) Zln 112) Zxh 26) TUJ 56) THl 44) TWR 24) TdU 46) TPe 16) 107) 90
    have Tzud:= R TUs Twsd 12
    have TBud:= R (R (R Txid (R (R (R Tfh (R Zzr (R (R Tll Zms 170) Zwq 213) 214) 154) (R Taw Two 49) 25) Tvo 41) 49) Thf 18) TTi 34
    have TGud:= R ZXd (R (R Tga Zxb 67) Totd 66) 68
    have TMud:= R Tuh (R Tvz (R (R TEid TQg 29) TRg 9) 19) 25
    have TUud:= R (R Zzn Zql 104) Zxf 80
    have Tcvd:= R TUud ZQm 110
    have Tfvd:= R (R (R Zun ZPm 110) Zeq 128) Zpl 104
    have Tpvd:= R Tjt ZIh 90
    have Trvd:= R Tjt TQt 90
    have Tuvd:= R Tjt ZUc 90
    have Txvd:= R Tjt ZTc 90
    have Tzvd:= R Tjt TNo 90
    have TAvd:= R Tjt Zbi 90
    have TBvd:= R Tjt TUg 90
    have TDvd:= R (R (R (R Zei u96 96) u84 84) u124 124) Zxh 90
    have TGvd:= R Tjt (R ZIh (R ZHh Tcg 94) 82) 90
    have TIvd:= R Tjt TYB 90
    have TJvd:= R Tjt TOF 90
    have TLvd:= R Tjt TZA 90
    have TMvd:= R Tjt TKK 90
    have TNvd:= R Tjt Tedb 90
    have TOvd:= R Tjt TFx 90
    have TPvd:= R Tjt (R (R (R (R Zyc Tfl 105) TWg 89) ZPc 74) Zsd 75) 90
    have TQvd:= R Tjt (R (R Tga ZTc 66) ZPc 73) 90
    have TSvd:= R Tjt TIfb 90
    have TVvd:= R (R (R Tzc Tda 66) Tfa 73) Zxh 90
    have TWvd:= R Tjt Tkib 90
    have TYvd:= R Tjt (R TMpb ZSc 74) 90
    have Tcwd:= R Tjt (R TEhd TOf 87) 90
    have Tdwd:= R Tjt TEhd 90
    have Thwd:= R Tjt (R (R ZYh TXo 123) TUg 89) 90
    have Tkwd:= R Tjt (R (R (R (R (R ZHh (R (R (R TQt (R (R TEi TRh 93) TYB 87) 95) (R (R TQt (R ZIh (R ZHh (R (R TPf Tcg 86) ZYi 93) 94) 82) 95) TUg 89) 79) TYB 87) 94) TUg 89) Zbi 92) TFo 123) TCo 122) 90
    have Trwd:= R Zzt Tued 43
    have TCwd:= R TZo (R ZTs (R (R (R TIz Zat 190) Zwr 154) Ztq 207) 208) 188
    have TKwd:= R (R (R Tpu (R Tpvd ZSd 92) 75) (R (R ZRl TLo 105) TGo 123) 89) TPnd 122
    have TRwd:= R (R (R Tkl (R Teh Txo 25) 41) TPu 170) TUv 154
    have TXwd:= R (R (R ZXd Zxd 75) Zkm 108) Zzb 68
    have Thxd:= R (R (R ZTl Zyd 75) TXo 123) Zjm 108
    have Tjxd:= R (R ZWd Zxd 75) Zxb 68
    have Tkxd:= R (R (R Tuh (R Tth (R (R (R (R (R TMgb TRF 139) Tpc 2) Tgc 9) TNg 25) TCa 3) 19) 11) TNg 25) Tmc 12
    have Tmxd:= R Ttcb (R TPi TSf 24) 30
    have Tqxd:= R (R Tnl (R (R (R Tkl TOE 41) TUi 2) TSi 38) 34) (R (R Tgy Tpc 2) Tgc 9) 10
    have TFxd:= R (R TTX ZJs 183) ZTr 163
    have TJxd:= R TBj (R Tzod Tjk 35) 40
    have TLxd:= R (R TYt Taid 94) Zeq 128
    have TTxd:= R (R (R (R TSj TOnd 109) TInd 103) TcB 102) Zim 108
    have TUxd:= R (R Zxn Zll 104) Zhn 111
    have TVxd:= R Tuw (R (R TND (R TGf TRa 4) 3) TEid 19) 202
    have Tlyd:= R Zit Tued 43
    have Tzyd:= R (R Zek Tbk 104) Tdk 98
    have TJzd:= R (R (R (R (R (R ZYd (R (R Zbe (R (R (R Zst (R Tga (R (R Zft ZAb 72) TMe 8) 66) 14) (R (R (R Tga (R Zet ZAb 72) 66) TJe 8) TGe 14) 15) Zrd 73) 68) TlZ 67) 75) Zcf 80) (R TQvd (R (R (R Zae (R (R (R Thud (R (R Zft TGe 15) TMe 8) 14) Zxb 72) Thwd 107) 68) TOib 83) (R (R (R (R ZVc u106 106) Zwd 76) Tda 66) (R u65 Zvc 65) 73) 75) 67) 74) (R (R Thud (R Trwd TGe 15) 14) Zjm 107) 108) Zcf 80) TAvd 92
    have TFAd:= R (R TJzd (R (R (R Tcfd (R Tvld Zjm 107) 108) TQvd 74) (R TJzd (R (R (R (R (R (R (R (R (R (R (R ZWd (R Zae (R (R (R (R (R (R (R ZRt Tued 43) (R Tap (R TMu (R ZTs (R ZSs (R ZWs (R (R (R (R (R (R (R Tjn (R (R (R (R Tnl (R TgA (R TOE TZj 38) 41) 46) TTi 34) TNod 39) (R (R Tln TUi 34) Tif 18) 2) 54) TQx 164) Tow 179) TWt 178) TPu 170) (R (R TMu TTi 36) Zln 48) 34) Tdn 49) 214) 206) 208) 36) 188) 51) Tued 43) (R (R ZRt TPo 51) TQo 43) 59) Zln 48) ZXl 44) Zzc 10) 108) 74) (R (R TJzd (R (R (R (R (R (R Thud (R Tlyd TMe 8) 14) Zxb 72) TWrd 107) TWed 100) Zcf 80) Ttpd 103) 79) TAvd 92) 68) TWrd 107) TWed 100) TXY 115) Ttpd 103) ZVa 3) TBvd 89) Zcf 80) TAvd 92) Zud 75) 79) 67) 79) TAvd 92
    have TdBd:= R TFAd (R (R (R Tcfd (R (R (R (R (R (R Tjt (R (R ZWd Zwf 80) ZSc 74) 90) (R (R Tcfd (R (R Tap (R ZXs (R (R (R (R (R (R TLvd (R (R (R ZYh (R TYvd (R (R TFf ZIf 19) ZAf 18) 82) 83) TWvd 87) Tzo 123) 122) TBvd 89) TAvd 92) Tuv 74) Zlb 4) Tzy 148) 216) 188) ZXl 44) 108) Tuv 74) 68) Zud 75) TAvd 92) (R Twt TQo 43) 59) Zjm 107) 108) TAvd 92) Tuv 74) 78
    have TIBd:= R (R TFAd (R (R (R (R ZWd (R Tvld Zyd 107) 75) (R (R (R (R TFAd (R (R (R (R (R (R (R Trvd (R TYvd (R (R Tkf Tqa 66) TxA 86) 82) 95) TWvd 87) TAvd 92) (R TLvd Tzo 122) 123) TBvd 89) TAvd 92) Tuv 74) 78) TdBd 79) (R (R (R (R Tga Zrd 73) Zwd 67) (R (R Tlyd (R Trwd TJe 15) 8) ZAb 72) 66) Zyd 107) 75) TdBd 79) 68) Zcf 80) Tuv 74) 78) TAvd 92
    have TMBd:= R (R Tft (R (R Tyt TKe 48) TIBd 112) 15) Zud 79
    have TcCd:= R Tyt TIBd 112
    have TACd:= R (R (R (R (R (R TcCd (R (R ZWd (R (R (R TcCd (R Tbt TNe 14) 48) (R (R (R Tyt (R (R Zft TKe 15) TQe 8) 48) (R (R Tga Tqkb 73) (R (R (R (R TKt TGa 75) THa 83) (R (R TKic (R ZYh (R TGvd Tzo 122) 123) 86) THa 83) 95) TBvd 89) 67) 79) (R (R (R ZWd (R (R (R (R ZWd (R ZYd (R (R (R Zmm u106 106) u124 124) ZDb 100) 108) 68) (R (R (R Trvd (R Tga TPib 73) 95) TWvd 87) TXo 123) 107) Zxb 67) TBvd 89) 68) Tkwd 105) TAvd 92) 72) 78) Tkwd 105) 68) (R (R Tbt Tuv 78) TNe 14) 74) 48) Zcf 80) TAvd 92) TIBd 112) TMBd 75) (R (R (R (R (R (R ZWd (R (R (R (R (R (R (R Zjt (R Zwt TMe 14) 8) (R (R Zet TQe 8) TNe 14) 48) TYvd 78) TWvd 87) (R (R Tpvd TGo 89) Tzo 122) 123) Tqa 82) ZAb 72) 68) Txvd 74) Zcf 80) TAvd 92) TIBd 112) TMBd 75) 66
    have TBCd:= R TUs TACd 76
    have TDCd:= R Tft (R TBCd THe 12) 15
    have TsDd:= R (R TUs (R TcWb (R (R (R TUs (R Tyt TPe 48) 12) (R (R (R (R TDCd (R (R Tvld (R (R (R (R Thwd (R Trvd (R (R (R TKic (R (R (R (R (R Tpqd (R Tpu (R (R Tga (R (R (R (R Tjt (R ZGh TUg 89) 90) (R (R (R (R (R (R (R Tap (R (R TFf TWG 148) (R (R Zot (R Zdt TXa 8) 36) (R (R Zht TVa 8) TYa 36) 12) 4) 188) (R (R (R ZYh (R (R Zic TJa 71) THa 68) 83) ZFd 75) TXo 123) 72) Thib 59) Tdg 70) (R (R TPf TYf 86) Trg 87) 88) ZAf 18) (R TXY ZFd 75) 115) 82) Zim 100) ZXl 44) 67) TCo 122) 108) 105) (R Tga TMA 67) 99) (R Tjt (R (R (R TMt ZKi 94) ZGf 82) ZUc 74) 90) 66) (R Tjt TOy 90) 94) ZYi 93) 86) ZIf 19) TIvd 87) 95) 83) TJvd 73) Zgn 111) ZEd 75) 107) (R Tvld TXo 107) 123) 79) TBvd 89) Zcf 80) TACd 76) 112) TACd 76) 78) 12) TACd 76
    have TtDd:= R TBCd TcWb 12
    have TvDd:= R (R TLxd Zjo 118) ZRm 110
    have TVEd:= R TtDd (R (R (R (R (R (R (R (R (R (R (R Tjt TJrd 90) (R TMvd (R ZIe (R Tbw Tta 66) 77) 82) 70) TOvd 74) Tzvd 122) Taid 94) ZRm 110) (R (R Tvld (R (R Tafd (R (R (R Tebb ZZi 95) ZSf 83) ZFd 75) 87) Zgn 111) 107) ZCd 75) 67) TBvd 89) (R TtDd (R (R (R (R (R Tjt (R (R (R (R TQv (R (R TYt (R TeO (R (R (R (R Tkf (R ZJe (R ZKe (R (R TRd Zrf 79) Tea 73) 80) 77) 66) THC 70) Teg 86) Thp 93) 82) 118) TIfb 109) 125) ZRm 110) ZMi 94) (R (R (R (R (R (R ZKe (R TAgb (R (R ZJh TJo 89) THC 82) 125) 70) (R ZKe (R (R TOn Tgg 86) Tgk 102) 70) 118) TNo 122) ZRm 110) ZMi 94) Zeq 120) 128) 90) (R TOvd (R Tvld (R (R (R Tebb (R (R Zbf (R Zaf Zze 80) 77) TJa 71) 83) Zgn 111) ZCd 75) 107) 67) 74) TBvd 89) (R TtDd (R (R TBt (R Tvld (R TtDd (R (R (R TsDd (R (R (R (R (R (R (R (R (R (R TAgb (R (R (R (R (R (R (R (R (R ZKe Tfg 94) Tgg 70) (R (R Tfo THg 24) (R Tdo (R TSj (R TOvd (R (R (R (R ZVk ZPj 99) ZYb 71) Zmo 119) ZWk 104) 67) 103) 55) 40) 74) Zko 102) ZZn 54) THg 24) TJF 109) (R TSj (R ZNs (R (R (R Tbp TWmd 44) Tkw 188) TKC 100) 210) 103) 184) Zko 102) 118) (R TtDd (R (R TBCd (R (R (R (R Tpqd (R (R TPs (R (R (R Tjt (R (R (R Tga (R (R TJrd ZKb 70) TFx 74) 66) TOF 73) Zxf 80) 90) (R (R Tthd TIa 68) ZMb 70) 67) TIA 104) 72) TJF 109) 99) TIo 105) Zcf 80) TOe 8) 12) Zgn 111) 78) 125) TCC 64) Zcf 80) TACd 76) Tzvd 122) Taid 94) ZRm 110) TvDd 120) ZUh 75) 92) Zgn 111) TJF 109) 78) 107) 56) TvDd 120) 78) 95) Zcf 80) 78) 86) Zcf 80) TACd 76) 78
    have THFd:= R ZZe (R ZXe ZUh 75) 95
    have TIFd:= R Tvld (R TBCd (R (R TtDd (R (R (R TPs (R (R (R (R (R TBqd (R (R (R (R (R Tktd (R Zmc (R (R (R (R ZFb u84 84) (R (R (R ZKe Tuvd 74) ZKb 70) TATb 110) 66) ZSb 67) (R (R Zkc Zml 104) ZWb 71) 103) 68) 71) (R Tjt ZKi 90) 94) Zhh 88) Zvl 104) ZMb 70) 86) Zgn 111) (R (R (R (R (R TSj TQpd 109) TOod 102) Zim 108) TKC 103) Zgn 111) 100) ZEd 75) TXo 123) 72) Zcf 80) TACd 76) 78) TOe 8) 12) 107
    have TlHd:= R TDCd (R TBCd (R (R Tyt (R TBCd (R (R TPs (R (R TsDd (R (R (R TtDd (R (R (R TsDd (R (R (R (R (R TtDd (R (R (R (R (R (R TSj (R TUud (R (R TRl (R Zxn Zgn 111) 107) Zql 104) 108) 102) (R (R (R (R Zxn (R Zwn (R TRl Ztl 100) 108) 104) (R THFd (R (R (R (R (R (R (R Tga (R (R (R TEY Zen 111) TRj 103) (R (R TBqd (R ZHe ZMb 70) 86) Tuvd 74) 72) 66) Zge 77) ZNm 110) ZEd 75) TJvd 73) Zgn 111) ZSb 67) 71) 107) Zen 111) Zge 77) 109) TATb 110) (R (R (R TUxd (R (R THFd (R Zyn (R (R (R (R (R TRl (R Zkc (R TBqd (R (R TMvd (R (R Tpqd (R (R Tbp (R ZTs (R (R (R TCt (R TBt (R Tzt (R (R Tjn TDn 54) Tdn 49) 51) 56) 62) Toy 34) TWt 178) 208) 188) ZOj 115) 99) TCo 105) 122) TYf 82) 86) 88) 107) ZXl 44) ZCe 74) ZEe 70) ZFe 94) 108) 77) Zll 104) 110) ZWb 71) Zhn 111) 103) Zcf 80) TACd 76) 78) TIp 128) (R (R ZXt TFp 56) TDp 62) 64) TIFd 120) TVEd 126) 92) (R (R (R (R (R TSj (R Zxn (R (R (R (R ZHe (R (R (R Tga (R Zjc ZBb 68) 66) ZVe 71) Zee 73) 77) TOvd 74) TNrd 67) ZNb 70) 111) 102) TATb 110) (R (R (R (R TUxd (R THFd (R (R (R Zjc (R (R Tga ZBb 66) TEpd 67) 68) ZEe 70) Zee 73) 77) 110) ZWb 71) Zhn 111) Ztl 104) 103) (R (R (R Zxn Zrf 80) Zen 111) ZNm 110) 109) Ztl 104) 100) Zcf 80) 78) TIp 128) TIFd 120) 92) TVEd 126) 72) TOe 8) 12) 112) TPe 48) 12) 79
    have TsHd:= R Tst (R (R TSpd (R Tsd (R (R ZRq (R TFGb TPu 170) 208) Tqo 41) 140) 59) TYa 4) 36
    have TZHd:= R (R TVv ZPm 110) Zeq 128
    have TUId:= R (R (R TSj (R TYab (R (R TSj Zfn 103) Zdn 109) 111) 109) TKC 103) Zim 108
    have TZId:= R Totd Zvf 80
    have TaJd:= R (R (R ZWd ZAb 68) ZRc 74) Zvf 80
    have TdJd:= R TLxd ZRm 110
    have TeJd:= R (R (R (R Zpn Tjm 46) TGl 44) TNe 16) TGp 64
    have TfJd:= R (R (R Zrn Thm 46) Zbl 40) TFl 44
    have TkJd:= R (R (R Zon Tim 46) Zdl 40) TFl 44
    have TnJd:= R TGud Zvf 80
    have TpJd:= R (R (R (R (R (R Tsp Tci 30) (R TNbb (R (R (R (R Tqp (R Tdh Tuo 25) 61) Tdu 190) TUv 154) Tin 18) 34) 54) Tci 30) Tim 46) Tdu 190) TCp 64
    have ToKd:= R Zmc (R Zkc (R u65 Zcb 65) 71) 68
    have TrKd:= R (R Zae (R ZYd (R (R Tga (R (R (R (R (R ZUl Tqw 105) Zyd 75) TIa 99) THa 83) TXo 123) 67) ZOc 73) 74) 68) Zyd 75
    have TEKd:= R (R TBW (R (R Tth TQg 25) TGfd 31) 29) TDg 22
    have TRKd:= R TJib TGg 24
    have TALd:= R TUs (R Tdfd (R TdJd Tmc 26) 78) 12
    have TXOd:= R (R (R (R ZVk Zkl 104) (R (R (R (R (R (R (R ZRl (R ZVn TKo 113) 105) TVo 123) (R (R Zac u69 69) Tug 87) 83) Topd 79) TFab 67) (R (R Zyn Zvl 104) Zyf 80) 72) Zjm 108) 71) ZOj 99) Zfn 111
    have TrPd:= R (R Twt (R Tahd (R (R Tst (R (R (R (R Tst (R (R (R (R Twt (R Tahd (R (R Tzt (R (R (R (R (R TKcb (R (R Tdwd (R (R ZTs (R (R TBnd (R (R (R TYt (R (R ZRp (R (R (R (R (R (R (R (R Tst (R (R Tahd (R Tzt (R TKcb (R ZXs (R (R (R (R Twt (R TSj (R (R (R ZSs (R (R ZXs (R (R Tahd (R (R Twt (R (R Tnt (R (R TPs (R (R ZIo (R (R (R ZSs (R (R ZXs (R (R (R Tqn (R Tth Two 25) 49) Tqf 19) TAy 155) 216) Tow 179) 206) (R (R (R (R Tap (R ZXs (R ZSs (R (R (R Tvh (R Tqn Two 49) 25) Tow 179) TAy 155) 206) 216) 188) TTo 59) Tqf 19) (R (R (R Tsn Tqf 19) TTo 59) (R (R (R (R Tft (R ZWl Zgn 111) 79) Zxj 99) ZXc 75) TuE 15) 35) 11) 31) Zmo 55) 119) Thtd 88) 72) (R TRKd TXa 4) 8) 27) ZXp 128) 107) Tued 43) 112) Tzy 148) 216) Tow 179) 206) (R (R TUs (R (R TSpd (R (R (R (R Zxn Zeq 128) (R Tft Zgn 79) 111) THe 15) Zcf 80) 16) TALd 10) 12) (R (R (R Zzn (R (R ZUl (R (R TPs (R (R (R Tird (R TMi ZQi 31) 95) TGg 24) Tpjb 83) 8) Zcf 16) 99) Tgqd 72) 80) Zyd 75) Zjm 108) 76) 91) Zpl 104) 102) 107) Tued 43) Thib 59) TjC 160) 216) 188) 51) 112) TIl 44) 36) TNnd 123) Tgib 89) ZXp 128) (R (R ZHo Zuo 119) Zkl 104) 103) TIo 105) TSqd 109) Zri 30) 125) Tgib 89) 94) TNnd 123) ZZn 118) 54) TWt 178) 208) Tcwd 93) 87) Tzvd 122) 188) (R (R Tqdb (R (R Tap ZTs 188) TWt 208) 178) TPo 59) 26) TBn 116) (R (R Tahd (R (R (R Tbt (R (R TUs (R TZZ (R ZTs (R (R (R (R Tnl Tjc 10) TTi 34) TJl 44) TPu 170) 208) 188) 12) (R Tahd (R (R Twt (R TPcb (R (R (R Tbt (R (R (R Tzt (R (R (R (R (R TgB (R (R Terd (R ZTs (R ZWs (R (R ZTs (R ZSs (R ZWs (R (R (R (R (R (R (R TBnd (R (R Tln Tdn 49) (R (R TOL (R u21 Zsg 21) 22) TNod 39) 18) 54) Tdn 49) (R TQW Tgm 46) 45) TQx 164) Tow 179) TWt 178) TPu 170) 214) 206) 208) (R (R Tord (R (R (R (R Tnl (R (R Tyj (R (R TKwd Zxj 99) Zzc 74) 35) ZAf 82) 10) Tndb 40) TQx 164) (R (R (R Tyib (R Ttw Toc 10) 25) TUv 154) TPu 170) 26) 18) TPu 170) 38) 214) 208) 188) TIl 44) 80) Zjm 108) ZXp 128) ZFp 62) TFp 56) 51) Thib 59) ZAm 46) 14) ZRm 78) Zfn 111) 103) 107) Tued 43) 112) 76) 14) ZRm 78) ZAm 46) 112) Thib 59) 110) Ten 113) 51) ZXp 128) 112) 107) Tued 43) Toy 34) TIl 44) 36) (R (R Tst (R (R Twt (R Tahd (R (R (R Tahd (R Tst (R (R (R (R TUs (R (R (R Tbt (R (R TsHd TLe 16) Tdfd 10) 14) (R TdJd (R Tgbb TSvd 109) 118) 78) Twsd 26) 12) (R Tahd (R (R (R Twt (R (R (R (R (R TPs (R TSj (R (R (R TZHd (R (R (R Tfvd (R (R Zzn (R (R (R (R (R Tft (R (R Tdwd (R (R ZIo (R (R (R (R Tnt (R (R TVZ (R TMi Tlw 160) 188) TuE 31) 27) Tird 91) Tqg 83) (R (R (R TPf TZf 86) Trg 87) TRh 93) 95) 88) Zto 119) 87) (R (R (R THf (R Tgh (R Zwr (R Zir Ztq 208) 207) 154) 148) Thf 18) THfd 10) 26) 15) Zwf 78) Zcf 16) Zgn 79) Tgib 89) 80) Zri 30) 111) Zio 118) Zpl 104) 94) TGg 24) TXa 4) 102) 8) TOnd 109) Tgqd 72) Zjm 108) ZXp 128) 107) Tued 43) TIl 44) 112) 76) ZXp 128) TIl 44) 36) 112) (R (R (R (R (R TYed (R ZVk (R Zun (R (R TUs (R (R Tdwd (R (R (R Tft (R Tcf (R (R (R (R (R TNvd TGh 92) (R (R (R (R (R Tvld (R (R (R (R (R (R (R TSj (R (R (R (R ZTp (R (R TNvd (R (R (R Tdwd (R (R (R (R TsHd (R (R (R Tdfd (R ZJo (R TMvd (R (R Tkf TYf 86) (R (R (R (R ZJe TRd 77) Tta 70) Tua 74) Tea 73) 66) 82) 88) 78) Zzc 74) Zuo 119) 10) TBn 116) (R (R (R (R (R ZWl (R ZVn ZVh 83) 75) ZOj 99) Zso 119) Zfn 111) TXo 123) 115) TIo 105) 87) (R TQZ Zeq 128) 100) Tehd 113) 92) Tcwd 93) 125) (R (R (R (R (R (R (R TsHd (R (R (R (R ZRl ZJj 99) Zim 108) Zfn 111) (R TKC (R (R (R Tkl (R Tpd Tfz 140) 170) Zxl 41) ZXc 11) 75) 105) 100) Tdfd 10) ZRm 78) ZAm 46) ZHd 76) TXo 123) TKl 44) 110) Zfn 111) Zkl 104) 103) TKl 44) TlHd 16) ZHd 76) (R TSqd (R Tehd ZMm 110) 113) 109) TXo 123) Zeq 128) 107) ZLe 79) Tzvd 122) TBvd 89) TZHd 102) 91) Zeq 128) ZHd 76) Taid 94) 78) 15) ZXb 72) ZZb 79) 87) Twsd 26) 12) Zjm 76) 108) 71) 80) ZOj 99) Zso 119) Zkl 104) Zfn 111) 103) ZXp 128) 112) 107) Tued 43) 36) (R (R (R (R (R TPcb (R Tbt (R (R (R TUs (R (R (R (R Tsd (R Tnl Tfz 170) 140) TLe 16) TYa 4) Tdfd 10) 12) TXOd 76) (R TSj Zso 103) 119) 14) 103) ZMm 109) ZRm 78) ZPm 102) ZAm 46) 110) 115) TIl 44) Toy 34) 36) ZXp 128) 112) 107) Tued 43
    have TURd:= R TyE (R (R Twt (R Tahd (R (R TCC (R TrPd (R (R (R TTxd (R (R (R Tahd (R (R Twt (R TCC (R TrPd (R TTxd (R (R (R (R Tzt (R (R (R Tzt (R (R (R (R Tahd (R (R Twt (R TCC (R TrPd (R TTxd (R (R (R (R TQZ (R (R (R TSj (R TZHd (R (R (R TUs (R (R (R TZZ (R (R Tscb TPo 59) (R Tzid (R ZTs (R ZSs (R (R (R (R (R (R (R (R (R (R Tyt (R (R (R (R TTxd (R (R Tcf (R (R (R (R Tzt (R TSj (R (R (R (R ZIo (R TWnd (R (R Tpn Zxj 35) Zmo 55) 99) 119) Zio 118) ZPm 110) Tdn 49) 102) 51) TKC 103) (R TdX ZWn 116) 115) Thtd 88) 72) TOnd 109) 80) Zim 108) Zsl 104) Tkhd 128) 112) Twud 48) ZHd 76) ZLl 43) Taid 78) (R Tjt ZIi 90) 93) Tow 179) (R (R (R (R Tgh (R TXD (R Tjw Zri 94) 54) 30) TWt 178) TUv 154) Thf 18) 26) Zlb 68) ZXc 75) 206) 208) 4) 11) 188) TALd 10) Teud 44) 12) (R (R (R (R (R TSj (R (R TZHd (R (R TQZ (R (R Tft (R Tzt (R TTxd (R (R (R (R (R (R (R ZIo (R (R Zih u84 84) u96 96) 88) (R (R ZIo TZf 88) Zjo 118) 86) (R (R Zwo u117 117) u127 127) 119) (R (R (R (R (R (R (R ZRp (R (R ZEk (R (R (R TWnd TBw 75) TGv 99) Zvj 66) 98) (R TPs (R (R (R ZOb u69 69) (R (R (R (R (R Tjt (R (R ZIh TJo 89) TAo 122) 90) (R (R (R Zek Zvj 98) Znl 104) (R (R (R Tnt (R (R (R TQI TTo 59) (R TMi (R ZRr (R ZEs Zuq 209) 210) 160) 179) TuE 31) 27) Zxj 35) TAvd 91) 99) 92) Tta 82) Toa 68) Tsa 74) 66) TGg 24) 8) 70) 125) TPvd 73) Tzvd 122) TPd 77) (R (R (R (R ZOi u96 96) TOf 93) TMf 86) Zxh 90) 26) TOf 93) TMf 86) 87) (R TDcb Zyf 80) 72) (R TfBc Zeq 128) 78) Zcf 16) 80) 51) 15) Zgn 79) 111) Zri 30) 94) Zio 118) 102) TOnd 109) Zim 108) Thrd 103) Zsl 104) 76) Zio 118) 94) 102) Zgn 79) Thrd 103) 111) TOnd 109) Zim 108) Zcf 16) 80) 100) 120) 107) Tued 43) 112) ZXp 128) Thib 59) Tdn 49) 51) (R (R TPcb (R (R (R TKC (R (R (R TUs (R Tscb Tdfd 10) 12) (R (R Tybd (R (R (R (R Tnt (R (R (R (R (R (R TKwd (R Zek (R Tga (R u65 ZTa 65) 66) 98) 82) Zkm 108) Zsd 73) Zxd 67) (R (R (R Tlx Tqf 19) (R (R (R (R ZCr (R ZDr (R (R (R (R (R (R (R (R Trn (R TFf (R (R TEf (R TFW (R (R (R (R Tln (R Tkn (R (R (R (R TFW (R (R (R (R (R (R (R Trn (R (R Tuw (R (R (R (R TFf (R TEf (R (R (R (R Tln (R Tkn (R TtE (R (R (R (R ToM (R TND (R (R TgD Tdl 41) Tcp 61) 9) 62) Zyo 56) TYj 38) Tka 2) 45) 54) 34) ZCs 178) Tyeb 216) TBa 3) 24) 4) (R (R (R (R (R (R Zir (R Zhr (R (R (R (R Tfh (R Tln (R Tvh (R (R (R TND TRb 9) TFN 3) Tma 2) 11) 34) 10) Tcu 155) TWt 178) TUv 154) 206) 208) TNg 25) Tdn 49) TTo 59) Thf 18) Tqf 19) 148) ZGs 182) TuD 194) 202) TaX 39) 35) Tqf 19) TTo 59) Tdn 49) (R TFW (R (R (R (R (R TEf (R Zhr (R (R Tth ZBr 155) Zyq 205) 206) 148) Tog 31) TlN 24) TTo 59) Tqf 19) 55) 23) TNg 25) Thf 18) 55) (R (R (R TOL (R (R TgD TOE 41) Tdp 61) 62) TYj 38) (R (R TgD Tcl 41) Tep 61) 45) 29) TTf 22) Zyo 56) 54) 34) ZCs 178) Tyeb 216) TaX 39) 55) 24) TBa 3) 4) 35) Tqf 19) TTo 59) Tdn 49) THjb 2) (R ZFs Zvq 211) 179) Tmz 148) TWt 178) 212) 208) Tdn 49) Thf 18) TNg 25) 155) TTo 59) 26) TuE 31) 27) ZRd 68) ZQd 74) TZbb 91) 15) ZSj 36) 76) ZXc 11) 75) Zsn 111) (R (R TSI ZPm 102) ZMm 109) 99) 103) ZRm 78) 110) Thib 59) 51) TFp 56) Zsl 104) Zcf 16) 80) 100) 120) 107) Tued 43) 112) ZXp 128) (R (R (R (R (R TdX Zim 108) Zsl 104) (R (R ZKo (R Taab (R (R (R TYt (R ZHo (R Tfvd (R TWnd (R (R (R (R Tcf Tnx 78) ZRd 76) Zgn 79) Zto 87) 75) 111) 119) 94) Zhc 72) (R Zdk (R Taab (R u101 Zzk 101) 102) 98) 110) 102) 88) (R Zdk (R (R TZi Tdk 102) TsX 66) 98) 118) 68) ZLj 99) ZWn 116) 115) 80) Zsl 104) Zim 108) 100) 120) ZXp 128) 112) 107) Tued 43) 126
    have TfSd:= R (R Zon ZYm 47) ZXk 40
    have TiSd:= R (R (R (R (R (R TBC (R TOi (R (R (R TYo (R ZXs (R (R (R (R (R Tuh (R Tvz (R (R Trd (R (R Tey TAa 3) TQg 29) 4) (R Trd (R Tpd Tia 10) 4) 2) 19) 25) (R (R TBC (R TYo (R (R (R Tvz Thg 19) Tig 31) (R ZSs Tcu 206) 155) 188) 24) TRo 59) 23) TRx 140) TOG 9) TAy 155) 216) 188) TRo 59) TSf 22) 30) 24) TRo 59) Zcd 11) Txi 31) TURd 64) THe 16
    have TxSd:= R (R (R (R TOtd TPy 41) Tdu 190) TPu 170) Tim 46
    have TBSd:= R (R Tsrd (R Ttcb (R TBW TVh 29) 30) 24) TURd 64
    have TsTd:= R (R ZKe ZNb 70) Zvf 80
    have TQTd:= R (R (R TOv Tgf 18) Tpc 10) TURd 64
    have TbUd:= R (R (R (R (R (R (R Tlx Txi 31) (R (R (R (R Tju TRo 59) (R (R (R (R Tdh TNg 25) (R (R (R TNi (R Tlx TAf 19) 24) TjC 160) TAy 155) 18) TDy 154) (R (R TDed TND 202) Zhd 9) 30) 11) Tmf 23) Txi 31) 19) TURd 64) (R (R Tvh Zkd 11) Tpf 19) 3) TAy 155) TNg 25) TRo 59
    have TxUd:= R (R Tbp (R ZXs (R (R (R (R (R (R (R (R TPi Tdnc 31) ThX 198) TRXb 22) THe 16) THg 24) TjC 160) TRx 140) TDy 154) 216) 188) TURd 64
    have THUd:= R (R Tnl TUi 34) TKmb 10
    have TQUd:= R (R (R TOD TGqd 39) TfJd 38) TdH 45
    have TUVd:= R (R (R (R (R TYo TRo 59) (R ZTs (R (R (R ZWs (R (R (R ZXs (R (R (R (R (R (R (R Tby (R Tuw (R (R (R (R (R (R TVpd (R (R (R (R TxSd (R (R ZNc (R TMud TRb 11) 9) (R TxSd (R TNbb Tma 34) 10) 2) 10) TIi 30) TNe 14) TGi 31) 16) (R (R (R (R (R Tord (R (R TFZ (R Tix (R TNbb (R (R (R (R ZNc (R (R TBj (R Tyj (R (R Tmgb TBa 3) Tia 2) 35) 4) (R (R TcD TTD 204) ZXk 39) 40) 138) Tfi 14) (R u1 Zrc 1) 9) Tif 2) 30) 41) 10) TAjb 45) 18) TTi 34) Tim 46) TPu 170) TZcb 38) 36) (R Twud (R (R (R (R (R (R (R (R Tqp (R Teh (R Zbt (R (R (R Tkl Zks 170) Zuq 209) Txo 41) 210) 25) 190) Tay 154) Tci 30) Tmc 10) (R (R (R TEy Tuo 25) Tmc 10) Tci 30) 61) THl 44) Tim 46) TDp 64) 26) 12) TLD 168) TzD 138) TZcb 38) 202) 198) TJM 29) TAg 23) TGg 8) Tued 43) TRo 59) TAy 155) 216) TQx 164) TWu 176) 214) TxM 22) Tdu 190) 208) 188) TURd 64) Tim 46) (R (R (R TYo (R ZTs TpJd 208) 188) TRo 59) TURd 64) 26
    have TpXd:= R (R Tbp (R ZTs (R (R ZXs (R (R Tbt (R Tyib (R (R (R Tkl Toc 10) Tjm 46) Txo 41) 25) 14) TDy 154) 216) TPu 170) 208) 188) TURd 64
    have TqXd:= R TpXd TGl 44
    have THXd:= R (R (R (R (R TQi TGg 24) TQe 16) (R Trkb (R TRhd (R (R (R (R (R Zqn TQe 16) Zel 40) (R (R Zfc (R (R (R (R TAj (R (R (R TEv (R u21 ZKg 21) 23) Tnk 39) TLZ 45) 35) Tai 22) TVh 29) Zzh 10) 7) TfJd 38) 47) Zel 40) TXa 4) 18) 31) 30) TGg 24) TQe 16
    have ToYd:= R (R (R Tipd TPe 16) Tmc 10) TURd 64
    have TWYd:= R (R TpXd (R Tst (R (R (R (R (R Tbp (R ZTs (R (R (R Tst (R (R Tst (R TBt (R (R (R (R (R Tbp (R ZTs (R (R Tst (R Tzt (R Tqdb TTi 34) 51) 36) TWt 178) 208) 188) TURd 64) TGl 44) (R (R (R (R Tbp (R ZVs (R (R ZTs (R (R ZXs (R (R TCt (R (R (R (R (R TMab (R (R (R (R TNi TBp 64) Tci 30) THg 24) (R Tmhd Tog 23) 31) 55) (R (R (R Tbp (R ZVs (R (R ZWs (R (R ZTs (R (R (R ZXs (R (R (R TkJd (R (R (R (R (R TmY (R Tbp (R ZWs (R (R TkJd (R ZTs (R (R (R (R ZVs (R (R (R ZXs (R (R (R (R (R (R (R TMy (R (R Tqxd (R (R Tco (R Tfo (R TUn Tjg 23) 24) 55) (R (R (R TAj Zdl 40) (R (R TGf (R (R TpZ (R (R (R (R (R Zni ZGr 157) Ztq 207) TOg 25) Zvi 30) (R (R TpZ Tcp 45) Tdp 29) 61) 29) TCg 23) 24) TEa 19) 35) TRa 4) 54) 3) ZLs 183) 198) TOD 202) ZMe 13) ZVm 45) (R Zon (R TjZ ZOe 16) 47) 31) TfSd 39) Tzy 148) 216) TQx 164) TUy 184) 212) Tqpd 38) TPu 170) Tdu 190) 208) 47) TWu 176) 214) 188) 16) Zdl 40) TURd 64) (R (R (R (R Tqp (R TOtd (R (R (R (R (R TMy (R Tqxd (R TEv (R (R THf TCg 24) TRa 4) 23) 3) 198) ZVm 45) TfSd 39) Zzh 18) Zvi 29) 10) 30) Tqo 41) Too 61) Tytd 22) 59) Zdl 40) 47) Tqpd 38) Tzy 148) 216) TPu 170) Tdu 190) 208) TWu 176) 214) TUy 184) 212) 188) TURd 64) Tim 46) 15) (R TXJ Zvi 30) 29) Tytd 22) Tim 46) 62) TjC 160) 216) Tdu 190) 208) TUy 184) 212) 188) TURd 64) TGl 44) ZKn 51) 115) Zdl 40) 56) 36) (R (R (R (R (R (R (R (R Tap (R ZTs (R (R (R TfE (R Tix (R TLx TIcb 54) 46) 30) TWt 178) TPu 170) 208) 188) TTi 34) TIl 44) Tpkb 41) Thf 18) (R (R Tln TTi 34) (R u57 ZMo 57) 49) 59) Thf 18) TJp 128) 126) 36) Zln 112) TWt 178) 208) 188) TURd 64) TGl 44) (R Tnt (R (R Tbp (R ZWs (R (R (R ZTs (R (R ZXs (R (R (R (R (R TPs (R (R Tft (R (R TUs (R (R TCt (R (R (R (R Tord (R TNbb (R TFZ Zzh 10) 30) 18) TPu 170) Tim 46) TTi 34) 62) (R (R (R (R TSj (R (R (R (R TsTd (R TTw (R (R Tthd Zxb 68) Zsf 80) 67) 74) Zrl 104) ZNb 70) ZSm 110) 102) (R (R (R (R Tnx (R (R (R (R TBqd (R ZWe (R (R (R TSj (R (R (R Zkc ZVb 71) Zgh 88) Zrl 104) 102) ZDe 70) Zjn 103) 77) 111) ZVb 71) ZZi 95) ZNi 86) 87) ZEd 75) Zqf 80) TJF 109) 94) TJF 109) (R (R (R (R (R (R (R Zaf TKic 95) Zjn 111) Tktd 86) ZWb 71) Zml 104) ZEd 75) Zqf 80) 103) 126) 76) ToYd 12) 79) (R (R Tbp (R ZWs (R (R ZXs (R (R (R (R Tbp (R ZWs (R (R (R TBSd TQUd 202) TKe 16) TWu 176) 214) 188) TURd 64) (R (R (R (R (R (R TQi TDed 30) TBW 24) Tvi 29) Tyi 23) TQUd 202) TKe 16) 31) TjC 160) 216) TWu 176) 214) 188) TURd 64) 15) 72) THXd 8) TjC 160) Tzy 148) TqD 136) 216) TPu 170) 208) TQx 164) TWu 176) 214) 188) TURd 64) 91) 120) TGl 44) 36) 78) TGl 44
    have TgZd:= R Tft (R (R (R (R (R Tkxd (R Tshd (R (R (R (R ZWe Tbw 77) ZVb 71) ZQi 95) Tjxd 67) 87) 31) Zzc 74) ZLl 43) TaJd 66) Zvd 75) 79
    have TJae:= R (R (R TWYd (R (R Tbp (R ZXs (R (R Tbt (R Teib Toc 10) 14) TDy 154) 216) 188) TURd 64) 27) TGl 44) (R Tst (R TWYd (R (R (R (R (R (R Tbp (R ZWs (R (R (R (R ZTs (R (R (R (R (R (R ZXs (R (R (R (R (R TUs (R TPs (R (R (R (R (R (R (R TMgb (R (R ZOq (R Tnl (R TxD (R (R Tvv Tma 10) (R u1 ZKa 1) 18) 2) 34) 196) Tkxd 10) 139) (R (R Tlx (R Tju TCa 11) 19) TRo 59) 3) TNg 25) TUod 9) (R Tft (R (R (R (R TCt (R (R (R (R (R (R Tcdb (R (R TVxd TFi 24) TRXb 22) 30) TURd 64) Twi 23) Tui 29) (R TgZd (R (R TSj (R (R (R Zaf ZWb 71) Zsf 80) Zjn 111) 103) ZSm 102) 110) 10) TJF 109) 126) TpJd 62) Zvd 75) ZQi 95) 79) 31) TKed 80) TbUd 15) 72) 76) ZLl 43) TAy 155) Tzy 148) TDy 154) 216) TRo 59) TQTd 2) Zpe 14) TUod 9) TPu 170) 208) ToYd 12) (R (R Zrn Zel 40) TQe 16) 8) TWu 176) 214) 188) TURd 64) Tyab 92) ZLh 91) (R (R TWYd (R (R (R (R (R (R (R (R (R (R Tbp (R ZWs (R (R (R ZTs (R (R ZXs (R (R (R (R (R TCt (R TUs (R (R (R (R TPs (R TBud TgZd 10) 72) TKed 80) THXd 8) TbUd 15) 76) 126) TjC 160) TAy 155) Tzy 148) TqD 136) 216) TPu 170) 208) TQx 164) TWu 176) 214) 188) TURd 64) TRo 59) TQTd 2) Zpe 14) ZAm 110) Tim 62) ToYd 12) Tyab 92) ZLh 91) 27) TGl 44) 46) TGl 44) 27) 36) 78
    have TKae:= R Tsib Zvf 80
    have TMae:= R TLjb Zsl 104
    have Tqbe:= R (R TFab Zfn 111) Zjm 108
    have TGbe:= R Tyt (R Twt TJae 107) 48
    have TObe:= R (R (R (R TOv Thf 18) Tmc 10) TKl 44) TURd 64
    have TRbe:= R TdO TURd 64
    have Tide:= R Tvld (R (R (R (R (R Tzt (R Tst (R (R Tnt (R (R (R (R (R (R TPs (R (R Tyt (R (R (R (R (R TBt (R (R (R (R (R (R Tga TCqd 67) TpC 75) (R Tga (R Tqw ZUf 83) 67) 105) TpC 75) (R Tft (R (R TUId ZEd 75) (R (R (R Zek Zol 104) Zvj 98) ZBb 68) 102) 79) 66) TxUd 15) 56) TrC 120) (R (R Tga Zyb 67) ZBb 66) 68) TEA 73) Zim 108) 112) (R (R (R (R (R (R (R Tsd (R (R (R TrP (R (R (R (R Tbp ZTs 188) (R (R (R (R Tfh Ttw 25) Zjs 170) Zwr 154) Ztq 207) 208) Thf 18) Zoj 34) 98) (R (R (R (R (R (R (R TfU THg 24) (R (R Tbp (R Tsrd (R (R ZXs (R Tmhd (R (R TWy Tzy 148) Tkg 19) 23) 216) TVh 29) 31) 188) TxUd 15) 30) THg 24) TURd 64) Tmc 10) TPe 16) TKl 44) 56) Zlb 68) 4) TPe 16) TURd 64) Tkpd 8) TRbe 140) Tmc 10) TKl 44) 48) 72) Tkpd 8) TRbe 140) Tmc 10) TDvd 92) ZLj 99) 91) TKl 44) 100) 115) Tzud 36) (R (R ZIt TXo 91) TVo 115) 123) TObe 27) (R (R (R (R (R Tzt (R Tnt (R (R (R (R (R TRXb (R (R Tgh (R TNi TXu 160) 154) (R (R (R (R (R TKt (R (R (R ZXh (R TPf TXg 93) 89) ZTf 87) TWo 123) 83) (R TQi (R (R Tft THe 15) ZEd 79) 16) 75) ZQr 160) ZQi 95) TUv 208) 31) 154) Tmc 10) TDg 24) Tai 30) TDvd 92) 91) 115) TURd 64) TObe 27) Zng 86) Tef 18) 22) 107
    have Tmee:= R TUs (R (R TCt (R Tide (R (R (R (R (R (R (R TYo (R (R ZXs (R (R Tvld (R Tbt (R (R Tst (R Tyt (R (R TPs (R (R (R (R (R Tft (R TBt TxUd 56) 15) Tlfd 120) (R (R TLjb Ztl 104) Zuf 80) 79) Zxf 80) Zim 108) 72) ZRm 110) 112) 100) Tkpd 8) 78) 107) TRx 140) 216) (R (R (R (R (R TYo (R (R (R (R TYo (R Tvcb (R (R TYo TYgd 188) (R TEab (R ZXs (R (R (R (R TOi (R (R (R Teh (R (R Tey TOg 29) TPg 9) 25) Tig 23) (R (R Trhd ZFc 10) TLe 16) 22) 31) TDy 154) TjC 160) Tza 3) 216) 24) 11) 4) 188) Tbi 30) ZFc 10) (R Tvcb (R ZXs (R (R Tgh TDy 154) Tja 18) 216) 4) 2) 188) Tbi 30) ZFc 10) TLe 16) TURd 64) 14) 188) TKl 44) Tmc 10) (R Tide (R Tvld (R (R (R (R (R TYo (R ZXs (R (R (R (R (R (R (R (R (R Tpd Tmc 10) THl 44) (R (R (R TSF TJic 9) (R (R Tbp (R ZXs (R (R Tpd (R TPab Tza 4) 11) TRx 140) 216) 188) TURd 64) 3) (R (R (R Tbp (R (R Tbp TYgd 188) (R TPab (R ZXs (R (R (R (R (R (R (R (R (R TBSd Tdnc 31) Trhd 22) TND 202) Tgy 198) TDy 154) TjC 160) TSa 2) Zbd 3) ZYc 9) 216) 4) 11) 188) TURd 64) Zff 16) 15) 11) Tmc 10) (R (R (R (R TYo (R ZSs (R (R ZXs (R (R (R (R (R TFf Tyeb 4) Tdn 49) Thf 18) Tqf 19) Tzy 148) 216) Tow 179) 206) 188) THl 44) TURd 64) TPo 59) 27) ZLl 43) TDy 154) (R (R Tsd ZHc 10) TSa 4) 2) TRx 140) 216) 188) TURd 64) TPo 59) TPe 16) THl 44) 107) 51) 48) TURd 64) Tzud 36) TPo 59) 51) 126) (R (R (R (R Tbp (R ZXs (R (R TQw Tci 30) TDy 154) 216) 188) TURd 64) TKl 44) Tmc 10) 62) 12
    have Tnee:= R ZOt TIl 36
    have Toee:= R (R (R (R Zzn TPcb 110) TgB 103) (R Zwn (R (R (R TSj Zpl 102) Zdn 109) TgB 103) 111) 104) Tkhd 128
    have TDee:= R (R Tga (R (R Tnt (R Tft TbUd 15) 27) ZEa 2) 66) Zvd 79
    have Thfe:= R Tmee (R Tyt (R (R (R TGbe ZLl 43) (R (R (R TZo (R ZXs (R (R Tmee (R (R (R (R TZo (R ZXs (R Tmee (R (R (R (R TZo (R ZXs (R (R (R Tmee (R ZZd (R (R Tnt Teib 27) Zzc 10) 74) 76) Tyab 92) TDy 154) 216) 188) Twgb 59) TURd 64) (R (R TDee Zxd 67) Zsd 73) 75) 76) 216) 188) Twgb 59) TURd 64) (R (R (R (R (R Tga (R (R Tzt (R Tnt (R TPs TRKd 8) 27) 51) TVcb 115) 73) Zzb 67) ZCb 66) ZDb 72) Zlb 4) 68) 76) Tzy 148) 216) 188) Twgb 59) TURd 64) 100) (R TJae Zkm 100) 108) 48) 76
    have Tlfe:= R (R (R (R (R Tga (R (R Tqkb Zzd 75) Tfl 105) 73) TXwd 67) Tnsd 66) Zpf 80) Zyd 75
    have TXfe:= R Tyt (R TqXd (R Tyt (R Tft (R (R Tmee (R (R (R (R TJae (R (R (R TPs (R Tfib (R (R ZXs (R ZWs (R Tsrd (R TfU (R (R (R (R (R (R TDed (R (R (R (R (R Zqn (R (R (R TEv Zal 39) Tadb 23) Tzhb 38) 40) TURd 64) TKe 16) (R (R (R Tpu (R (R TOD (R TSI Zqk 102) 38) TYab 109) 99) ZYm 39) ZTm 111) 47) TdH 45) 202) Tai 22) Tvi 29) Tyi 23) TWu 176) TjC 160) 30) 31) 214) 216) TGg 24) 188) 8) TGl 44) TKae 72) 100) TURd 64) TXo 123) Zyd 75) 76) TKe 16) 15) 48) 78) 48
    have Tmge:= R Tbt (R (R (R (R (R Tfib ZTs 188) TRwd 208) TGl 44) TTed 46) Tbi 30) 14
    have Tqge:= R Tyt (R TXfe (R (R Tmge (R TXfe (R Tyt (R Tmee (R (R (R TTw (R (R (R TJae (R (R TEX (R (R Tpu (R ZUl (R TNm (R u101 Zxm 101) 109) 105) 111) (R (R (R (R (R Tpu (R (R Zek (R u101 ZQk 101) 104) Zzb 68) 111) Zxd 75) ZJj 99) TZi 98) (R (R TNm TQj 109) (R u101 Zmk 101) 103) 102) 103) 111) TGv 99) 100) ZRc 66) ZOc 73) 67) TXo 123) Zyd 75) 76) 48) 74) 78) Zzc 10) 74) 48
    have Tohe:= R (R Thfe (R Tyt (R Tqge (R (R Tyt (R TqXd (R Thfe (R (R Tqge (R Tmee (R TGbe Tlfe 100) 76) 79) ZLl 43) 91) 78) 48) (R (R Tmge (R (R (R Tmee (R (R (R (R TTw (R (R (R (R (R TrKd (R TJae (R (R TSj (R (R TLW (R TEX (R (R (R (R (R (R (R (R TPs (R (R (R TfU (R (R (R Zpn (R Tkl (R Zxs TPu 208) 170) 176) (R (R TCt (R ZVp ZAm 110) 126) Zri 94) 46) (R (R Tbp (R (R (R (R (R Zpn (R (R Zpn (R Tqp (R Zxs Tdu 208) 190) 176) (R Zys (R TTu Too 59) 210) 61) 176) TCp 64) (R ZWs (R (R Zrn (R (R ZTs (R (R (R ZWs (R (R ZTs (R (R ZXs (R (R Zrn (R (R (R TQi (R TOi (R Tsp (R (R TEv TWj 38) Tig 23) 54) 31) 24) TJM 29) (R (R TQi TxM 24) Tei 30) 22) 40) TjC 160) 216) Tdu 190) 208) TWu 176) 214) (R (R Tqp TUl 46) Tcp 61) 45) Tdu 190) 208) Tkk 39) 40) TWu 176) 214) 47) Tim 46) Tci 30) 188) TURd 64) 62) 30) TQe 16) TGg 24) 8) ZTm 47) Zxl 41) TCo 122) (R TNrd Zqf 80) 72) Tzyd 118) TTnd 125) TGl 44) 111) 105) ZUd 68) 102) TGv 99) 100) 92) (R (R Tqab ZDd 75) Zjn 111) 103) ZRc 66) ZOc 73) Zpf 80) 67) TURd 64) TQpd 109) Zyd 75) 76) TXo 123) Zzc 10) 78) Zzc 10) 74) 79) 48) 91) (R (R Tmee (R TGbe Zkm 100) 76) ZLl 43) 108
    have TAhe:= R Tmee (R Tohe (R (R (R (R (R (R TZo (R ZYd (R (R ZXs (R TDee Zsd 73) 216) TlZ 67) 75) 188) Tyab 92) Twgb 59) TURd 64) Zjm 108) Zwf 80) 112) 76
    have TFhe:= R Tmee (R (R (R (R TSj TsTd 102) Tisd 103) Zjm 108) Zwf 80) 76
    have Tmje:= R Tft (R Tmee (R (R (R (R ZXd (R (R (R (R (R (R (R (R TCt (R (R (R ZKe (R (R TBt (R (R (R TPs (R (R (R Tst (R (R Tbp (R (R ZXs (R Zgc TqD 136) 216) Zfl 40) 188) (R Tmee (R (R (R ZXd (R (R (R (R Tnee (R (R (R ZKe (R ZIe (R (R (R ZEb u84 84) (R (R (R Tmib (R (R (R TRd (R u101 Zym 101) 109) (R TSj (R ZUl (R (R (R (R (R TPf (R (R ZVp Thp 125) Tnx 94) 93) TCo 122) Tgk 118) TOf 87) TNf 86) 105) 102) 93) TIa 99) 111) Tqbe 103) Tfa 73) 67) TFhe 72) 77) 70) Thab 66) ZRm 110) 126) Tci 62) Zri 94) TZpd 109) 68) Zjm 108) Zwf 80) 76) 44) 36) (R Tmee (R (R (R (R ZXd (R (R (R (R (R Tga (R ZXd Zzb 68) 67) Tnsd 66) (R (R (R TWpd Thf 18) Thib 59) TVcb 115) 73) TURd 64) Zlb 4) 68) Zyd 75) Zjm 108) Zwf 80) 76) 100) TJe 16) 8) ZGb 6) TSB 24) 56) TFhe 72) 70) Toee 120) ZRm 110) 126) Tci 62) Zri 94) TURd 64) Zln 48) TZpd 109) TXo 123) Zlb 4) 68) Zyd 75) Zjm 108) Zwf 80) 76) 15
    have Tble:= R Tmee (R Tohe (R (R (R (R TAhe (R (R (R ZXd (R (R (R Tmee (R Tohe (R (R (R TAhe (R (R ZXd (R (R (R (R (R Tft (R (R (R Tst (R (R Tbp (R ZXs (R ZWs (R (R (R (R TPs (R (R (R (R (R (R ZUl (R ZXd (R Tuj TIa 67) 68) 99) (R ZTl (R ZUl (R u101 ZRk 101) 99) 111) 103) (R TnJd Tfl 73) 105) (R (R (R Tga (R TSj (R TEA (R (R (R Tcvd (R (R TFhe (R (R ZKe (R (R (R ZHe (R ZKe (R Tsi TSh 93) 94) 77) Zxh 90) (R (R (R (R (R Zkc ZMb 70) (R TFb ToKd 67) 71) ZMb 70) TZf 88) (R (R (R Tsi TOf 93) TMf 86) Zxh 90) 87) 86) 94) (R Tzj (R (R ZEk Zoj 98) ZQp 118) 34) 126) 94) Zxj 35) 128) ZNb 70) TATb 110) 99) 102) 73) Tmtd 103) Zxb 67) 115) TZId 66) TIA 104) 72) TJpd 8) TQx 164) TjC 160) 214) 216) 188) TIl 44) 36) (R Tohe (R TAhe (R Tmee (R (R (R Tft (R (R (R ZXd (R (R (R (R (R TPs (R Tga (R (R (R (R TYD Thib 59) TVcb 115) TJe 16) TGg 24) 73) 8) Tnsd 66) Zzb 67) TKae 72) TURd 64) 68) Zjm 108) Zwf 80) 15) Tmje 30) Zyd 75) 76) 91) 112) 100) Tmje 30) 15) TURd 64) TZpd 109) TXo 123) Zlb 4) 68) Zyd 75) 91) Zjm 108) Zwf 80) 112) 76) (R Topd (R (R (R (R (R ZTl Zgn 111) Zvd 75) Zjm 108) (R (R (R (R (R (R Tst (R Tga (R (R (R Tbp (R TPs (R ZXs (R ZTs (R (R (R (R (R TGf (R (R (R TNi (R TXab TXo 123) 31) ZIf 83) (R Tmee (R (R (R (R Thab (R (R (R (R Zlt (R ZOt (R TRhd (R Tkl Zzh 10) 18) 36) 8) Tnee 44) ZRm 126) ZAm 46) 110) Tci 62) Zri 94) Zwf 80) 76) 30) 19) TPu 170) Tzy 148) TjC 160) TGg 24) 208) 216) 8) 188) TIl 44) TnJd 72) 66) 36) Zxl 41) TLo 89) Tdib 73) TIa 67) Tlfe 100) 105) Zgn 111) 99) 79) Zlb 4) 68) Zyd 75) TXo 123) 91) TURd 64) Zjm 108) Zwf 80) 112) 76
    have Trle:= R Tft (R Tmee (R Tble (R (R (R Tga (R (R Tohe (R (R (R (R (R Tnt (R Zae (R (R TPs Zxb 72) TVsd 8) 68) 27) Tyab 92) TURd 64) Zjm 108) Zwf 80) 112) Zxd 75) 67) ZRc 66) ZOc 73) 74) 76) 15
    have Twle:= R (R (R (R TJpd (R TYD (R ZQr (R (R (R Teh Zwr 154) Ztq 207) Tro 25) 208) 59) 160) TJe 16) TGg 24) TURd 64
    have Tkme:= R Tst (R TBud TIl 44) 36
    have TEne:= R Tmee (R Tohe (R (R (R Tble (R (R (R Tga (R (R (R (R Tmee (R Tble (R (R (R Tga (R (R Tohe (R (R (R (R (R (R Tft (R Trle (R (R TrKd (R (R (R TSj (R (R (R Tmee (R Tble (R (R (R Tga (R Tohe (R (R (R (R Trle (R (R (R TSj (R (R TrKd (R (R Tft (R (R TCt (R (R (R TPs (R (R (R Tcvd (R Zjc (R ToKd (R TIp (R (R (R Thtd (R (R (R (R TNi (R ZQr (R ZRr (R (R (R (R Tbp (R TZo (R (R (R Teh (R Tqp (R u42 ZEl 42) 46) 10) Too 61) Tro 25) 59) 44) Tkw 188) Tdu 190) TUv 154) 210) 208) 160) Tci 30) TURd 64) (R TXab TXg 89) 31) 93) ZWg 24) (R (R TFb Tug 87) TJa 67) 83) 120) 88) 71) 128) ZNb 70) TIA 104) 72) Twle 8) Tci 30) 62) Zzc 10) 15) ZUd 68) 92) Zwf 80) 102) TZpd 109) TXo 123) 91) Zxd 75) Zjm 108) Tqbe 103) 112) 67) ZRc 66) ZOc 73) 74) 76) (R (R (R TPs (R (R (R Zjc (R ToKd (R (R (R (R ZUl (R (R TMg (R (R TAgb Zko 118) TCo 122) 86) Tnx 94) 105) TTnd 125) ZTb 87) TKa 99) 88) 71) ZNb 70) TIA 104) 72) (R Tga (R Tmee (R (R (R (R (R (R TSj (R Twle (R (R Tkme (R Tga (R (R TLW (R (R (R TAgb TCo 122) Tzyd 118) TTnd 125) 105) TGv 99) 67) 100) Zri 94) 30) 102) TZpd 109) TXo 123) Zxd 75) Zjm 108) Tqbe 103) 76) 67) 8) Toee 120) 126) ZQm 110) 102) ZUd 68) TZpd 109) 92) TXo 123) 91) 15) Zln 48) Zjm 108) Zwf 80) Zzc 10) Tqbe 103) 112) Zxd 75) 67) ZRc 66) ZOc 73) 74) 76) (R Topd (R (R (R (R (R (R (R (R TSj (R ZXe (R (R (R (R (R (R Tmee (R Topd (R (R (R Zwn (R Zvn (R TSj (R TIp Zpl 120) 102) 104) 128) (R (R Zvn (R u101 ZPk 101) 104) Zfn 111) 103) Zjm 108) 99) 76) Zgn 111) TAgb 126) ZBe 94) (R (R Zvn Tbk 104) (R u101 ZBk 101) 110) 118) ZQm 110) 77) 102) (R (R (R TPnd (R Tuj Tpab 67) 99) TCo 105) Tzo 123) 122) (R (R Tpab TIo 105) TEo 123) 125) TKa 71) ZQj 115) TUcb 100) (R (R TZpd (R (R (R (R Zzm ZNm 110) Zge 77) Zen 111) TEo 125) 123) Tel 105) 109) Zgn 111) 99) 79) Zxd 75) Tqbe 103) 67) ZRc 66) ZOc 73) 74) Zwf 80) Zjm 108) 112) 76
    have Tzqe:= R Tvld (R Tmee (R Tohe (R (R (R (R (R (R Tmee (R Tohe (R (R (R Tft (R Tbt (R (R (R (R Tnt (R (R TCt (R (R (R TPs (R (R (R Tmee (R (R (R (R Tkme Tsib 100) Zyd 75) THfd 10) Zyf 80) 76) (R (R (R Tst (R (R Tbp (R ZXs (R ZTs (R (R TRwd (R (R (R TBt Tlfd 120) ZAm 110) TPx 56) 46) TjC 160) 208) 216) 188) TIl 44) 36) (R Tmee (R (R Tft (R (R (R (R Tnt (R (R (R (R (R (R (R (R (R TUId (R TcB (R (R Zmc (R Zjc (R TFb (R u85 ZPg 85) 87) 71) 88) (R (R (R TBt (R (R (R (R TYD Tbi 30) Thib 59) THg 24) (R Tga TVcb 73) 115) 56) Tsa 66) Zeq 120) 70) 128) 102) ZDb 68) TKC 103) TGe 16) Zyf 80) TIA 104) TZpd 109) TXo 123) Zyd 75) 91) Tidb 27) TURd 64) Tbi 30) 15) Zjm 108) 76) 100) TVvd 67) 74) Zyf 80) 72) Twle 8) THfd 10) 126) (R Tmee (R (R Tft (R Tbt (R (R (R (R Tnt (R (R (R (R (R TPs (R (R (R (R (R (R TCwd TDp 64) Tnm 46) Toc 10) Tbi 30) (R (R (R (R (R (R (R (R TIz Zzr 154) Zct 190) (R (R (R (R u42 ZJl 42) u58 58) (R (R (R Tyib (R (R (R Tqp (R Zbt (R Zxr Zuq 209) 210) 190) Tnm 46) ZEi 30) 154) Tto 61) Txo 25) 41) Tfw 170) 214) Toc 10) ZEi 30) Tnm 46) (R Thib (R Tst (R (R (R (R (R (R (R (R Zek (R Tga Zzb 67) 68) ZLj 99) TVcb 73) Zkm 108) (R Zek ZCb 68) 66) ZLj 99) Zkm 108) Zoj 98) 100) 115) 34) TKrd 36) 59) TIA 104) 72) (R Tbt (R (R Twle THfd 10) Tbi 30) 14) 8) TZpd 109) TXo 123) Zyd 75) 91) Tidb 27) TURd 64) Tbi 30) 14) 15) Zjm 108) 76) 62) 91) TGe 16) Tidb 27) Tbi 30) 14) 15) TURd 64) Zjm 108) 112) 76) TEne 78) (R Topd (R (R (R (R Tbt (R (R (R (R Tmee (R (R Tnt (R ZYd (R Tcdb Zzc 10) 74) 27) Tyab 92) 76) TURd 64) (R (R (R Thxd (R (R Tmee (R (R Thxd (R (R (R (R (R (R (R (R ZXd (R (R (R (R TXod (R (R TZbb (R (R (R (R (R (R (R (R (R Zaf (R (R Tpqd (R (R Tebb (R (R Tzf Tug 87) TJa 67) 83) TLo 89) 105) TEtd 99) 71) TUbb 95) Ztf 80) TZpd 109) Zyd 75) TXo 123) Tdib 73) Zjm 108) TEtd 71) 99) (R (R (R (R Zaf TEb 71) (R (R (R Zai ZZi 95) ZTf 83) TWo 123) 87) Tmtd 103) TQbb 95) 115) 77) (R (R Tga ZCb 66) Zzb 67) 100) (R (R Tga ZAb 66) Zxb 67) 72) Tmib 67) 68) Ztf 80) Tdib 73) TZpd 109) TXo 123) Zvd 75) Zjm 108) TLo 89) 105) Zgn 111) 76) (R (R (R (R (R (R Tzc Zxh 90) (R (R (R TXod (R (R Zaf (R Tlrd (R (R (R TEb Tug 87) TJa 67) Twk 103) 83) 71) TQbb 95) 77) Tdib 73) (R (R (R (R (R (R (R (R Zvn (R TIA TZpd 109) 104) ZEd 75) Zgn 111) TXo 123) (R (R (R Zjc (R Zlc (R (R (R (R (R ZPb u69 69) ZGe 78) (R u101 ZCk 101) 102) Tsa 66) (R u85 Zxg 85) 86) 88) 70) (R (R (R Zyn Zgn 111) (R (R (R TCt (R TIp (R TCwd (R (R (R TrP TPo 51) Zxo 56) TKrd 36) 59) 120) 62) TPcb 126) ZWb 103) 128) ZAm 46) 71) TIA 104) 110) Zdc 8) (R u65 ZSa 65) 98) Tpa 68) 72) 66) TVvd 67) Zzc 10) TLo 89) TZpd 109) 74) 105) Tdib 73) TXo 123) 91) Tbi 30) 14) Zgn 111) Ztf 80) Zvd 75) 99) 79) TEne 78) TURd 64) Zjm 108) 112) 76) 107
    have TQqe:= R (R (R (R (R (R (R (R Tga TXwd 67) TJvd 73) Tuv 74) Tnsd 66) Zkm 108) Zpf 80) Zvd 75) Tzqe 26
    have TYqe:= R Tzvd Tzqe 26
    have TZqe:= R TBvd Tzqe 26
    have Tare:= R Taid Tzqe 26
    have Tere:= R TJvd Tzqe 26
    have Tsre:= R Thwd Tzqe 26
    have Tvre:= R TAvd Tzqe 26
    have Twre:= R Tuv Tzqe 26
    have TBre:= R TlHd Tzqe 26
    have TCre:= R (R TWvd Zyd 75) Tzqe 26
    have TDre:= R (R (R Trvd TAvd 92) Zyd 75) Tzqe 26
    have TLre:= R TGud Twre 74
    have Tpse:= R (R (R (R TZo (R ZXs (R (R (R (R ZTs (R (R (R (R ZXd (R TLre (R (R (R (R (R Tap (R TGf TWG 148) 188) (R TFf (R Tft (R TEKd (R (R (R TND (R Tth (R (R Ttw Tla 10) TUi 34) 25) 2) (R (R (R (R (R ZXs (R ZSs (R (R (R Trn (R Tvh Two 25) 49) Tow 179) TAy 155) 206) 216) TTo 59) ZQf 19) Zkd 11) ZCj 35) 3) Txi 31) 202) 15) 18) 24) Tere 79) Znc 9) Zlb 4) 73) 68) Twre 74) Tzy 148) TPu 170) 208) TIl 44) (R (R (R Tvz (R Tft Txi 15) 31) Zvd 79) ZXc 11) 75) TAy 155) 216) 188) TTo 59) TURd 64) Tqf 19
    have Twse:= R (R (R (R TLjb TTZ 104) TJF 109) Zrf 80) ZRm 110
    have TBse:= R TEjb ZZc 11
    have TMse:= R (R TPi TGe 16) Txi 31
    have TRse:= R (R TATb (R (R (R TPs (R TMnd Zyf 80) 72) TIp 128) ZRm 126) 103) Zjm 108
    have THue:= R (R (R (R (R (R Tsre (R Tzf TEX 67) 83) TEsd 115) Zkm 108) TCre 87) Tvre 92) TXo 123
    have Tlve:= R (R (R (R (R TMae (R Taab (R TATb ZJj 103) 99) 110) (R (R Zvn Zrf 80) ZQm 110) 102) Zrf 80) Zim 108) Zsl 104
    have Tnve:= R (R (R Tmqd Zjm 108) Zwf 80) Zeq 128
    have THve:= R (R (R (R (R (R (R TYZ TpC 75) (R Tga (R (R (R (R ZUn ZUf 83) ZNj 99) TWo 123) TKo 113) 67) 105) TEA 73) ZLj 99) (R (R (R TsX TTZ 104) (R (R (R (R (R ZRl Zdn 111) Tel 105) ZLj 99) TVo 123) Zim 108) 109) ZLj 99) 66) ZWn 116) Zim 108
    have Texe:= R (R TVZ TGl 44) (R ZSs (R (R ZXs (R (R (R (R (R (R (R TEf Tqf 19) (R (R TJib (R TRI (R (R (R (R Tjj (R ZWr (R (R (R (R (R TPi TGfd 31) TEKd 24) (R (R Zwb TQe 8) TPe 12) 16) TSD 132) (R ZVr Zqq 201) 202) 204) 163) TBa 3) Tja 2) TaX 39) 35) 4) TJod 22) 18) Tqf 19) TURd 64) TjC 160) TAy 155) Tzy 148) 216) Tow 179) 206) 188
    have TYye:= R (R Tbp (R ZWs (R (R TUs (R (R (R (R Tbp (R ZWs (R (R ZXs (R (R (R Tnt (R (R (R TBt (R (R (R (R Tft (R Tzt (R (R (R Tbt (R TEsd (R TeJd ZTm 47) 111) 14) Zvd 75) TQqe 78) 115) 79) Texe 51) Ttab 15) THg 24) 56) (R (R Tnt (R (R (R Tbp (R ZXs (R (R (R (R Tbt (R (R (R Tnt (R (R Tbp (R ZXs (R (R (R Tbt (R (R (R Tft (R (R (R (R Ttcb (R (R (R TPs (R (R TNI Tzqe 26) (R TKae (R (R (R Tuh TIh 31) TJh 25) ZXc 11) 75) 29) 72) TPhd 23) Tmxd 22) 30) TVsd 8) TKe 16) TuE 31) 15) TQqe 79) Twre 74) 78) TjC 160) TAy 155) 216) 188) TURd 64) 27) Twgb 59) (R (R (R Tft Ttab 15) TUVd 24) TQqe 79) 62) 78) (R (R (R (R Tbp (R ZWs (R (R ZTs (R (R ZXs (R (R (R (R TeJd (R (R TQhd (R Zrn (R (R (R (R (R TVpd (R TOD (R (R TkX (R (R (R Tzt (R (R Zdk ZWn 116) ZLj 99) 115) Zoj 98) Texe 51) 34) TGg 24) 45) 8) Tkk 39) ZWk 104) TLD 168) (R (R (R TmY Tndb 40) Thm 46) TURd 64) 38) 40) 202) TNe 16) 47) Tjm 46) Tued 43) TjC 160) 216) TPu 170) 208) TWu 176) 214) 188) TURd 64) ZSj 36) Zxo 56) 14) Zxo 56) TjC 160) 216) 188) TURd 64) Zkm 108) 27) Twgb 59) 120) Twgb 59) 27) Tued 43) TjC 160) 216) TWu 176) 214) 188) TURd 64) ZSj 36) (R (R (R (R THue (R (R (R Zpn (R (R TCt Tim 62) (R TCxc Tzqe 26) 126) 46) TeJd 14) ZTm 47) 111) Zyd 75) TBre 16) ZLh 27) 91) 76) TWu 176) 214) 188) TURd 64
    have TFze:= R (R (R Ttab (R (R (R TEKd (R (R Tmn TAf 18) TmM 54) 19) TfJd 38) TGqd 39) 24) TQUd 202) TKe 16
    have TDAe:= R (R Tbp (R ZTs (R (R (R ZXs (R (R (R (R (R (R (R TTt Tdu 190) TPu 170) (R Tix (R (R (R (R (R (R (R Tth TEid 19) (R (R (R TVxd Tui 29) Twi 23) THUd 2) 31) Tdl 9) Txo 25) TJn 22) TJM 29) THUd 2) 41) 54) TUVd 24) Tim 46) TAy 155) Tzy 148) 216) TPu 170) Tdu 190) 208) 188) TURd 64
    have TECe:= R (R Twt (R (R (R Tyt (R (R TUs (R Tbp (R ZTs (R ZWs (R (R (R (R (R Tst (R (R (R TPs (R (R (R (R Tbp (R ZTs (R (R (R (R (R Tst (R ZVs (R (R ZWs (R (R (R ZSs (R (R Tnt (R (R (R TBt (R (R (R (R (R (R (R (R (R TQE (R THf (R Tfo Tin 54) 18) 34) THg 24) Zdl 40) Tmz 148) (R ZXr Zvq 211) 164) TUy 184) TEp 64) (R (R (R (R (R Tyj Zdl 40) (R (R (R Teo Zdl 40) (R (R (R (R (R (R Tyj (R TBj (R (R ZIj u33 33) TBa 3) 4) 35) ZTr 163) Tyv 196) (R (R (R (R (R (R TEv Zoo 23) Zno 39) (R (R (R Tth (R Txu TOh 61) 31) TQg 25) Tcu 155) 29) Tqf 19) Tdn 49) TOE 41) 51) Tok 39) TRa 3) 55) (R (R Tmn Tff 18) TFn 54) 22) 35) (R (R TQE TUi 34) TUa 4) 2) (R (R (R (R Tjl Thm 46) TSi 34) TFl 44) (R (R (R Tjn (R u50 Zbo 50) 54) TSi 34) Tvo 49) 41) 38) Zdl 40) 4) THg 24) 56) (R (R (R Tnt (R (R (R Tbp (R ZTs (R (R (R (R (R Tst (R ZWs (R (R (R (R ZXs (R (R (R (R (R (R (R Tbt (R TeJd (R (R (R TbA (R (R Tyj Tkk 40) Tnk 35) 39) (R (R Zrn ZHm 46) Zbl 40) 38) TNe 16) 47) 14) (R (R (R Tst (R (R Tnt (R (R (R (R (R Tbp (R ZWs (R (R (R TPs (R TUs (R (R (R (R Tft (R (R TLre Tere 73) Zvd 75) 79) (R (R Tnt (R (R Tzt (R (R (R (R Tbp (R ZWs (R (R ZXs (R (R (R (R (R (R (R (R TLre (R (R (R TPvd Tzqe 26) (R (R (R Tybb (R TNm (R (R (R (R Tga (R (R ZUl Zsd 75) Tfl 105) 73) ZOj 99) (R TCqd Zxd 75) 67) TVo 123) 103) 111) Zie 109) Tfl 105) 77) TZId 66) 73) (R (R (R Tvz (R Tuh (R (R Tuw TQg 29) Tmf 23) 25) 19) ZXc 11) Tmxd 22) 75) TQUd 202) TKe 16) TuE 31) ZLe 79) TjC 160) TAy 155) 216) TWu 176) 214) 188) Taqd 44) TURd 64) Twgb 59) 115) Tpse 51) 27) Zvf 80) 15) Zvf 80) (R (R Tst (R (R Tbp (R ZWs (R (R (R (R TPs (R TUs (R (R (R (R (R Tnt (R ZTs (R (R (R (R (R ZXs (R (R (R TCt (R (R (R (R (R (R (R (R (R Tjt (R (R TMt ZSc 74) ZMi 94) 90) Tzqe 26) (R (R (R Tjt ThF 90) Tzqe 26) (R (R (R Tmn (R (R ZVp ZZn 118) ZAm 110) 54) ZAf 18) (R (R (R (R Tjt ZHh 90) TJo 89) TAo 122) Tzqe 26) 125) 46) 82) Tare 94) Twre 74) TWt 178) TYqe 122) (R (R (R (R Tft (R (R (R TSj (R (R (R (R (R (R Tshd (R (R Tagd (R TSj Zml 103) 104) TsTd 102) 87) Zsf 80) Tuv 74) Taid 94) Tzqe 26) ZSm 110) 102) (R (R (R (R (R Zaf (R ZXe (R TDi TTh 93) 77) 95) Tagd 87) ZWb 71) Zjn 111) Zml 104) 103) TJF 109) 79) TFze 15) ZTd 75) (R (R (R (R (R (R Tpvd Tzqe 26) (R Tkf (R TGvd Tzqe 26) 86) 82) (R Tga (R (R Tjt TWg 90) Tzqe 26) 73) 89) Zxb 67) ZAb 66) ZVd 92) 68) 92) TYqe 122) 126) TjC 160) TAy 155) 216) TWt 178) TWu 176) TkX 45) TPu 170) 208) 27) Twgb 59) Zxo 56) Twre 74) Zvf 80) 76) 72) TJfd 8) Toy 34) TQx 164) 214) 188) TURd 64) 36) TYye 100) 108) 76) 72) TJfd 8) TQx 164) 214) 188) TURd 64) TDAe 62) Zxo 56) Twgb 59) 27) Toy 34) 36) TYye 100) Taqd 44) 78) TFze 15) TDAe 62) Zxo 56) TjC 160) TAy 155) 216) TWt 178) TQx 164) TWu 176) 214) 36) TkX 45) Toy 34) TYye 100) TPu 170) 208) 188) Taqd 44) TURd 64) 27) Tued 43) Twgb 59) 120) Twgb 59) 27) Tued 43) 206) TWt 178) TQx 164) 214) TUy 184) 212) 36) TkX 45) Toy 34) TYye 100) TPu 170) 208) 188) Taqd 44) TURd 64) (R (R (R (R (R (R (R TCt (R (R (R Tjt TYE 90) Tzqe 26) (R (R Tjt Tcx 90) Tzqe 26) 94) 126) TTed 46) (R (R Tjt (R (R ThF (R TNbb Zri 30) 94) Tim 46) 90) Tzqe 26) 62) (R (R (R TDre (R (R (R (R (R (R (R (R Tga (R TPib (R (R TDi TYg 91) (R u121 Zwh 121) 93) 89) 73) Tjxd 67) (R Tkwd Tzqe 26) 105) TaJd 66) Zvf 80) Twre 74) Tvre 92) Zyd 75) 95) TCre 87) TXo 123) 78) TCre 87) Tvre 92) TXo 123) 91) 72) TJfd 8) Toy 34) 36) TYye 100) TQx 164) TWt 178) TPu 170) 214) 208) 188) 76) Taqd 44) 48) (R Tyt (R Twud Tzqe 26) 48) 12) TURd 64) 107) Tued 43
    have TIDe:= R (R (R TXfc TJxd 39) TTi 34) TIl 44
    have TyGe:= R TECe (R (R Twt (R (R (R (R (R Twt (R (R (R Tnt (R (R TZo (R ZXs (R ZWs (R (R (R (R (R (R TZo (R ZSs (R (R ZXs (R (R (R Tnt (R Twt (R Tst (R (R TBt (R (R (R Tft (R (R (R (R (R TNi THg 24) (R TPs (R (R Tbt (R (R (R (R (R (R Tga Tgrd 66) TXwd 67) TRse 110) (R (R (R (R (R (R Tft (R TPs TVsd 8) 15) TKae 72) Tere 79) (R (R Tjt ZPc 90) Tzqe 26) 74) Zsd 75) TURd 64) 73) Twre 74) Zri 94) 78) (R (R Zet Zyf 72) Zwf 78) 80) 72) 30) TMse 14) (R (R (R TwE TJe 16) Txi 31) TRo 59) 8) TuE 31) 15) (R Topd (R (R (R Tzt TRI 51) Zxj 35) (R Topd ZLj 99) 115) 99) 79) THg 24) 56) (R ZSs (R (R ZTs (R (R ZXs (R (R (R (R Tzt (R (R (R (R TRI (R (R (R (R (R (R Tvz (R Tft (R (R (R Tjj TqM 163) Zkd 3) Zhd 9) 15) 11) Topd 79) (R (R (R (R (R TTX ZMs 183) ZWr 163) TIv 204) Tui 29) Twi 23) 31) Zxj 99) TJod 22) THjb 2) 35) Tqf 19) TaX 39) Tdn 49) 51) (R (R (R (R (R (R (R Tga TsX 66) TVcb 73) (R (R (R TrC ZNj 99) Zzb 68) Zlm 108) 67) Zsl 104) ZLj 99) ZWn 116) Zjm 108) 115) Zxo 56) TAy 155) 216) TWt 178) 208) Tow 179) 206) 120) 100) 107) 27) Tued 43) TjC 160) 216) Tow 179) 206) 188) Twgb 59) TURd 64) (R (R (R (R TBt (R (R (R TPs (R (R Tbt (R (R Tft (R (R (R Tzt (R (R Tybb (R (R Tga ZAd 73) ZDd 67) 75) (R (R (R TFgd Zsf 80) Zvd 75) (R Txvd Tzqe 26) 74) 66) 115) (R Topd (R (R (R (R (R (R (R Terd (R (R (R ZXs (R ZSs (R (R (R Tth (R Trn Two 49) 25) Tow 179) TAy 155) 206) 216) TTo 59) Tqf 19) 188) TRo 59) (R (R (R (R (R Tpu (R Zaf TEtd 71) 99) Ztf 80) Zgn 111) Zvd 75) ZQi 95) 31) ZKn 115) Zjm 108) ZSj 100) Zxj 35) 99) 51) Zgn 111) 79) TMse 15) 14) (R TPs (R (R (R (R Tzt (R (R (R (R (R (R Zzn THA 104) TMnd 103) (R (R Zwn ZNm 110) Zdn 111) 109) Zxf 80) (R (R (R (R (R (R (R (R (R (R Tybb TBw 75) (R TSj Zdn 109) 111) TsTd 102) Tgrd 66) Zjm 108) Twre 74) Tisd 103) Zjm 108) Zyf 80) (R TIp Tare 126) 94) 128) TRse 110) 115) Tpse 51) Zjm 108) Zyf 80) 72) 78) 72) (R (R TBj Zfl 40) TXa 4) 8) THg 24) 56) (R (R (R (R (R (R Tbt (R (R TCt (R (R (R TYo (R ZUs (R ZTs (R (R (R (R TQy Zjs 170) Zbt 190) Ztq 207) Zuq 210) 208) 209) 188) Tnm 46) Tfi 30) 62) (R (R (R TZo (R ZTs (R (R ZXs (R (R (R Tnt (R (R Tft (R (R TEt (R (R (R (R (R (R (R (R Tzt (R (R (R TSj (R (R TZHd (R Zet (R Tidb Zri 30) 14) 94) Tgqd 72) 102) TPcb 110) (R TXOd Zso 119) 103) 115) Tcqd 8) TURd 64) TOnd 109) Zeq 128) Zjm 108) Tnve 78) (R (R Tjl (R Tll Zwe 10) 46) (R (R Tth Tqf 19) Txo 25) 41) 51) 30) TuE 31) 15) (R (R (R Tmqd Ztf 80) Zjm 108) Zeq 128) 79) 27) TjC 160) TAy 155) 216) TPu 170) 208) 188) Twgb 59) TURd 64) 126) 14) (R (R (R (R (R TZo (R ZWs (R (R ZTs (R (R (R (R (R (R (R (R TCt (R (R (R (R Tft (R (R Topd (R ZXd (R (R Tzod Zxj 35) Zlb 4) 68) 99) Zvd 75) 79) (R (R (R (R TZo (R ZWs (R (R ZTs (R (R ZXs (R (R (R Tnt (R (R (R TIDe (R (R (R (R ZXd (R (R (R TNi (R TMud (R (R Tmn TWf 54) Tff 18) 22) 30) ZXc 11) (R (R (R Tvz (R Tth (R (R TTW TQg 29) Zhd 9) 25) 11) Txi 31) TCf 19) 24) 75) TUa 2) TRa 3) Zlb 68) 4) TVsd 8) TuE 31) 27) TjC 160) TAy 155) 216) TWt 178) 208) TQx 164) 214) 188) Twgb 59) TURd 64) TTi 34) 15) TAjb 45) (R (R (R Tjn TIn 54) TSi 34) (R (R Tix Tvo 41) Tlm 46) 49) 38) 62) Zwf 80) Tnve 126) Twre 74) Zln 48) Zjm 108) TPu 170) TWt 178) 208) TQx 164) 214) 188) Twgb 59) TURd 64) TIl 44) Zxo 56) 78) TURd 64) Twgb 59) TTi 34) TIl 44) 120) TIl 44) TTi 34) 36) TQx 164) TjC 160) 214) 216) 188) Twgb 59) 27) TURd 64) Zjm 108) 107) Tued 43) (R (R (R (R (R TDre (R Tsre (R (R (R (R Tst (R (R TPs (R (R (R (R Tga TOib 67) (R (R Tjt (R (R ZYd ZPc 74) Zsd 75) 90) Tzqe 26) 73) (R (R (R Tjt (R (R Zbe ZAb 68) ZTc 74) 90) Zyf 80) Tzqe 26) 66) Zyf 80) 72) (R (R (R TPi (R TGf (R Zjr (R ZRr Zuq 210) 209) 148) 160) TGg 24) TXa 4) 8) 36) (R (R (R (R (R Tbt (R (R TDre (R (R (R (R (R THue (R TUId (R (R Tft (R (R TEi (R (R (R TBt (R (R (R (R (R (R Tga (R (R (R (R (R (R ZUl (R ZYh (R ZXh (R (R Tzf Ttg 87) TMA 67) 95) 83) 99) Zyd 75) TXo 123) Tfl 105) TVcb 115) TYg 89) 73) TlB 66) (R (R Tbbb Zkm 108) Zxd 75) 67) Zkm 108) Zyd 75) (R (R (R (R (R TPi (R TPs (R (R ZQr (R TwE (R TCt (R (R (R (R (R Tqp TBp 64) Tfi 30) Tnm 46) Too 61) Tdu 190) 62) 59) 208) (R (R Tjt Tchd 90) Tzqe 26) 126) 8) 160) Zsn 110) Ztn 128) Zyf 72) THg 24) 80) 56) (R (R (R (R TCt (R (R (R (R TZo (R TOi Tlw 160) 188) TGe 16) Tfi 30) TDp 64) 62) Thib 59) TZHd 126) THve 115) 120) TRh 94) 93) TxA 86) 15) Zgn 79) 102) 111) TURd 64) TBre 16) TCre 87) ZQi 31) 95) TXo 123) 14) (R (R ZYd Zwf 80) Twre 74) 78) Zyd 75) Zjm 108) Tvre 92) 100) ZIf 19) ZQi 31) 83) 95) Zyd 75) Tvre 92) TXo 123) TBre 16) 91) Zjm 108) TURd 64) 107) Tued 43) 112
    have TqHe:= R (R (R Tbp (R ZTs (R (R (R ZXs (R (R (R (R Tbt (R (R TEgd (R (R (R TQhd (R TND ZZc 9) 202) TLe 16) (R TWTb Zed 11) 3) 11) (R (R THjb (R Tll Tvo 41) 49) TXi 34) 2) 14) Tdfd 10) TjC 160) TRx 140) 216) TPu 170) TWt 178) 208) 188) Teud 44) TURd 64
    exact Cert003456.empty f (R (R (R Twt (R TECe (R (R (R TUs (R (R Tbp (R ZXs (R ZTs (R ZWs (R (R (R (R (R (R (R (R (R Tbp (R ZXs (R (R ZTs (R TUs (R TECe (R (R Twt (R Tnt (R (R (R Tft (R (R TqHe (R (R (R (R TUs (R (R (R Tbp (R ZXs (R (R Tnt (R (R Tft (R Twt (R TqHe (R TECe (R (R (R Tst (R (R (R (R (R (R Zwn TATb 110) TInd 103) TIp 128) (R (R (R (R (R (R ZSs (R (R ZXs (R (R ZTs (R Tlve (R (R (R (R (R (R (R (R Zyn (R Zzn (R TzTb Zen 109) 110) 111) (R TAY Zhn 111) 103) Zrf 80) (R (R TMae (R TCt (R Tga (R Tzt (R (R (R (R (R (R (R (R (R (R (R (R (R Tuw (R (R (R (R TND TTod 9) (R (R TND Tlc 2) Tec 9) 10) (R TFxd (R (R (R Trn ZQf 19) ZEj 35) TTo 59) 39) 3) TTv 196) 202) TJM 29) Tdu 190) TPu 170) TTo 59) (R (R Tnl Tlc 10) TXi 34) 2) TPu 170) Tdn 49) (R TPs (R TPhd TOe 16) 8) 23) TJod 22) Tqf 19) (R (R (R (R Zmc ZBb 68) ZKb 70) Ztl 104) Zxf 80) 72) ZAm 46) 51) 66) 62) 110) ZGo 88) 128) (R Tlve ZWn 116) 115) Tere 73) Twse 126) Zrf 80) 116) 208) TjC 160) 216) Tow 179) 206) Zgn 111) Zim 108) TUcb 67) Zxo 56) Zsl 104) 120) Twse 126) Zim 108) 100) Zgn 111) Zrf 80) 112) 78) 107) 79) TiSd 15) 27) TjC 160) 216) 188) Teud 44) TURd 64) 12) TyGe 76) Tued 43) (R (R TBt (R (R (R (R (R (R TZo (R ZXs (R (R (R ZVs (R (R ZWs (R (R ZTs (R (R (R (R (R (R (R (R (R (R (R Tbt (R (R (R (R (R (R TEgd (R Tfid Trdb 202) 10) TLe 16) (R (R Tfid (R (R TND (R Tsd Zqb 4) 2) Trdb 10) 202) ZZc 9) 11) (R (R (R (R TBC TCg 24) Twi 31) TRo 59) TFp 64) 23) TLe 16) (R (R Tqd Znb 4) Zed 11) 3) 14) Tdfd 10) TURd 64) TIl 44) ZHd 76) (R (R (R TnA (R TWpd (R (R (R (R Tzt (R (R (R (R Tjt TMt 90) Tzqe 26) (R (R (R Tjt ZGh 90) Tzqe 26) (R (R TOvd Tzqe 26) (R (R (R (R ZWl ZDd 75) ZQj 99) TVo 123) TLo 105) 67) 89) 74) (R (R (R TNi (R TCt (R (R (R (R (R TMy (R Tsp Zdo 54) 38) (R (R Tqp Tfm 46) Tcp 61) 45) Tolc 46) (R Tgy (R (R Tqd Tlc 10) TSa 4) 2) 198) ZOh 11) 62) 31) Tare 126) Zri 30) 94) 115) ZAf 82) Tpf 3) TJib 51) 18) 19) TGh 92) (R (R (R TAj (R TMab Tok 55) 35) ZYk 40) TYa 4) 39) 78) THg 24) ZHd 76) TjC 160) Tzy 148) Tdu 190) 208) TQx 164) 214) TUy 184) 212) TBse 9) TRx 140) 216) 188) Twgb 59) TURd 64) TYa 4) (R TCt TYqe 126) 122) (R (R Tjt (R (R (R (R (R (R (R TSR Tdu 190) TWt 178) TTi 34) TDn 54) (R (R (R (R (R (R TgA Ttx 41) TDn 54) TTi 34) TPu 170) TWt 178) (R (R Tmn TDn 54) (R (R (R TMt ZAf 82) Zzc 74) Zri 94) 18) 10) 30) TWt 178) TTi 34) 90) Tzqe 26) 62) 56) (R (R Tbp (R ZWs (R (R (R (R (R ZXs (R (R (R ZTs (R Tldb (R (R (R (R (R (R TCt (R (R TIDe (R TMy (R (R (R (R Trd (R (R Tgy ZZc 9) Zed 3) 11) (R (R Tgy Znb 3) Zqb 2) 4) (R (R (R Tsd Ztb 4) TOe 16) Tlc 10) 2) TOe 16) 198) 8) TAjb 45) 62) (R (R (R (R (R (R (R (R TSj (R TYed Zhn 111) 103) (R TSvd Tzqe 26) 109) ZRm 110) Zeq 128) TWv 102) Tare 94) Zeq 128) Zrf 80) 126) Zxo 56) Zln 48) TPu 170) Tndb 38) 40) 208) TBse 9) TRx 140) 216) TJxd 39) TYa 4) TTi 34) TQx 164) 214) 188) TURd 64) 120) 36) 78) Zgn 111) 79) TiSd 15) TGh 92) 27) 107) Tued 43) 112) 12) 208) TjC 160) 216) 188) Teud 44) TyGe 76) TURd 64) (R (R (R (R (R (R (R (R (R Tbp (R ZVs (R (R ZTs (R (R ZXs (R (R (R (R Tst (R (R (R TBt (R (R TPx (R TPi (R (R (R Tft (R (R (R (R Tpu (R Tmhd (R (R (R Tzt (R Tbp (R ZSs (R (R (R (R TBC (R (R Tsn Tjg 55) Thg 19) 24) (R (R Tsn Tog 55) Tkg 19) 31) TPo 59) Tow 179) 206) 188) 51) ZLj 115) Zxj 35) 23) 99) (R (R (R (R (R (R Tlrd TKic 95) (R TEf ZIf 19) 83) Tff 18) TDg 24) Zng 86) TZqe 89) 22) Zgn 111) ZEd 75) 79) (R (R (R Tgtd (R (R (R (R (R (R Tdo TWf 54) TSf 24) (R TEf (R (R Tkgb (R Tfo (R Tdo Tlk 55) 40) 39) TGZ 51) 19) 55) TFn 54) Tff 18) ZKs 183) 22) ThX 198) THg 24) 15) TIh 29) 31) 30) THg 24) 56) (R Tst (R (R (R (R (R Tbp (R ZXs (R (R (R (R Tbt (R TEgd (R (R (R (R TPs (R TCt (R TUId (R (R (R (R (R (R (R (R TUId (R (R TZHd (R Tfvd (R (R (R Tdwd Tzqe 26) (R (R TWnd (R (R TIvd Tzqe 26) (R (R (R (R (R (R (R (R (R (R (R (R (R ZKo Zsl 104) (R (R (R Taab Zio 102) Zim 108) Zsl 104) 118) Zeq 128) TSI 99) (R (R (R ZKo Zpl 104) Zio 118) Zeq 128) 102) TOnd 109) Zeq 128) Zim 108) (R (R (R (R (R TSI ZEk 102) Zbk 104) Zak 98) (R TGv ZLb 66) 70) Zyc 73) 116) (R (R Tjt ZEh 90) Tzqe 26) 74) ZQl 105) TPd 77) Zgh 88) 92) 99) (R Tcwd Tzqe 26) 93) 87) Zio 118) 111) 94) TPcb 110) 102) TKC 103) TOnd 109) Zim 108) Zeq 128) TZqe 89) TXo 123) (R Tfvd Zgn 111) 79) 102) 126) 72) ZXc 75) (R (R (R (R (R (R (R Tkl (R (R TwB Tto 61) Tqo 59) 41) (R (R (R (R TYo (R (R Tqp Too 61) Zct 190) 59) Tfw 214) ZTs 188) TPu 208) 170) Tnm 46) Tjc 10) Tfi 30) TURd 64) TKl 44) 62) Tkpd 8) 11) 14) Tdfd 10) (R (R (R Tst (R (R (R Tbp (R ZXs (R (R ZSs (R (R (R Tzt (R (R (R (R (R (R (R (R (R (R (R Tft (R (R (R TFxd (R (R (R TCt (R (R (R (R (R TPi (R Tby TAg 23) 24) (R (R TOi Tvi 31) TXh 30) 29) ThX 198) Tgtd 31) (R (R (R TEab Tei 30) TDg 24) TURd 64) 22) 62) (R (R (R TdJd Tzqe 26) (R Tgbb TSqd 109) 118) TYqe 122) 126) ZFk 103) 39) TxD 196) TfH 9) 15) (R (R (R (R (R (R TUId TOod 102) TXo 123) ZEd 75) Zim 108) Zgn 111) Zrf 80) 79) TZqe 89) TXo 123) TnN 2) Zxo 56) Ten 113) Tdn 49) (R (R (R Trd (R (R Trn TBa 35) TAa 19) 4) (R (R TFN Tdn 49) TPo 59) 11) Tdn 49) 3) TRx 140) (R (R (R TPi TlN 24) (R (R Tqn Tog 55) Tkg 19) 31) Tdn 49) 23) 51) TBre 16) Tow 179) 206) TjC 160) 216) 188) Thib 59) THve 115) 100) Tued 43) TURd 64) 78) TRx 140) 216) 188) Teud 44) TURd 64) TXo 123) Zim 108) 100) 120) Zim 108) 100) TjC 160) TRx 140) Tzy 148) 216) TWt 178) 208) TUy 184) 212) 188) Teud 44) TURd 64) ZLh 27) TBre 16) (R Tldb (R (R (R Tipd (R (R Tzod (R (R Trd (R (R (R (R TSF (R (R (R (R (R Zil Tcqd 8) Zgs 168) Tgtd 31) (R (R Tipd (R (R TPx (R TnA (R (R THf TYa 4) (R TPi (R (R (R (R (R (R Tuf (R TLf (R Zcr THu 196) 149) 147) TnF 51) Tkg 23) TUf 22) TIh 29) TKmb 2) 31) 18) 19) 30) THg 24) 10) TURd 64) 56) Tgy 198) 15) TDa 3) Tec 9) TJxd 39) 11) TCjb 22) 35) Tndb 38) 10) TTi 34) TYa 4) 40) 36) TnN 2) TBre 16) ZLh 27) 91) TQx 164) Tzy 148) TRx 140) TjC 160) 214) 208) 216) 188) Teud 44) 12) TyGe 76) Zln 48) 112) 107) Tued 43) TURd 64)
  · intro h20 h100 h114 h115 h116 h120
    have u20:= posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
    have u100:= negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
    have u114:= negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
    have u115:= negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
    have u116:= posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
    have u120:= negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
    have u84:= (R u20 Zca 20)
    exact Cert003456.empty f (R (R (R (R (R (R u116 Zau 116) u115 115) u114 114) u120 120) u100 100) u84 84)
  · intro h92 h100 h112 h122 h124 h127
    have u92:= negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
    have u100:= posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
    have u112:= posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
    have u122:= negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
    have u124:= posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
    have u127:= posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
    have u108:= (R u124 (R u100 (R u112 Zbu 112) 100) 124)
    have u121:= Zia
    have u123:= (R u127 (R u121 (R u124 Zcu 124) 121) 127)
    have u128:= (R (R (R (R (R u124 Zdu 124) u123 123) u122 122) u108 108) u92 92)
    exact Cert003456.empty f (R u112 (R u124 (R u127 (R u128 Zeu 128) 127) 124) 112)
  · intro h43 h63 h123 h124
    have u43:= negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
    have u63:= negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
    have u123:= posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
    have u124:= posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
    have u121:= Zia
    have u127:= (R u121 (R u124 (R u123 Zcu 123) 124) 121)
    have u107:= (R u121 (R u124 (R u123 Zfu 123) 124) 121)
    exact Cert003456.empty f (R (R (R (R ZTt u43 43) u107 107) u63 63) u127 127)
  · intro h58 h62 h106 h114
    have u58:= posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
    have u62:= posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
    have u106:= negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
    have u114:= negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
    have u57:= Zha
    have u50:= (R u62 (R u57 (R u58 Zgu 58) 57) 62)
    have u42:= (R u62 (R u57 (R u58 Zhu 58) 57) 62)
    exact Cert003456.empty f (R (R (R (R Ziu u42 42) u106 106) u50 50) u114 114)
  · intro h12 h42 h44 h112
    have u12:= posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
    have u42:= posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
    have u44:= posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
    have u112:= negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
    have u1:= Zaa
    have u65:= Zba
    have u76:= (R u12 ZHd 12)
    have u21:= Zda
    have u85:= Zea
    have u37:= Zfa
    have u101:= Zga
    have u106:= (R u42 Zju 42)
    have u108:= (R u44 ZXl 44)
    have u43:= (R u12 (R u42 (R u44 Zbm 44) 42) 12)
    have u48:= (R u12 (R u42 (R u44 Zem 44) 42) 12)
    have u36:= (R u12 (R u42 (R u44 Zgm 44) 42) 12)
    have u60:= (R u12 (R u42 (R u44 Zhm 44) 42) 12)
    have u57:= Zha
    have u121:= Zia
    have u5:= Zja
    have u69:= Zka
    have u17:= (R (R Zku u48 48) u112 112)
    have u81:= (R (R Zlu u48 48) u112 112)
    have u33:= (R (R Zmu u48 48) u112 112)
    have u97:= (R (R Znu u48 48) u112 112)
    have u100:= (R (R (R ZMt u36 36) u48 48) u112 112)
    have u107:= (R (R (R ZQt u43 43) u48 48) u112 112)
    have u53:= (R (R Zou u48 48) u112 112)
    have u117:= (R (R Zpu u48 48) u112 112)
    have u124:= (R (R (R Zqu u48 48) u112 112) u60 60)
    have u123:= (R u107 (R u121 (R u124 Zfu 124) 121) 107)
    have good : Claims4 f s2599544 := ⟨⟨⟨⟨⟨(R u1 Zxa 1),Zsi,(R u121 ZXo 121),(R u1 Zxa 1)⟩,⟨(R u12 ZZc 12),(R (R Zwj u97 97) u106 106),Zru,(R u1 Zxa 1)⟩,⟨Zsu,(R (R (R u107 ZRl 107) u108 108) u123 123),ZEr,(R u1 Zxa 1)⟩,⟨(R u57 Zlh 57),(R u124 Ztu 124),(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨(R u65 ZRa 65),ZNi,(R u42 (R u57 Zuu 57) 42),(R u1 Zxa 1)⟩,⟨(R u44 (R u12 Zvu 12) 44),(R (R (R (R u37 Zlk 37) u33 33) u53 53) u5 5),(R u124 Zwu 124),(R u1 Zxa 1)⟩,⟨Zxu,Zyu,Zws,(R u1 Zxa 1)⟩,⟨Zzu,ZAu,(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨(R u12 Zsb 12),ZBu,(R u57 Zzp 57),(R u1 Zxa 1)⟩,⟨(R u12 Zef 12),(R u37 ZHk 37),Zvq,(R u1 Zxa 1)⟩,⟨(R u85 ZCg 85),ZHn,ZCu,(R u1 Zxa 1)⟩,⟨(R ZDu u123 123),ZEu,(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨Zmc,Zjj,ZFu,(R u1 Zxa 1)⟩,⟨ZGu,Zrl,Zmr,(R u1 Zxa 1)⟩,⟨ZHu,ZPn,ZIu,(R u1 Zxa 1)⟩,⟨(R u124 ZJu 124),ZKu,(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 ZDa 65) u69 69) u81 81) u97 97),Zyi,(R u121 Zep 121),(R u1 Zxa 1)⟩,⟨(R u107 ZAd 107),(R u100 ZKj 100),(R ZLu u123 123),(R u1 Zxa 1)⟩,⟨(R ZWf u81 81),(R u37 Zrm 37),ZMu,(R u1 Zxa 1)⟩,⟨(R u121 Zrh 121),(R u100 (R u124 ZNu 124) 100),(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨(R u1 ZYa 1),ZOu,(R u121 ZPu 121),(R u1 Zxa 1)⟩,⟨Zge,(R (R (R (R u101 Zpk 101) u97 97) u117 117) u69 69),(R u124 ZQu 124),(R u1 Zxa 1)⟩,⟨(R u85 Zkg 85),(R u107 Zin 107),ZBs,(R u1 Zxa 1)⟩,⟨ZHh,(R ZRu u117 117),(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨(R u100 ZBb 100),ZSu,(R u121 ZTu 121),(R u1 Zxa 1)⟩,⟨ZUu,(R u37 ZNk 37),ZCq,(R u1 Zxa 1)⟩,⟨(R u21 ZHg 21),ZVu,ZWu,(R u1 Zxa 1)⟩,⟨(R Zai u123 123),(R ZXu u117 117),(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨Zyc,Znj,ZSp,(R u1 Zxa 1)⟩,⟨ZIf,(R u57 (R u42 Zzl 42) 57),ZYu,(R u1 Zxa 1)⟩,⟨Zfh,(R ZUn u123 123),(R (R ZFt u48 48) u112 112),(R u1 Zxa 1)⟩,⟨(R u124 ZZu 124),(R u57 Zav 57),(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩⟩,⟨⟨⟨(R u1 ZHa 1),ZDi,(R u121 Zbv 121),(R u1 Zxa 1)⟩,⟨(R u107 ZEd 107),(R u100 Zcv 100),(R Zdv u123 123),(R u1 Zxa 1)⟩,⟨Zbg,(R u42 ZIm 42),ZUr,(R u1 Zxa 1)⟩,⟨Zxh,Zbo,(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨(R u65 Zdb 65),Zev,(R u57 Zqp 57),(R u1 Zxa 1)⟩,⟨ZHe,(R u37 Zvk 37),Zlq,(R u1 Zxa 1)⟩,⟨(R u21 Zpg 21),(R u107 Zfv 107),ZEs,(R u1 Zxa 1)⟩,⟨ZPh,Zoo,(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨ZGb,Zgv,(R u121 Zhv 121),(R u1 Zxa 1)⟩,⟨ZDf,(R u101 Ziv 101),Zjv,(R u1 Zxa 1)⟩,⟨(R u85 ZQg 85),Zkv,Zct,(R u1 Zxa 1)⟩,⟨(R u12 Zlv 12),Zxo,(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨(R u12 ZHc 12),Zoj,Zmv,(R u1 Zxa 1)⟩,⟨ZOf,(R u44 (R u42 Znv 42) 44),Zyr,(R u1 Zxa 1)⟩,⟨Zov,Zpv,(R (R Zqv u48 48) u112 112),(R u1 Zxa 1)⟩,⟨(R u21 Zfi 21),(R u57 ZOo 57),(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩⟩,⟨⟨⟨(R u65 ZMa 65),ZJi,(R u57 Zgu 57),(R u1 Zxa 1)⟩,⟨(R u44 (R u12 Zrv 12) 44),(R (R u100 Zek 100) u108 108),Zsv,(R u1 Zxa 1)⟩,⟨Ztv,(R (R Zuv u112 112) u106 106),Zbs,(R u1 Zxa 1)⟩,⟨Zvv,Zfo,(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨(R u65 Zib 65),Zwv,(R (R (R u124 Zdu 124) u123 123) u108 108),(R u1 Zxa 1)⟩,⟨Zxv,(R u101 ZAk 101),Zrq,(R u1 Zxa 1)⟩,⟨(R u85 Zvg 85),(R u121 Zyv 121),Zzv,(R u1 Zxa 1)⟩,⟨ZTh,ZAv,(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨ZVb,Zcj,ZKp,(R u1 Zxa 1)⟩,⟨ZBv,(R u100 ZCv 100),Zir,(R u1 Zxa 1)⟩,⟨ZWg,ZDv,ZEv,(R u1 Zxa 1)⟩,⟨ZFv,ZBo,(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨(R (R ZGv u76 76) u106 106),(R u100 ZHv 100),ZIv,(R u1 Zxa 1)⟩,⟨(R ZRf u17 17),(R u42 ZFl 42),ZCr,(R u1 Zxa 1)⟩,⟨Zhh,(R u124 ZJv 124),(R (R ZVt u48 48) u112 112),(R u1 Zxa 1)⟩,⟨(R u85 ZKv 85),(R u57 ZSo 57),(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Zza 1) u5 5) u17 17) u33 33),Zui,(R u121 ZYo 121),(R u1 Zxa 1)⟩,⟨(R u12 Zcd 12),Zxj,ZLv,(R u1 Zxa 1)⟩,⟨ZTf,(R (R (R u107 ZTl 107) u108 108) u123 123),ZMv,(R u1 Zxa 1)⟩,⟨(R u57 Zmh 57),(R u124 ZNv 124),(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨(R u65 ZSa 65),ZOi,(R u124 (R u121 ZOv 121) 124),(R u1 Zxa 1)⟩,⟨(R u12 ZPv 12),(R u101 Zmk 101),(R u124 ZQv 124),(R u1 Zxa 1)⟩,⟨ZRv,ZSv,ZTv,(R u1 Zxa 1)⟩,⟨ZDh,ZUv,(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨(R ZVv u36 36),ZWv,(R u57 ZAp 57),(R u1 Zxa 1)⟩,⟨(R u12 Zif 12),(R u37 ZIk 37),Zwq,(R u1 Zxa 1)⟩,⟨(R u21 ZEg 21),ZIn,ZQs,(R u1 Zxa 1)⟩,⟨(R ZXh u123 123),ZXv,(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨(R u1 Zoc 1),Zkj,ZOp,(R u1 Zxa 1)⟩,⟨ZYv,(R u100 Zul 100),Znr,(R u1 Zxa 1)⟩,⟨ZZv,Zaw,(R (R Zwt u48 48) u112 112),(R u1 Zxa 1)⟩,⟨(R u124 Zbw 124),Zcw,(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩⟩,⟨⟨⟨ZEa,Zzi,(R u121 Zfp 121),(R u1 Zxa 1)⟩,⟨(R u107 ZBd 107),(R u107 (R u100 ZLj 100) 107),(R Zdw u123 123),(R u1 Zxa 1)⟩,⟨(R Zew u81 81),(R u101 Zfw 101),ZSr,(R u1 Zxa 1)⟩,⟨(R u121 Zth 121),(R u100 (R u124 Zgw 124) 100),(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨(R u1 ZZa 1),ZTi,(R u121 Zhw 121),(R u1 Zxa 1)⟩,⟨Ziw,Zqk,(R Zjw u112 112),(R u1 Zxa 1)⟩,⟨(R u85 Zlg 85),Zkw,ZCs,(R u1 Zxa 1)⟩,⟨ZIh,Zmo,(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨(R u100 Zlw 100),Zmw,(R u121 ZDp 121),(R u1 Zxa 1)⟩,⟨ZAf,(R u101 ZQk 101),ZRq,(R u1 Zxa 1)⟩,⟨(R u21 ZLg 21),Znw,Zat,(R u1 Zxa 1)⟩,⟨Zow,(R Zpw u117 117),(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨(R u12 Zqw 12),Zrw,ZTp,(R u1 Zxa 1)⟩,⟨ZJf,(R u57 (R u42 ZAl 42) 57),Zsw,(R u1 Zxa 1)⟩,⟨Ztw,(R Zuw u123 123),(R (R Zvw u48 48) u112 112),(R u1 Zxa 1)⟩,⟨(R u124 Zww 124),(R u57 Zxw 57),(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩⟩,⟨⟨⟨(R u1 Zyw 1),ZEi,(R u121 Zip 121),(R u1 Zxa 1)⟩,⟨(R u107 ZFd 107),(R u100 Zck 100),ZXp,(R u1 Zxa 1)⟩,⟨Zcg,(R u42 ZKm 42),ZVr,(R u1 Zxa 1)⟩,⟨Zzw,Zco,(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨(R u65 Zeb 65),ZAw,(R u124 ZBw 124),(R u1 Zxa 1)⟩,⟨ZKe,(R u37 Zwk 37),Zmq,(R u1 Zxa 1)⟩,⟨(R u21 Zqg 21),(R Zkn u112 112),ZFs,(R u1 Zxa 1)⟩,⟨ZQh,ZCw,(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨ZKb,ZDw,(R u121 ZEw 121),(R u1 Zxa 1)⟩,⟨ZEf,(R u101 ZUk 101),Zcr,(R u1 Zxa 1)⟩,⟨(R u85 ZFw 85),ZKn,ZGw,(R u1 Zxa 1)⟩,⟨ZHw,Zyo,(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨(R u42 (R u12 ZJc 12) 42),(R u42 Zsj 42),ZIw,(R u1 Zxa 1)⟩,⟨ZPf,(R u44 (R u42 ZJw 42) 44),Zzr,(R u1 Zxa 1)⟩,⟨ZKw,ZLw,(R (R ZMw u48 48) u112 112),(R u1 Zxa 1)⟩,⟨(R u21 Zgi 21),(R u57 ZPo 57),(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩⟩,⟨⟨⟨(R u65 ZNa 65),ZNw,(R u42 (R u57 Zhu 57) 42),(R u1 Zxa 1)⟩,⟨(R u44 (R u12 ZOw 12) 44),(R (R u100 Zgk 100) u108 108),ZPw,(R u1 Zxa 1)⟩,⟨ZQw,(R (R ZRw u112 112) u106 106),Zds,(R u1 Zxa 1)⟩,⟨ZAh,Zgo,(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨Zlb,ZSw,(R (R (R u124 ZTw 124) u123 123) u108 108),(R u1 Zxa 1)⟩,⟨ZZe,(R u101 ZBk 101),Zsq,(R u1 Zxa 1)⟩,⟨(R u85 Zzg 85),(R (R (R ZBn u117 117) u97 97) u81 81),ZUw,(R u1 Zxa 1)⟩,⟨ZVw,ZWw,(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨ZWb,ZXw,ZLp,(R u1 Zxa 1)⟩,⟨(R ZYw u17 17),(R u100 ZZw 100),Zjr,(R u1 Zxa 1)⟩,⟨ZZg,ZMn,Zax,(R u1 Zxa 1)⟩,⟨(R u12 Zbx 12),ZCo,(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨(R (R Zcx u76 76) u106 106),(R u100 Zvj 100),Zdx,(R u1 Zxa 1)⟩,⟨Zex,(R u42 ZJl 42),Zfx,(R u1 Zxa 1)⟩,⟨Zgx,Zhx,Zix,(R u1 Zxa 1)⟩,⟨(R u85 Zjx 85),(R u57 ZTo 57),(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 ZAa 65),Zvi,(R u121 ZZo 121),(R u1 Zxa 1)⟩,⟨(R u12 Zed 12),(R (R (R ZGj u36 36) u33 33) u43 43),Zkx,(R u1 Zxa 1)⟩,⟨ZUf,(R (R (R u107 ZUl 107) u108 108) u123 123),ZQr,(R u1 Zxa 1)⟩,⟨(R u57 Znh 57),(R u100 (R u124 Zlx 124) 100),(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨(R u65 ZTa 65),ZQi,(R u124 (R u121 Zmx 121) 124),(R u1 Zxa 1)⟩,⟨Znx,(R u101 Znk 101),(R u124 Zox 124),(R u1 Zxa 1)⟩,⟨(R (R (R (R u21 Zig 21) u17 17) u5 5) u53 53),(R (R Zpx u48 48) u43 43),ZAs,(R u1 Zxa 1)⟩,⟨Zqx,Zrx,(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨(R u100 Zyb 100),Zsx,(R u57 Ztx 57),(R u1 Zxa 1)⟩,⟨(R u12 Zlf 12),(R u37 ZKk 37),Zxq,(R u1 Zxa 1)⟩,⟨(R u21 ZFg 21),ZJn,Zux,(R u1 Zxa 1)⟩,⟨(R ZYh u123 123),Zvx,(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨(R u65 Zvc 65),Zlj,ZPp,(R u1 Zxa 1)⟩,⟨(R Zwx u81 81),(R Zxx u112 112),Zor,(R u1 Zxa 1)⟩,⟨Zdh,(R ZSn u123 123),(R (R Zyx u48 48) u112 112),(R u1 Zxa 1)⟩,⟨(R u124 Zzx 124),ZJo,(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩⟩,⟨⟨⟨(R u1 ZFa 1),ZBi,(R u121 Zgp 121),(R u1 Zxa 1)⟩,⟨ZCd,(R u107 (R u100 ZMj 100) 107),(R ZAx u123 123),(R u1 Zxa 1)⟩,⟨Zca,Zzm,ZBx,(R u1 Zxa 1)⟩,⟨(R u121 Zuh 121),ZZn,(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨(R u1 Zab 1),ZUi,(R u57 ZCx 57),(R u1 Zxa 1)⟩,⟨ZDx,(R u37 Zrk 37),Ziq,(R u1 Zxa 1)⟩,⟨(R (R (R (R u85 Zmg 85) u81 81) u69 69) u117 117),(R u107 ZEx 107),ZDs,(R u1 Zxa 1)⟩,⟨ZJh,ZFx,(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨(R u100 ZGx 100),ZZi,(R u121 ZEp 121),(R u1 Zxa 1)⟩,⟨ZBf,(R u101 ZHx 101),ZIx,(R u1 Zxa 1)⟩,⟨(R u85 ZNg 85),ZJx,Zbt,(R u1 Zxa 1)⟩,⟨ZKx,(R Zvo u117 117),(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨(R u12 ZFc 12),ZLx,ZUp,(R u1 Zxa 1)⟩,⟨ZLf,(R u121 (R u107 ZBl 107) 121),Zwr,(R u1 Zxa 1)⟩,⟨ZMx,ZNx,ZKt,(R u1 Zxa 1)⟩,⟨(R ZOx u76 76),(R u57 ZLo 57),(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩⟩,⟨⟨⟨(R u1 ZIa 1),ZPx,(R (R u121 Zjp 121) u123 123),(R u1 Zxa 1)⟩,⟨(R ZGd u76 76),(R u100 ZQx 100),ZRx,(R u1 Zxa 1)⟩,⟨Zdg,ZOm,ZZr,(R u1 Zxa 1)⟩,⟨ZSx,Zdo,(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨(R u65 Zfb 65),ZTx,(R u124 ZUx 124),(R u1 Zxa 1)⟩,⟨ZVx,(R u101 ZWx 101),Zpq,(R u1 Zxa 1)⟩,⟨(R u21 Zrg 21),ZXx,ZYx,(R u1 Zxa 1)⟩,⟨ZRh,ZZx,(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨ZMb,Zbj,(R Zay u117 117),(R u1 Zxa 1)⟩,⟨ZFf,ZVk,Zdr,(R u1 Zxa 1)⟩,⟨(R u85 ZTg 85),Zby,Zcy,(R u1 Zxa 1)⟩,⟨(R u12 Zdy 12),Zzo,(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨ZQc,(R u42 Zuj 42),Zey,(R u1 Zxa 1)⟩,⟨ZQf,(R u44 (R u42 Zfy 42) 44),ZAr,(R u1 Zxa 1)⟩,⟨Zgy,Zhy,(R (R ZUt u48 48) u112 112),(R u1 Zxa 1)⟩,⟨(R u85 Zoi 85),(R u57 ZQo 57),(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩⟩,⟨⟨⟨(R u65 ZOa 65),ZKi,(R u57 Ziy 57),(R u1 Zxa 1)⟩,⟨(R u44 (R u12 Zjy 12) 44),(R (R u100 Zhk 100) u108 108),(R u124 Zky 124),(R u1 Zxa 1)⟩,⟨Zly,(R (R Zmy u112 112) u106 106),Zes,(R u1 Zxa 1)⟩,⟨ZBh,(R Zho u53 53),(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨(R u12 Zmb 12),Zny,(R (R (R u124 Zoy 124) u123 123) u108 108),(R u1 Zxa 1)⟩,⟨Zaf,ZEk,Ztq,(R u1 Zxa 1)⟩,⟨(R u85 ZAg 85),Zpy,ZNs,(R u1 Zxa 1)⟩,⟨ZUh,Zso,(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨Zic,Zqy,ZMp,(R u1 Zxa 1)⟩,⟨(R Zry u17 17),(R u100 Zsy 100),Zkr,(R u1 Zxa 1)⟩,⟨Zty,ZNn,Zuy,(R u1 Zxa 1)⟩,⟨(R u12 Zvy 12),Zwy,(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨(R (R Zxy u76 76) u106 106),(R u100 Zyy 100),Zzy,(R u1 Zxa 1)⟩,⟨ZAy,(R u107 ZBy 107),ZDr,(R u1 Zxa 1)⟩,⟨ZCy,(R u124 ZDy 124),Zqa,(R u1 Zxa 1)⟩,⟨(R u85 ZEy 85),(R u57 ZUo 57),(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 ZBa 65),Zxi,(R u121 Zap 121),(R u1 Zxa 1)⟩,⟨Zzd,(R u107 (R u100 ZJj 100) 107),ZFy,(R u1 Zxa 1)⟩,⟨(R ZVf u81 81),(R (R (R u107 ZVl 107) u108 108) u123 123),ZRr,(R u1 Zxa 1)⟩,⟨(R u57 Zoh 57),(R u124 ZGy 124),(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨(R u1 ZXa 1),ZRi,(R u124 (R u121 ZHy 121) 124),(R u1 Zxa 1)⟩,⟨Zee,(R u101 Zok 101),(R u124 ZIy 124),(R u1 Zxa 1)⟩,⟨(R u85 Zjg 85),(R u107 ZJy 107),ZKy,(R u1 Zxa 1)⟩,⟨ZGh,ZLy,(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨(R u100 ZMy 100),ZYi,(R u57 ZBp 57),(R u1 Zxa 1)⟩,⟨Zqf,(R u37 ZLk 37),Zyq,(R u1 Zxa 1)⟩,⟨(R u21 ZGg 21),ZNy,ZRs,(R u1 Zxa 1)⟩,⟨(R ZZh u123 123),(R ZOy u117 117),(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨(R u65 ZPy 65),Zmj,ZRp,(R u1 Zxa 1)⟩,⟨(R ZHf u81 81),Zxl,Zqr,(R u1 Zxa 1)⟩,⟨Zeh,(R ZTn u123 123),(R (R ZQy u48 48) u112 112),(R u1 Zxa 1)⟩,⟨(R u124 ZRy 124),ZKo,(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩⟩,⟨⟨⟨(R u1 ZGa 1),ZCi,(R u121 Zhp 121),(R u1 Zxa 1)⟩,⟨(R u107 ZDd 107),(R u100 ZNj 100),(R ZSy u123 123),(R u1 Zxa 1)⟩,⟨ZXf,(R u42 ZCm 42),ZTr,(R u1 Zxa 1)⟩,⟨(R u121 Zvh 121),Zao,(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨(R u1 Zbb 1),ZTy,(R u57 ZUy 57),(R u1 Zxa 1)⟩,⟨ZVy,(R u37 Zsk 37),Zkq,(R u1 Zxa 1)⟩,⟨(R u21 Zog 21),(R u107 Zjn 107),ZWy,(R u1 Zxa 1)⟩,⟨ZLh,Zno,(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨(R ZXy u76 76),ZYy,(R u121 ZZy 121),(R u1 Zxa 1)⟩,⟨ZCf,(R u101 ZSk 101),Zaz,(R u1 Zxa 1)⟩,⟨(R u85 ZOg 85),Zbz,Zcz,(R u1 Zxa 1)⟩,⟨Zdz,(R Zwo u117 117),(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨(R u42 (R u12 ZGc 12) 42),Zez,ZWp,(R u1 Zxa 1)⟩,⟨ZNf,(R u121 (R u107 ZCl 107) 121),Zxr,(R u1 Zxa 1)⟩,⟨Zfz,Zgz,(R (R Zhz u48 48) u112 112),(R u1 Zxa 1)⟩,⟨Ziz,(R u57 ZNo 57),(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩⟩,⟨⟨⟨(R u1 ZJa 1),ZHi,Zjz,(R u1 Zxa 1)⟩,⟨(R u44 (R u12 Zkz 12) 44),(R (R u100 Zdk 100) u108 108),Zlz,(R u1 Zxa 1)⟩,⟨Zeg,ZSm,Zas,(R u1 Zxa 1)⟩,⟨Zmz,Zeo,(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨(R u65 Zgb 65),Znz,(R (R (R u124 Zoz 124) u123 123) u108 108),(R u1 Zxa 1)⟩,⟨Zpz,(R u101 Zyk 101),Zqq,(R u1 Zxa 1)⟩,⟨(R u21 Ztg 21),(R u57 ZAn 57),ZGs,(R u1 Zxa 1)⟩,⟨ZSh,Zqz,(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨ZNb,Zrz,ZFp,(R u1 Zxa 1)⟩,⟨Zsz,ZWk,Zhr,(R u1 Zxa 1)⟩,⟨(R u85 ZUg 85),Ztz,Zuz,(R u1 Zxa 1)⟩,⟨(R u12 Zvz 12),ZAo,(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨ZUc,(R (R Zwz u33 33) u36 36),Zxz,(R u1 Zxa 1)⟩,⟨(R Zyz u17 17),(R u44 (R u42 ZEl 42) 44),ZBr,(R u1 Zxa 1)⟩,⟨Zzz,ZAz,(R (R ZBz u48 48) u112 112),(R u1 Zxa 1)⟩,⟨(R u85 ZCz 85),(R u57 ZRo 57),(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩⟩,⟨⟨⟨(R u65 ZQa 65),ZMi,(R u57 ZDz 57),(R u1 Zxa 1)⟩,⟨(R u44 (R u12 ZEz 12) 44),(R (R u100 Zik 100) u108 108),ZFz,(R u1 Zxa 1)⟩,⟨ZGz,ZTm,Zms,(R u1 Zxa 1)⟩,⟨ZCh,ZHz,(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨(R u12 Zpb 12),ZIz,(R u57 ZJz 57),(R u1 Zxa 1)⟩,⟨Zcf,(R u37 ZGk 37),Zuq,(R u1 Zxa 1)⟩,⟨(R u85 ZBg 85),ZGn,ZOs,(R u1 Zxa 1)⟩,⟨ZVh,Zto,(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨Zkc,Zfj,ZNp,(R u1 Zxa 1)⟩,⟨ZKz,(R u100 Zol 100),Zlr,(R u1 Zxa 1)⟩,⟨Zch,ZOn,(R (R Zjt u48 48) u112 112),(R u1 Zxa 1)⟩,⟨(R u12 ZLz 12),ZMz,(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩,⟨⟨ZXc,ZNz,ZOz,(R u1 Zxa 1)⟩,⟨ZPz,(R u107 ZQz 107),ZRz,(R u1 Zxa 1)⟩,⟨(R u57 Zkh 57),(R u100 (R u124 ZSz 124) 100),(R u1 Zxa 1),(R u1 Zxa 1)⟩,⟨Zri,(R u57 ZVo 57),(R u1 Zxa 1),(R u1 Zxa 1)⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (init4 good) p2599544 ok2599544)
