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
private def s2755201 : Store4 := (node (node (node (node (node (lf 57349) (lf 1228978) (lf 21445242380391) (lf 3375461)) (node (lf 46732801105941) (lf 3855203557447) (lf 113814957596911) (lf 98959537438748)) (node (lf 13745841758241) (lf 6107603027) (lf 14497415412) (lf 14227767363)) (node (lf 1532067) (lf 68724644913245) (lf 3326231) (lf 57349))) (node (node (lf 4630683653) (lf 139100369150141) (lf 40138953252969) (lf 3441009)) (node (lf 117110136152213) (lf 12175328519691258413132) (lf 111222946652335306103947377) (lf 4497588254)) (node (lf 15100682401) (lf 9002893934458002096341) (lf 33541346779261) (lf 116553871327304)) (node (lf 2617647151) (lf 9298077864036864311517) (lf 3408169) (lf 57349))) (node (node (lf 10134610055) (lf 1310896) (lf 893035) (lf 2349989904)) (node (lf 14429511831) (lf 15906513101) (lf 417915) (lf 13422362787)) (node (lf 125906229502117) (lf 675662003990888663) (lf 14900117754) (lf 138546788335700)) (node (lf 9732219057) (lf 13893296351) (lf 3178821) (lf 57349))) (node (node (lf 9961593105864873525263) (lf 97923139341081707800969285) (lf 139103590818029) (lf 12080021528)) (node (lf 1286173) (lf 1712209) (lf 6779019381) (lf 16912449571)) (node (lf 3825606695) (lf 13490643161) (lf 3350935) (lf 15772450916)) (node (lf 11547355586613) (lf 720690304085901537) (lf 3424597) (lf 57349)))) (node (node (node (lf 1106053) (lf 16845873339) (lf 108200263123375765546926183) (lf 3506533)) (node (lf 29137393885205) (lf 127008023109831) (lf 13893427439) (lf 116553870966812)) (node (lf 53327991922721) (lf 14430150867) (lf 2056315) (lf 15033172035)) (node (lf 7315267629) (lf 139103322202333) (lf 3473689) (lf 57349))) (node (node (lf 13221601413) (lf 16980025533) (lf 4899790953) (lf 3359091)) (node (lf 1237015) (lf 1597647) (lf 792761093605671153) (lf 117653516828702)) (node (lf 319523) (lf 5461335231894010872021) (lf 114851347550751874175942781) (lf 126450683936840)) (node (lf 11208630447) (lf 47834863509599) (lf 3522857) (lf 57349))) (node (node (lf 13356032135) (lf 811075) (lf 1941739) (lf 109955995795472)) (node (lf 84626873444406688246579225) (lf 9464291533) (lf 111827483358109623317872756) (lf 14362001571)) (node (lf 1026893294888829093) (lf 53332018913369) (lf 53333898272897) (lf 7182401622)) (node (lf 16174424241) (lf 1843297) (lf 3408201) (lf 57349))) (node (node (lf 97316242579601) (lf 125908377215173) (lf 112716922265837) (lf 14227767320)) (node (lf 77525570298013) (lf 62128917160017) (lf 3557597301) (lf 109955996090420)) (node (lf 604446769) (lf 900843085005242585) (lf 3514795) (lf 131948913410150)) (node (lf 93091567845056528723099701) (lf 15504023779) (lf 3359063) (lf 57349)))) (node (node (node (lf 1335431) (lf 68723033989181) (lf 91822577492199) (lf 3457383)) (node (lf 46732800991253) (lf 99135754527527676150333513) (lf 70925815767153) (lf 126450683576348)) (node (lf 53327455035425) (lf 1744981) (lf 2072827) (lf 15435874371)) (node (lf 15906250925) (lf 139102516945117) (lf 3391773) (lf 57349))) (node (node (lf 1105927) (lf 86323274096829) (lf 4899872873) (lf 3391869)) (node (lf 47830836387863) (lf 1053962172592931020) (lf 680053) (lf 7181942814)) (node (lf 1368227) (lf 12652370255959) (lf 114850166887069163874893949) (lf 138546788237384)) (node (lf 16040190127) (lf 17047732625503) (lf 3326251) (lf 57349))) (node (node (lf 40133852176393) (lf 1859779) (lf 1941613) (lf 125351037632528)) (node (lf 84628054252186994437439513) (lf 1007214671) (lf 1466613) (lf 15301640355)) (node (lf 10847144885804830310439) (lf 13750405619801) (lf 3219847) (lf 125351038287968)) (node (lf 1275502643) (lf 106386653294217221775278177) (lf 3539273) (lf 57349))) (node (node (lf 5570224147) (lf 4870967368337971495109) (lf 6346598834234642481389) (lf 15435874328)) (node (lf 8117414146138700988573) (lf 9353432932433) (lf 1745141) (lf 125351037927476)) (node (lf 10920940870399106088998) (lf 5682723190073005408475) (lf 3293453) (lf 16912449643)) (node (lf 666622917422235829) (lf 107595726417583856952295525) (lf 3539287) (lf 57349)))) (node (node (node (lf 873787397950718084) (lf 12148236477) (lf 747706404963156199) (lf 3342701)) (node (lf 117110136266901) (lf 99132212824727516806152265) (lf 111222946868494894346649713) (lf 138546787876892)) (node (lf 9732087969) (lf 102759433059461374308663381) (lf 1532155) (lf 16107044931)) (node (lf 15906349229) (lf 139101979975901) (lf 3227943) (lf 57349))) (node (node (lf 2617434119) (lf 9297861669261564919997) (lf 16175112425) (lf 3539325)) (node (lf 10671513751) (lf 7315431501) (lf 680055) (lf 12080021667)) (node (lf 3557138469) (lf 103363969765253282097987671) (lf 846797692601319677) (lf 126450684035156)) (node (lf 1141219377) (lf 14430249183) (lf 3424565) (lf 57349))) (node (node (lf 4899151881) (lf 2754483920965) (lf 24747401158765) (lf 10469212184)) (node (lf 10404369013425695866907) (lf 16040648911) (lf 1466595) (lf 876707)) (node (lf 1035901593252544679) (lf 13748794990681) (lf 3285391) (lf 131948913360992)) (node (lf 1532083) (lf 88525250486497) (lf 3293515) (lf 57349))) (node (node (lf 7748434236364146507923) (lf 56630687899719) (lf 25845436391535) (lf 16912449560)) (node (lf 122605681205407) (lf 79729694154961) (lf 12148777205) (lf 131948913000500)) (node (lf 1433773) (lf 68725181735005) (lf 3490065) (lf 57349)) (node (lf 1098959683946250421) (lf 7232222684961165820133) (lf 3473761) (lf 57349))))) (node (node (node (node (lf 286727) (lf 1228966) (lf 108201443931164866220195943) (lf 3391845)) (node (lf 2750725431317) (lf 3855203622983) (lf 96222771552495) (lf 4497571868)) (node (lf 9347795247137) (lf 1275764819) (lf 1900788) (lf 14227767491)) (node (lf 1053944578259140780) (lf 15951308005469) (lf 3375385) (lf 57349))) (node (node (lf 4630814725) (lf 139098758537405) (lf 6778839145) (lf 3457393)) (node (lf 810720511164301461) (lf 1695949) (lf 97322685817073) (lf 13087522846)) (node (lf 1008885491838468257) (lf 5461119072305768186069) (lf 33542420570237) (lf 117653517172808)) (node (lf 1006952495) (lf 5756303001884630401245) (lf 3424553) (lf 57349))) (node (node (lf 11208351879) (lf 565315) (lf 909419) (lf 10939924496)) (node (lf 963843998140743831) (lf 14832672973) (lf 680035) (lf 14227767331)) (node (lf 125903008342181) (lf 675648809851355351) (lf 1949946) (lf 123151746515030)) (node (lf 16174670001) (lf 10672070879) (lf 3227973) (lf 57349))) (node (node (lf 113810124972175) (lf 97923139413139301838897221) (lf 112716922364141) (lf 548888)) (node (lf 85837127447602426754056221) (lf 53331213541457) (lf 5705277557) (lf 16912449699)) (node (lf 604446759) (lf 15101239513) (lf 3416479) (lf 131948913393764)) (node (lf 11547355619381) (lf 720690304085885153) (lf 3473749) (lf 57349)))) (node (node (node (lf 1204357) (lf 1125984581184880827) (lf 91824456540391) (lf 3539301)) (node (lf 46729579929621) (lf 74232538783943) (lf 11745943791) (lf 117653516812316)) (node (lf 53327455051809) (lf 14698586323) (lf 6107930747) (lf 15033172163)) (node (lf 872718381) (lf 139102516895965) (lf 3490073) (lf 57349))) (node (node (lf 11074183301) (lf 10537509053) (lf 40139758542953) (lf 3391859)) (node (lf 17043705503767) (lf 1794255) (lf 792747899197702385) (lf 123151746056222)) (node (lf 417827) (lf 5461335231894010921173) (lf 114850166959131156764639357) (lf 7182286920)) (node (lf 16040468655) (lf 17048537931871) (lf 3162411) (lf 57349))) (node (node (lf 1677778953) (lf 1614019) (lf 1958123) (lf 116553870868496)) (node (lf 84628054036027405657882649) (lf 4765392975) (lf 2056437) (lf 15033172003)) (node (lf 1368103) (lf 40137879380057) (lf 3162371) (lf 15772336214)) (node (lf 1080943086950269105) (lf 18148183760993) (lf 3424585) (lf 57349))) (node (node (lf 7674566185379739844753) (lf 73131819081925) (lf 95124736221421) (lf 14362001432)) (node (lf 103913849364637) (lf 62128917127249) (lf 3557466229) (lf 116553871163444)) (node (lf 10920940896786848186406) (lf 5570814043) (lf 3547567) (lf 138546788483174)) (node (lf 93091567845043334583566389) (lf 1876069) (lf 3408215) (lf 57349)))) (node (node (node (lf 1597575) (lf 15945938935869) (lf 91822577541351) (lf 3506535)) (node (lf 83418980624443589542428693) (lf 99132212824723117954351177) (lf 44538878877809) (lf 7181926428)) (node (lf 53327455002657) (lf 102762974618163938568323157) (lf 14698914043) (lf 15435874499)) (node (lf 12684927149) (lf 86325958811869) (lf 3490077) (lf 57349))) (node (node (lf 1543577607) (lf 139099832230077) (lf 15369822441) (lf 3441021)) (node (lf 47829225775127) (lf 4631175245) (lf 417909) (lf 131948912820254)) (node (lf 1466531) (lf 103367511323955846357647447) (lf 114850166887069163874943101) (lf 117653517271124)) (node (lf 1450033) (lf 17048269447263) (lf 3178801) (lf 57349))) (node (node (lf 1677860873) (lf 1613893) (lf 68726255657069) (lf 126450683478032)) (node (lf 84628054252186994437423129) (lf 13356376271) (lf 1859835) (lf 15435874339)) (node (lf 9061130407) (lf 13748795007065) (lf 3227907) (lf 126450684133472)) (node (lf 1482931) (lf 106386653294212823460331617) (lf 3162443) (lf 57349))) (node (node (lf 10134659219) (lf 1630279) (lf 6346598834233837175021) (lf 876568)) (node (lf 1302559) (lf 123708548702417) (lf 1482997) (lf 126450683772980)) (node (lf 10920940870399106088996) (lf 1810525) (lf 3326221) (lf 16912449771)) (node (lf 1098968481649803445) (lf 107595726417583857220780133) (lf 3375457) (lf 57349)))) (node (node (node (lf 872488965) (lf 10537623741) (lf 747706405768413415) (lf 3211631)) (node (lf 99514729078933) (lf 128107668889801) (lf 111222946652322112232865905) (lf 2350104606)) (node (lf 15100797089) (lf 102759433059461374577098837) (lf 2072701) (lf 16107045059)) (node (lf 15905956013) (lf 86325421842653) (lf 3309863) (lf 57349))) (node (node (lf 4765048839) (lf 10738860220) (lf 13490757865) (lf 1611792400)) (node (lf 14429610135) (lf 872980557) (lf 417911) (lf 1597475)) (node (lf 335978533) (lf 103363969765253282903294039) (lf 846797692064448765) (lf 7182385236)) (node (lf 7583670321) (lf 10672152799) (lf 3473717) (lf 57349))) (node (node (lf 79791760533807327124439049) (lf 2755557662789) (lf 42339587104877) (lf 10603446296)) (node (lf 80824776237211) (lf 16040845519) (lf 1466579) (lf 1925283)) (node (lf 3288637479) (lf 13748795088985) (lf 3293443) (lf 138546788434016)) (node (lf 1204403) (lf 88525250470113) (lf 3342667) (lf 57349))) (node (node (lf 1220629) (lf 3854129766471) (lf 13503223870426318766191) (lf 86863433138204)) (node (lf 639593620794769567) (lf 8855446071661970440401) (lf 12148580597) (lf 138546788073524)) (node (lf 1532077) (lf 15951307956317) (lf 3522833) (lf 57349)) (node (lf 10134806707) (lf 6051414895859687244005) (lf 3490145) (lf 57349))))) (node (node (node (node (lf 286739) (lf 1678155833) (lf 108200263339544148808892519) (lf 3424613)) (node (lf 29139004497941) (lf 118211393167559) (lf 13893509359) (lf 13087506460)) (node (lf 53328260358177) (lf 6107619411) (lf 1769716) (lf 14362001475)) (node (lf 2483429421) (lf 68724644814941) (lf 3408153) (lf 57349))) (node (node (lf 13221568645) (lf 11611316413) (lf 40139758559337) (lf 3506545)) (node (lf 954835699240157333) (lf 1597645) (lf 114914603426033) (lf 109955995910174)) (node (lf 1335331) (lf 5461335245087881969877) (lf 33541346828413) (lf 123151746400328)) (node (lf 7449403439) (lf 5756519170268697673949) (lf 3457321) (lf 57349))) (node (node (lf 11208417415) (lf 581699) (lf 811115) (lf 98959537340432)) (node (lf 31336685543449) (lf 15906414797) (lf 417891) (lf 14227767459)) (node (lf 594574118403457189) (lf 675648810656612567) (lf 1818874) (lf 125351038206038)) (node (lf 9732202673) (lf 10672005343) (lf 3342661) (lf 57349))) (node (node (lf 927837191354237071) (lf 97923139413143700153843781) (lf 95124736319725) (lf 1597464)) (node (lf 85837127663775208867840029) (lf 62128917176401) (lf 3557793909) (lf 4497768500)) (node (lf 3825606693) (lf 13490626777) (lf 3449251) (lf 138546788466788)) (node (lf 93088026142251970527117365) (lf 6913040483) (lf 3490133) (lf 57349)))) (node (node (node (lf 1597573) (lf 1548349) (lf 109417447891175) (lf 3359079)) (node (lf 46732801155093) (lf 4944763352931173466311) (lf 6420394805633704919279) (lf 123151746039836)) (node (lf 9347526795297) (lf 9866748115) (lf 3960447099) (lf 15301640259)) (node (lf 11074412717) (lf 86325958762717) (lf 3522841) (lf 57349))) (node (node (lf 13221666949) (lf 16979959997) (lf 7584129129) (lf 3342715)) (node (lf 47830031081495) (lf 1794243) (lf 974965) (lf 125351037747230)) (node (lf 811043) (lf 1761367) (lf 114850166887073562726711421) (lf 15772221512)) (node (lf 9597935791) (lf 43436548563039) (lf 3244331) (lf 57349))) (node (node (lf 40133852192777) (lf 1630403) (lf 1859819) (lf 117653516714000)) (node (lf 84628054252200187771666457) (lf 6376005711) (lf 1859829) (lf 15033172131)) (node (lf 6912598055) (lf 13749600313433) (lf 3187075) (lf 131948913279062)) (node (lf 1466419) (lf 106390194852906591895404641) (lf 3457353) (lf 57349))) (node (node (lf 7674638242973777772689) (lf 125908377247941) (lf 7527406614540028035309) (lf 15033171992)) (node (lf 121506035409053) (lf 9352358994001) (lf 2072821) (lf 117653517008948)) (node (lf 10920940870398569119782) (lf 14967087323) (lf 3383707) (lf 16107044971)) (node (lf 93091567845043334852001845) (lf 107596907225372958430871653) (lf 3473751) (lf 57349)))) (node (node (node (lf 1335443) (lf 68722497069117) (lf 891843583271567591) (lf 3539303)) (node (lf 99516339609749) (lf 99132212824727516000862281) (lf 26946692817009) (lf 15771861020)) (node (lf 79725130408097) (lf 102759432843301786334412885) (lf 12551430395) (lf 876739)) (node (lf 15906152621) (lf 139101980074205) (lf 3522845) (lf 57349))) (node (node (lf 4764803079) (lf 139098758488253) (lf 16175128809) (lf 3473789)) (node (lf 10256416743074157494295) (lf 6241787981) (lf 1007735) (lf 138546787893278)) (node (lf 1859747) (lf 103363969549093694123737175) (lf 990921676770197757) (lf 123151746498644)) (node (lf 1141235761) (lf 17047732543583) (lf 3375413) (lf 57349))) (node (node (lf 40133852274697) (lf 55530505183301) (lf 42337976590445) (lf 131948912705552)) (node (lf 32437673631771) (lf 14966989007) (lf 1728763) (lf 15435874467)) (node (lf 15503581351) (lf 40138684670041) (lf 3252619) (lf 7182483552)) (node (lf 12550840499) (lf 106386653294212823460315233) (lf 3195211) (lf 57349))) (node (node (lf 14161191059) (lf 47834058006599) (lf 1957999) (lf 1925144)) (node (lf 52227809140767) (lf 123708548686033) (lf 15370002677) (lf 7182123060)) (node (lf 483363) (lf 46735754485853) (lf 3244303) (lf 138546788565104)) (node (lf 1098959685556781237) (lf 90725616001253) (lf 3408225) (lf 57349)))) (node (node (node (lf 4630585349) (lf 16980074685) (lf 1908841) (lf 3342703)) (node (lf 117106915123349) (lf 128107668971721) (lf 111222946652335306372399217) (lf 10940039198)) (node (lf 9732071585) (lf 102759433059461374577147989) (lf 51135948742781) (lf 16912449603)) (node (lf 8707493810103840538797) (lf 86328643068125) (lf 3326247) (lf 57349))) (node (node (lf 10134560903) (lf 1441980) (lf 13490856169) (lf 85763787194384)) (node (lf 9060999319) (lf 7315628109) (lf 811131) (lf 1597603)) (node (lf 6778429477) (lf 83028094951639) (lf 846797692064399613) (lf 15772319828)) (node (lf 7583440945) (lf 14430200031) (lf 3506485) (lf 57349))) (node (node (lf 9887797121269524201485) (lf 55531042086981) (lf 24747401060461) (lf 286744)) (node (lf 102815008792731) (lf 9598394575) (lf 801756197561516276) (lf 16107044899)) (node (lf 3825508391) (lf 14295949529) (lf 3318163) (lf 126450684166244)) (node (lf 1482805) (lf 936867484514631905) (lf 3375445) (lf 57349))) (node (node (lf 29138736013333) (lf 3855203508295) (lf 13503223870426050281583) (lf 2350088220)) (node (lf 999877192669462687) (lf 1728595) (lf 12148449525) (lf 13422362691)) (node (lf 1925293) (lf 68725181784157) (lf 3178773) (lf 57349)) (node (lf 10067689650) (lf 6051414895859955679461) (lf 3539297) (lf 57349))))) (node (node (node (node (lf 9518817198302440767492) (lf 12014035131) (lf 108200263123375764741619815) (lf 3457381)) (node (lf 46731190542357) (lf 127008023060679) (lf 11746025711) (lf 109955995893788)) (node (lf 9347526811681) (lf 1275781203) (lf 1769704) (lf 14362001603)) (node (lf 4094042157) (lf 15951307907165) (lf 3424537) (lf 57349))) (node (node (lf 11074117765) (lf 10537574589) (lf 7584145513) (lf 3539313)) (node (lf 954862085908611221) (lf 1794253) (lf 97322417381617) (lf 116553870983198)) (node (lf 303139) (lf 5461335231893742436565) (lf 33541346664573) (lf 125351038091336)) (node (lf 7449206831) (lf 1826911) (lf 3506473) (lf 57349))) (node (node (lf 13355901063) (lf 680003) (lf 1007723) (lf 13087408144)) (node (lf 31336685641753) (lf 15906611405) (lf 417875) (lf 14362001443)) (node (lf 1026893294351958181) (lf 1777753) (lf 1818862) (lf 126450684051542)) (node (lf 16174653617) (lf 5830098986477832372447) (lf 3375433) (lf 57349))) (node (node (lf 82209907429036952245092369) (lf 125907840344261) (lf 95121515094253) (lf 13422362648)) (node (lf 85837127663770810016071709) (lf 53331213525073) (lf 5705080949) (lf 13087703092)) (node (lf 604446757) (lf 13490725081) (lf 3482023) (lf 7182532710)) (node (lf 93091567917114122761027637) (lf 106991189711787550579654755) (lf 3539285) (lf 57349)))) (node (node (node (lf 1204359) (lf 15946475855933) (lf 91825261846759) (lf 3408231)) (node (lf 46732801187861) (lf 1646665) (lf 1974385) (lf 125351037730844)) (node (lf 53327991906337) (lf 5387323087712029409491) (lf 13945999777987946315899) (lf 15301640387)) (node (lf 12685025453) (lf 86328643117277) (lf 3277083) (lf 57349))) (node (node (lf 13221798021) (lf 16979828925) (lf 4899774569) (lf 3375485)) (node (lf 3850371276823) (lf 1925339) (lf 1007733) (lf 126450683592734)) (node (lf 1351843) (lf 12649149227095) (lf 114850166887069164680200317) (lf 131948913164360)) (node (lf 16040386735) (lf 17048269496415) (lf 3309867) (lf 57349))) (node (node (lf 1677762569) (lf 1728707) (lf 2056427) (lf 123151745941520)) (node (lf 84628054252186993632133145) (lf 7449747535) (lf 1728757) (lf 15301640227)) (node (lf 6912270375) (lf 40138684686425) (lf 3195139) (lf 138546788352086)) (node (lf 3959857203) (lf 106386653078044439661494369) (lf 3490121) (lf 57349))) (node (node (lf 1543675923) (lf 73132892922053) (lf 6346598821040502948077) (lf 15301640216)) (node (lf 8117197977754633715869) (lf 9353432735825) (lf 1876213) (lf 123151746236468)) (node (lf 10920940870399105990694) (lf 10403700955) (lf 3178761) (lf 16107045099)) (node (lf 93091567845043334852050997) (lf 107595726633752241019568229) (lf 3490135) (lf 57349)))) (node (node (node (lf 1597587) (lf 68721423327293) (lf 747728395195711719) (lf 3244397)) (node (lf 117108525654165) (lf 99132212824727516806168649) (lf 111224127460115611757953137) (lf 131948912803868)) (node (lf 10537394337) (lf 102759433059474568448196693) (lf 1794299) (lf 1925315)) (node (lf 9463898285) (lf 86328643166429) (lf 3211559) (lf 57349))) (node (node (lf 2617368583) (lf 139098758422717) (lf 13490774249) (lf 3506557)) (node (lf 10256777017851012857879) (lf 6241689677) (lf 811127) (lf 12080021539)) (node (lf 1351717) (lf 103363969765266476237520983) (lf 846806488694341885) (lf 125351038189652)) (node (lf 7583686705) (lf 14698684639) (lf 3391797) (lf 57349))) (node (node (lf 4899086345) (lf 55531042054213) (lf 42339587203181) (lf 138546787778576)) (node (lf 50029859676187) (lf 14966907087) (lf 1466619) (lf 1925155)) (node (lf 15503253671) (lf 13750405603417) (lf 3260675) (lf 15772418144)) (node (lf 9866485939) (lf 119311844499681) (lf 3244363) (lf 57349))) (node (node (lf 14161207443) (lf 56630151028807) (lf 43437622435951) (lf 16107044888)) (node (lf 122605681254559) (lf 132506252288209) (lf 14296260853) (lf 15772057652)) (node (lf 10994736881379513319468) (lf 68725987041373) (lf 3293455) (lf 57349)) (node (lf 1098959683946168501) (lf 90722931646693) (lf 3440993) (lf 57349)))) (node (node (node (lf 2483134469) (lf 86323811016893) (lf 62129185808489) (lf 3408241)) (node (lf 117110136348821) (lf 8560262142083108225225) (lf 111222946652335306103963761) (lf 98959537455134)) (node (lf 15100780705) (lf 81928449106133) (lf 51134606565501) (lf 16912449731)) (node (lf 1433647) (lf 86328643002589) (lf 3375401) (lf 57349))) (node (node (lf 11208302727) (lf 1310908) (lf 900851882172137705) (lf 86863433039888)) (node (lf 14429708439) (lf 14832771277) (lf 680059) (lf 13422362659)) (node (lf 55525673181221) (lf 891834786104672471) (lf 14967234811) (lf 131948913262676)) (node (lf 11216124808772719067185) (lf 10672103647) (lf 3522869) (lf 57349))) (node (node (lf 918828892453634189) (lf 2755557761093) (lf 110013873240751490256945261) (lf 1335320)) (node (lf 120407194837147) (lf 9598525647) (lf 2007157) (lf 16107045027)) (node (lf 604282919) (lf 15101255897) (lf 3326211) (lf 7182516324)) (node (lf 11548966199349) (lf 720690304354336993) (lf 3391829) (lf 57349))) (node (node (lf 46730922057749) (lf 56630687948871) (lf 15504122095) (lf 10940022812)) (node (lf 1318945) (lf 5839167571) (lf 5839315063) (lf 13422362819)) (node (lf 1532079) (lf 15948623650909) (lf 3277079) (lf 57349)) (node (lf 1360050) (lf 1892455) (lf 3162467) (lf 57349))))))
set_option maxRecDepth 65536 in
private def p2755201 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcca287c4470a1d 0x17da3bbc279069e 0xf442c3c5870aca 0xd5c046837d019a) (w 0x7c426881f88ef3 0x1dee0e9820083e3 0xc4a3bec2ff066d 0x18cc2f18529097e)) (q (w 0x181430385650ace 0x114c12b842b07e6 0x1e062b186028eff 0x12e419a47838c3e) (w 0x15b42f4833b8676 0xd4419ac0d10b06 0x132c29d4785875e 0xf0419f453d8a7a))) (q (q (w 0x1e1e2b685e88a77 0x1e2e19d87898b8e 0x1e3613c8429052a 0x17d43c7c5630c61) (w 0xf443c9c5290f23 0x1e5e3c385828f2b 0x131c19b4799866e 0x133c191479b8976)) (q (w 0x1354192432b8656 0x14d2191c4f70a6a 0x1e7e27b879d8a22 0x1e8617f834b062d) (q (w 0x14a43d1c78f0c3d 0x2140f447a5892e 0x19e43cf86688f4f 0x1eae276879c8f53) (w 0xf9420147ad8df6 0x1ba41b286ea8f5f 0x199c1b286688f63 0x199c1b3866c8f67))))) (q (q (q (w 0x17d42b185908f6b 0x1ede28885388b23 0x17723dcc4f30a09 0x14123ddc5e90ada) (w 0x13b428247bd89e2 0x8a427c87b68f7f 0x1f0e2b685f28f83 0x18a62b686290991)) (q (w 0x1c943e2c4370a01 0x15942dc47c78ea6 0x18442b385ec8f93 0x144423f85428f97) (w 0x1f3e26882008f9b 0x177a3e8c4c307e1 0x1f562fa87d38ac6 0x1f5e333843b0cdd))) (q (q (w 0xccc3e1c7c30bd1 0x17ee2b485fa8fb3 0x1f6e28284ed0cf1 0x7aa3eec1cd0401) (w 0xd0a3efc5630b6e 0x15942f047e1850e 0x1f963e785048fc7 0x141a3f3c5110a6d)) (q (w 0x10f428047e9887a 0x140a3f6c4ed0fd7 0x12cc0f247ef89e6 0x13b437d41ef83de) (q (w 0x15a42c941e589e6 0x1fc621b85068b27 0x1baa3f9c4ed0fcd 0xf4a3fac4f909ee) (w 0x135c10047f78be6 0x16bc2ae85d88ff3 0x7d22ecc1770542 0xd023fdc09903ae)))))) (q (q (q (q (w 0x74c0fa47fd8612 0xc72400c2290fff 0x16c218ac3150962 0x8fa2d8c1770ac2) (w 0x13141f84803845e 0x201e106823e900b 0x14ea404c5150305 0x15842c04285850a)) (q (w 0x158c2db40b5816a 0x202e2b485bc8b03 0xc640f5880d8bca 0x181c2b385e2901f) (w 0x204e1f883191023 0x1eda40ac7d507a9 0x205e117839d09ee 0x1dec33048198cf2))) (q (q (w 0x7b4263831a9037 0xc7640a831c8637 0x203a40ec5690bc9 0x114429e480f89d6) (w 0x20860f28504903f 0x1804411c56d0c19 0x209e2638318904b 0x60a2d7c5af02ed)) (q (w 0x145c2a24829831e 0x20b626585449057 0x1a7634e86a30031 0x1a8e098813303f9) (q (w 0x18ca3e4c7c90c65 0xd54375482f8aca 0xd5433348318dd2 0x158c2d048338cd2) (w 0xe9c2a048358b6e 0x20e61b28500906f 0x131c0f4483b89e2 0x172e2b285ca907b))))) (q (q (q (w 0x210614b883f8bee 0x14442a0484387a6 0x211e02b863a908b 0x16b4424c5550aa5) (w 0x654238484b800e 0x140a426c3f907f6 0x8cc0c1484f8822 0x18842b285a290a3)) (q (w 0x214611088508c43 0xa8400388490bad 0x1e4e3c983cc9093 0x14b22d1c4d70a81) (q (w 0x14b2429c5630c62 0x215e1ea88558f22 0x7da42cc5550bad 0x13c4281485b83a6) (w 0x88c11b818290bb 0x157e2b0855e8447 0xc4c11bc4c307d9 0x217e2b185df0c06)))) (q (q (w 0x5aa2f7c5690bdd 0x7640c14861827a 0xdfc047831690c7 0x1e441ea486589d6) (w 0xfc2434c52910cf 0x150a435c13d085e 0x21be281886d8996 0x104e209886d109d)) (q (w 0xf42427c4ed0a05 0x13bc28047d98fb2 0x21ce17583d490e3 0x12a416984670561) (q (w 0xc5a233c24d0956 0x21541e8487585fe 0x13c41ae850090ef 0x21ee1d3854690f3) (w 0x1e1243ec5190305 0x15a42e747858162 0x1632440c5a710ff 0x220e069858d8ad6))))))) (q (q (q (q (q (w 0x1a7c442c1170481 0x222612b8312910f 0x140a445c0870d01 0x1f8c319488d89de) (w 0x14b425f8316911f 0x15a431985e51123 0x16e62dc85bd0aca 0x1a449c117047d)) (q (w 0x16e22a9c5550aa6 0x178418b45b989c6 0x7a431984c70aca 0x225627185b90a5a) (w 0x141a44bc4ef07f1 0x6a411e489986d2 0x12ac16084729137 0x10bc14a44738952))) (q (q (w 0x227e02980d0913b 0x1bc244ec0591139 0x14a2450c6e904ae 0x218c10048a38572) (w 0x7ca431c13102aa 0xbb432248a583a6 0x16a62b585a8914f 0x22a61758431052d)) (q (w 0x37407848ab80b2 0x22b62b585be81e3 0x96612f82590e4d 0x2292425c84b02ed) (q (w 0x20fc1ea48af8282 0x22ce2dc81e89163 0x16b40bb48b589c6 0x22de02c80d28b5b) (w 0x14a445cc88f062d 0x22f625f85289177 0xa5245fc4bd07d9 0x10bc3b148c180b2))))) (q (q (q (w 0x175e2eb82a09187 0x1ffa10cc2190305 0x87c0c148c5844e 0x12fc296421f8462) (w 0x158c2ef86310626 0x188e2b38622918f 0x232e25088c98bf2 0x10ac14848cd87aa)) (q (w 0x37c1b848cf84ae 0x34206fc517077e 0x158c2c2437180b2 0x234e06988d18b6e) (w 0x1a1a46ac7810b91 0x1e042d048d7810e 0x236e01581f491b3 0x7aa46ec19303e9))) (q (q (w 0x173246fc4eb011a 0x238e2c488e18ace 0x1922445c08d1115 0x1612472c2eb05e2) (w 0x152c00348e78fa6 0x1ec0fa454b8a9a 0x79409e876491d3 0x89c34c48eb89de)) (q (w 0x23be2b385a491db 0x1e5c19c48f18b12 0x23d608783d091e7 0x237a47bc0a90401) (q (w 0x12c06848f9915a 0x2a43bd48fb8166 0x21f6227887c91fb 0x23fe18b88e70199) (w 0x237a480c8e7062d 0x1e12481c1270256 0x4f43a247858212 0x241e2888542920b)))))) (q (q (q (q (w 0x242606988d103d5 0x5ba434c38310d1 0x8ea485c13d085e 0x1304296490d822e) (w 0x16dc318890f83d2 0x202c0f445b78ac6 0x12b6256880b8b16 0x18c619d87c307a5)) (q (w 0x1a92471c8e301a1 0x16448549118162 0x25c06d80789227 0x220e44185fc81b7) (w 0x139431b85bd121d 0x1e62b6859e921f 0xbfc1bf881510c9 0x85c04788b2902b))) (q (q (w 0x114c29448b389ca 0x116410a852a922b 0x24663e183cc922f 0x1ffa10cc2250431) (w 0x1dc187491b89e6 0x1bac1a686ec923b 0x18840b8491f8cc2 0x22ce1c388b29243)) (q (w 0xfba491c56d0c01 0x249e0f58925898a 0x15ac2b285bf0c0a 0x14b22dfc6390c66) (q (w 0x23c1c387a1111e 0x12a2494c4e5042e 0x192255c4ab0582 0x1640b844a9835a) (w 0x6340a342c18862 0x7d40f9823b0136 0x8f2495c11f044e 0xd9c282492d831a))))) (q (q (q (w 0x24c626881fe925f 0x5742034933925e 0x15a4304861307e2 0xa541f284e70b9e) (w 0x1ba421488a10de2 0x24de0548202926b 0x7040e282070305 0x24e6120823f03fe)) (q (w 0xbbc322893b8242 0x17a42b685c7052e 0x10e437c89370672 0x13fc17f8279126a) (q (w 0xd7c1b186ed0dd6 0x1642828503068e 0x1bdc37986e90852 0x137249ec2050d72) (w 0xabc2268717123a 0x44061444d889e 0x130c2014015802a 0x7fa48ec3390023)))) (q (q (w 0x24c449e893f83a6 0x70410c49339266 0x48449ec241047e 0x250e1c387a09283) (w 0x89c11f4945810e 0x252621c8502928f 0x8fa4a5c3630a09 0xd7c282494d8452)) (q (w 0x254608f823e929f 0x17624a9c387062d 0x32a06ac0d501ae 0x252c05340d791ce) (q (w 0x252a053c4d103a6 0x29c0ff495589e2 0x29e03980c30012 0x10624abc4350a05) (w 0x30a4acc43307d2 0x1ffa4adc00b0012 0x5240a384f30326 0x60a4aec95b002a)))))))) (q (q (q (q (q (q (w 0x7642a1895f8916 0x216c37b81ff09ae 0x540a380a7002a 0x8fa00ac93112b6) (w 0x15141ec8241031e 0x5428281ff09ae 0x256410280f31262 0x24fc34f4959865a)) (q (w 0x6ac0c781ca802b 0x24e4053c241047e 0x74c20d86f70236 0x8140ff813309b2) (w 0x8144ac801512ae 0x35c18c49599262 0x251a06bc101010e 0x25641014947823e))) (q (q (w 0x56279894e92b3 0x24e64a7893f0dd9 0x24e2417c82f0c09 0x24cc4ac8931040a) (w 0x63c10d81829267 0xcfa4acc241047e 0x1bb449cc35f0772 0x1bb24b0c4cf09e6)) (q (w 0x16240654963929e 0x169408080870ace 0x4dc113816d0d16 0x30c039885b03ea) (q (w 0x8624b2c0a90d52 0x46c120823f0352 0x4c40a5804512ca 0x10741a3874b03a6) (w 0x1641b187330a06 0x253c28283670e46 0x236c45249658ef6 0x258a4b3c1d311b7))))) (q (q (q (w 0x24cc102896112ca 0x25a6022877a92c3 0x25ae10080a90195 0xc5a4b6c3b90a89) (w 0x19224b7c77d0f76 0x25124b8c05900a6 0xf642a3494589c6 0x6bc0d4824112e7)) (q (w 0x25de279850512eb 0x1c5c26e8075061d 0x216c10c844f055e 0xabe0e984f3114a) (w 0x1dce11487730431 0x29438bc0730ef5 0x1dcc187c96703ea 0x24ac2828363128a))) (q (q (w 0xc623b9c4f303a6 0x139c12b821911d2 0x178c3b9868f0d2a 0x1640b685a50ace) (w 0x24ac1a3841d0296 0xabc09b81d30866 0x25dc3f781590816 0xcb4279850506c6)) (q (w 0xc3a157c2ff0262 0xabc396830f8432 0x74c219892b06ce 0xd8c4bb87ef02b2) (q (w 0xabe09884f30a0a 0x24ac157873d061d 0x4c44bb81590866 0x14141b187ef03a6) (w 0x35a4b4c96909e6 0x94c271869f0162 0x9041fe86fb0236 0x63c0cc822d0d02)))))) (q (q (q (q (w 0x7640c181930456 0x9e449a820109b2 0x1bac37482ff00b2 0x14141a3836306ce) (w 0x13fc02286f70262 0x64e10281570de6 0xe1c2b685dd062d 0x64a4bbc88b0bd2)) (q (w 0x1df20c9c0450f9e 0x1bac48f82ff12ee 0x1a0419684df09e2 0x60c115868092ef) (w 0x82427382ff01ae 0x1bc4375805904ae 0xd1c1b186e909ba 0x141421b840b0866))) (q (q (w 0x102e37b81310a06 0x24ae10d822b0305 0x1be2157c3a70a89 0x14c42a1845308fe) (w 0x25dc2b284b50c66 0xe1c18b82af0bc2 0x1bac48f82ff1116 0x13bc27881e50de2)) (q (w 0x1dc20584cb09be 0x83419680f30186 0x1bdc495868102b2 0x151203bc0a90262) (q (w 0x60c104840b8776 0x1a7c08d8241031e 0x4c437b820100ee 0x103c2a1407792d2) (w 0x178626b84d10a06 0x4c40c9815900ee 0x8e20c9c20512d2 0x6a4120811f120e))))) (q (q (q (w 0x64c0bc817f035e 0x94c1fe419392d2 0x71c374843f0f1a 0xd1c1b3818d0322) (w 0x14140c180b100a6 0x1a7c32282af0a06 0x135c26884d903b2 0x8fc100811b0242)) (q (w 0x11437986f7047a 0x226c102813102b2 0x139c17f80d68def 0x1ba437886eb04ae) (q (w 0x10dc219834706c6 0x35e05885030a0a 0x222c480c9010195 0x1bac48f838705fe) (w 0x35c26f84f103ca 0x1a7c32280b100a6 0x47c08d81210d02 0x64c37b823f01fe)))) (q (q (w 0x1bde196820512d2 0x258206bc4e70631 0x1402499c9330dee 0x1e361b389618876) (w 0xce245cc8b90a59 0x7ca03bc4090f96 0xc3e0bd81d5028e 0x7fc279819312c9)) (q (w 0x132c4b6419383a6 0x258e37689630e5b 0x76c023840b0185 0x1bdc0ff820309ae) (q (w 0x8140c98963065a 0x11c00c41939266 0x7fc101895b03b6 0x8fc19686f70236) (w 0x93410286b912c6 0x25920c9c1931266 0x64c279893f12d2 0x11c02481fc8327))))))) (q (q (q (q (q (w 0x2596261840692d3 0x1402499c3670f89 0x52c10146f786be 0x1e843dd83388ee7) (w 0xbfc27f82790696 0x1a560e182408f77 0x101a474c23f0432 0x1724307829502c6)) (q (w 0x1d643586030ac6 0x19bc33083e504ae 0x140c26f84ef09e6 0x19a4214827909fe) (w 0xd7c1b187b50cd6 0x25e61e48507068e 0xf9412b834b00e9 0x52c0ff407589fe))) (q (q (w 0x158c307840712f7 0x19dc22983ef0c06 0x107403a8667087a 0x13b433c84df09a2) (w 0x4f41f284f10cd2 0x13cc33084ef0cde 0x11d42a1497d89fe 0x158c307897b080a)) (q (w 0x19dc22983ef0c06 0x25f413c8667087a 0x1344265841d09fe 0xf94276867909be) (q (w 0x1984277866f027a 0xe1c18d497d89e6 0x256218dc08f042e 0x19aa4bdc2410386) (w 0x25e4265897d12da 0xa540b383f092fb 0x18342b685c70c02 0x24fc0a5840712ff))))) (q (q (q (w 0x139c12b80750cc2 0x1d627f827907ca 0xe1c3bd80a90f75 0x89c03d86790cb2) (w 0x2606452885b0452 0x183c2a184750811 0x177c100856309ae 0xe1c3dd87a10152)) (q (w 0x150a3d0c4ff04f2 0x6ac4c1c1ff09ae 0x8fc49589858352 0x47c32f86750482) (q (w 0xf7a3d0c7a10cb2 0xdcc1d3863b0242 0xc5c19982e105de 0x171c2ee85ed052e) (w 0x1834308856d0ace 0x11d448343df85fe 0x1e8433c83df0812 0x59c4c0866103c2)))) (q (q (w 0x9e41a3813702ba 0x19ac27f83c90f6a 0x14141b18669129e 0x7fc0d4882882bb) (w 0x135c28c8241047e 0x11d42a3854307b2 0x60a414c6750cbe 0x48412081a9038a)) (q (w 0x7640b680570c76 0x15b410082030b3e 0x102403b860d0152 0xd1c33a865f1052) (q (w 0x18ea0b3c4ff04f2 0x171c14b82ef1276 0x2a419c85e90ada 0x58c33a865f0406) (w 0x13ac40d41638296 0x59c03b815d0152 0x10e433b882902c6 0x25e420e80750cde)))))) (q (q (q (q (w 0xf243da8279068e 0x253c33582ff09fe 0x25f428283630cd2 0x25e6447853092fb) (w 0x1822302c5650c09 0x20441f645658ad2 0x25f60c9897c80eb 0xf82414c4510a6d)) (q (w 0x1a540c143e1874e 0x1a5611f822d043a 0x1832308c5670c21 0x25f4338460d80f2) (w 0x9cc20d497d8326 0x126c149814b08ea 0xa4e02b82ef02da 0x1e62a1840f03fd))) (q (q (w 0x14140b1c4cb09a2 0x16ec18d41678a0e 0x10440fe431b8bc6 0x2a40fe44118686) (w 0x159c30340778296 0x206e219887082bb 0x9022b6c4350a0d 0x89c0fc493b8352)) (q (w 0x4dc1c3807b0cb2 0x178c1f983130632 0x17342b485670c12 0x15c17782990b9e) (q (w 0x197c22989410c76 0x139c12b82ff0cea 0x14e426b81f49283 0xc4c18c837300f6) (w 0x135c41483f28b9f 0x7e60fc81f5026e 0xf6c23781910475 0x20a629b8539058e))))) (q (q (q (w 0x63429e83db0475 0xac1f9814708a2 0x20a426b81f3026e 0x17942b4860903f2) (w 0x250433c82290b9e 0xbfc337825709ce 0x107421986770cd2 0xd1c1b187b50cd6)) (q (w 0x14144a7850312ae 0x19d432f83c909e6 0x19d428888289283 0xc6c4a886589053) (q (w 0x114c1f986070ace 0x139c09e88290cf2 0x19dc334866f04ae 0xd8c3da841d0866) (w 0xf24282850312ae 0x1062414c9410cc2 0x5b414a814b04e6 0x15c2b385a50b9a)))) (q (q (w 0x48432c863b0636 0x10bc12b823f023e 0x58c28383470f6a 0x19e43378669027a) (w 0x137c27684ef09e2 0x19841e48829099a 0xf642a248299282 0x17362de81ec8b4b)) (q (w 0x17944358569098a 0x23c2b383130c0e 0x4f412b831b070e 0x9040e1892a8637) (q (w 0xbfc2d2831b0cb2 0x19e433786690cd6 0x13c41a3835f0f6a 0x132c26f84ed09de) (w 0x197c1e489570ada 0x7fa2d2c20d0cea 0x1964495856782aa 0x1ed433582ff0636))))))))) (q (q (q (q (q (q (q (w 0x19a4283834706be 0x13c40b186790cde 0x134426f84ed09de 0x198433a865f0792) (w 0x58e414820d1282 0x7fc31d84d90525 0x7042d085c90c3e 0x904495856302aa)) (q (w 0xfcc32c8603023e 0x19d432f84530636 0x95c09e84e7041a 0x7342b485cc8c07) (w 0x55418c81ff0bca 0x87432c8183011e 0x180c33c822d045e 0x19bc273813d04ae))) (q (q (w 0x1074219866905fe 0xd1c1b187b50cd6 0x58c282894f0a06 0x20a410685a50cee) (w 0x197c33a89410cc2 0x25f60c983c912fa 0x7fa4a0c3d90481 0x94c1f8497592ea)) (q (w 0x169622585429053 0x1d1a0b1c4610a6d 0x1cba301c73905fe 0x17a22f2c74d04f2) (q (w 0x1e8c25049239246 0xbbc14c47a38a52 0x1736164805e8bd3 0xff22afc55f000d) (w 0x15c14c42938322 0x21ae49d81fe8c0f 0x90220cc15703f9 0x9e420445cf8366))))) (q (q (q (w 0x13ec0a181f68813 0x26060d781fe83f3 0x1e8628881e18a86 0x8ce11982210306) (w 0x7da110c3e50809 0xee41a048dd91ba 0x80c0d680fc87bf 0x6b60d4820281fb)) (q (w 0x13fc13c83e5080d 0x26260ca853c930f 0x8f24c5c04503fd 0x6f433b498d8432) (w 0x6cc11e498f8c76 0x74c4ba898c9323 0x8ce0e9823292eb 0x151a4c6c87d0a85))) (q (q (w 0x6f43ba4993881e 0x6f432949958cae 0x6f439f49978ed2 0x15942c549998c96) (w 0xd8c22689748acb 0x6cc27987b906be 0x25d63bd81d312fa 0x261c12b84e712fd)) (q (w 0x19c4337827907ca 0x25fe20e89570872 0x7fa226c2ef0c75 0x24fa4cdc1310266) (q (w 0x21f24bac9750262 0x8740c1493f8356 0x23c4a9499d845a 0x5fc11c499f89d6) (w 0x6ac48349a182f2 0x6b412049a3933a 0x25be17f896e835b 0x24d24d2c2790665)))))) (q (q (q (q (w 0x1ba41a584ff04f2 0xc6e10b831a926b 0x1bca4d3c3670fd1 0x140c4ab8439126a) (w 0x269c374894503ca 0x1be42c285630bbe 0x222c05881bd0196 0x47c34f86450d02)) (q (w 0x5a407f811b0242 0x177e1a689750326 0x25d433085cf0325 0x19844aa86eb0bbe) (w 0x25d64ba896312ea 0x25f40b0897f0a05 0x19a44d386670696 0x5864ba820512aa))) (q (q (w 0x13bc33c831b0cdd 0x199c1a5816109da 0x47c4c78659134e 0xbfc275897d0242) (w 0x25d410289550cd2 0x25f64be81b30482 0x19ac396c72d129d 0x25d64ba820512fa)) (q (w 0x151c2a2848710f9 0xa8442c85c292fb 0x2166229845704c6 0x170e29a84d307f9) (q (w 0x1d920b0c87d0a89 0x12a218dc73104ae 0x112c24644a98086 0xa36126828c891b) (w 0x562138c24b04e1 0x112423641598262 0x11be224846e88db 0x51a224c44908e1))))) (q (q (q (w 0x4bc0a24147825e 0x5260978148828b 0x23aa238c4f31149 0x13cc42d48eb89da) (w 0x117e220845e90b7 0x9920a8c12902a1 0x90c13142658486 0x11ee221847a84c7)) (q (w 0x11f2130c24304c1 0x11141f3447d8886 0x261e210898687cf 0x22aa3bbc4ff0eed) (q (w 0x13d42e148ab86b6 0x254e27189528b87 0x16fa0bec17d08cd 0x60418745bf89d2) (w 0x20561a48814861f 0x1dfa0c0c119047d 0x138c45d477f89c2 0x216622088589177)))) (q (q (w 0x1a4bbc4f312ed 0x153c003455b8ab6 0x155e2ab80068a9f 0xa822d5c5ab02ed) (w 0x175415045d38ba6 0x176e2ed82a08bab 0x13222ffc5ff07cd 0x18b4287462b8c56)) (q (w 0x158e2b1862a8c5b 0x162a2bcc5690af1 0x15ac2ca458b8ad2 0x15ae2b5857a8b2b) (q (w 0x174a2d5c54d0b55 0x15342ff45d38a9a 0x153e2a8854e8bff 0x16622eac5510ba9) (w 0x15642ab45998aaa 0x15c62ae85708aaf 0x156a2bbc55d0aed 0x15842ce455d8aba))))))) (q (q (q (q (q (w 0x15ce2b085728b3b 0x62154c2a90031 0x92c00c424f849e 0x1aee35d80188497) (w 0x6238ac7150031 0x94400c424d849a 0xa96152801884a3 0x62156c2ad0031)) (q (w 0x1bfc00c470f8e1e 0x1c0e38180188dff 0x6238fc71f0031 0x1c1c00c471b8e36) (w 0x1c4e38980188e0f 0x62332c6650031 0x1b9c00c470b8e16 0x191e32380188dcf))) (q (q (w 0xac200cc6850031 0x1af41584017802e 0x3600682b08d7b 0x1af2009c0130561) (w 0x49435d46db8db6 0x1c5636c87148d77 0x259a128c13504a1 0x4b42ff496789e6)) (q (w 0x1c3e368870e8bff 0x1c0a37fc6c10dfd 0x1b8c38f47038d8a 0x1b7e36f871a8e3f) (q (w 0x1c4a383c6c90e0d 0x197c33247138daa 0x1c2e366870a8ccb 0x191a373c6b90dcd) (w 0x19fc00c46438c86 0x218e43182028033 0x79242cc24310b1 0x4f4493497792ee))))) (q (q (q (w 0x191e09e83f2924f 0x1c6e09e880503cd 0x4ec0e881cf1095 0x1c6a35ec1ef03d2) (w 0x1c6e27485810f02 0x22b4302892503cd 0x114c29586390c66 0xac6272813d085a)) (q (w 0x11bc0ccc1990a71 0xcac16284d50d0b 0xe4419184f7064a 0x62415c85d88647) (w 0xb161f783f10882 0x158637482790de5 0x154a2adc5110a89 0xcdc19d830704f6))) (q (q (w 0x1a1634285348ab3 0xbc40b986210941 0x63c49f462180a6 0x90411f85450a8e) (w 0x18860de8620927f 0x16ec2aac15d07dd 0x79c2a6c4bd0aa3 0x4f4274842d0562)) (q (w 0x704120457b88a6 0x268c1204569933a 0x15a411f49a3847e 0xac4260857a8ad3) (q (w 0x21ce1ad88728563 0x7ca315c48b120d 0xc3e18781d50056 0x1e3c1f784bd0a51) (w 0x2122287c4e10f02 0xc52181c3030602 0xbac14c4301810e 0xdfc043831c9093)))))) (q (q (q (q (w 0xf9e47383148993 0xdfc04382a181a6 0x22c6458829882ef 0xc0a003c19508dd) (w 0x6c15d82cd0096 0xf441ea80d3062a 0x43c043895301ce 0x1f8c2fd82270d16)) (q (w 0x18cc31b858d0b2a 0x114c1be85330c72 0x139c114874f0a92 0x8343a487050d8e) (w 0x6e1d383448fc7 0x16043e9882703d1 0x14e40c88808904f 0x130445a48098a7a))) (q (q (w 0xd742824895912a 0x53c42548b589e2 0xe9c2ad484b829a 0x75418781f488cf) (w 0x7140e08182861f 0x176a4bfc23b0087 0x34a4b1c2e505d2 0xeac1e840838106)) (q (w 0x20de23a88368bbf 0x15fa313c58d0c4d 0x156a05bc0b70aae 0x11443f3457f8786) (q (w 0x177e1ba85de8327 0x24d603f80ab0199 0x14e243dc47510f5 0x189c24d49a9858e) (w 0x16412b82989357 0x12c05780d0935b 0x4b41f786ce935f 0x4dc45249b1824e))))) (q (q (q (w 0x47408b863e9367 0x1c7422983ec8c7f 0x1c7612182490e1a 0x143a4dac37d07a9) (w 0x14b24dbc45306fa 0x16ac2d949b98a1a 0x62422f41bf837e 0x9842af85c488bf)) (q (w 0xfba010c2430042 0x8944be45b3888a 0x131420349bb847a 0x30405d871e937b) (q (w 0x4a4093816e937f 0x13c04580d29383 0x23b611488ec9387 0xfb2400c4f91001) (w 0x1640b749c587ca 0x13e411488a4938f 0x272e24389069393 0x18624e6c4d70a71)))) (q (q (w 0x1866220845f0b62 0x151a15ec2bd07d9 0x16414b49cf88fe 0x16ce22085b293a3) (w 0xa5a45fc8bf0a55 0xbb414c49d385c6 0x1fc038831693ab 0x5c009870e80ff)) (q (w 0x28438f4071801a 0x2766478817293af 0x26240a349db81a6 0x262640089c90056) (q (w 0x2776184809f0651 0x5424efc4d70a89 0x11141f649e18b32 0x121442249e38882) (w 0x6543f349e58782 0x2724400802b028e 0x195a4f3c4f90452 0x3424f4c63d073a)))))))) (q (q (q (q (q (q (w 0x55420b49eb8b0e 0x27c3ff49ed8906 0x71c4be47ff844e 0x4c38349bb9376) (w 0x27be3a58017001a 0xa624f8c4fd0ffd 0xf5241fc3d3107e 0x121c2a148419082)) (q (w 0x1624470829893e7 0xfbc25e853093eb 0x13840c48185030e 0x26320c2c78f0f02) (w 0xfb24c6c1c70386 0xcf43bd49f7905e 0x3040ac49f98a0a 0x151c3bd81ff090e))) (q (q (w 0x27ee3f7843503a6 0x51a2b2c56501a5 0x27f627988a512ce 0x60c42884650a6d) (w 0x24d44e1855290a3 0x13cc4fc49af935e 0x24d6006827093f3 0x4b44e088d907e1)) (q (w 0x10d428048d9824e 0x230e21888c29387 0x5c44ffc8f101a1 0x280e050885a9403) (q (w 0x14e4228837310bd 0x1502502c5110fce 0x46449e4a0785b2 0x71c0e181829413) (w 0x2836187823d1417 0x4be099812f03e5 0x27ea2d2c44f0b49 0x3b405249fb93f2))))) (q (q (q (w 0x74c4c981fe889f 0x27ec2798503087e 0x264e2c383d293f7 0xa2c1a14a0f81a6) (w 0x27ee4fc89fa8517 0x139c1be845310bd 0x27c05080189423 0x28563c083ec9427)) (q (w 0x1b7a502c4e71409 0x285e3b780170026 0x284a50cc50b0a51 0xe3436d4a138132) (w 0xc5a50dc019049a 0x1ee250ec3d10faa 0x27ee4fd8a1f86c2 0x14124d4c9a90fcd))) (q (q (w 0x56c24c4a2186c2 0x88631183ef0442 0x1e7a0adc4d50a89 0x802511c4630732) (w 0x28960e9885b12ba 0x7d2513c23313f9 0x141210fc09f043e 0x6542384a2986ca)) (q (w 0x14441198a270a6e 0xd943dc423389e6 0x28ae119874e944f 0x30a516c3470a09) (q (w 0x3dc0228a250132 0xda44dd877b03fe 0xf240e988e90a0a 0x10f4364874b09e6) (w 0x2632512c9fb0fde 0x282432644a7894e 0x28c621e8368945f 0xbac3ff88690d15)))))) (q (q (q (q (w 0x15241e4872306d2 0x142403c47ff868e 0x13840e987ff087e 0x1ffe3a2874d08a6) (w 0x1f8c4fe892d08e1 0x1d343ff83650e66 0x1fbc4fd8745144a 0x28962798505068e)) (q (w 0x4240898a2f0d51 0x27ec364874b144a 0x27ec364874b1456 0x1dfe1be877e93f7) (w 0x254a4eac05513a9 0x116c1f6474b810e 0xcfa22dc4e104aa 0xb2c2014a2b84e6))) (q (q (w 0x186c23d42cf859e 0x90c14886fc8597 0xf943484a25848a 0x10542098416945f) (w 0x103416c828c882f 0x10d423f886e8827 0x1ffe1b287e890df 0x1f8e08982ed07a5)) (q (w 0x150a496c14b126d 0x1040324471891a 0x13c4193406585ba 0x21a627785048083) (q (w 0x26324acc1ad12b1 0x104c2a0498d88fe 0x1f0c19b4a33867e 0x128c3f347c387a2) (w 0x241c243899d047a 0x85c25f88768947 0x17d43e984eb133e 0x141251ac37d07a2))))) (q (q (q (w 0x15244db4a37905a 0x28e617884a0936f 0x21c22b9c57300b9 0x9dc2014a3b8876) (w 0x23241ea4a3d88ee 0x11845064a3f893e 0x283627c82290fce 0x290643b84bf0f85)) (q (w 0x98e2a585c104c5 0x51a433c8670a65 0x802521c1f711ba 0x10cc28149df93be) (q (w 0x1dda523c4ef148b 0x12c443b496592ca 0x6e17e801a9493 0x225a444c4e71111) (w 0xd0a44bc43307d2 0x13fc3be4a4b8612 0x74c4c5877a949b 0x293e16d848c9317)))) (q (q (w 0x30c528c03d00d9 0x3dc19e812300ca 0x294e207848c80cb 0x260a180c2570601) (w 0x56252ac1550916 0x8044c08a57808a 0xcf41004a5983fe 0x86c021888494b7)) (q (w 0x10cc1f4841694bb 0x2b4059855e94bf 0x29862eb85db0ab2 0xda2531c1910479) (q (w 0x2996281850709e2 0x299e19d87cb0805 0x25fa4a4c4ef1291 0x13c45144a69823a) (w 0x29b621d883a94d7 0x29be21d83610a01 0x24aa0c0ca5d0301 0x45c11f85470356))))))) (q (q (q (q (q (w 0x260443e4a5d910a 0x562538c5470a8a 0x7fa539c1ff081e 0xd843e24a7582b2) (w 0x25fe08c897e8f8b 0x22c645880c50639 0x277a3fec35d0ff9 0x2604539431d874e)) (q (w 0x140c2a2854709ae 0x1542f44a73905a 0x1e1c411891c818b 0x29de1b187b8923b) (w 0x15a218ec0a90639 0x8c445745698242 0x26ce10689b2915f 0x292a180c3590601))) (q (q (w 0x95c18a4a4b8182 0x107c1f7423186aa 0xc143e14a7987ca 0x14ca53dc3770752) (w 0xe0422b88730f22 0xc84016832494fb 0x43c0bb402d89e2 0xd5c1f380cc82ef)) (q (w 0xf9e043810f06fe 0x33253fc10f07a9 0x16341b84a81810a 0x2a1640681e89507) (q (w 0x2a1e04e826b0655 0x512544c80703d1 0x8bc29e4a8b832a 0x2a3e1178538951b) (w 0x2a4624283c50a8d 0x102a549c51112d9 0x22b43054a958a22 0xd0416b8342952f))))) (q (q (q (w 0x13b429c42d786ba 0x18a42da81e89533 0xc9416183269537 0x14ee144853a8587) (w 0x7d254ec54910e5 0x13bc3c64a9f89e6 0xcfc02383409543 0x2a8e21b8502808f)) (q (w 0x2a962a184d3082d 0x10ac14888d50e39 0x1c7612182450e1a 0x11a553c05501a1) (q (w 0x11843ce4aa989aa 0x13d40b1479d89ea 0x1186184833e82c7 0x1ddc21287891449) (w 0x91c37e82eb069e 0x239e47380ce9557 0xf4214fc269053d 0x272c4ce4269875e)))) (q (q (w 0xfec54583f8955b 0x1c6e106871a9517 0x2abe1c884f70641 0x1f9a558c4cf0fc1) (w 0x168c0fe4ab394c6 0x1d1427f875c8b47 0x3400b8702956b 0xa5239ec73d0026)) (q (w 0x57e4c3827902be 0x13c40e9809f03ed 0x28f62128a3c956f 0x1992463c37d118d) (q (w 0x19d40068013002e 0xbcc17a80128ceb 0x1dbc0068a169573 0x2a060808a808edf) (w 0x6c60d882df0919 0xf3216fc4d710d5 0x253c3654a178be6 0x2ec35d81f913f6)))))) (q (q (q (q (w 0x74c27986c70182 0x261c3e5833a9577 0x1cc35d4abd84f2 0x1efa55fc96703ea) (w 0x8a44b34ac1868e 0x1dec4c580730d76 0xb840364ac39002 0x1644ff89c0958b)) (q (w 0x2b1e07b82409383 0x6a4022895d14e6 0x216c09286d70432 0x270435f495d865a) (w 0x1e124e0c41d0876 0x140a564c05904f2 0x2e434d81011382 0x2aec4ae81430d76))) (q (q (w 0x89c33e80450152 0x2aee279885b145a 0x2706092833d14e1 0x1524420c2eb1081) (w 0x1afc36e805904f2 0x1b1c4ae843b0872 0x1fbc282841d1382 0x25d4365810f0706)) (q (w 0x13cc0e98a2d1576 0x19f41128ac30dc2 0x8640aa86d3044e 0x29ca55dc1250dae) (q (w 0x138c27f896f074e 0x27042824a73870e 0x1b0c5168a730d8e 0x1ec03986bb0142) (w 0x19f40aa86d31576 0x4941138219044a 0x1b8427981d30dae 0x2afc02280a91586))))) (q (q (q (w 0x7fc27981d3008a 0x2afe32e877b03a6 0x4a427f8279080d 0x114c1f74ac3825a) (w 0x1aee12b83f09577 0x1972539c12d024e 0x49c094816f00a6 0x1b5c09285690c82)) (q (w 0xe9c19b49c192ea 0x14c069495d8f0e 0x2b361b385009597 0x21d23bfc5490efd) (q (w 0x114c4d8487586fa 0x4340694acf8d9e 0x2b4e029864095a3 0xebc02a89eb0fc5) (w 0x47434d86410162 0x8fc1a980ff022e 0x10e436e469b841a 0x1a6c29185491362)))) (q (q (w 0xd8c3658503083a 0x79c042867d0f7a 0x1e042c0812703d6 0x4ac55f86b709ca) (w 0x114c36e469b89e2 0x1a6a291c6cf1362 0x1a6e55f86b7040a 0x107421e843b0a45)) (q (w 0x139434d86bf1076 0x1a6e3c08abf0d6e 0x2afc35b84e5159d 0x197434d86c2959f) (q (w 0x49c09489c68d37 0x9a60848268938f 0x1b0a291c4330da5 0x8144e3485d90ba) (w 0x1afa320cabf0d6e 0x168432e86411452 0x1a6e36184f10d36 0x1a6e34d841d10b9)))))))))) (q (q (q (q (q (q (q (q (w 0xfa442ec47f082d 0x10c421486dd0da6 0x23bc10289c7083a 0x27ae55f86b70b76) (w 0x27ac3f1c2051205 0x27ae32e8abf0d6e 0xc5c1be8acd0d95 0x81448185bd103a)) (q (w 0x13bc4f586bf0876 0x1adc04682ff09ca 0x1a6c32e834d157e 0x1b4c266885c93d7) (w 0x1b7420e84230a02 0x15ec4d886bf06ce 0x148428f82570d96 0xc5c18c837d0a3a))) (q (q (w 0x16f4314815d103a 0x81448185b50b76 0x234272812d0256 0x27ac3678abf0d6e) (w 0x1a6c17f865d069a 0x207e106881e8d37 0xebc1d480b50c59 0x5d60ba80050006)) (q (w 0xd9c32e86410d7d 0x23bc40e88650d96 0x23c0f685bb0b7a 0x4ac106822f0cfa) (q (w 0x1adc27582ff024e 0x1620e87bf157e 0x197455f82050d6d 0x2b0c29189b08007) (w 0x158c314860f0c02 0x13ac17f812d0256 0x18a620e8abf0d6e 0xce419981750d95))))) (q (q (q (w 0x16a42f789c1138e 0x9e456186150c26 0x1a6c37084330da6 0x222230ac41d05fe) (w 0x185436789b11022 0x1adc27582ff0c52 0x240a314c41d157e 0x10ec32e89b1152e)) (q (w 0x1adc27586290d7e 0x1144001841d157e 0x144429c853706e6 0x1b842768503000a) (w 0xe5c29c40058d36 0x141a6865c8007 0x18a61ce867c800b 0x1436184f70a05))) (q (q (w 0xca24d8c69b0dc2 0x18a429e490389aa 0x79c2288085041a 0x1b3c27483ef03d6) (w 0x208c56186d30866 0x16842cf85810f02 0x1efc1b286bf138e 0x1adc09681270256)) (q (w 0x1b0c34d86e1157e 0x19744d8841d000a 0x2afc35b865d040a 0x1f9c52a899c9363) (q (w 0x11ba002c6d7024a 0x26a4219869b8322 0x26740028503047a 0x49428884ed0f9a) (w 0x13fc3698a550dae 0x190432e40059362 0x2b3c35f860b0b52 0x140c20e8433086e)))))) (q (q (q (q (w 0x1b844d884ff0da6 0x2b4c32e4641800a 0x8fc0d9811d02da 0x267c33e892b047a) (w 0x182c30485a9103a 0x141c1a3842d159e 0x13bc03c86c30d9e 0x190426584d109e2)) (q (w 0x49c36b81250252 0x295425c8abf0d6e 0x1b844d884ff0da6 0x21bc36e4005800a) (w 0x26c427f86d3000a 0x217621a885c9363 0x2362539c42f14e5 0x95c217820500b2))) (q (q (w 0xd84367865d0d7e 0x1b1c281850709de 0x2afc35b84eb1362 0x2afc3f186b691b3) (w 0x182c45687e38cba 0x10f436786bf14e6 0x1adc27588d90872 0x22d436148d9957e)) (q (w 0x23664d886c711b2 0x29ce4d888b50d8d 0x271a369c37d1129 0x197435f82050862) (q (w 0x1b1c55f86b706c2 0x23bc46c86dd1362 0x10b456749b18b76 0x13bc27686cf0dc2) (w 0x16ec0ae88d90dba 0x23644d8850491b3 0x29cc3f186c291b3 0x8340c948d991b2))))) (q (q (q (w 0x92612485fe8327 0xb5a4eec4fd13b9 0x13ec45742d78612 0x5de1ab8176915f) (w 0x2752323c4e90c8d 0x14444d449d586b6 0x1dfe1aa877e9353 0x26b2413c4eb104d)) (q (w 0x139c42f49ad885e 0x87e27e821e90bf 0x249a48ec4ff1239 0x43c264492789d2) (q (w 0x214627c88508993 0x256245fc4e1117d 0x152453e4959823e 0x1961ec806494fb) (w 0x13224d6c3591359 0x13b450244c986ae 0x24007844e940b 0x4f427483f0889f)))) (q (q (w 0x211c33345ff87ca 0x4fc0f5484792e2 0x98e46c826294e7 0xc5c406c80d03dd) (w 0x14d429b8373041a 0x1b0e21e87ee8fc7 0x23840ae815f07e1 0x22242ee85e31046)) (q (w 0x139c1f2834b05fe 0xc1c056833882bf 0x26c627f827906a6 0x13a40f58a9707e1) (q (w 0x3343cb877c8dbb 0x14b444789528d9f 0x254e27184c1098e 0x1b861f282790805) (w 0x1372038c76100e1 0x1bc01047618a22 0x1be46c80d301a2 0x2b3e27f82790671))))))) (q (q (q (q (q (w 0x12c412a845507d9 0x112c4af44558986 0xbb4397444b8836 0x69424f495f85e2) (w 0x1e0449346c78342 0x2c41d98336957f 0xf4c15a83d08767 0x35646c80d4856b)) (q (w 0x212a35ec8d90d79 0x2364162484b91b2 0x152e46c854a858b 0x153a2abc8d90aad) (w 0x2364181454f91b2 0x157e46c855e8607 0x15722a9c8d90aa5 0x23642d7455d91b2))) (q (q (w 0x16c646c85b08b5f 0x16aa2d6c8d90b59 0x23642ac45ab91b2 0x2de46c80b68ab3) (w 0x6fa2ecc8d90bb1 0x23644d741bf91b2 0x8646c8020935f 0x298230cc8d90c31)) (q (w 0xdb41e348d991b2 0x1ade21e884e94c3 0x1976334835d0cd5 0x1f12438c43910e1) (q (w 0x22d439b46bf89e2 0x1645a873e938f 0x7aa2b7c54b0add 0xbac24f44b9827a) (w 0xea41ba8a1c824f 0x34009870a86eb 0x176a3abc757002e 0xe3c33a46d78abe))))) (q (q (q (w 0xb6c33a4125873e 0xb1c483855b06da 0x8a427c87e70f82 0x19dc22686668253) (w 0x19060428688889b 0x1304459467d811a 0xea42eb49299252 0x4f43bf4ad3875a)) (q (w 0xa644408172825b 0x4ae09e81729103 0x34255fc581157d 0x234067459f820e) (w 0x18a62c680ce9587 0x1762537c4ef14dd 0x2f453a461588b2 0x7fc52b82009023))) (q (q (w 0x262c0e98a748c27 0x270641a81e68bdf 0xca22b1c3070ac5 0x74442548299052) (w 0x95c2ff46cb839e 0x259613c896482eb 0x14a202dc56f00b5 0x25922b7c50b06f2)) (q (w 0xa324b2c7871046 0x11e42ec40498092 0x57e214815e8a47 0x9022aec55d0b35) (q (w 0x1814110462d81fe 0x18bc31986351046 0x464120462f87ca 0xfb446a82908443) (w 0x14a4447888887db 0x4f427481e6911f 0xf9409e8aba9113 0x4741204abb89ca)))))) (q (q (q (q (w 0x2d603e86d691ab 0x209a0f3c1cf03cd 0x101a4f5c08d04ae 0x2e406d43199096) (w 0xf5206dc30d03b6 0x14761738299056e 0x258a2bdc0590531 0x14061e883d306ee)) (q (w 0x2b3605680b30abd 0x14aa56ac04f0aa5 0x23d2295c50d0422 0x12f420248f58706) (w 0x2b6617583cc95af 0x154a3e8c2570fa1 0x2cc0674adb8122 0xa0c19c4add8096))) (q (q (w 0xc4a56fcacd0abe 0x262215ec25d057a 0x6840a84ae18452 0x292571c16f02e6) (w 0x2b9640089c90056 0x7fa573c05302e5 0xec0b7415782ae 0x2bae24b876c95d3)) (q (w 0x2bb608b811f0d55 0x1eda577c4d703f9 0x1f3437c4af1845e 0x1984094867895e7) (q (w 0x1bc43ce86f88253 0x5342ec479d8df6 0x27842d64af584fe 0x2bde2cb8ae293c3) (w 0x126a57cc1b50b59 0x126e0db8171034a 0x2a563a88a950d59 0x14442a28a4f120d))))) (q (q (q (w 0x6ec0db85ac949f 0xe141bc85d695f7 0x2be60dc8af895fb 0x6e63a883970d1d) (w 0x293c57fc1af0405 0x16c0b74b01920e 0x154c2d68af90342 0x8440f3405b8cc6)) (q (w 0x212c02d816a83cf 0x16740a8416b8cc6 0x167613a82790bb6 0x14a202dc11f1005) (q (w 0x2bcc3794b038982 0x2ba601a8ae895e7 0xce401c803302dd 0x212c2024ae995d2) (w 0x1fe63fc840a8073 0x84e09c821303dd 0xce3ad89c90ddd 0x51201ac4d307f1)))) (q (q (w 0x16940c14b0588d6 0x218e2d288628307 0x88a239c5a508e5 0x169442642238b4a) (w 0x8662d28218909b 0x23a2495c5a51255 0x16944ce48e98b4a 0x24f62d2893c933b)) (q (w 0x2022006c5a50019 0x169402148098b4a 0x4e2d280128087 0x214200bc5a5002d) (q (w 0x169449a48518b4a 0x87e2d2821e926b 0x128a506c5a51419 0x169450444a38b4a) (w 0x282e2d28a0a9413 0x2562119c5a50465 0x169434a49598b4a 0x268e2d289a28d2b)))))))) (q (q (q (q (q (q (w 0x25fa4bdc5a512f5 0x16940c0497f8b4a 0x29762d28a5c8303 0x29a22b4c5a50ad1) (w 0x169455c4a698b4a 0x16962d28aac9573 0x74c556c86b0c25 0x2c2600686e6960f)) (q (w 0x1a5a422c4891089 0x45c31e4489822e 0x46c33d4b0b8232 0x2c22576caed0d1a) (w 0x1a7a584c0170026 0xf941f74b0d94ba 0x19b404686ee961f 0x2c4e1f283f09623))) (q (q (w 0x2c5633b808d0df1 0x222c32c808f0cc1 0x11f630e847c962f 0x2a0230ec45307e5) (w 0x266c4d14b198162 0x2c763bd86fa9637 0x156c48382db078d 0x5c0098018963f)) (q (w 0x11e424f4b21801a 0x2c96400875a9647 0x8fa593c99d047d 0x2cae08f8b299256) (q (w 0x25e2596c11f12f5 0x25e64cf8387042e 0x60a597c8c9093d 0x11bc3f9446b88d6) (w 0x1f2c3704b319352 0xfb622983ec8f97 0x1efa314c6290be1 0xdf447f4b3386d2))))) (q (q (q (w 0x4243e14b3589c6 0x185622b8614966f 0x2cda03ac0750625 0x27d40684b37875e) (w 0x2ce6470829693eb 0x1d259dc3690a09 0x121c239407584ae 0x176a239c92b0456)) (q (w 0x9ec36b4b3d959a 0x2d0625a8876967f 0x332467c5c9119d 0x1f2c3bb4b4391a2) (w 0x25a64b4824c8f97 0x2d161a4834d0cd9 0x2d1e1c283790bb1 0x246617589190eed))) (q (q (w 0x1dde08982f107a9 0x1f5618b87d50799 0x19625a4c10111fd 0x25042824b4b870e) (w 0xa0c13f86d69283 0x99c01a85348daf 0x1e6a133c4f508d2 0x29544ce4035855e)) (q (w 0x2d3e1118538969b 0xf4a422c3c51089 0x99a464c4971192 0xefc1e28675024a) (q (w 0x13ac54441258ab6 0x99e40186589513 0x2d463a98a450ea1 0x19c25a9c1b302e5) (w 0x22025aac6671546 0x15a4423898f089a 0xda409e825712ea 0x10cc21a84370cde)))))) (q (q (q (q (w 0x197c188867116aa 0x220627685030f7e 0x181a226c0570bd1 0x10e43ae460785da) (w 0x1a5421f4b57886a 0x2a24262840296b3 0x17c42f688ad0c22 0x19bc0928b1e8bdb)) (q (w 0xe3c28880030fae 0x199c276822f0f6e 0xbc41d783ce824b 0x17ec31d865b01fe) (w 0x182453488850476 0x2cc41f7817b0322 0x2d5421e83e50cee 0x4941f5813d109e))) (q (q (w 0x197c275832d0cce 0x1edc1b987e708a2 0x2c5c11780030cda 0x49628884ed03ba) (w 0x5ee48382db0a89 0xc092828f1665 0xcb41888b17045e 0xe28881dd09da)) (q (w 0x21941b98af10cb1 0x782092c4eb062e 0x8344ce81ed039a 0x57453c84510fce) (q (w 0x19dc2f385e3115a 0x1f5c21e8125027a 0x14144278b550f6a 0x13ac27682ff0cce) (w 0x22023ebc5110cbe 0x17b41994881865a 0x156c23a83a707b2 0x220427f82790a86))))) (q (q (q (w 0xa3c282836912ea 0xc4428880030fae 0xe27682ff065a 0x5ea3ebc0571151) (w 0x298c237417b8a22 0xc28d812888df 0x25341ed89888007 0x44c44f41298452)) (q (w 0x2c408486ce913f 0x17b621b884e9103 0x200a565c1131595 0x122635986970912) (q (w 0x194435681810d1d 0x1cc0fe46d18da2 0x5e405281fd82b2 0x259c4c480ed089e) (w 0x74c400894d13fa 0x18a43be444f8452 0x5cc2cc8afa8c53 0x1b042b4459995c6)))) (q (q (w 0x7ba4b8c05912e2 0x3fc456823f041a 0x2343be86cf0be2 0x90410e80428efb) (w 0x33a10ec119047e 0x266c59349d993b2 0x24cc3f786ee964f 0xd9c3df46cf886e)) (q (w 0x1b3c21d844e824b 0x140c28286ef06d2 0x57449346cf89da 0x7862f385e3115a) (q (w 0x6460ff889b0c25 0x11ba440c3af1101 0x11be29c8537058e 0x5744328a2f07dd) (w 0x7bc22885bb03c2 0x1f8e275813d0fc6 0x1ab44d180f715fd 0x241c440899b133a))))))) (q (q (q (q (q (w 0x8bc3f18ab50ab6 0x10dc288846f041a 0x14142818369087a 0x13b417f832d0622) (w 0xc102808d0792 0x1af610986bc88df 0x140c3f1c43b06d1 0xc442378ab58a0a)) (q (w 0x11be1e484ed065a 0xabc37884e712dd 0x28be0bd8b089103 0xdb458f81170745) (w 0x156c4d487b71346 0x10ec22784ed0d72 0x140c2828369086e 0x24dc440444f89da))) (q (q (w 0x267448384ff035e 0x222c379851106fe 0x8bc11486810d72 0xda421d8437089e) (w 0xcb418885050a06 0x11bc1e4800309da 0x2a5458c81b888df 0xc5c2f381e10b1a)) (q (w 0x1f9c3db845106e6 0x1f9e04684eb05fe 0x2a427f813d0ef9 0xf6410187530ea2) (q (w 0x26744d18a55035e 0x156c48383a71336 0x1f9e27687e70a0a 0xdb40bd83d70ead) (w 0x26a43db855b0a0a 0xf6458d43d789da 0x140c21d8b3b0ab6 0xc4410287e70a0a))))) (q (q (q (w 0x11bc00184ed065a 0x1f9e251843e8007 0x156c35c83d91345 0x141436783d70452) (w 0x11bc276832d0622 0x207c49340038006 0x10cc3f7481f83de 0x11be0d7848c924f)) (q (w 0xe001841d109d 0xfea367c8d1019d 0xfe627a83f9160a 0x128a582c5f50799) (q (w 0x12321fdc19109a2 0x1e842f743d78356 0xdbc10545ef83a6 0x3400986fe86df) (w 0x23440f7420b802e 0x120436d81829677 0x144c28a84170906 0x120e231846509a6)))) (q (q (w 0xc62587c423161d 0x78218cc1d1039e 0x5ec33a4481885a 0x26a627689a88efb) (w 0x213a54ac4ed0f6d 0x145423541b98876 0x113e21f850288d7 0x88c29c846b0a79)) (q (w 0x269627f89a48447 0x148a235c14b0581 0xedc2ad452388ee 0x17fe21185fe9103) (q (w 0xc0a22ac42b08a9 0x62430c4303848e 0x9a61a882688313 0x29ca1d9c3050765) (w 0x13fc3704a7389d2 0x98e12182628dc3 0x245a0bac42f02e9 0x107c55d491789ca)))))) (q (q (q (q (w 0x1876270861c9577 0x2cc248ac4e11229 0x10c42264b3189da 0x120e21a8482889b) (w 0x231a111c4f50445 0xe1c4a948c789c6 0x259627f896492a7 0x27aa494c34b1251)) (q (w 0x13944bc49eb86b2 0x1856220861492f3 0x148a36bc2450dad 0x13fc53345238886) (w 0x204e273881294cf 0xaf21bac30506e9 0xd3c48c42bd89ce 0x2cd61ab8b349233))) (q (q (w 0x18ba59bc351166d 0x9ec2ce462f884e 0x2b7e27f8ade8b3b 0x236257ac24515e9) (w 0x108437048d986a6 0x57e12b815e8dc3 0x2cda1bac34906e9 0x9142ce4b378162)) (q (w 0x11ce11784728b3b 0x35a30cc4ed1265 0xe5c4c440d784ae 0x3c0fe4235846a) (q (w 0x7d44fe80a502f2 0x14f24fec1d312ce 0x232c1e9453d87ea 0x7f60a589649197) (w 0x1da249bc32d1665 0xa163c4310852 0x1a6c11d40039582 0x1b5c203469b8a6e))))) (q (q (q (w 0x2a2609d81ea8c23 0x7c25adc4d910d5 0x235c3334195832a 0x2d762c68aa691af) (w 0x2d7e30c88390e69 0x24225b0c42f0de1 0x1d443778059027a 0x16043c0881e9213)) (q (w 0x1e64066481f827a 0x2b45a181ea8f33 0x2b43cc4b6383a2 0x144c3424307860e) (q (w 0x1e6623383d28a27 0x20e2597cb2f07a5 0xdcc4394b65886e 0x16142c6881f0bfa) (w 0x15725b3c05901a6 0x212457180ad04b6 0x16842e48add019e 0x157602c83510b0a)))) (q (q (w 0x14740e781a10311 0x23842fe81eb1216 0x16342c08abf11de 0x34c4ed85850b12) (w 0x2da609e84e900b2 0x2da4084810f0911 0x2da628d872f0ec6 0xe2c1cc817b0415)) (q (w 0x2c410e86a48913 0x161456580cd0c92 0xd443608489103e 0x1e625b3c35116ce) (q (w 0xbac069858d0bfa 0xd445b3872700b2 0x2d9e1e4832d1666 0x1b04352821d0c91) (w 0x19fc10e867a8f33 0x27a628d839d13d2 0x207c2e48a250ab9 0x4f43cc82eb13d2))))))))) (q (q (q (q (q (q (q (w 0x43c59983510da2 0x2da45b381090226 0x10741a883c9065a 0x1a7c10e864496d3) (w 0x283c5b3c1090226 0x1be402c82eb08ce 0x10d45b486b90dd2 0xd441ff85ed109e)) (q (w 0x49c0d3806096d3 0x15d432281bd00ce 0x2b434f8553043a 0x15ac31180cb0162) (w 0x17f42fc825b0b1a 0xf4c41f827b04ea 0x1ae437283511086 0x2d9c1758059085a))) (q (q (w 0x1ae423387bf0f62 0x2da41028af30de2 0x2d7a5b4c3ff0006 0x1cfa5afc4ed086e) (w 0x15a2579c75912aa 0x25c44ed89990d8a 0x2d9e39b8735027a 0x1e1c4778ae90b31)) (q (w 0x131c0e785830b12 0x16448480d30976 0x1d5439284e9027a 0xd1c5b389550ea2) (q (w 0x15a25b3c0030a0a 0x2426086864b1336 0x207c11d85a116a5 0x24243448397045e) (w 0x1cdc39a813d12e2 0x874355490981fe 0x1b3408681010c9e 0xe5c401868c872f))))) (q (q (q (w 0x2d9c07f890912aa 0x1bba579c00315e6 0x2bca5b3c6eb12aa 0x107421a8b67040a) (w 0xffc5b48b5f0a06 0x13b4522800309da 0x2afc0c981ee96d3 0xf4c2fe85f5115a)) (q (w 0x44432c4193827a 0x87411f863b045e 0x99a5afc0ff0cbe 0x3fc5af865b020a) (w 0x1842bb859a96bf 0xdc0d182d102a2 0x263c03387d702da 0x196c10e863b108e))) (q (q (w 0x19dc17584310cbe 0xe7454647d796be 0xe2c1cc877c951b 0x1ea400186690efb) (w 0xc28d84a108a2 0x119c1e985f90c46 0x15c42d747a985d6 0x38c072805d041e)) (q (w 0xdcc1ce865901aa 0x1eda06ac6730cc6 0x95406a80e3969a 0x210c41f827504b6) (q (w 0x5a40db81bb037a 0x15ac2e587d70f52 0x17f42fb85a90b2a 0x119c5af819307a6) (w 0xbac219866f027a 0xd1c1b2866d0862 0x25545aa85030cee 0x197c33487cd0a0a)))))) (q (q (q (q (w 0x13b41ff8b690cc2 0xbac5074b698006 0x11442e14a0f80b2 0x276c2508253026e) (w 0x1640de82ef089a 0x16444145c38862 0x14440cc879e9107 0x5540c1419989ee)) (q (w 0xe241ca873c96ab 0x120e24185388713 0x2c8259ccb390b11 0x20121cac38b0732) (w 0x201609f8a7304b6 0x156418284550bad 0x73c0f44559866e 0xe2c1cc8a2e88ab))) (q (q (w 0x12e627484b8945f 0xe2241dc4371075 0x2d7e36280e302f6 0x38a0c9c36d0e79) (w 0x19a427b865f0efa 0xe745a7465f8006 0x5c1254b4f89ee 0x9bc13686db0026)) (q (w 0xa5c12a8b3e84db 0x9ec19a42998532 0x153c57b404d809a 0x136059804c95ef) (q (w 0xc8e1b1881b0645 0x230c397842d0e4d 0x2cfe08e823e9187 0x140c21b805b1665) (w 0x2a32599c68909da 0x13b41ce822f0906 0xd8c4e18322951b 0x18ac5a7448389da))))) (q (q (q (w 0x2a0c2fe4b4f8a22 0x2d344d44a8387a6 0x205c042867f1642 0x19fe2ad817b077e) (w 0x1df634686cd169d 0x164175899301a1 0x15ae0588109075e 0x205c34b867b0d0e)) (q (w 0x19fc3be87cd010a 0x1ec2418085040a 0xf1a33fc4ed16ca 0x2da23bec2a3054e) (q (w 0xcb4599467f8cfe 0x19fc0018b69010a 0x186419187208cff 0xd441a989c30f8e) (w 0xc276867f068e 0x19fe5b4807b07fe 0x38a4e1c3991611 0x10ac24b47c78d72)))) (q (q (w 0x17e423486230de2 0xefc23a83d31612 0x11440b08907074e 0x1ae428d87ad0332) (w 0xe2c4e1416185d6 0x1be4340810f02c2 0x21143e6862b169e 0x2d965b286e90d72)) (q (w 0xcb43e3838b163d 0x1bbc3fa835116ca 0x1ec00186eb0906 0x1aa5b4c67f16d2) (q (w 0x24a014c029004a 0x15f6331854b0afa 0x5c25b4cb690cbd 0x136c0ff465f837a) (w 0x5cc41a81ee8127 0x1ae1068888906b 0xcdc3cd84b103d1 0x16142c185810f0e))))))) (q (q (q (q (q (w 0x96496833a866f 0x120e4b280770675 0x1ca219bc3370199 0x20a23fac65305da) (w 0x1612414c2fd0986 0x26ac44f4b65903e 0x13724d5c2f1037a 0x4cc09a86db0616)) (q (w 0xe2c1e3897c8267 0x16943f987b708ca 0x288c28884f70266 0x11961e4832d02f6) (w 0x1b209ac2790669 0x256c061803d00be 0x7fc101812303b6 0x1f1e2ad877d1346))) (q (q (w 0x6bc0d58a6d05f6 0x6643428a4f0362 0x1df41c5813301c6 0x156c2a18b1f02f6) (w 0x14441e484f7065a 0xd943df4133902e 0x211655f85848333 0x12b2099c4650265)) (q (w 0xcde19b80cd0976 0x2a441df86db0945 0x4cc51184f70ab6 0xd94071843e9447) (q (w 0x13dc3df884f1336 0x93c051832881c7 0x1b6c00b800d0026 0x12b627b846904da) (w 0x5ec40b879f01c6 0x22da3cfc55b077e 0xf3c2fe858d040a 0x1041b2820b05d6))))) (q (q (q (w 0x43c051824b049e 0x340098675010a 0xe543b786db002e 0x205c3cf83730732) (w 0x156c1df83a702f6 0x268c07b82028f3f 0xe560d789a38ab6 0x1ae458489a9133a)) (q (w 0x150c0bd83bf0f3e 0x4cc3cfc5110ab6 0x1e7a560ca231582 0x12e2099c1331446) (w 0x2a060428a8111a2 0x8040a580a91579 0x1e1c3cd4abd83fe 0x2c6405885831502))) (q (q (w 0x14e426b81909633 0x2a361ce8a8d045e 0x2140878b430971 0x2ce659c80d29687) (w 0x18364c3860d1215 0x2a3a59dcb3b01a5 0xa5a547c4f7073a 0xd944b048e391c6)) (q (w 0x8a40978a0c92c3 0xfd421f412f89ee 0x1fcc18f836503e2 0x8a43e087ef0f7e) (q (w 0x2cc418f819487eb 0xfd421987bf0fe6 0x2b0411487c10fde 0x7c400385369583) (w 0x26241cc831f0a22 0x262627b85050452 0x2b0218fc31f0a79 0x16941fd4a239446)))))) (q (q (q (q (w 0x2b06129864687f7 0xcea29eca9703dd 0x12c4414400791ee 0xe2c1cc87569053) (w 0x1cc05144b182f6 0x1edc2d286848a6f 0x13dc36687c18a22 0xe5448343f59446)) (q (w 0x1edc58f899d072b 0x288c36684f7065a 0x288c25883f5054e 0x1aaa1fac9490963) (w 0x193c48e821d0162 0x23844e882ef0926 0xd4c36685830b12 0xe5c069449384f2))) (q (q (w 0x135c0ff4397810a 0x8bc54782231136 0x2d4424983970d1a 0x1641a986cd09ee) (w 0xfd43ac866d040a 0x1bbc39284b107d6 0x124c1cb42239446 0x88c1ce868d16a2)) (q (w 0x19b41a98059040a 0xfac39284f70dde 0x288c1fa87590962 0xcc18f87ee87eb) (q (w 0x7741148505164a 0x12c427b851b07ea 0x10bc258c1991446 0x10c44a4875887eb) (w 0x12c451183f50ea2 0xfd441c872487eb 0x288c27b84b1083a 0x109c3944a2392aa))))) (q (q (q (w 0x21b2163c2c70e5e 0x26a40c944b188ea 0x16942ad817b0f6e 0xc0c9c4ed0d8a) (w 0x298c59843f59446 0x213c21f8b4d0fe6 0xc51186c507ea 0x1fce2638ace87eb)) (q (w 0x299a531c40b0d4d 0x24da41cc475074e 0x1c5c57249379446 0x11a439e47179002) (q (w 0x156c1c483b70a6a 0x6ac4a0438982f6 0x2d7c52789070a8a 0x24dc4a484f50a22) (w 0xfd60018a2307ea 0x1f1a1fdc7cd07f5 0xa7459889a3045e 0x6c40bc81af0356)))) (q (q (w 0x14142a18a4f109e 0xfd4362832d07fe 0x288c0c9851109da 0x2a8c39c41938006) (w 0x288c27683f50326 0x6e41fa4a238006 0xfd61fa81251446 0x288e348810f0ce1)) (q (w 0x44632c81110c75 0x91612282470665 0x2b32123c3f516d1 0x13c0414acd809e) (q (w 0x11dc13f87ae8107 0x3ec06e80428373 0x376027817081f7 0x15620c9c02315c5) (w 0x3fc58d455984ea 0x110c37087668f8f 0x11042218aea926f 0x17540d282ca95d7)))))))) (q (q (q (q (q (q (w 0x24de49b86e1130e 0x157e044807d0abd 0x33a460c2791181 0xc2c06f42cb91fa) (w 0x2c408080d08617 0x2b9e0de8ae681bf 0x29922acc5590675 0xd3c09947e78fce)) (q (w 0x4cc36687e68267 0x1f9a099c4f7065a 0x13dc19681330d82 0x1f9e05488e28267) (w 0x4bc099c9550265 0x199a099c1331312 0x2da2366c34f06a2 0x4bc5b449899312))) (q (q (w 0x4cc1fa898907ea 0xb6616c848c8267 0x284621582571421 0x27b420a817d0305) (w 0x150c26985170a32 0x2baa4f6c47f131a 0x86220ac76d05d6 0x7d40bec1ff02aa)) (q (w 0x262627981d30db2 0x3400980171435 0xc9416183bd0686 0x13c416b830906ba) (q (w 0x234042873b0ffa 0x14ec49a47fd80f6 0xb0c135826f071a 0xc241ae8327064a) (w 0x21439d869309e2 0x3043398715011a 0x19ca193c07b0176 0x262437a83270ffa))))) (q (q (q (w 0x1caa193c74900f6 0x1dc43b687550efe 0x21741ef87e10e76 0x133426784f109da) (w 0x1d7a42ec13d0a0a 0x204a42ec85d1036 0x10bc12b86dd098e 0x291c3af481b827a)) (q (w 0xd74395873b1036 0x19cc102885d06c2 0x2114066485d888a 0x253c3aa8109040a) (w 0x21bc3b6842b0882 0xee45198506908b 0xc541be875506be 0x95c4f18609103a))) (q (q (w 0x13c4276873b0ee2 0x10ac42284cb099e 0x1cac274886f0eda 0x10dc1b08506908b) (w 0x291c3af884513c7 0x2fc06086b10ce6 0x1a4a42ec85d0152 0xdf41c1873b013e)) (q (w 0x110427085490f4a 0x1dc204fc443088e 0xfac215809f0466 0x21bc3b682eb0db2) (q (w 0x27c522875e813f 0x253c3e287550e56 0x217437a84f31312 0xc9e3b38749064e) (w 0xd6442ec7bd0e75 0x56c19f82870e56 0x1cea0adc3470772 0xd6c1ab872b0d7e)))))) (q (q (q (q (w 0xc9c339815b0eaa 0x2172193c7490ece 0x2176339834706ae 0x1d541dc8347146d) (w 0x7e242ec74910ba 0x128c23741f98142 0x1b64483817b0406 0x21b42688a588143)) (q (w 0x156a0adc505146f 0x28605086bf867a 0x1dc41be85490f49 0x25243b682eb0142) (w 0x1cac40d875f09de 0x234275815b06c2 0x111c22088b50e76 0x11161ff84450886))) (q (q (w 0x108428184ef0ebd 0x10740ad83610e56 0x25243af444787fe 0x81422384448883) (w 0x29c41128966888b 0x262c05d833d0e2a 0x1bd40e987b90ef6 0x1b643968755088a)) (q (w 0x19cc42e83270e92 0xc9e267833e90bb 0x16ca41ec83d062d 0x108c09e87af104a) (q (w 0x332221c44309d2 0x21da3d7c357011a 0x1b660878383042e 0x21bc2a184870c25) (w 0x10f428184cb09a2 0x2bf41bd857c888b 0xdee33185530bae 0x1266229842d0931))))) (q (q (q (w 0xe1c0f487c90a61 0x1f2610b84e5011e 0x138c0478a85133d 0x2a161dd8a5c933f) (w 0x1bb2023c0470519 0x202a2bec6eb0006 0x2a40ff80c9039a 0x19a2405c86302aa)) (q (w 0x2d64281444792aa 0x25345b484ed024a 0x13d41c44b5987ea 0x5ec256438996b2) (q (w 0xe241c88a8f0a6a 0x22045ac84f5129a 0x2d6611786889103 0x1b12440c5111101) (w 0x47c38b494d92aa 0xe264aa894d1102 0x1efc06483db16c9 0x3fc4ba80530846)))) (q (q (w 0x1a9c05881210c96 0x2da439c87370236 0xe245b3808507ea 0x220408f86890792) (w 0xe264aa8669129a 0x1cfc47086230b85 0x16243908a2d07b6 0x32409287bf1292)) (q (w 0xfd41e48b67010a 0x2c408f868901fe 0xe2427a811b0d4e 0x484325805312ea) (q (w 0x2554334894d1102 0x220408f89550e2e 0x2ec100494d929a 0x253c4aa87329103) (w 0x5ca4a6c4ed129a 0x4f402c890b0342 0x22060ed88808e2f 0x1c8a4e2c2571389))))))) (q (q (q (q (q (w 0xe260018359024a 0x1b2c13e84bb1379 0x1af40f481ef0046 0x160441388230426) (w 0x202c2c285830e8e 0x67c08684eb01a6 0x267434586ed1116 0x834116822f0452)) (q (w 0x202e00187050d92 0x8fc0ff83db1399 0xf6c404489b9136 0x202c44d823d164e) (w 0x140c20e85690c9a 0xe24092872312e2 0x141442e89750cd6 0x253400186c909da))) (q (q (w 0x15462a884b8929b 0x2d52549ca931299 0xfa61f4841b0262 0x1cf22cfc0530b3d) (w 0xa3220dc9ef0006 0x2c0a5aac2d30026 0x12bc2994b038966 0xe34185452f8a5e)) (q (w 0x1c0c4ee80188617 0x27761b9837d0706 0x1e1c13c84250905 0x21f410380788907) (q (w 0x90411f818f0306 0x764505401994aa 0x4c630982410967 0x18524a6c23f1342) (w 0x14121c4c50d0a16 0xfd43a049319262 0x10fc3f741258a92 0x29c40bc815892e3))))) (q (q (q (w 0x80455e8045074e 0x19a41a986c503fe 0x20e42a1456987fe 0xd4c2b484d70a8a) (w 0x1cdc21083e50cd2 0x20dc19d456984f2 0x24da41bc787123a 0x208c22d8acf06d6)) (q (w 0x160c16687810f0e 0xcd406888e30b0a 0x10841f283ff06a6 0x1fe435342cd84f2) (q (w 0x15a422dc0a90162 0x116c33445698cd2 0x46c00c850288b7 0xdae362840b0996) (w 0x140c20789730031 0x1b1426581ff0a0a 0x2c64595868892e7 0x15142a183a70916)))) (q (q (w 0x25d433486c512e6 0x2caa4b9c36b0d4e 0x2a042a186890916 0x1a9c4b981cd09ae) (w 0x19a41a986c506d6 0x30a22dc97508b6 0xeec46e836b80e6 0x103c2a1854710fa)) (q (w 0x1dec4c581ff02aa 0x25ce3f784f303a6 0xcb4362845b0dd6 0x15a639b85690e72) (q (w 0x192c22dc11d0d11 0xac43108019042e 0x10d439f8453024a 0x4f43a0842f1132) (w 0x1ee43758247040a 0xda439a86690d8a 0x1b1639c832d051e 0x814306814b1261)))))) (q (q (q (q (w 0x1b143dc86eb00b2 0xa3c334856906d2 0x23fa2b4c32d0e6e 0x1b165a2838705fe) (w 0x22843748b610af5 0x130c06b48998dd6 0xef458441259036 0x13bc5454a818782)) (q (w 0xd3c3184a8b8872 0xa42595c27905d6 0x2b6a167c2cf04ee 0xe9c5154adb8102) (w 0x121414683449457 0xa462a2854709aa 0xbac1be8a111609 0x2c660518040960b))) (q (q (w 0x492209c4130a8d 0xddc50c4125811a 0x155625e85549433 0x16043c0892514e5) (w 0x49209fc13f09d2 0xedc415412586b2 0x29ce1bc852c9057 0x2496127824d1271)) (q (w 0x2c1249bc8b50e05 0x13e43b04b0586aa 0x12c56a476183a6 0x5bc0e881cf15f6) (q (w 0x2bee09e84b910c2 0x2a7a56ac35d0081 0x2b0a54fc1d30432 0x26042a34ac380b2) (w 0x74c3bd8613067a 0x291428282050dce 0xf5219dc66509de 0x17242fa8849018e))))) (q (q (q (w 0xd6c175837d1422 0x22c2063c2570856 0xdcc54c48b186b6 0x8bc34e81091162) (w 0x1c7c59085110afe 0x95c06384e70992 0x266c15282ad0552 0x1c3c21582eb0cca)) (q (w 0x81437340c78676 0x1c0c063820b143e 0xab41548665116a 0x190a063c99b054a) (q (w 0x1a6c2e4811d018a 0x95c502c22f140a 0x1a1420e86ff0746 0x1efc276884f06c2) (w 0xd5c2a4871f0a22 0x1c0c4928757018e 0x199419d870f116a 0xa9415682a9091e)))) (q (q (w 0x28141d1433b9336 0x1074188848f0f82 0x1bfc12b83eb0a06 0x266c15282ad1442) (w 0x15241578b048f83 0xd5c1e487c10e3e 0x1b9a3e0ca210dfe 0x1524507808d03a6)) (q (w 0x1c7a502c10906ae 0xcf434e8a051602 0x29142a283a70786 0x288437f87c100e2) (q (w 0xaa419d848f0a0a 0x93c26e82a5055a 0x22d438182511336 0x151c0bc8a528f83) (w 0x7fc100833d14e2 0x1f0426b85050a06 0x1f064cd82a9091e 0xe9c05480ff0ef1))))))))))) (q (q (q (q (q (q (q (q (q (w 0x8342a28201047e 0xdf41ab808d112a 0x13b4373871f0a92 0x1f0426584d109e6) (w 0x19d445a87030676 0x93c12689390eae 0x266c15282ad0552 0x8fc0c78a708677)) (q (w 0x102c08d84d70482 0x15243ab89df0186 0xcec4f783f50e3e 0x266c15282ad0552) (w 0x2aec4918a4c8f83 0x10dc1a686e70e26 0x24bc283870309e6 0x2a841b3870f12aa))) (q (q (w 0xeec34e80b1074e 0x1c7c2a487570f82 0xcec4f7866507ea 0x266c15682a50552) (w 0x1e6c29281e89247 0x16043e98787062e 0x16406785850b06 0x138c17f835312ea)) (q (w 0x248c37f83a7011a 0x1a7405889550e06 0x1d5c33287c10776 0x27bc1fa871f0a92) (q (w 0xab415282a90676 0x1dec37349239336 0x1f041dd80c31246 0xfd438f85490eae) (w 0xa94154833b13de 0x2ab23e0c99b055a 0x13bc4264aad886e 0x94424789238876))))) (q (q (q (w 0x1bfe4cd82a50496 0x225627883930641 0x2b9c1f182f90c85 0x78418b85a106e6) (w 0xbfc1a6808d157e 0x47c1b388950e06 0xac409e82171642 0x1bfc3878453085a)) (q (w 0x92c28d84e50cca 0xaa419d89ef049e 0x1f044cd82ad054a 0xd8c55746ff92ea) (w 0x92c37f871f0836 0xa94154833b049e 0x120237fc99b055a 0xdf4387831708a6))) (q (q (w 0x23438f8923040a 0x106c33282ff09d6 0x123c1a383650e06 0xcec4f7824b04a2) (w 0xa9415486ff0eae 0x178a240c99b055a 0x155618b88bb0aaa 0x1554557c08d0ce9)) (q (w 0x1c3c229842d027a 0xd2438f892306fa 0x1c0c20d82ff09d6 0x27bc1258251091e) (q (w 0x1bfc3ab87c10676 0x266c15682a50552 0x2c0c25e85508dff 0x199410285bf122a) (w 0x1c3c229842d027a 0x123c28d84e51246 0x1ec3e082a504a2 0x13c419083730082)))))) (q (q (q (q (w 0x1bfc4cd824b049e 0xe7405143e38902 0x10419083e30e3e 0x92c24086ff09e2) (w 0x82c4cd81dd049e 0x266c15282a9055a 0xc861b283208903 0xdcc1c18a130651)) (q (w 0x3f40ac46ff89fa 0xd9445d870281fb 0xbfc3814041868e 0x1ec28283650082) (w 0x1c4c53c813710b6 0x245431986051546 0x13840e984dd0a12 0x123c491870f08a6))) (q (q (w 0x27bc127824b04a2 0xab410587c10676 0x1b9c4cd82a50552 0x82a491c51b0902) (w 0xa9415482ad125e 0x1c0c1be87571336 0x82c127824b0642 0x266c15282a9055a)) (q (w 0x106a491c92306e6 0xcec491871f144e 0xa9415482ad0416 0x13cc24086e71336) (q (w 0x10c4240c4810dce 0x43c4f88b209247 0x26041f48146944f 0x2adc10f88dd02fe) (w 0x74c2798b211426 0x17f42c6896a9427 0x1bfc194887300f6 0x43c3b0871f074a))))) (q (q (q (w 0x9440e98a1301c2 0x16427987c1049a 0x92c127866506a6 0x1d5c19d89ef0902) (w 0xab415282a914ee 0x289c439424d9336 0x17bc2fc871f0dfe 0x1c4c13c829711c2)) (q (w 0x29dc3ab82eb049a 0x92c332805906a6 0xaa419d89ef049e 0x1f044cd82ad054a) (q (w 0x2b3a53bc9230902 0x199405488ab0f12 0x74c1a582ff0402 0xcec4f7848104f2) (w 0x266c15682a50552 0x29c41dd80c2849b 0x23722f7c1d30ef6 0x25c42f788af014a)))) (q (q (w 0x123c389824d0eae 0x29dc3818481051e 0xaa415282ad0676 0x936279899b03a6) (w 0x9344cd833b12e5 0x114c44b807092e7 0x297c0a3489788a2 0x1ec23a885b11ba)) (q (w 0xdf417588bb0f4a 0x22ee0e984e309e6 0x225c45d89730ead 0x74c26e8509049a) (q (w 0x1f04127824b04a2 0xd2c17f892309e6 0x1c7c24089ef0e06 0xab419d8a770836) (w 0x29de4cd82a9054a 0x2562447c4e3111d 0x11241fe49599336 0x25645904145828a))))))) (q (q (q (q (q (w 0x1f043ab89751252 0x1c7c2408a770dce 0xaa419d89ef0006 0x2a44cd82ad054a) (w 0x12340ac85a29253 0x123c277814502f2 0x2a453b824b04a2 0xdf448c83a707fe)) (q (w 0xbfc24080030e3e 0xaa419d89ef0f82 0x24a44cd82ad054a 0x95c1f283ec8b47) (w 0x24a417585a30e1e 0x1b9c2758279084a 0x1c7c240834b14ee 0xaa419d89ef0006))) (q (q (w 0x24a64cd82ad054a 0x28461758a11119d 0x35c1f981e3117d 0x13ac3e987810f1e) (w 0x207406b43f384ae 0x10ac3238609155e 0xbfc53b86e704ae 0x1c4c44b84810696)) (q (w 0x27bc001871f1252 0x92c15482a50676 0x213244bc99b055a 0x225c03884ef0866) (q (w 0x94424789290e26 0xcec4f780030496 0x266c15682a50552 0xa4e0c682929253) (w 0x19d4561c2051585 0x2b3c2f8858d112f 0x13bc42684330e26 0xbfc1258251091e))))) (q (q (q (w 0x12041a58a770dce 0xaa419d89ef0006 0x24a44cd82ad054a 0x161449488968be3) (w 0x1c3c229842b07e6 0xd2c001871f0be2 0xaa419d89ef05fe 0x1b9c4cd82ad054a)) (q (w 0x17c63e0848114ee 0xd8c44a8a771631 0x92c12785f10e06 0x10042cc48959336) (w 0x2b7448588a9092e 0x16842e4861f00b2 0x1ec55f86650b0a 0xd3c21887c10e2a))) (q (q (w 0x1d5c175833b13de 0xab415282a9112a 0x1b9c09e84811336 0x9e423e440194ee) (w 0x22a424b85b104ea 0x16842e4861f0936 0xdcc332850f00b2 0x85410884010652)) (q (w 0x93c12587150562 0x17c438184f10f82 0xcec4f7834f0862 0xaa444a875705d6) (q (w 0x12044cd82ad054a 0x114c53b86e7027a 0x1d5c10286748eaf 0x266c15282a9055a) (w 0x260a373ca770dce 0x10cc0bc848d02b2 0x1b9c038884d028a 0x92c128848f0a36)))))) (q (q (q (q (w 0x29dc2f8870309e2 0x266c15682a9054a 0xf1c1ca8a4e8dcf 0x14441fc84330a8a) (w 0x2254373871f0266 0x123c53b85f10e06 0xcec4f7824b04a2 0x266c15682a50552)) (q (w 0xce2240c481051e 0x1d219cc4b5097e 0x12be25f84bd095e 0x141420e8347147d) (w 0x12bc29440758a06 0x153e03e854e8677 0x1dbe3b7800d0901 0x2ae617a8ab9002e))) (q (q (w 0x7b426084c71171 0x267a2dcc4e30b72 0x4f45b1499f842e 0xc4a5b1c07d040a) (w 0x139c3e987810fa2 0x5ce4ff81728fa3 0x24aa45cc38107a9 0xb8c31849ef8382)) (q (w 0xc2456a4a77875a 0xbc0158ad48be3 0x7640c1402f8612 0x27fc4854ad58402) (q (w 0xe3400649ff80b2 0xf9436e48958736 0x21410b81ee8dcf 0xace159826487f3) (w 0xdc2373c13d0dcd 0x131c4bc437186b6 0xaec13149798982 0xc5403f804b00b2))))) (q (q (q (w 0x33404180d301ce 0x21c2c58593103a 0x1fb61b087ec8b27 0x24e203fc9a70ee9) (w 0x25b426a8aa90826 0xcf4416850292db 0xd4c460482d8a0e 0x1bc421d829e9183)) (q (w 0x138c27086eb0f62 0xd5c4da429f8dd2 0x24e62c38370936b 0x150a209c869087d) (q (w 0x57c37440a7814e 0x12e21a843d0de6 0x1e9430f84bd1429 0x125e22984e1092e) (w 0x4ca3d2c7bf0df5 0x1bb437d87a506ca 0x258437447a5916a 0x1a7c08480b11656)))) (q (q (w 0x2c241db83bf0dde 0x11a42ad817b074e 0x198451787ad0f3a 0x1e941f582470de6) (w 0x79445a86ed07ea 0xcf410147a58df6 0x5da517c1af0f7e 0x28bc4ce417780b2)) (q (w 0x2a044d489070d72 0x1bec3d2857d0ab6 0x28e00480a28f4b 0x27d22bec8930d3d) (q (w 0x642517c2ef020e 0xe1c02547ad841a 0x2cb44aa86810dd6 0x1e9435c84390de2) (w 0x1e760ec86128873 0x1b224bc475092d 0x80c0ac84a9007e 0x65c16d84a980ca)))))))) (q (q (q (q (q (q (w 0x15142a185050306 0x135c26881d903b6 0x8f44d081190c26 0x19140e488d5129a) (w 0x146c35c82e105da 0x21bc4ba86ef0f4a 0x12940cb84a8929b 0x1414281818305b6)) (q (w 0x7640ed85450a86 0x46430984d709a2 0x2354120823d1342 0x1bb2254c86f0392) (w 0x80455e803f867a 0x150c1d3850509ae 0x8ac243897d10da 0x252437886b91256))) (q (q (w 0x17ca584c86f0de6 0xf3c376820303fa 0x15141d383c301ee 0x48c1c1861309ae) (w 0x8f458486811342 0x1bcc4a48b610482 0x1914089835b10de 0x1ae43d2851b0952)) (q (w 0x1e725b0c6610dde 0x1ae45b08a0b0386 0x25364a6886f12ea 0x1bc437583a71609) (q (w 0x132c27784f10a82 0x1e8a3cec7a50a92 0xdf43bf84af02ca 0x13842a482eb0862) (w 0x1cc194477f88a6 0x256c240837304a6 0x55c3c9883f01ee 0x135c28483a70402))))) (q (q (q (w 0x150c2a380ff09aa 0x22d433080590032 0x114c21f877f0dd6 0xa3c35c83eb09c2) (w 0x1e942a482eb0862 0x1e7428283470a06 0x25d4377894d0df2 0x135c1d3800682af)) (q (w 0x171c2a185470f0e 0x19842b080591152 0xd1c14788b50dda 0x253437c879d0a0a) (w 0x1bbc0ab86f114be 0xfc10048a992ea 0x17cc2a184d70906 0x152417583a7079a))) (q (q (w 0x1be43ce8505068e 0x1bc452f86f3129a 0x22a4375837d02ae 0x151c3d289750dde) (w 0x26042078a569153 0x132c26b850303fe 0x1bb252bc54513be 0x3fc054833d1656)) (q (w 0x6ac0d782410406 0xe9c37c86f3091a 0x114c4644b2b85b6 0x291400c86f101fe) (q (w 0x141428183471656 0x1be42a482eb0d72 0x2cae1d384750f4a 0x1bc437588310efd) (w 0x295c59584ef09e2 0x253437c84311152 0x25d4377828f0f4a 0x2ac655887c4929b)))))) (q (q (q (q (w 0xdf427182ff1439 0x59425884989153 0x18d4302862314f2 0x114c26f85490c66) (w 0x150c1eb823c8c67 0x18d6299820d07af 0xdf414286f30c66 0x133c26f8453086e)) (q (w 0x1bc428386eb0996 0x29bc1b088b51442 0x25d43778549091e 0x18d2319c7a50dd2) (w 0x151423a82db0c5e 0x114c1be862f8a86 0x13bc27886f10dd6 0x152424784cb09be))) (q (q (w 0x18d637984ff0f4a 0x18be229848f0c5d 0x64443581171341 0x1a7c31784d70c26) (w 0xdf417f86f1166e 0x10ec14e8661053e 0x1414281829b0f62 0x146c37984ff0c6a)) (q (w 0x1ba44ba86ef0a92 0x253431986ed0f4a 0x2c5c08788a88537 0xa7633083490d02) (q (w 0x1e5434f84b5166d 0x24ac11f80ff022e 0x1bc42458453053a 0x13bc33082af082e) (w 0xd2417f84cb099a 0x1bac281837d09c6 0x1bb414d883b086e 0x1e9435c85490c66))))) (q (q (q (w 0x253437489750dde 0xa7459b857c8c67 0xa7617f837d0cc2 0x45c505836f078d) (w 0x151411f823d090a 0x11ca1b7c6b90a86 0x25dc1b7892b0386 0x1bb415784ff11ee)) (q (w 0x1bcc1b084cb09a2 0x21bc3f486610a06 0x18cc37c843d1292 0x1ae44a686e912ea) (q (w 0x18d408f86ee929b 0x121c0d586f90482 0x122e26585430916 0x25bc2a4836f1629) (w 0x1e94377837d053a 0x122c49584df0996 0x13c4375891f0d72 0x254437684d111ee)))) (q (q (w 0x1bb435c848b1256 0x1bbc4d5864492df 0x114c216811f023a 0x21b437c823f08ea) (w 0x1e9427f86f310de 0x24ac27786f1129a 0x134447b86b90916 0x122c157896e8917)) (q (w 0x13c42658661123e 0x2c45ae448b8dda 0xf4c34f86450bfa 0x8fc07f8117023a) (q (w 0x152414e87b105d6 0x19841a3894d0f4a 0x2214564869e853b 0x21bc25386e90de6) (w 0x2d764a686b9087a 0xbac54180b10d3d 0x6437480ff022e 0xa7427f86f3086e))))))) (q (q (q (q (q (w 0x1be42a4894d0d72 0x14141a3866116ba 0x2c3214ec7a50a06 0x1ae414e83a7075e) (w 0xa744a886ee853b 0x238c5228560853b 0x41c51782ef1142 0x129c05886450df2)) (q (w 0x90434f80590086 0x2a1433086e90dd6 0x25344978955023e 0x140c20e8505068e) (w 0x86e35c829d0436 0x15ae3d285490ad5 0xdf437984ff166d 0x1ba43d8843705fe))) (q (q (w 0x2d7437c85490ad6 0xd1c281894d0f4a 0x198410d86ef0a0a 0x215642a83cc96bb) (w 0x2a0a2b5c4e306fa 0x1ec4330811311ee 0xbc426b85090ad6 0xe9c37c80a70a92)) (q (w 0x221452e8645094e 0x2d7434f81170302 0xa74106821b0dde 0x122c2828503068e) (q (w 0x1bb44a687a50d72 0x227c17889928917 0xe2429649938226 0x834495819f0a66) (w 0x14ce3ff86e8833f 0x263421a84ab1501 0x11fe35c847f139e 0xd5c1ad85330dd5))))) (q (q (q (w 0x1fae1b087ea8a67 0x1fac0c88b090dd1 0x1fae23f84cb09ae 0x184c259c4b30479) (w 0x1fac2a184871256 0x1bbc299847f0d72 0x14ce330848b0e5a 0x1d422984ef0de1)) (q (w 0x12763d28549093a 0x140c44c84330c25 0x150c26584d71442 0x172c311849d08ea) (q (w 0xbc43bb85f70bf2 0x8fc07f811d0c8a 0x1be42a486b91256 0x1e941be81b30a66) (w 0x198445a86eb06ae 0x2614245872d0dde 0x18dc2fd85de930b 0xd5c4d7819f0bae)))) (q (q (w 0x4242a484e306fa 0x26bc23b849c935f 0x1bcc22b858d0c46 0x295443385fd0bf2) (w 0x138c1be8357136a 0x83449581bd05e2 0x22d411e86450dd6 0x1bd4372810911aa)) (q (w 0x1be42a4894d0d72 0x122c39686ef0a66 0x221c4c286610f4a 0x5dc3304985930a) (q (w 0x1a044a689491142 0x22d4375828f130a 0x125a0bbc72d0dde 0x13bc3ce86f11142) (w 0xbac3d28549051e 0x43c4418a9c8f3b 0x5dc37c8661162e 0x1bbc1c1894d06aa)))))) (q (q (q (q (w 0x1e944c286810e5a 0x28720bbc8b50dd6 0x2c5c1ab8795097e 0x138c34083830cc2) (w 0xe9c1e1869f020a 0x1be422985490a8a 0x29bc3f484cb0de2 0x5dc37483611442)) (q (w 0x1cb437788b50dd6 0x5de3d289850d02 0x33c34f80a90ff1 0x1a044a6805901be) (w 0x16340bb86ed130a 0x222c4a283690bce 0x1bb44c286810f4a 0x1ba4375834702ee))) (q (q (w 0x223e257888e928b 0x12324a2c9450cc1 0x140c0d7843d086e 0xf1426b84d10a86) (w 0x1a7c10089df0406 0x43c36280a90162 0xd9c3778661162e 0x1e9437584e3128a)) (q (w 0x1bb44c28681129a 0x15844e8494582ee 0x2a742fb85cb05d6 0x142c46c45618f4a) (q (w 0x95419782750662 0xdc4455857b122a 0x158452286f10106 0x1bd43728a65083a) (w 0x17f42c682eb0dda 0x17dc2e585f30f0e 0x43c54e85f50f1e 0x1bbc1c185490cc2))))) (q (q (q (w 0xd1c0bb894d0f4a 0xc443d8836509e2 0x25144c2868106c6 0x2d8425488a68deb) (w 0x1bd437c8a65094e 0xd8c1b287b10dde 0x146c35c89450622 0x1baa35cc1770f4a)) (q (w 0x141c37884f10096 0x1e941c189490a0a 0x1bb435c89850d02 0x10e428346f182ee) (q (w 0x5dc37686f10dde 0x2c5c5a446f18d72 0x247c34f838705fe 0x137c278840b0dd6) (w 0x1a044a687a50996 0x19840bb86ed130a 0x1bbc28284d111ee 0x1e7437446ef8d72)))) (q (q (w 0x18d420e86eb086e 0xe0c282850709e2 0x1ae437886f90dde 0x261434081770dda) (w 0x70c49549858f4a 0x22164428117047e 0x6ee21881bb0941 0x1fc24fbc4c313ed)) (q (w 0x27bc11f47f186ce 0xd7423049ef8482 0xaac16983a108c3 0x7ec1a242bf857e) (q (w 0xc0c18941fb89b6 0xbfc59b408b8116 0x3c051430386fa 0x2a9e0898aa6801f) (w 0x704021892b01e1 0x114c11b80d681e3 0x8de3c087d304ae 0x3ea2a7c0890a9d))))))))) (q (q (q (q (q (q (q (w 0x21434540fb822a 0x138450c41158cd6 0x7600e82609433 0x98605580af0aa5) (w 0x64a36fc4810dbd 0x165c2e082650002 0x1b7a2eac5d50ba6 0x19aa04ac0950136)) (q (w 0x254a04dc6690006 0x267a459c8b3011e 0x1a5c3a6895385fe 0x2b420c9c73f0eea) (w 0x75c2404ad1810a 0x7c427d814303ea 0x22e045831483e3 0x14aa3fdc4fd0ff5))) (q (q (w 0xd84558452b89ca 0x15be271856e9563 0x6e233fc3f50cfd 0x139c4e241b989fe) (w 0x2c162a48b04938b 0x1aea092c2050249 0xd5450846bb89ce 0x230621488c09423)) (q (w 0xafa561c3591585 0xd6c55342bf85aa 0x22ce10b88b2954f 0x22a238bc2050e2d) (q (w 0x9d453b48a98692 0x1f4612b87d094ef 0x3c2373c4230dcd 0x13fc3e540f1823a) (w 0x2d0e1028b428f97 0x1b62402c4e91009 0x13cc4fe46d989ca 0x283e1ad8a0e93fb))))) (q (q (q (w 0x2a0a362c0870d89 0x139c19d4a8386b6 0x155627185548677 0x1bea2acc2450ab1) (w 0x267a122c679011a 0xc39b42d592f2 0x2a43f241438e8a 0x139410b87a68fcb)) (q (w 0xbfc1a688fe8f4f 0x199c070838711ae 0x75e08d86a491af 0x3fc08f88d70d0d) (w 0x235a000c6c111d2 0x12a434386490206 0x1b040588001165a 0x1c9c27386a512ea))) (q (q (w 0x1cc44aa87211292 0x2c408088d68003 0x235e001873109c6 0x2aa419f82f50519) (w 0x2aa626a82a307ba 0xa362a486c30ed1 0xbc423a8997147d 0x1fbc3298547083a)) (q (w 0xe9c1d786af1412 0x180a36ac7690daa 0x1f0e19687c31452 0x24543f7843b0eb9) (q (w 0x17d43c787c3096a 0x1b0c3b486d507a2 0x3fc1b484f3051a 0x14141e4832d160e) (w 0xacc14a428d89e6 0x22d43a042b3852e 0x11e02383268dab 0x35e17f834b01ad)))))) (q (q (q (q (w 0x203a095c42f0255 0x1d3a3e1c81b098a 0x23b40fa4915916a 0x19e40fac07b010e) (w 0x180e3d281d303ca 0x35c2f3858d0595 0x1644ba87650c06 0x1d3c1a386790e62)) (q (w 0x1e941b1874106be 0x160c0fa80ce8c07 0x1dac47e8acf0f0e 0x7940e98603124e) (w 0x1cc402c89750f4a 0x1d3c17f83470cf2 0x180e1b1874106be 0xbfc56787971585))) (q (q (w 0x2c43fc86b4959f 0xd1c3b58acf0152 0x1d0433c835f0e9e 0x1cc43018a4706c6) (w 0xc6c09e87c28f2f 0x180c04687970eca 0xd8c3a7874105fe 0x19e44ba834706be)) (q (w 0x131447c46038e62 0x4f4092881b0bce 0x2084092c359011a 0x180c33c873112ea) (q (w 0x1ef43a048f98eca 0x21a430188f90f2f 0x1fe03f86038c06 0x203e40784c51025) (w 0x4f42c087ad03dd 0x4841f08a4c8f5b 0x2b9c32b88f705f2 0x1dac3d685a10bd6))))) (q (q (q (w 0xd3428284d10fe2 0x180c1b3867912ea 0x4f403f842d0e9e 0x1fe30183670f2e) (w 0x1d94277878d0c05 0x180c1b3882100fe 0xe4c543472d8e5a 0x91404287410d32)) (q (w 0x180c1b386790df6 0x180c1b387b90e5a 0x74c5508a42950f 0x9143cb439389e6) (q (w 0x180c1b38a870726 0x195a396c72d00f6 0x2a458e46038226 0x223620e888c950f) (w 0x1d94216886f0ee9 0x25243b2488d911a 0x1dac21384230eea 0xb7c0e5488d911a)))) (q (q (w 0x90411f818f014e 0x13ac10288fe814f 0xdfc08788f711ff 0x1a6458b81d90df6) (w 0x29c4f78043127a 0xd2417f86e30482 0x24f633c872d0eb6 0x30c21d80731485)) (q (w 0x74c4c5895b06d2 0x79458e88210fde 0xdfc04388ff0f4a 0x47435a86990162) (q (w 0xbfc188832d0232 0x19e4396875b0692 0x21c48041e581fe 0x1d9447684e706fe) (w 0xda421b843b0322 0x208454387ef03a6 0xbfc188832d0f4a 0x19e4396875b0692))))))) (q (q (q (q (q (w 0x140c3f18764950f 0x276c475813d0a0a 0x14c5438205011a 0x3fc0f28657132a) (w 0xc441968679127a 0x2234396875b0692 0x81409e880c911b 0x1bec106837f062e)) (q (w 0x23a411f8699162e 0x1d9427386e312f6 0x1e6a37dc6791292 0x45c25c86b5075e) (w 0x160c34c85810f0e 0x23fc066837f0b0a 0x10f428184d111ee 0x81404681250e62))) (q (q (w 0x3fc33c89490eca 0x1d6c1a4888d0df6 0x1fba37dc2ff0e5a 0x1bec3d288211462) (w 0x1cb4188832d111a 0x145c1df8544911b 0x1bee4c5871e877f 0x2aca3d2c72d0eb5)) (q (w 0x4a43a7422d845a 0x25d409286ed07d6 0x4a6188828f06d2 0x1d3411b85c90bd1) (q (w 0x8ec5348a0b0c9a 0x1b2408f8227061e 0xd1c12b84e707d6 0x1bb42798059085e) (w 0xc441b48975024a 0x8d43a7430f851e 0x49437683eb061e 0xc44147836912ea))))) (q (q (q (w 0x193450486a887d7 0xe1c150810d0202 0x1b2409483eb0d16 0x1bb402c8257068e) (w 0xa3c1b48975024a 0x89c48d41298622 0x1a2c04686ed00f6 0x814092491b810e)) (q (w 0x1bb409487b8824b 0x34a48dc91b024a 0x22e2566c0cd159a 0xeb41d485db12c6) (w 0xdc2280c3510a02 0x171400e48b98212 0x23ec010806f159a 0x11e40a684048043))) (q (q (w 0x274e13a89d288f3 0x11a037c2ef11c5 0x12fc4294047899e 0xea418287d890a7) (w 0xbac1c18a7e8fb3 0x151c26b8a5894ff 0x29a00ec3a70a8a 0x11640dd46ed93de)) (q (w 0x66e0cd85cc8377 0x21e34b80870ced 0x1aa22e6c8e91309 0x8644c241298776) (q (w 0x8a6114898487d7 0x1cca451c2b71145 0x236c37d491b9236 0x8643fd81d309fa) (w 0x275e04c89d68ff7 0x29c4194877d0749 0x1fbc2a183f70a2e 0x7dc39689f10dc6)))))) (q (q (q (q (w 0x290c18684fd03a6 0x74c27e895b0186 0x29c24ebc9d7065a 0x6a44eb86e3158e) (w 0x5e43bd898102a6 0x7fc37187fb03a6 0x8248ac91503a6 0xfc61f883ef0572)) (q (w 0xae608483af1505 0x9c21bfc37f0e81 0x13c4192832906ca 0x216e42d8984864b) (w 0x4d2145c28b0dbd 0x19543b480550226 0x3a40ce413586a6 0xc9423681b30456))) (q (q (w 0xda40b986970292 0x2d0c4ad8a610efa 0x26141238059027a 0x1d8c07f80f71262) (w 0x136c0e981d90306 0x291c00c840f039a 0x266c03c886f14aa 0x10741a9853f05b6)) (q (w 0xcb414783c914ca 0x24ac34840798152 0x121c4c2823d1686 0x74c0ec8a0b16ae) (q (w 0x1e452c8769039a 0x29941a9899b0152 0x1e6196828f0792 0x4f4485820d1381) (w 0x2d5c02c823d09d2 0x7640c1848d038e 0x52c0d7840f039a 0x1dec1018201130a))))) (q (q (q (w 0x299416d899b00f2 0x1e6196828f0792 0x48c04282ed1615 0x16449580d3052e) (w 0x71c25480ff047a 0x4c42c185c7045a 0x6bc4b28183091a 0x10741a9899b0296)) (q (w 0xcb414783c914ca 0x26140ec84d104f2 0x4c61ff8a5903a6 0xfec4a484a90ca1) (q (w 0x18b41b841c79336 0x2a9c0e381350086 0x299c41b83e50b06 0x76409882030152) (w 0xffc13c8a5903a6 0x11d41d3899b00f2 0x10741a9853f05b6 0xcb414783c914ca)))) (q (q (w 0x5fc46a82388a7f 0x184c0d4890702f2 0x6a60ff8a590322 0x17c01e82fb00d9) (w 0xcf44ad80c30efa 0x5e40d781190406 0x6c4246824111aa 0x150c282804305b6)) (q (w 0x13440ed81d90a8a 0x6a64cd81a909ae 0x94c14a88490bc9 0x162407588e10652) (q (w 0x3441b48a610246 0x80c054833d01ee 0xb6c24683d7035e 0x136c2a285430a0a) (w 0xf2414784d709a2 0x136e07f83ff06b6 0x23bc3a6865f0c99 0x160c2c4833d12ca)))))))) (q (q (q (q (q (q (w 0x151c0688505074e 0x29640a580a910da 0x3fc26d81ff0402 0xb1c0d48059014e) (w 0xd6c1e4828f07fe 0x5c20d4c985040a 0x6cc0b844db932e 0x136c52a892b047a)) (q (w 0x140c07b841d0246 0xf244cd886d0a8e 0x20b453244db814e 0x23bc26d8a59081e) (w 0x52c05480d10b12 0xf2414781ff0402 0x6a44c2820506b6 0x136e05380ff00b2))) (q (q (w 0x1d941758549165d 0x8f40d9812b0ec6 0x48c2c4892b11de 0x8b405480f701a2) (w 0x1034207844b0406 0xf244cd8a55148e 0x3fc02c820506b6 0x107423a83a7014e)) (q (w 0x8bc091440d8a06 0x1524101876b01ee 0xf5c4cb8b2f035e 0x10343b487f5091a) (q (w 0xe9c16d8475083a 0x7642a285430a06 0x136c26b84d109b2 0xf2414780a701fe) (w 0x29e0d4898506b6 0x266c4ce822d1661 0x219425f88569663 0x17d43e984e3042e))))) (q (q (q (w 0x21a432c37d07aa 0x2c1a462c07b118a 0x23a2583c7ef086e 0x2c1e583872f0d82) (w 0x23a63a7888d0e81 0x28da583cb071309 0x1cbc1b385050fe2 0x141c2688aac946f)) (q (w 0x23dc3624aad8a0a 0x64c08781cd0d8b 0x22344cd89ef0d2e 0x13ac3a687590006) (w 0x81456586550e7e 0xdf418b85e70b1a 0x234001888d05fe 0xd943a6873f09d6))) (q (q (w 0x19dc556834706c2 0xdf418b4aad8eb2 0x28dc556872e8327 0x21d439f4b07960e) (w 0x28de1b083650e9a 0x25e04e80970dbd 0x184a369c08d0da5 0x282c11f820710de)) (q (w 0x2c1c4cd82410386 0x64e2638192960f 0x1e9e3d388d115a1 0x70e102813d07f1) (q (w 0x1e1c0f383b30589 0x9fc0da85810f02 0x1e140b985850b06 0x192442380b1113e) (w 0x3fc08b811d0d4a 0xf9427f84e50dfa 0x162c1f84785827a 0x70c2dd85bd02ba)))))) (q (q (q (q (w 0x4f45b187850d0e 0x140c393841d07ca 0x1c9439187291292 0x13c41b188b512ae) (w 0x81437e80ff0622 0x75a4abc34709ca 0x1c84391836911ae 0x2b2c254864883af)) (q (w 0x1c9c0e185bd0b16 0x75c1af89490e4a 0x146c10286c103ba 0x255c390808d068e) (w 0x1f4c0c984b883af 0x25242c287270b02 0x47439286491596 0x2340eb8687023e))) (q (q (w 0x8141a389570e42 0x1dc064495789ca 0x16f4477858b02de 0x15b40ad40c98b76) (w 0x23fa4abcb0712ae 0x207c25c8373098e 0x2343d785850b02 0x117c3b98860903f)) (q (w 0x5742a98b0f0c2e 0x16ec12c825d11de 0x2bc3ee88df0dba 0x23440f80a90156) (q (w 0x2ae1f2813d09d2 0x1f7645a81330e45 0x73456588d111bd 0x1a9410e82010c92) (w 0x23440f80ab0152 0x1ca409e87dd0e42 0x1c941a38727083a 0x1efc4a4884f0f9a))))) (q (q (q (w 0x8144ab87311526 0x2c1c07f86c10dfa 0xbfc47b8b3492af 0x3fc3628aec8f9b) (w 0x1e1c01a84b88d8b 0x3342c285830b02 0x1d4436280b1006b 0x1f3604680ff0f9a)) (q (w 0x2cd42c284c70fbd 0x23dc59ac08d0f5e 0x3fc3e689050e86 0x3fc01a47cd840a) (q (w 0x8344f68190806b 0x16043c3879b1112 0xebc44f85850b06 0x45c08e86a70c96) (w 0x23dc01a80850d12 0x1f3439b87330e6a 0x134426f899b11d2 0x140c1a383610996)))) (q (q (w 0x81421e8507134e 0x252458389570d6e 0x199a4abc9570ffe 0x199a4abc957088a) (w 0x1b0c4c244458d86 0x608d80008fff 0x256c06180991485 0x2660e9877b1316)) (q (w 0x283400083691292 0x141419684450d82 0x26142798b070ffe 0x3dc3bd444592ae) (q (w 0x111411e822512fa 0x1ffc36087ef094e 0x1ffe5838957130a 0x1b0439189f91375) (w 0x255c4c287ff0d86 0x177427f895c92af 0x296451b828d0a8e 0x1fbc271837d086e))))))) (q (q (q (q (q (w 0xc17f88c50eea 0x1d643a6873f11ee 0xd1c1b3836106ca 0x1cbc27981d30f72) (w 0x4643594a3792ae 0x23fc56580b10caa 0x21d42f3858d040a 0xc17f877506fa)) (q (w 0xd4407f84eb011a 0xa34535873e851b 0x255c33b872f160e 0x23fa146ca37130a) (w 0x2c41c382ff069a 0x1acc3ba873f010a 0x46c54989550d2e 0x3fc1468759023e))) (q (q (w 0x26144ab8677160e 0x14c064428d946e 0x134420e808507f2 0x253c28386970caa) (w 0x1dd407f811f0242 0x1f3c51040c98f7e 0x2a459a80049443 0x4f406487591442)) (q (w 0x1efc3ba80ff040a 0x29bc3b184e906c2 0x1cbc583828d0e9a 0x28dc4c289570cee) (q (w 0x149c560832a946f 0x1dec4c24ac186e6 0x158e0e885628657 0x2ee06080bb0dbd) (w 0x1902259c4b30321 0x2612320c9851116 0x14ac2ec49bb9376 0x27c64f889849117))))) (q (q (q (w 0x23a2428c8511309 0xe0c3444915922a 0x22405a4b0786fa 0x13940468874816b) (w 0x15a4390487586a2 0x114c215888e8ad3 0x4fc2e48848911f 0x10ac028825b0112)) (q (w 0x6e139801a8857 0x9cc1d382fd067d 0x2afc03d8ac085fb 0x2b0609e87810a1e) (q (w 0x242c2cc803b1155 0x16421685a10b92 0xdf4447490b827a 0x284417e888f8a92) (w 0x1ee44c242fd960a 0x64090863a8f73 0x26142e487ef089a 0x266c1c382d510be)))) (q (q (w 0x114c216834712ea 0x1ed4523866f04ae 0xd7c33582ff0792 0x217e0b383630cd2) (w 0x16a4423898f0255 0x191c305811f13de 0x25d44cd8947130a 0x196412b8453085a)) (q (w 0x1ed4334866f10be 0x291c0b3836306ce 0x47c37641678792 0x8644b3411f9336) (q (w 0x159c1008073014a 0x1ce0e9811f1336 0x237400580090bdd 0x266c4a780731486) (w 0x25542798a4703a6 0x2e3f8868680e7 0x173a2a6c54d0a61 0x192c02c812b0242)))))) (q (q (q (q (w 0x131425e87c90e42 0x16ec573815d07de 0x4f455f83f90b42 0x1ab23e4c4e508a6) (w 0x2b0c08080a90ff2 0x164e1ac858b0b26 0x25e40ff849508d5 0x169c2de81e9039a)) (q (w 0xd641c388b30b26 0x230c3e487270e6e 0x25d43f8821709ca 0x1a24092800a8f93) (w 0x255432087c90d1e 0x59c08f8073130a 0x2a4c3964167948e 0x1a2a0b3c1670e5b))) (q (q (w 0x19da039c6890006 0x26143978641824a 0x255439f87f10ec6 0x35c47b88e68fe3) (w 0xd6400a88c50e9a 0x74c3b1897500b2 0x1fc427989330e5e 0x59c33b89550e7e)) (q (w 0x3dc1b54167948e 0x642078a9f0a8e 0x1fbc4c58a5503fe 0xcb4207c1d30ef6) (q (w 0xac45247f19336 0x1dec54f82190176 0x266c2b387f10e9a 0x27fa3f8c1d309e6) (w 0x140c0a5801901fe 0x1cfc278877b83fe 0xd4451b88f7024a 0x26143ac899b040a))))) (q (q (q (w 0x291c3b181670fe2 0x14fc2a14a9f8cee 0x1cbc33b82050a8a 0x28da29fc4d71076) (w 0x2a7c29f873f0c82 0x1fc44c287590ec6 0xa2a54fca4702ce 0x76c208428b8176)) (q (w 0x1d32145c0bb0516 0x1cfa54fca9f116a 0x261451b8a9f0c82 0x1d8e52387630fe2) (q (w 0xa661a789d30531 0x1fc634381250d1d 0xd0413983a71085 0x28ac47143438686) (w 0xd6c1a180a91506 0xbf43ed434380b2 0x22d4334866f06aa 0x2ac43b18a470cce)))) (q (q (w 0x13b4116886285fb 0x284400d888e845b 0x199c1168679160a 0xbf41a3865d0cde) (w 0xcb43b18a471562 0x223c12b89f69563 0x278c41986670676 0x114c2a4831106fa)) (q (w 0x19a2270c66f09c2 0x19bc21684e1116a 0x1afe35f87be89c3 0x2ac43b184e10cf2) (q (w 0x43c3684ab1948e 0x234e46984b889c3 0x178610085e10405 0x259a501c02f1405) (w 0x1b4a0bec1d302fa 0x1fc41f3831b0a92 0x162c1b843e786ae 0xe0c158890f0e4e)))))))))) (q (q (q (q (q (q (q (q (w 0x1b54042810f0a92 0x1a642a482b0921f 0x24ac1f3890f0d1e 0x1cda1f3c20d133a) (w 0x424369834306ba 0x1c9c35682eb06b6 0x1ad21a1c5490562 0x2d6245cc7311172)) (q (w 0x16f42c588b9116a 0x271e10689c71112 0x8bc2de858b1171 0x13ac04687f103d2) (w 0x26824e3c20d138e 0xd0c4e380e1169a 0x5542b38093039a 0xf9e4c2820d07ce))) (q (q (w 0x1d9439881250da9 0x68401d89e08dab 0x16447189ff02e6 0x68609e82eb06b6) (w 0xafc01482dd08c1 0x47444a85f10512 0xd74184802d013a 0x68439086870c92)) (q (w 0x21740b383ff166a 0x188427280a9065a 0x84410a813d08a6 0x1b542a482b1042e) (q (w 0x278c46182050d7e 0x261452387631562 0x266c2f080bb02fa 0x1a9c1ae8ac0966b) (w 0x42435281251216 0x114c1588211166a 0x1524196885d07fe 0x261410286bf0daa))))) (q (q (q (w 0x230c4cd80bb02fa 0x2ac42f080bf13c6 0x1fc259ac763148e 0x8fc39b811d10ca) (w 0xd6c08488b5014e 0x2cd439386ad05d6 0xf9c35f86d50a92 0x230c0be8985040a)) (q (w 0x2a405d80bf13c6 0x266c5238ab10bc2 0x2c415c4ab18ec6 0x21d428e85d48573) (w 0x1f4c47788e10bfa 0x16142c4858d0752 0xdc44fa8a8314ee 0x138253bc05906a2))) (q (q (w 0x1c341ff8a770226 0x1d942a482b90ebe 0x1d8c17581dd0cfe 0x291c1028ab10e8a) (w 0x138605485e094ef 0x291c461872714ee 0x27be08e89ee8e4f 0x2ac44cd864d0d16)) (q (w 0x85c09e84530c42 0x8143b185490562 0xa643c4855894ef 0xfbc50c807d096e) (q (w 0x1e3c2878abf0796 0x4f448581a10f02 0x10ac02c82eb09d2 0x84410a835b08a6) (w 0x16ca215c5490562 0x29dc2158aeb0f06 0x146c2a4871d09c2 0x4f41028a4707fe)))))) (q (q (q (q (w 0xd6c3b182eb09d2 0x73c01d859889c3 0x23840f58afb1156 0x16142c4858111de) (w 0xd6c274813d019e 0x295459841eb80b2 0x2cc6399874f09e2 0x4740f580850d31)) (q (w 0x178405380190152 0x2cc433f871d0ee2 0xd6c09284e114ca 0x59c4cd83ff05d6) (w 0x230c0ee8ab1040a 0x1c9c2748a470ec6 0x19244f7868687ff 0x114c1588621042e))) (q (q (w 0x1c8c33f87310a92 0x814393813d07fe 0x77455887631336 0x19a2393ca471186) (w 0x23a21ffc0030266 0x203a096c12d0136 0x4b240dc81b0986 0x6cc465412d8622)) (q (w 0x299400c823d01fe 0x152422982b1041a 0x266c33583af069e 0x1962465c67905d6) (q (w 0xac410682171126 0x232c32d86790a92 0x4b4334866b0266 0x19e2096c6671186) (w 0x17621ffca4707fe 0x12840db816913a6 0x286429583810376 0x143c2e586230b66))))) (q (q (q (w 0x17dc2fc87810f1e 0x13a409e82eb0bea 0x17de2298549069e 0x1962287c01914c9) (w 0xebc1c1865b022e 0x143c07f83d307aa 0xd3c1ff85490bee 0xbac33188c31336)) (q (w 0x2ac4393812d0cce 0x19ac52381670ec6 0x1c9c3378ab10e4e 0x3fc3d74727948e) (q (w 0x17842c6823f0152 0x21d436985e7041a 0x15241a4866f040a 0x20ec39b80030eca) (w 0x91c47447af8e8a 0x17b62f68726848f 0x81436987cd100d 0x132c26883470cd6)))) (q (q (w 0x23a42a485030a0e 0x10dc0b387330bda 0x1c9c3d784e91076 0x17b652387631562) (w 0x196424c892b1321 0x10dc52a8aa508ea 0x23c3b1899b0a92 0x26dc2aa861f011a)) (q (w 0x10b417f834906fa 0x114c2a485ed027a 0x1d8c55887270f5e 0x116c11f49b7948e) (q (w 0xac4325820d042e 0x26dc33482050c42 0x10b441d854908a6 0x2ac439387af027a) (w 0x17b41238a470ec6 0x77455887271076 0x17b64cd840e8e4f 0x2ac4393840f1309))))))) (q (q (q (q (q (w 0x280c1454ab19336 0xc261ae830910f2 0x18dc30e89b30a61 0xc042f1881d02ba) (w 0xd643468387095e 0x290c20c866d012a 0x139c0e9842d0176 0x5f43a8845304ae)) (q (w 0xc2439a89e70f4a 0x13cc2f687c50e4a 0xe1c2a645ed9336 0x1536274821707f2) (w 0x193c2a689ef0d19 0x2afc2df85a115ce 0x114c3368b11040a 0x261409e842d1336))) (q (q (w 0x19b2573c7510bda 0x1d0c3e28725024a 0x2b9c3ad84ed0006 0x2b9e2f689850ea2) (w 0x161411e858100d5 0x5cc06881cd0366 0x6405480ff0ef6 0x140c28283470bc2)) (q (w 0x1d4409e842d1336 0x17b44c2820509e2 0x20ec392866d00b2 0x291c3b18ae70e6a) (q (w 0x2612558cab102ce 0x15a439947ef8fde 0x59e1478a368ad3 0x28da558c86f1561) (w 0x123c51b486f824a 0x19e409287408ec7 0x4f440d4ae78eca 0x1cf240dc257085e))))) (q (q (q (w 0x21521c7c38f073e 0x222a42ac3770a16 0xef42ad488b922e 0x181c3e885c8922f) (w 0x2b8657089848c0f 0x1d123b7c0130edd 0x5c3b7491b9236 0xd5c1ad87208edf)) (q (w 0x28e62298a388e7b 0x274a4afc95f0ca9 0x9d61d682750f16 0x1e2e47483610e61) (w 0x20ee1b2835d0e45 0x20ec39083610e65 0x1e2c1b287308bdb 0x14e41b6876e8f17))) (q (q (w 0x14e628884ed1352 0x1dba1b6c05911a5 0x15321c5c38b0732 0x161c3bb454d8b7e) (w 0xd7c4b647779596 0x281c023496d8772 0xc9e1dc84cb064e 0xbfc1a4837d0625)) (q (w 0x281e277843e8627 0x104e55884130a0d 0x250e00189431119 0x1bda113c2271309) (q (w 0x1bde558835f064e 0x144a47ec8fd1309 0x25b437b42a7854e 0x50411281f292db) (w 0xb941d683cc8283 0x240e2658902844b 0x16da2b1c50d0ac5 0xddc3ec45b789ca)))))) (q (q (q (q (w 0xc407e82028fb3 0xba422b88668063 0x74e0e9898481fb 0x21de285837710ed) (w 0x1ce24b3c9671309 0x18e444841f39562 0x39a448c4e30bce 0x22461c388910b2a)) (q (w 0x26120fbc1f71309 0x13e44c244f389e6 0x13f627e898489f3 0x261227dc4fb1309) (w 0x22944c241d583aa 0x237646e8984914b 0x26124d0c1dd1341 0x27244c248019002))) (q (q (w 0x27ee4fd89849393 0x2c424c5c98b1309 0x77458b4b1183ba 0x27f64fe8984962f) (w 0x2a2a4eec9dd1309 0x77429b4a8b83ba 0x3e0ee800e8a6f 0x26120f8c1f11309)) (q (w 0x24544c241f983f2 0x7760ee81a8922b 0x261204cc0991309 0x6b459449858282) (q (w 0x2b4602c8ad09653 0xe361c6839b0edd 0x5ec0b185390a89 0x2a220b1c22f0a22) (w 0xc3a34a898112 0x75426e41f383e6 0x2a5c1fc45198a32 0x2ae61798ab887f3))))) (q (q (q (w 0x1d2a179c9810919 0x2b5a3a5c34d05fe 0xe0407e4ad7896a 0x2236001888c81fb) (w 0x20f203dc07b03ed 0x20f627585810fa6 0x2142589c15d1625 0x4dc03d48519396)) (q (w 0xd543e987d10462 0x81408a836c8fa3 0x29641f5892b039a 0x296633586c9090e) (q (w 0x3dc04c820513fd 0x7fc100814b0152 0x29642a1854709ae 0x2ac411e824101fe) (w 0x129c28283470e8a 0x252448d84f10a06 0x1d344ab86c90cd6 0x2c8e0db8b2292af)))) (q (q (w 0x16de10b83830b6d 0x255a301c6030cf1 0x266c4be4957891e 0x29660a686bc9237) (w 0x2b3656688fb0abd 0x1e1c41180110665 0x461d6847704fe 0xe0422b88bd166d)) (q (w 0x152415a87910a92 0x39215ac3af06a2 0x2b5a072c3d10b22 0x2aa45aa4ad78d8e) (q (w 0xcfe26a833f07ba 0xc52313c62701a5 0x2ac433845278a4e 0x19f458b8668862b) (w 0x108458985e29553 0x139e273823104ae 0x19b2539c50b14e5 0x10844e2423192aa)))))))) (q (q (q (q (q (q (w 0x2c1c1bf8698938b 0x108c55881f286ff 0xaf40c441f38286 0x6d43e98781157e) (w 0x131426381cf037a 0x2b2c46989db0b0a 0x14c4fd813d011a 0x9024fdc3570226)) (q (w 0x51c0c689fd01da 0x2ac440089c90056 0x27ec1028ae10452 0x1ccc28d814303e6) (w 0x2ac411481908287 0x13c59d419183a6 0xaac1d141f38112 0x145434d42a38546))) (q (q (w 0x50c326811d14d2 0x19ac1ce839f02c6 0x16c3a1822f12ae 0x8bc3db86c909da) (w 0x10c110422f89da 0x10ec0ee87228443 0x19ac558874703bb 0xa9c4d183c68087)) (q (w 0x241c0bd81af0086 0x8a44ce884f0ab6 0x13b43648743152a 0x7740c84a9592ae) (q (w 0x1d0c4ab8ab10e8e 0x13b42818a930cd6 0x874530855a83bb 0xd9415181430c9a) (w 0x1efc28181dd087e 0x8bc5498743152a 0x19ac55884ed0d92 0x2e41b546c992ae))))) (q (q (q (w 0x8be4c5832b0dbe 0x192c4cc8a390e6d 0x257e472895e9333 0x10bc1aa82570c0d) (w 0xc4e189888c86ab 0xed61d683b50d55 0x14f655d813d0a79 0xd52303c9490ea1)) (q (w 0xe0c2974355827a 0x13f44a548e5842e 0xef41e0876e9297 0xe761ce838e8edf) (w 0x92a1c7c9490dbd 0x128c36f424b9336 0x1c7c27b871f1336 0x1b7c3f6820a89ef))) (q (q (w 0xa9415684f70836 0xaa638f899b0552 0x2a2c38781250cc9 0x92c12886df0552) (w 0x2ae227bc4f70e06 0xfd43644ab985ee 0x20ce39e883287eb 0x6e23a5c74b1119)) (q (w 0x2ac4527441f883e 0x21d643a888c949f 0x26120f3c4e503cd 0x138c53944fb89f6) (q (w 0x1361a9804c94e7 0x223238bc42f0e2d 0xc0c44648a99152 0x274e1a789d28607) (w 0x2b5223cc42708f1 0xd3c13a4ad58d46 0x244e102891284eb 0x2c8a544c2051511)))))) (q (q (q (q (w 0x10843e54b23884e 0x277612589dc8f97 0x1b4a567c353159d 0x13fc00846d386ae) (w 0x23fe04688fe8023 0xad21b6c20506d9 0x81456642b58212 0x14062a48500959b)) (q (w 0x944288851910a1 0x93c27b84f90dbe 0x1aea38fc71f1336 0x261e1f28987104a) (w 0x21ba412c38f0e1d 0x209641286650902 0x95c4e2852713d5 0x27163c087d3011a))) (q (q (w 0x235249bc825126d 0xe9419241c98392 0x24c15288850a6e 0xefc0a5899b0406) (w 0x16434e870f0c1a 0x28dc3898ac91516 0x92c36f84811562 0x199438f851b04a2)) (q (w 0x255438589370e0e 0x1c3a49bc665040a 0x24dc3818a8b10de 0x94412586df0902) (q (w 0x3dc06142518cca 0x266c2e6832b1376 0x1b7e36f8251065a 0x7dc45282270149) (w 0x178c0ae86bb026e 0xb8c173827d0116 0x1f442e489ad113a 0x1c0c271835704ae))))) (q (q (q (w 0x1c3c1f284230e2a 0x27740e98ab10e26 0x253c3858a370e3e 0x94433284f30e0e) (w 0x22d4240838f0dbe 0x2452383c6df0e0e 0x130c2a84915865a 0x13ac0f08317098e)) (q (w 0x3438341e1827a 0xff200bc0170026 0x199a164c2c9004e 0xa1423749119222) (q (w 0x133c268886d03fe 0x2ac451b8505091e 0xa161a384cf851e 0xd641fec7bd0e69) (w 0xd1c33682850e4a 0x1d0c5a283fc850b 0x1c1a142c347050a 0xdea4b4c9691496)))) (q (q (w 0xdee411887f059e 0x6dc24c81a510c1 0x115610884548933 0x1842367c6cf03dd) (w 0x147c54d81d10d96 0x2c3c18b845d06f2 0x16f4411815d103a 0x97412f85b50b76)) (q (w 0x108c09e881303de 0x138c17f84ff07ca 0x23cc56e44e3911a 0x23ce27f80b30506) (q (w 0x13e027813b1069 0x131c1828a8911b1 0xa0420149a5934a 0x245c23180168807) (w 0x118e5498678922f 0x29cc2eb84570a5d 0xef400b4afd95fa 0x98c23b8402877b))))))) (q (q (q (q (q (w 0x14b422b8859097a 0xdf44638a730a5e 0x2bfc2a04a738f1e 0x150416c81fa95ff) (w 0x135c57f82030402 0x6cc4864aff8402 0x14065668500921b 0x167410883a910a9)) (q (w 0x9e417586c713c2 0x158c2a549e184f6 0x9942e085ab0492 0xb040b781b70276) (w 0x6ec02c89e11226 0x9ee13d827905d6 0x26924dcc2111371 0xd124e9c05913a6))) (q (q (w 0x2212024c049008a 0x49432848859336 0x245c3d546518c76 0x1144464491793ca) (w 0x13540248aee9193 0x2fc54885450522 0x203a1e1c3c31562 0x108c09e86e7098e)) (q (w 0x2ae419f85448847 0x2ac441583b907ba 0x27142c2435f86be 0xd8422749c581a6) (q (w 0x1efe2768ab10f7e 0x113e3ba837d0e7d 0x156c3b784690f7d 0xdcc48bc9170f56) (w 0x17fc02c85648edf 0x296c28245ff840a 0x121c4f9886d09ae 0x12cc495822b12fa))))) (q (q (q (w 0xdfe4cd837f1562 0x30426b898114e9 0x2ac457f85450a8e 0x135c237854295ff) (w 0x281a237c2010406 0xcf42828507099e 0x2ac457f83c108de 0x9dc13e80b495ff)) (q (w 0x22d41bf8afe84ef 0x133e1b084ce86ff 0x1d421bfc76f06fd 0x252407f8725138a) (q (w 0x2bfc4bd84cf108e 0x234558875313de 0x1a344cd866d040a 0x1e9445a8735070e) (w 0xdcc1bf8285122e 0x176c2af80d286ff 0x174405783b10b1a 0x16445588e31086)))) (q (q (w 0x10c608482eb0862 0xbbc0838627093d 0xdfa24fc059037a 0x19a21b9c37306be) (w 0x8542d64b4b9696 0xe34078435f8422 0x266c07d806900c6 0x1a622981e081f7)) (q (w 0xa5a0c0c99b0301 0x16b417685530076 0x4ac4898185037e 0x23bc47081e70e2e) (q (w 0x1642c285890b02 0xf3a38bc42f027a 0x15e42fd806701ea 0x15e6176812b0b4e) (w 0xf3c12a83ab04ed 0x17ec57b89d5052e 0x16ec2de88ef11c2 0xbb42bc8af903ce)))))) (q (q (q (q (w 0x4f403e810900b2 0x22413080af085e 0x60e4cd818284c3 0x24aa43ec99b10f9) (w 0x266c505492b9336 0x1a564cd86949417 0x25fa538c99b14e1 0x266c52e497f9336)) (q (w 0x8764cd821c94bb 0x268a2d2c99b0b49 0x266c1fd49a39336 0x27be4cd89ee87f7) (w 0x12ca253c99b094d 0x266c59444b39336 0x24fe4cd893e9653 0x25a2110c99b0441))) (q (q (w 0x83425949699336 0x6dc0a689209337 0x6043294b239646 0x2cfe1068b3e8ca7) (w 0x1d721cec17b0739 0x2ac420e843b00d2 0x1ab4442868e80d3 0x1a44042836c9243)) (q (w 0x1ce2057c35b1446 0xc54217c75d024a 0x23bc48945799562 0x96c0c385890d96) (q (w 0x2cec4ed80d306da 0x164102813d0bfe 0x19440e48b168bff 0x1cd21aac35509ce) (w 0x17fa273c751024a 0x26a41de46518212 0x279428885a50a8a 0x1cdc32886a693cb))))) (q (q (q (w 0x34a328c4290e02 0x20f435685850212 0x1641028651024a 0x192c13083708ca3) (w 0x1a9c38b89ef0212 0x19f403e87010e6e 0x834328808d0112 0x2b9c42e83c30966)) (q (w 0xcb410289490af2 0x27942478a371562 0x4f41aa48339066 0x19c433489490cde) (q (w 0x2ac41b988b51066 0xdce57f848f146e 0x25b433688b509cd 0x123c51b83731292) (w 0x2bda267c4cf15fe 0x16402680d111e2 0x168430f849881a3 0x4417287f68c3f)))) (q (q (w 0x238456989d28fef 0x16242a985810f0e 0x4ec17385850b06 0x43c59d8b3901a6) (w 0x10a402c8279042e 0x44c59c4ad389ca 0x208c18c49d385da 0x160c262813b0272)) (q (w 0x43456887a71676 0x85c042842900b2 0x22b452c840695a3 0x20f42f384c50c1e) (q (w 0x85c1c3874b133e 0x223417f808d09d6 0x40410b833689d7 0x7a24cfc0b1010a) (w 0x160c2c087870fe6 0x2a32067c0cf0b0a 0x2d045204a8d89da 0x246442985f49483))))))))) (q (q (q (q (q (q (q (w 0x2bf248cc2eb079a 0x20742fa8637044a 0xdf41a48313118e 0x9e42148842918f) (w 0x25962148964903b 0x15e02b82ed1039 0x139410b838310ad 0x1c8c1ad866a90af)) (q (w 0x23243d5435b8d9a 0x140c1c58475083a 0x5ec4838369074e 0x13b41fa85050a8a) (w 0xbac464c35b0a22 0xf4562481d899e 0x30c0cd86310246 0x1eac05480f712b6))) (q (q (w 0x11bc0d881ab03b6 0x293c58d87a10716 0x15140bd890708ce 0x14441fa86c91562) (w 0x1da42f2873f07eb 0x1b240018ab1103a 0x268a40ec4cf06b6 0x268e5278543035e)) (q (w 0x207408781050cb6 0xfd4039481d8a22 0x1b24558869104f2 0x268c33d4073899e) (q (w 0x207432c80730212 0x2076267835b0a22 0x256c061819b14a1 0x6ac10e81db0f56) (w 0x1e841c5846f0362 0x241c170895f149e 0x43c55888c902f6 0x1cbc33386870e42))))) (q (q (q (w 0x133c3648003103a 0x2a410283368007 0xe9c1eb846f041a 0x1b24558854502f6) (w 0x133c142866d0a22 0x19b434680850f8e 0xe9c49f40038006 0x85c1c185491232)) (q (w 0x2b5a3e3c67909ca 0x188c51e86150a46 0x142c28684591046 0x17cc2fc84b5097a) (w 0xf5442b886714fa 0x139410b83830a92 0xbac1ad8425021e 0x1c143a3866b0e9e))) (q (q (w 0x12d655884cf0e9a 0x2a742fa82050b6d 0x1dac04283830a92 0x2ce2285cab10ce2) (w 0x11ba51ec20500b2 0x11d416d8a670152 0x2af426b85450a86 0x10940428a3c94cf)) (q (w 0x2b5e1a782eb04f2 0x208c31186c70809 0x17e41d686150a46 0x143422c84570be6) (q (w 0x219c1ea8919097a 0xe0c2a488570fb2 0x198c33c84e5042e 0x13fc13c842515ae) (w 0x142e175834f0a16 0x3fc08787c71445 0x142e1a78ab10a16 0x33c05680b315a5)))))) (q (q (q (q (w 0x85c042820500b2 0x1dd433b84ff09ca 0x142c3b487190eda 0xc25a834f1562) (w 0x210c18e88e2896b 0xbac1a7820500b2 0x2ac4348842504f2 0x1096267868b0a92)) (q (w 0x26841e2820908e1 0x268611f893f0442 0x424089867b0c7a 0x1a5c558842501fe) (w 0xc25a86590d32 0x4644af8856896b 0x1a942a2893f0a12 0x1cbc2a483a7075e))) (q (q (w 0x7c2ab4857821e 0x16542c781ed01ce 0x2cc05880d9115a 0x17f4260850d015a) (w 0x21dc36c8a4101ca 0x214087885711ea 0x1c8c37e835b0cce 0xe0c10b84e5099e)) (q (w 0x1cc4343872f0a92 0x299a25ac003096a 0x299e13c8ab107ca 0x23dc35581d90441) (q (w 0x2b4419b899f0c9e 0x1d541428709040a 0x1d4c13c84ff010a 0x2ac400e82171562) (w 0x1d0c34680030f4a 0x12d4267866d0e4a 0x193c4d086aa803b 0x7407f810d0202))))) (q (q (q (w 0xc25a866d0d1a 0x81436940039562 0x151426585050bda 0x1b243a7866b051e) (w 0x17b43de44b5899e 0xd5c51a45ed8e66 0x152425a83a70bda 0x19ac3a7810f042e)) (q (w 0xa3c267874d0d92 0x4ec0f944b58006 0x1e2c3de413b840a 0x2a419b48e991d2) (q (w 0x5ec29c846f041a 0x81447484670ab6 0x2141478ab1099e 0x1ecc3ed446786a2) (w 0x223414784670fb7 0x119c08787da88cf 0x12d4001828f111a 0x7c0c5857288cf)))) (q (q (w 0x16e417882e912c6 0x23c40a83751122 0xe0c10b84e50692 0xb6c17948158a92) (w 0x132c268886d0a8a 0xf42265cab10a06 0x16142fa80cd063a 0x28dc2a482050b6e)) (q (w 0xe0c1a88085051e 0x2aec41788e48b6f 0x1ecc51d866f08a6 0xc543398549102a) (q (w 0x16dc331828f146e 0x119e23384b50006 0x704246887d0a85 0x196c12083c5038a) (w 0x43c082893f0222 0x119e558846701fe 0x223434c81990d11 0x19ec585893e820b))))))) (q (q (q (q (q (w 0x22a41818777074e 0x29ac58386890cfa 0x13fc0828549040a 0x1a5c1a88ab10d22) (w 0x19f62fd8500960f 0x1a2c0018b070cb1 0x1b4a583c467099e 0x8145358689100e)) (q (w 0x3fc32c81050a92 0x119c3458697160e 0x1cd2233c003099e 0x66644687a50332) (w 0x183c45684790d79 0x20f447985e7098a 0xbfc3a5838712a6 0x85c1028a6b0e6a))) (q (q (w 0xa14384819909ca 0x1d4c27f80850eaa 0x1d643a1868d1562 0x133c00184670cda) (w 0x40409489de8007 0x161456180d30152 0xe1c4ba8059107a 0x85c4aa873306b2)) (q (w 0x133c36487230e9e 0x1cb40014359810a 0x161447b8ac28253 0xe1c4a9883d039a) (q (w 0x23de10b80850e72 0x73426b895314c5 0x33c05480b10402 0x214558805911ee) (w 0x25544ba821709ca 0x46c1dd893e91ef 0x23dc39088d70d4a 0x1cb44aa8413068e))))) (q (q (q (w 0x2b521acc35912ea 0x63e11f8241031e 0x7a21acc3590005 0x80445681cd12ea) (w 0x1eec4a180a90bce 0x85c5a586691552 0x118c4aa866709ca 0x133c1ac866b062a)) (q (w 0xfe455d43598006 0x4f42a643f9827a 0x109c550874508a6 0x4543a3866b0e66) (w 0x25544ba8ab1099e 0xd340348506822b 0xd9c5588739070e 0xe2034c08512ea))) (q (q (w 0x124422c860f009e 0x13140e781d1092a 0x254c45982d5107a 0x1d7c17f8387069a) (w 0x21410b870d0e6e 0xfe4550842709fe 0x19ba034c97500d2 0x19a451d808f0a7a)) (q (w 0x255408a8069062a 0xd9c1478a3712ea 0x4a410b800306b2 0x2bb40d6818e8253) (q (w 0x1a4456780a90162 0x222a0c7c6591562 0x183c30f856f083e 0x78429285211146) (w 0x138c2118abf0b7e 0x2a843478453027a 0x25d4213818f0d0e 0x25543448aa9069a)))))) (q (q (q (q (w 0x1964549869909ca 0x1a44267868b0792 0x1a5c34986831562 0x1d3a094c1290006) (w 0x205c3b546c98d92 0x2ca23b5c1291562 0x27bc08b86030fce 0xbac13c80590d6a)) (q (w 0x1e9439886cd1592 0x1b240948205102e 0x1dac55882c7099e 0x4a240cc1291032) (w 0x206414788e9102e 0xe745784819899e 0x4a440c874109da 0x206626786c9111a))) (q (q (w 0x20643ba88170e7d 0x133c364888d0252 0x44c02a88e28d93 0xeac13b849e80ab) (w 0x27bc35484750c9a 0x4a453e8a5d0a8e 0x109c2a4820509ca 0x2ac43a3835b0e46)) (q (w 0x133c36487050e92 0x94c14943ab874e 0x134c0d581cb13ea 0x27bc11e80a9087e) (q (w 0x277c28185450a8e 0x81402c8129041a 0xd6c39182eb084e 0xe9c2678ab10e8e) (w 0x2dc08b80308a8f 0xddc05484310d52 0x28f442088e300fa 0x151c09d8a7d0756))))) (q (q (q (w 0x8142728129074e 0x16417584270a92 0x2ac43a3835b0e46 0x133c36487050e92) (w 0x2aec53e82648a8f 0x154c3c085c506be 0x1f413e85f50abe 0x20fc42183d30112)) (q (w 0xc442728547141e 0xd6c3a4870509e2 0x109c10280591646 0x2ac43a3872305d6) (q (w 0x1d1e3648549099e 0x44c35481810c99 0x133c09487470212 0xe9c52e474794d6) (w 0x81415c86af0d53 0x6062a48ab105d6 0x2b8c13d81e314f9 0x17e42cb85a90c46)))) (q (q (w 0x153c19885fd0bea 0x210c54183d3107e 0x13940c08a0f009a 0x1c441a88549040a) (w 0x1641758ab10ece 0x1d9c08986528ecf 0xae435782c70252 0x152439482eb040a)) (q (w 0x154a3b3cab10d92 0x2c0c19c8a890166 0x26e42d686150a52 0x152427285010796) (q (w 0x1a821d4c3a906a2 0xea61d383a914ba 0x2aac56c83811349 0x26c420a81bb0752) (w 0x1e1c00886250bf2 0x23842c688ad0f1e 0x17442e485c710fe 0x16415c88ab1646)))))))) (q (q (q (q (q (q (w 0x814272827905d6 0x2ac416383510a92 0x1aa435248ab89fe 0x2cf2354c8ab075e) (w 0x21543fb813b01fa 0x19244af81131326 0x152410284e513de 0x1cac55882c706a2)) (q (w 0x264e35488ab0dfa 0xc1c47780dd0dad 0x2b342af81b70b12 0x8142ed85d915ea) (w 0x9fe13f828309fe 0x115c352890d1199 0x15241c082b505d2 0x45c594438186a2))) (q (q (w 0x9fc53d80a91222 0xd442a484e50702 0x83437e872b09fe 0x3ea13fc2150422) (w 0x8ec0bf81d91022 0x1a943248ab112fe 0x42607f81090226 0x22ac55882c704fe)) (q (w 0x9fe4c9820d0d52 0x1764423895f1645 0x1f643fb838113de 0x1bf439584ff0a92) (q (w 0xd4455882c7041a 0x84410a827f0212 0x8142728993041a 0x4a43b386a91156) (w 0x1d1e3a386c90622 0x19f61a8858b0cf9 0x1ba3a3ca6b0e8d 0x24fc054864f01fe))))) (q (q (q (w 0x109c14289df13de 0x1d4c392805904f2 0x277e10283a71562 0x16a43c380250581) (w 0x6f44e885d10b8e 0xa144f7864f05de 0x2ac43a98279084e 0x28a4102872513be)) (q (w 0x4a426787470e86 0x2a402a474789e2 0x27bc594865512be 0x1acc1a882c7022e) (w 0x1da4102872f1592 0x1da409485e51562 0x59c267874d1562 0x196a3a3c7470eb2))) (q (q (w 0x59e1d783a714ba 0x1b7c0778b5b0591 0xe3400b826d012e 0xf1405e80f91256) (w 0x36c52e8b29047e 0xc2e278830b022e 0x27bc31d810b00ad 0x19ba085cab10ce2)) (q (w 0x42c32d830b14ce 0xd6c558867102ce 0x152433581290cce 0x133c3a3866d0d92) (q (w 0x19dc5358ab1058e 0x104a3a3c9550e8e 0x104e3a384cf06d2 0x1ddc3698b3f0c99) (w 0xd5c046837d040a 0x133c3a187330a92 0x1cce3a386c90252 0x44c4cc867d0c49)))))) (q (q (q (q (w 0x27bc265864b0876 0x1ce439d8701084e 0x8fa39cc5491562 0x8342fa82690c7e) (w 0xdf436987d30eee 0x81439c808d10ea 0x1b24094854906a2 0xd4639984130e8e)) (q (w 0x2ca41d380a90c51 0x3843558aed14ba 0x2ac43a984ff050a 0x11545a388fe81c3) (w 0xed409c814d0b02 0x18a44ec8a010b0a 0x3cc058859f020e 0x193c02981bd01c2))) (q (q (w 0xbfc102842713de 0x1d5439a8b1109fe 0xd443a98709050a 0x13940948ab10e66) (w 0x5aa399c7470d92 0x179c10881e30b52 0x115c1318313118e 0x109c2a484e508b2)) (q (w 0x198c56d80910102 0x29cc250828303be 0x208c3118abb0666 0x17cc2fc87810f0e) (q (w 0xf3404080910bea 0x18ec17881670faa 0x139409489ef131e 0xdf41a482ff0a92) (w 0x1d1c334867309fe 0x109c36484cf0cd6 0xa3c399866d062a 0x2e438344138826))))) (q (q (q (w 0xda43f287ba8e67 0x28dc33b828f011a 0x1d34558876909ca 0x1d64227873f099e) (w 0x104c3a386c90a36 0x104c08f81288827 0x104c26789568827 0x15a64a4856892af)) (q (w 0x221410081cd015d 0x255c05480b10d5e 0x2ac420989490eba 0x214546868c8d5f) (q (w 0x1a543a880ff0bfe 0x2a4c4a487550e12 0x104c214895706a6 0x2ac44a4842e9527) (w 0xd4c51b442f8826 0xe9c115891a86a7 0x21403e80d10d22 0x90436780ff0112)))) (q (q (w 0x83420e84a7027a 0x1abc2598a650eba 0x104c55884cf1292 0x164147820512ae) (w 0xc1456f46af8792 0xacc2e085c50ba6 0xb8c3c388e11362 0x2ce42c1858905ce)) (q (w 0x43c2ff813b01a6 0x10a402c8205010a 0x2524368408584f2 0x183449680ce8da3) (q (w 0x104c4e986d109d2 0x2b2413c842900b2 0x1d92368c957040a 0x24742da476587f6) (w 0x186c13a888908f6 0x7fc2a780a9039a 0x52c0a6814f0406 0x252436887650c1a))))))) (q (q (q (q (q (w 0x10a402c848f010a 0x255c10286af04f2 0x104c558899b0826 0x24864a489209337) (w 0x7641668a0b0c59 0x123c10181ff0152 0x2484306814b059b 0x2b242098059010a)) (q (w 0x266c4ab82050d5e 0x282e4908412810b 0x16043c088051095 0x4ac4ec85a1015a) (w 0x4f4306814d037e 0x104c24789d31416 0x2b2413c842900b2 0x274e4ab82050d5e))) (q (q (w 0x1f4490884b0c19 0x84410a89d30112 0x1644cd8085042e 0x8143578ac90826) (w 0x110c220499b92ae 0x1abc27f82791336 0x1c32357c9570826 0x25242e484b30e36)) (q (w 0x90c38888c10852 0x8144ab84131562 0x2ac44aa87528487 0x181e4aa86068ea7) (q (w 0x104c54982cd0f49 0x81402c860d0296 0x1abc3a9860712ae 0x133c14785690486) (w 0x104c2478a370826 0x13ac05889208ad3 0x10a413c8acf11e6 0x206c217844109fe))))) (q (q (q (w 0xc4410284130486 0x15a4046895705fe 0xd4c209848f146e 0x255e4ab8413091e) (w 0x17e4370887b079d 0xa5c2e388e11046 0x211c31d838305da 0xa3c44281190cb2)) (q (w 0x3fe07f82790852 0x1e040ac800f1051 0x2984032860f0406 0x12940cb86e10f96) (q (w 0x60c4958475090a 0x76c2a289f30a86 0xebc55e84d703b2 0x4f412080ff0cb6) (w 0xfec33784a70cf2 0x14144a485030966 0xf24267866b1562 0xc5421484f10826)))) (q (q (w 0x13c64ab866912ae 0x8c427887630825 0x19a64ab866912ae 0xda4438815f0cdd) (w 0xc442098ab10ce2 0x22341be83c9051e 0x19a426789570cd6 0xf264a4841286fb)) (q (w 0x1804304814f06f5 0xe140408091130e 0x95c09e817507ca 0xf24337815f1036) (q (w 0x19cc18a84ff0852 0x25d43358669111a 0x133c4ab837d0cda 0xdf6209848f146e) (w 0xd3c1a584470cd9 0x19ac209848f146e 0x255e4ab837d099e 0x208c204887b12c9)))))) (q (q (q (q (w 0xcac0fc89be9047 0x24544ab874f03a6 0x22044b4491592ae 0x20044b3822e92d3) (w 0x22d44ab82291292 0xe0c54e4915922a 0x7e40608706953b 0x74c345832b1102)) (q (w 0x262c399468b92ae 0x2a7649c8a9c8e67 0xc4432e89690cd5 0xc464ab81d303f2) (w 0x74c41d89690e45 0x255c3dc483b92ae 0x2a40878a9c8f73 0x1d344f8832b0d16))) (q (q (w 0xc4441d87b906ba 0x29b40e981f9122a 0x802188c9571292 0x1cce4ab81d30e66) (w 0x1da63b48ac90d65 0xebc59b85091491 0x83405c86a50a86 0x7c43838159035e)) (q (w 0x8bc0ff810f0706 0x27c419586871316 0x1ca451b84ff0a92 0x7e455889150cce) (q (w 0x29b4366832d03a6 0xe9c50b466792ae 0x29c41c1814b1046 0x27c427d865903fe) (w 0x19dc27f854905d6 0xb1c0e98915062a 0x199c53686cd1562 0x29fc33d431592ae))))) (q (q (q (w 0x152417585fb0572 0x4dc0b787690b4e 0x1c1c42d814b0172 0xcac4c5822f03fe) (w 0x199c18a805913e2 0xb1c188832d0d9a 0x2ac448a894914da 0xb1e4ab81d303f2)) (q (w 0x255c0e9835d12d1 0xb1c4a5874292d3 0x255c0e981f912d2 0x4041d383348e87) (q (w 0x9e402c868d14e2 0x1c9435589f109f6 0x23f44a58733050a 0x29b43a187530462) (w 0x255c0e981f9058e 0x145c1d28902858f 0x29c42a183f70efa 0x216c0d780b90fde)))) (q (q (w 0x8bc0ff870702b2 0x27c419584fb1316 0x25a44ba89150a36 0x2ac416381d303f2) (w 0x7da163c9571292 0x255c19541f792ae 0x13ce4ab84f28657 0x23720e9c95703a5)) (q (w 0x255c4c548dd92ae 0x13ee4ab84fa9317 0x13bc55a894915fd 0xf6449d42c7858e) (q (w 0x56427d87b914e2 0x262c52381d303fe 0x23740a342c7858e 0x256c1b582c703ee) (w 0x21ac538833d01ee 0x1ee40ff815902f2 0x13cc0e9832b1316 0x1562))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2755201 : (runProg 6 (evenMask 217) (s2755201,get4 s2755201 0) p2755201).2 = 0 := by rfl
set_option maxRecDepth 65536 in
private def s2379928 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359079) (lf 57349) (lf 57349)) (lf 89464347610309477081071657) (lf 181425459019852) (lf 11611513069)) (node (node (lf 112710479028365) (lf 126450683936840) (lf 57349) (lf 57349)) (lf 1417393) (lf 1744981) (lf 3557466229)) (node (lf 10256632902662937002007) (lf 16711606457) (lf 68724644913245) (lf 12819751163)) (node (lf 10537394337) (lf 11879784639) (lf 107595726417583856952295525) (lf 3309867))) (node (node (node (lf 13221568645) (lf 3424633) (lf 57349) (lf 57349)) (lf 1433773) (lf 14832672973) (lf 14027661549)) (node (lf 3422740499) (lf 93088026142251970527117365) (lf 1777753) (lf 15504187639)) (node (lf 84628054252186994437439513) (lf 4228358203) (lf 86325421940957) (lf 3260675)) (node (lf 1351717) (lf 2755557662789) (lf 109417447891175) (lf 3506487))) (node (node (node (lf 10134610055) (lf 109955995861016) (lf 57349) (lf 57349)) (lf 12684927149) (lf 14966989007) (lf 680059)) (node (lf 29139004497941) (lf 12648611995703) (lf 84129351377113) (lf 828789891161571577)) (node (lf 981886983147323547) (lf 68721423376445) (lf 10672103647) (lf 3244301)) (node (lf 594574118403506341) (lf 594600509367222469) (lf 22548109369449) (lf 3490121))) (node (node (node (lf 40134926082057) (lf 100059183480884) (lf 57349) (lf 57349)) (lf 16040468655) (lf 13490577617) (lf 1728763)) (node (lf 117106915090581) (lf 22543545589817) (lf 14161780955) (lf 51134606614653)) (node (lf 122605681254559) (lf 139099832230077) (lf 88525250470113) (lf 3244315)) (node (lf 74229317181607) (lf 99132212824727516000862281) (lf 92925444530409) (lf 3490133)))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 57349) (lf 57349)) (lf 128104178966697) (lf 14631420108) (lf 201213715529839)) (node (node (lf 113811198632079) (lf 123151746498644) (lf 57349) (lf 57349)) (lf 1466419) (lf 102759432843301786334412885) (lf 12148744437)) (node (lf 100615985455255) (lf 11342880953) (lf 15951307907165) (lf 104468504822010)) (node (lf 9732087969) (lf 10806042813) (lf 90722931646693) (lf 3244337))) (node (node (node (lf 13221666949) (lf 3391869) (lf 57349) (lf 57349)) (lf 1417261) (lf 9464160461) (lf 96770983788782)) (node (lf 14161191059) (lf 93091567845043334852001845) (lf 66525353123929) (lf 12282814711)) (node (lf 75327352250521) (lf 8254906427) (lf 5756303001884630401245) (lf 3326211)) (node (lf 55528894308389) (lf 11953508229142981181509) (lf 7306018669554367791335) (lf 3195197))) (node (node (node (lf 7305658333200028598407) (lf 86863433138204) (lf 57349) (lf 57349)) (lf 15905956013) (lf 16040648911) (lf 417875)) (node (lf 46732801155093) (lf 93696104550848436512423991) (lf 84129351278809) (lf 828781094263226617)) (node (lf 85837127663775208867840029) (lf 68721423261757) (lf 70923936571489) (lf 3195157)) (node (lf 1368103) (lf 1468176782292746311) (lf 136904567480553) (lf 3260747))) (node (node (node (lf 92919001292937) (lf 125351037927476) (lf 57349) (lf 57349)) (lf 16040190127) (lf 15101173969) (lf 1466579)) (node (lf 117110136152213) (lf 66523205394489) (lf 16846151899) (lf 114850166959131156764639357)) (node (lf 8191210130731634524319) (lf 17046121701439) (lf 720690304085901537) (lf 3309861)) (node (lf 127002654204071) (lf 75330573885641) (lf 92922223468777) (lf 3211615)))) (node (node (node (node (lf 2483101701) (lf 3211631) (lf 57349) (lf 57349)) (lf 5018343147148464668841) (lf 6241689677) (lf 1695983)) (node (node (lf 82209907429023758373994513) (lf 1867876) (lf 57349) (lf 57349)) (lf 3959873587) (lf 102759433059461374577147989) (lf 14296064245)) (node (lf 819728810064887959) (lf 136900540539065) (lf 86326764069085) (lf 53334435143809)) (node (lf 123705327067297) (lf 87972742922430) (lf 6051414895859687244005) (lf 3391797))) (node (node (node (lf 2617319431) (lf 3178881) (lf 57349) (lf 57349)) (lf 4093943853) (lf 4765392975) (lf 811125)) (node (lf 7748434236364146507923) (lf 81926301360309) (lf 13748795088985) (lf 31342055137401)) (node (lf 7969822190144826032281) (lf 12014035131) (lf 17048537931871) (lf 3457285)) (node (lf 10773348901211628470309) (lf 73131282211013) (lf 1908841) (lf 3227973))) (node (node (node (lf 22541666148361) (lf 1277980) (lf 57349) (lf 57349)) (lf 7449485359) (lf 53331213541457) (lf 1859829)) (node (lf 46732800991253) (lf 83024336642231) (lf 684683496225669337) (lf 3960168571)) (node (lf 121505498439837) (lf 16980074685) (lf 106386653294212823728767073) (lf 3277079)) (node (lf 56628540153895) (lf 73681105125575) (lf 13490774249) (lf 3211601))) (node (node (node (lf 110511187435657) (lf 116553871179830) (lf 57349) (lf 57349)) (lf 9348600668209) (lf 9732628689) (lf 6778986613)) (node (lf 17043705503767) (lf 66522131636281) (lf 1810525) (lf 114850166887069163874943101)) (node (lf 9347526811681) (lf 1532095) (lf 194620404039779) (lf 3408169)) (node (lf 1035901593789513895) (lf 5018487279930874314953) (lf 24747401060461) (lf 3490145)))) (node (node (node (node (lf 4630814725) (lf 3391859) (lf 57349) (lf 57349)) (lf 8559901840917436612777) (lf 873308237) (lf 14027694319)) (node (node (lf 7674638256167648870545) (lf 125351038287968) (lf 57349) (lf 57349)) (lf 9866485939) (lf 5461335245087881969877) (lf 6913204343)) (node (lf 84626873444406688246579225) (lf 16711360697) (lf 112714237878493) (lf 3195139)) (node (lf 9732038817) (lf 46734412161093) (lf 108201443931164866220195943) (lf 3522869))) (node (node (node (lf 4765048839) (lf 1179664) (lf 57349) (lf 57349)) (lf 11074412717) (lf 7449665615) (lf 811127)) (node (lf 46730922057749) (lf 9002677730887414988981) (lf 136904298897625) (lf 113641093475485347491004537)) (node (lf 10404369013425695866907) (lf 9224065689066677960891) (lf 87425873092831) (lf 3383707)) (node (lf 125906229469349) (lf 125908377247941) (lf 40140295430249) (lf 3211591))) (node (node (node (lf 40133852176393) (lf 1376296) (lf 57349) (lf 57349)) (lf 1007149103) (lf 9352359026769) (lf 1859831)) (node (lf 117108257218709) (lf 9076473715480616960183) (lf 8255168603) (lf 1794299)) (node (lf 8117414146137895731357) (lf 16980025533) (lf 88525518921953) (lf 3408153)) (node (lf 10847144885804830359591) (lf 4952433418313) (lf 16711983337) (lf 3342673))) (node (node (node (lf 9887797121269524201485) (lf 116553871327304) (lf 57349) (lf 57349)) (lf 9732219057) (lf 14698586323) (lf 5705277557)) (node (lf 30237039730711) (lf 84124787728569) (lf 68725181735005) (lf 846806488694341885)) (node (lf 53327991906337) (lf 1433791) (lf 20345596436581) (lf 3162411)) (node (lf 4951090962473) (lf 5018559341923764043977) (lf 13759193325) (lf 3391845))))) (node (node (node (node (node (lf 141838207991812) (lf 3457383) (lf 57349) (lf 57349)) (lf 89464347610309477081055273) (lf 1695949) (lf 95124736221421)) (node (node (lf 918828892453634189) (lf 136347496546376) (lf 57349) (lf 57349)) (lf 9732169905) (lf 11551113896021) (lf 16980582645)) (node (lf 100615180198039) (lf 84123982422201) (lf 15948086779997) (lf 12819620079)) (node (lf 123705595519137) (lf 10806042815) (lf 107595726417583857220780133) (lf 3326251))) (node (node (node (lf 10000375941) (lf 3473785) (lf 57349) (lf 57349)) (lf 1532077) (lf 15906414797) (lf 114364780478702)) (node (lf 5570224147) (lf 93091567917114122761027637) (lf 40138684670041) (lf 12282962167)) (node (lf 84628054252186994437423129) (lf 3423051835) (lf 86328643166429) (lf 3285391)) (node (lf 29140078370853) (lf 55531042086981) (lf 91825261846759) (lf 3522871))) (node (node (node (lf 11208417415) (lf 1245208) (lf 57349) (lf 57349)) (lf 9463701677) (lf 16040730831) (lf 417915)) (node (lf 46731190542357) (lf 12647001382967) (lf 136902688383193) (lf 828781095068549369)) (node (lf 981886983147339931) (lf 15945938935869) (lf 10672005343) (lf 3490065)) (node (lf 1026893294352007333) (lf 1630279) (lf 22544888143977) (lf 3162443))) (node (node (node (lf 79791760605864921162366985) (lf 109955996090420) (lf 57349) (lf 57349)) (lf 12819161263) (lf 15101190353) (lf 1466619)) (node (lf 117110136316053) (lf 13747452567609) (lf 16846135515) (lf 33542420570237)) (node (lf 122605144383647) (lf 139098758488253) (lf 936867484514631905) (lf 3277083)) (node (lf 127005875314855) (lf 99132212824727516806168649) (lf 13490921705) (lf 3539285)))) (node (node (node (node (lf 9798992004) (lf 3309933) (lf 57349) (lf 57349)) (lf 75328426123433) (lf 4631175245) (lf 1892591)) (node (node (lf 927837189743706255) (lf 125351038189652) (lf 57349) (lf 57349)) (lf 3691421747) (lf 102759433059474568448196693) (lf 15370002677)) (node (lf 100614374940823) (lf 10269139129) (lf 105177579882629007613313117) (lf 104468504756474)) (node (lf 123704790212769) (lf 10805977277) (lf 7232222684961165820133) (lf 3309873))) (node (node (node (lf 13221798021) (lf 3441021) (lf 57349) (lf 57349)) (lf 2483429421) (lf 9464291533) (lf 96770983788780)) (node (lf 10403111059) (lf 93091567845043334852050997) (lf 13748794990681) (lf 2039929)) (node (lf 119307817361561) (lf 8254611515) (lf 5756519170268697673949) (lf 3350935)) (node (lf 55525673082917) (lf 11953508229143518085189) (lf 6125427048836956487911) (lf 3277117))) (node (node (node (lf 1122313) (lf 98959537438748) (lf 57349) (lf 57349)) (lf 1433647) (lf 16040845519) (lf 111827483358109623317872756)) (node (lf 29137393917973) (lf 93696104550835242372890679) (lf 1117002673784783065) (lf 2056315)) (node (lf 85837127663770810821328925) (lf 11658468379566748942397) (lf 106390194852906591895404641) (lf 3277077)) (node (lf 30239724216359) (lf 1468176783903408199) (lf 110516288413929) (lf 3293515))) (node (node (node (lf 110511187337353) (lf 126450683772980) (lf 57349) (lf 57349)) (lf 8781289794697579331759) (lf 9732464849) (lf 6567986770423941349620)) (node (lf 6641422427458360197269) (lf 66522131652665) (lf 10403700955) (lf 114850166887073562726711421)) (node (lf 1318945) (lf 17045584797759) (lf 720690304085885153) (lf 3211559)) (node (lf 603582417304092839) (lf 128107668873417) (lf 6199006865046627991785) (lf 3408225)))) (node (node (node (node (lf 4630585349) (lf 3244399) (lf 57349) (lf 57349)) (lf 8560118009300698579113) (lf 7315431501) (lf 1433839)) (node (node (lf 82209907429036952245092369) (lf 1884262) (lf 57349) (lf 57349)) (lf 1275519027) (lf 81926838444245) (lf 12148580597)) (node (lf 1253401) (lf 136899466797241) (lf 139102516895965) (lf 211112675999873)) (node (lf 9732071585) (lf 87972742889662) (lf 6051414895859955679461) (lf 3424565))) (node (node (node (lf 4764803079) (lf 85763787194384) (lf 57349) (lf 57349)) (lf 7315169325) (lf 6376005711) (lf 680053)) (node (lf 1220629) (lf 5460974939523358539957) (lf 13752016314457) (lf 113642274139176853079769209)) (node (lf 7969822176950686498969) (lf 10403422395) (lf 17047732625503) (lf 3482023)) (node (lf 99517413531813) (lf 125908377215173) (lf 66527232319593) (lf 3293509))) (node (node (node (lf 40133852192777) (lf 1294366) (lf 57349) (lf 57349)) (lf 4228177967) (lf 9352359043153) (lf 1728757)) (node (lf 83418980624443589542428693) (lf 5534770924116560511159) (lf 1794139) (lf 2072827)) (node (lf 6936606357037222412445) (lf 139100369150141) (lf 106386653294212823460331617) (lf 3293463)) (node (lf 56625318928423) (lf 73682715787463) (lf 11343290601) (lf 3244369))) (node (node (node (lf 110512261177481) (lf 1490998) (lf 57349) (lf 57349)) (lf 1369116279906353201) (lf 6107603027) (lf 5705244789)) (node (lf 30237845037079) (lf 66522131537977) (lf 46735754485853) (lf 121511941677309)) (node (lf 53327991922721) (lf 11745550527) (lf 15504023779) (lf 3457321)) (node (lf 1384489) (lf 5018559337524912242889) (lf 1639334458719764589) (lf 3539297)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3539315) (lf 57349) (lf 57349)) (lf 8559901840917436596393) (lf 13222158541) (lf 11880210671)) (node (node (lf 7674638256167648854161) (lf 126450684133472) (lf 57349) (lf 57349)) (lf 12550856883) (lf 5461335231893742436565) (lf 3691978871)) (node (lf 84628054036027405657882649) (lf 136899466698937) (lf 139102516945117) (lf 3219847)) (node (lf 15100747937) (lf 55530505183301) (lf 108200263339544148808892519) (lf 3359031))) (node (node (node (lf 10134560903) (lf 85763787259928) (lf 57349) (lf 57349)) (lf 12685025453) (lf 1007214671) (lf 680055)) (node (lf 29139004448789) (lf 9002677730887683424437) (lf 84127740764377) (lf 113641093475485348296310905)) (node (lf 102815008792731) (lf 1548349) (lf 13893378271) (lf 3178761)) (node (lf 125903008243877) (lf 73132892922053) (lf 22548109385833) (lf 3342663))) (node (node (node (lf 22541666230281) (lf 123151746138152) (lf 57349) (lf 57349)) (lf 7449600047) (lf 9352358994001) (lf 1728759)) (node (lf 117110136266901) (lf 9076473715481422266551) (lf 1812717659) (lf 1532155)) (node (lf 1302559) (lf 10537509053) (lf 88525250486497) (lf 3473689)) (node (lf 100617059377319) (lf 4953238708297) (lf 13490757865) (lf 3391829))) (node (node (node (lf 9887797121271134715917) (lf 1638472) (lf 57349) (lf 57349)) (lf 1433777) (lf 9866748115) (lf 3557793909)) (node (lf 30238650294295) (lf 136901345861817) (lf 42336902717533) (lf 846797692601319677)) (node (lf 53327455035425) (lf 1302719) (lf 20345596518501) (lf 3195179)) (node (lf 89464347826477860343037993) (lf 647245) (lf 11611709677) (lf 3424613))))) (node (node (node (node (node (lf 1106053) (lf 3506535) (lf 57349) (lf 57349)) (lf 97317853388969) (lf 1794253) (lf 774731303007060205)) (node (node (lf 96217938927759) (lf 138546788237384) (lf 57349) (lf 57349)) (lf 1384625) (lf 11549503365205) (lf 15369969909)) (node (lf 100615985504407) (lf 136900540555449) (lf 15951308005469) (lf 122061764608250)) (node (lf 10268958881) (lf 10805977279) (lf 90722931597541) (lf 3178801))) (node (node (node (lf 11074117765) (lf 3506553) (lf 57349) (lf 57349)) (lf 1532079) (lf 9463963853) (lf 96772594434286)) (node (lf 10134659219) (lf 93091567845056528723099701) (lf 66526963736665) (lf 1892599)) (node (lf 88520686493849) (lf 8254890043) (lf 139101979975901) (lf 3293443)) (node (lf 55528357437477) (lf 2755557761093) (lf 91822577492199) (lf 3440955))) (node (node (node (lf 13355901063) (lf 126450683543576) (lf 57349) (lf 57349)) (lf 15906152621) (lf 9598279887) (lf 680035)) (node (lf 29137393885205) (lf 93692562848043878316441655) (lf 84126130249945) (lf 6789374724204352422137)) (node (lf 1286173) (lf 68722497069117) (lf 711682005453766879) (lf 3522833)) (node (lf 1026893294888878245) (lf 56630151028807) (lf 22544888307817) (lf 3195211))) (node (node (node (lf 92919001309321) (lf 116553871163444) (lf 57349) (lf 57349)) (lf 16040386735) (lf 123708548686033) (lf 1728739)) (node (lf 99514729078933) (lf 66524010700857) (lf 10403684571) (lf 33541346664573)) (node (lf 8190993962347835687071) (lf 9297861669261564919997) (lf 720694702400848097) (lf 3490077)) (node (lf 74229317230759) (lf 99132212824727516806152265) (lf 11343438057) (lf 3277149)))) (node (node (node (node (lf 872488965) (lf 3342701) (lf 57349) (lf 57349)) (lf 128102299902121) (lf 6241787981) (lf 13893427439)) (node (node (lf 44533509365777) (lf 126450684035156) (lf 57349) (lf 57349)) (lf 3959857203) (lf 102759433059461374308663381) (lf 14296260853)) (node (lf 603569221285380247) (lf 16711590073) (lf 117113089646813) (lf 104468504756470)) (node (lf 15100797089) (lf 96769372815550) (lf 6051631064243754516709) (lf 3326257))) (node (node (node (lf 1105927) (lf 3506557) (lf 57349) (lf 57349)) (lf 4094042157) (lf 5166151311110167986381) (lf 974965)) (node (lf 14161207443) (lf 90722394333365) (lf 13752016216153) (lf 48936925454457)) (node (lf 119306206847129) (lf 94905177962423457608597563) (lf 5756519170267892367581) (lf 3416479)) (node (lf 55528894341157) (lf 117111747322053) (lf 6125210880452889215207) (lf 3309885))) (node (node (node (lf 13745036255241) (lf 109955995893788) (lf 57349) (lf 57349)) (lf 2617647151) (lf 9598525647) (lf 2023669)) (node (lf 46729579962389) (lf 93696104550835243178197047) (lf 684657109557215449) (lf 6107930747)) (node (lf 85837127663770810016022557) (lf 12148236477) (lf 106386653078044439661494369) (lf 3162391)) (node (lf 56628003282983) (lf 127007486189767) (lf 92924102369513) (lf 3342667))) (node (node (node (lf 110512261079177) (lf 136347496382516) (lf 57349) (lf 57349)) (lf 1450033) (lf 15101141201) (lf 2007157)) (node (lf 7822014048175771500693) (lf 13746647244857) (lf 10403602651) (lf 114850166887069164680200317)) (node (lf 13745841758241) (lf 12282454207) (lf 1859683) (lf 3309863)) (node (lf 1035901593252593831) (lf 75331110838473) (lf 1941613) (lf 3440993)))) (node (node (node (node (lf 2483200005) (lf 3342703) (lf 57349) (lf 57349)) (lf 8559901836518584795305) (lf 872980557) (lf 11745747183)) (node (node (lf 7674566185379739844753) (lf 2031736) (lf 57349) (lf 57349)) (lf 12282405043) (lf 9002893934458002096341) (lf 12148449525)) (node (lf 18143351332889) (lf 10269040825) (lf 86325958762717) (lf 3162371)) (node (lf 123704790196385) (lf 87972742889660) (lf 6051414895859955728613) (lf 3473717))) (node (node (node (lf 2617434119) (lf 86863433039888) (lf 57349) (lf 57349)) (lf 7315365933) (lf 7449747535) (lf 417909)) (node (lf 15944596480021) (lf 9002749801675592450229) (lf 13752016117849) (lf 113641093547556135668465785)) (node (lf 7969822176951491788953) (lf 16845873339) (lf 1576276367489319007) (lf 3514795)) (node (lf 125905692598437) (lf 73131819081925) (lf 40138953252969) (lf 3342661))) (node (node (node (lf 22541129261065) (lf 109955995992104) (lf 57349) (lf 57349)) (lf 1006952495) (lf 53331213525073) (lf 1466613)) (node (lf 83418980840603177785114645) (lf 9076545786268794421431) (lf 6376104027) (lf 14698914043)) (node (lf 8117197977754633715869) (lf 11611316413) (lf 106386653294212823460315233) (lf 3326231)) (node (lf 56628540203047) (lf 1646665) (lf 92925444546793) (lf 3260753))) (node (node (node (lf 110512261243017) (lf 123151746252854) (lf 57349) (lf 57349)) (lf 1369103085766819889) (lf 1275764819) (lf 3557761141)) (node (lf 3850371276823) (lf 12148203705) (lf 68725987041373) (lf 103918681825533)) (node (lf 53327455051809) (lf 1499327) (lf 1876069) (lf 3506473)) (node (lf 26940518228009) (lf 5018559341922958753993) (lf 1639334458719961197) (lf 3342691)))) (node (node (node (node (lf 10000343173) (lf 3375481) (lf 57349) (lf 57349)) (lf 483375) (lf 14832771277) (lf 14027661551)) (node (node (lf 1204243) (lf 126450684166244) (lf 57349) (lf 57349)) (lf 9866502323) (lf 5461335231894010872021) (lf 3691831415)) (node (lf 84628054252200187771666457) (lf 9150269700074355736761) (lf 86325958811869) (lf 3227907)) (node (lf 15100682401) (lf 55531042054213) (lf 108200263123375764741619815) (lf 3408183))) (node (node (node (lf 11208302727) (lf 98959537405976) (lf 57349) (lf 57349)) (lf 9463799981) (lf 7449862223) (lf 417911)) (node (lf 46732801105941) (lf 9002677730887683473589) (lf 136902688284889) (lf 113641093475485348296294521)) (node (lf 120407194837147) (lf 15946475855933) (lf 87425067786463) (lf 3178765)) (node (lf 125906229502117) (lf 594591712737296581) (lf 22544888160361) (lf 3408201))) (node (node (node (lf 40133852274697) (lf 125351037829160) (lf 57349) (lf 57349)) (lf 11208630447) (lf 12396284114714376126545) (lf 1466615)) (node (lf 99516339658901) (lf 9076473715481422217399) (lf 1812947035) (lf 2072701)) (node (lf 34636160049183) (lf 16979959997) (lf 88524713615585) (lf 3490073)) (node (lf 74228780310695) (lf 99135754527527676150333513) (lf 11343274217) (lf 3424597))) (node (node (node (lf 95118293082253) (lf 123151746400328) (lf 57349) (lf 57349)) (lf 11342815409) (lf 9866797267) (lf 5705080949)) (node (lf 30237039779863) (lf 11342897337) (lf 68725181784157) (lf 846797692064448765)) (node (lf 53327455002657) (lf 11879817407) (lf 107596907225372958430871653) (lf 3244331)) (node (lf 89464347610305078229254185) (lf 745549) (lf 13759389933) (lf 3457381))))) (node (node (node (node (node (lf 1204357) (lf 3178861) (lf 57349) (lf 57349)) (lf 75327620833449) (lf 1794255) (lf 1957999)) (node (node (lf 113810124972175) (lf 1736788) (lf 57349) (lf 57349)) (lf 1188017) (lf 102762974618163938568323157) (lf 14296228085)) (node (lf 100614374891671) (lf 136899466813625) (lf 68724644814941) (lf 104469578563834)) (node (lf 123705327083681) (lf 11879784637) (lf 90725616001253) (lf 3211569))) (node (node (node (lf 11074183301) (lf 3539321) (lf 57349) (lf 57349)) (lf 12483674284) (lf 15906611405) (lf 96770983821550)) (node (lf 10403094675) (lf 93091567845043334583566389) (lf 13750405603417) (lf 1499383)) (node (lf 119307817377945) (lf 1812455483) (lf 86328643068125) (lf 3318163)) (node (lf 2752336175141) (lf 11953508220346888159301) (lf 91822577541351) (lf 3178813))) (node (node (node (lf 13356032135) (lf 136347496153112) (lf 57349) (lf 57349)) (lf 15906349229) (lf 14966907087) (lf 417891)) (node (lf 46729579929621) (lf 93696104622906030550351927) (lf 84129351475417) (lf 828781094263243001)) (node (lf 85837127447602426754056221) (lf 68721423327293) (lf 1843297) (lf 3178773)) (node (lf 1026893294888911013) (lf 3855203508295) (lf 15369822441) (lf 3244363))) (node (node (node (lf 110512261095561) (lf 1474612) (lf 57349) (lf 57349)) (lf 16040583343) (lf 13490561233) (lf 1466595)) (node (lf 117110136348821) (lf 13746647261241) (lf 14161797339) (lf 114851347550751874175942781)) (node (lf 8191210135129949470879) (lf 1564735) (lf 720690304354336993) (lf 3522845)) (node (lf 127005875364007) (lf 119311038996681) (lf 11343044841) (lf 3162463)))) (node (node (node (node (lf 1409359877) (lf 3162479) (lf 57349) (lf 57349)) (lf 128102300065961) (lf 7315529805) (lf 11745943791)) (node (node (lf 44533509529617) (lf 1835104) (lf 57349) (lf 57349)) (lf 1275502643) (lf 102759433059461374577098837) (lf 12148777205)) (node (lf 819742003399164055) (lf 84123982405817) (lf 139103322202333) (lf 855805990965002490)) (node (lf 10268942497) (lf 87973279793342) (lf 6051414891461640732901) (lf 3375413))) (node (node (node (lf 1543577607) (lf 3539325) (lf 57349) (lf 57349)) (lf 7315267629) (lf 1695823) (lf 1007733)) (node (lf 14161240211) (lf 90722394382517) (lf 66525353222233) (lf 48935314923641)) (node (lf 6789014396645300945049) (lf 12819341499) (lf 1826911) (lf 3449251)) (node (lf 55525673181221) (lf 125907840344261) (lf 6125210880453694472423) (lf 3178821))) (node (node (node (lf 22541129277449) (lf 116553870966812) (lf 57349) (lf 57349)) (lf 4228259887) (lf 1712209) (lf 2056437)) (node (lf 46732801187861) (lf 91822040228023) (lf 684683497836282073) (lf 3960447099)) (node (lf 85837127663770810016071709) (lf 10537623741) (lf 106386653294217221775278177) (lf 3211543)) (node (lf 3851982020647) (lf 126457663258823) (lf 16711999721) (lf 3178833))) (node (node (node (lf 92919001391241) (lf 109955996106806) (lf 57349) (lf 57349)) (lf 9348600684593) (lf 9732432081) (lf 8389599349)) (node (lf 1237015) (lf 66523205378105) (lf 5682723190073005408475) (lf 114850166887069163874893949)) (node (lf 53328260358177) (lf 10671841471) (lf 6913040483) (lf 3375401)) (node (lf 1035901593789464743) (lf 8560262142083108225225) (lf 42339587104877) (lf 3473761)))) (node (node (node (node (lf 4630683653) (lf 3359091) (lf 57349) (lf 57349)) (lf 8559901840916631306409) (lf 7315628109) (lf 15638307055)) (node (node (lf 7674638256167917306001) (lf 2064508) (lf 57349) (lf 57349)) (lf 12550840499) (lf 5461119072305768186069) (lf 2023543)) (node (lf 4950017105945) (lf 16711491769) (lf 86328643117277) (lf 3187075)) (node (lf 15100780705) (lf 1613893) (lf 1892455) (lf 3506485))) (node (node (node (lf 4764917767) (lf 109955995795472) (lf 57349) (lf 57349)) (lf 7314972717) (lf 6375923791) (lf 1007735)) (node (lf 29138736013333) (lf 9002677744081554522293) (lf 110516019831001) (lf 113641093475498541630537849)) (node (lf 32437673631771) (lf 10403438779) (lf 14698684639) (lf 3547567)) (node (lf 73129671336101) (lf 73132892823749) (lf 22546767208553) (lf 3162439))) (node (node (node (lf 22541666131977) (lf 116553871065128) (lf 57349) (lf 57349)) (lf 7449403439) (lf 9350748414033) (lf 2056439)) (node (lf 99516071174293) (lf 9076473728674756493495) (lf 5570814043) (lf 12551430395)) (node (lf 8117414146137895682205) (lf 10537574589) (lf 119311844499681) (lf 3375385)) (node (lf 56625319043111) (lf 44534852018249) (lf 92922223321321) (lf 3293521))) (node (node (node (lf 6198790635083466326153) (lf 126450683789366) (lf 57349) (lf 57349)) (lf 11342831793) (lf 1275813971) (lf 6779019381)) (node (lf 30238650343447) (lf 92920880750777) (lf 15949428908125) (lf 990921676770197757)) (node (lf 9347526795297) (lf 10671743167) (lf 37940466835557) (lf 3522857)) (node (lf 4951090978857) (lf 5018559341923764060361) (lf 16980418797) (lf 3375461)))) (node (node (node (node (lf 11074084997) (lf 3408249) (lf 57349) (lf 57349)) (lf 163831125229612) (lf 15906513101) (lf 11880177903)) (node (node (lf 1543675923) (lf 138546788466788) (lf 57349) (lf 57349)) (lf 1482805) (lf 5461335231894010921173) (lf 2040055)) (node (lf 84628054252186993632133145) (lf 1531963) (lf 139101980074205) (lf 3252619)) (node (lf 8264789946941574463649) (lf 2754483920965) (lf 108200263123375765546926183) (lf 3473719))) (node (node (node (lf 13355786375) (lf 100059183251480) (lf 57349) (lf 57349)) (lf 15906250925) (lf 13356376271) (lf 811131)) (node (lf 2750725431317) (lf 1499191) (lf 84126130151641) (lf 972905079237427449)) (node (lf 981886983952629915) (lf 68723033989181) (lf 10672152799) (lf 3195149)) (node (lf 125903008342181) (lf 594600508830318789) (lf 40140295413865) (lf 3457353))) (node (node (node (lf 40134926016521) (lf 126450683674664) (lf 57349) (lf 57349)) (lf 12819243183) (lf 123708548702417) (lf 1859835)) (node (lf 99514729046165) (lf 1515577) (lf 14967087323) (lf 33541346779261)) (node (lf 34636160000031) (lf 16979828925) (lf 114913529536737) (lf 3522841)) (node (lf 127005338443943) (lf 99132212824723117954351177) (lf 110517630574825) (lf 3473749))) (node (node (node (lf 112710479126669) (lf 125351038091336) (lf 57349) (lf 57349)) (lf 9732202673) (lf 80278980296915) (lf 3557597301)) (node (lf 10256416743074157494295) (lf 10269155513) (lf 15948623650909) (lf 846797692064399613)) (node (lf 84123176919201) (lf 10806075583) (lf 107595726633752241019568229) (lf 3260715)) (node (lf 89464347610309476275765289) (lf 745551) (lf 11611906285) (lf 3539301))))))
set_option maxRecDepth 65536 in
private def p2379928 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x228644384a5111d 0xb4e169865d05b5 0xace15986550579 0x121a16dc29505ad) (w 0x89a451c6e70c82 0x1fe2452c37106f2 0x193c37e48a78e5a 0x32415246ff8dfe)) (q (w 0x22a614586810dfb 0xd5c455c30b056d 0x22be39c879a915b 0x1cb441448b18eae) (w 0x165245ac7eb1167 0x22a2c7c58f0ca2 0x199c2d5408b84d2 0xa41df45958cba))) (q (q (w 0x1bdc24a84990bee 0x22de23c868d0daa 0x5540ac83330285 0x14f429c84088667) (w 0x22ee29b84089173 0x194c24b48bd8a76 0xa2c164449f893e 0x1a3436986f6892f)) (q (w 0x35c06f800a917f 0x230e06082a49183 0x1bea462c69f0d7d 0x1a7c36148c786b2) (q (w 0xdbc1bb82269193 0x23362b785989197 0x1262467c6d30df5 0x1dfc10f48d181c6) (w 0x184c135477f8e46 0x1b1a469c227114a 0xc64364c6c90c9a 0x235e142821891ab))))) (q (q (q (w 0x1f1246cc239044d 0x1a0c46448db8e36 0x237e236856291bb 0x23861ac868f119d) (w 0x205e39c88170c95 0x1b22471c6870d7d 0x1cbc3c948e58bd2 0x223c262887a91cf)) (q (w 0x1f163e2840091d3 0x1f6a475c6450b01 0xb9415348ed8e5a 0x1fc639a87f091df) (w 0x137626e832b0271 0xcae3968791054d 0x12523eec72f0fb9 0x1b4c37c48f1875a))) (q (q (w 0x234634a88d091e7 0x233a47ac6350d6d 0x178c36448f78a36 0xddc13e822691f3) (w 0x1b0247dc39506de 0x95416348fd8d3e 0xeb424f425984b2 0x23fe142839484ab)) (q (w 0x15aa3cdc79b058d 0x11b42b5490188ca 0x23be14588ee9207 0xaae15586350541) (q (w 0x1bfa3e2c71b0f89 0x1c9c3a942a18bee 0x1d9639a87648ea7 0x219a482c6831129) (w 0x22941c6490781c6 0x1e0439387ca9213 0x89a485c21f0802 0x78416c490d8c26)))))) (q (q (q (q (w 0x243e35186c283c3 0x220e441868910c5 0x89c13b88a50725 0x17a62f486c49223) (w 0x231a362c2850719 0x18cc24848c78d1e 0x1cac3c144898912 0x1cb440f4783843e)) (q (w 0x244e35b84918f22 0x1a9c16b491591de 0x24661ba82d2922f 0x5a248ac2e51229) (w 0x374433491b86f6 0x245634d8914923b 0xdd448fc2850725 0x248e1ba838e9243))) (q (q (w 0x24961b1868f0df5 0x87a493c5ff044d 0x24523bdc71b0ef6 0x1cac3aa49158cea) (w 0x24a639687908eab 0x1e5a495c5fd0dfd 0x2252496c7e10e6a 0x89a497c87b0992)) (q (w 0x1ccc3ef493186e6 0x24ce2c0848d0ffa 0x233a49ac277044d 0x24de1af85270d1a) (q (w 0xb4a49cc6d31249 0x1924247493b83b6 0x179c10d448f8552 0x24fe39a87e0927b) (w 0x223a4a0c3110d81 0xa1410d49438336 0x251e22f8408928b 0x10224a4c72f1041))))) (q (q (q (w 0x253628c894b8a1a 0x23da4a7c7391001 0x192424648f78d1a 0x1e063c0821e92a3) (w 0x22f24a9c5e50d91 0x255e42889558a42 0x15a24acc46d0ad1 0x22f24adc1870a7e)) (q (w 0x13942b2495d88d2 0x2586291892492bf 0x111c26f84210811 0x86a4b1c5690ad6) (w 0x18aa4b2c1b304fa 0x246a4b3c5ff04fa 0x86248dc18d0a7e 0x14140a7496984ee))) (q (q (w 0x86c122862492d7 0x40c005496d8bce 0x179c46b496f820e 0x25c61e6887a91af) (w 0xa94473c8e71055 0x30428283470dd6 0x1cbc41549738cf6 0x25de28286ea92eb)) (q (w 0x1baa271c4e30cd5 0xecc2c849798c6e 0x25f625e86be92f7 0x25fe20088db1021) (q (w 0x1c724c0c6d30e09 0xd8411349838e3e 0x260c3e3435386a6 0x1ba24c1c4010006) (w 0x22d437549858bda 0x262614582a2930f 0xae24c5c71f0f8d 0xa5c113498d852a))))))) (q (q (q (q (q (w 0x264614582c6931f 0x2c2394c72b0e51 0x19142be49938532 0x1cb43ed87f9090e) (w 0x265612082268ff3 0x7ea4cbc29b0cd5 0xa6c11349998352 0x1a2418686c09337)) (q (w 0x22d645a8554933b 0x267e0d485c30b01 0x1b024d0c36d071d 0x9f44b649a3862e) (w 0x2696344886692db 0x269e0f5825d0c51 0x219a4d4c33b0721 0x268c4d349ab861a))) (q (q (w 0x180420449a787ce 0x26b63148625087e 0x188a4c3c9870a9d 0x89c4d7c629047e) (w 0x1c1a4d8c4cd07ce 0x1b642a249b386ea 0x26d63868707088e 0x26be31189af0c09)) (q (w 0x1b04364868507ce 0x15141e88405062e 0x98c0f58705088e 0x193c4d149b7808e) (q (w 0x11c13181eb136e 0x26b64d68226936f 0x1b742a3837b136d 0xf444d386be936f) (w 0x1c3438384470c9e 0x188a4dbc047136e 0x1afc4d6823f07ce 0x193c36d83d1044e))))) (q (q (q (w 0x1c1c4da84470a82 0x1a1c4d849b58e1a 0xb3c1b686c10d92 0x1a844db81e7136a) (w 0x169c2d280470a8e 0x26d636d8226936f 0x1f024d8c26d0c51 0x1cdc3af47c18e6a)) (q (w 0xe4c1ad88ca8ebf 0x121a1f3c181072a 0x30c42549a7873a 0x250634489409097) (w 0x122a3eec7dd1055 0x20ac3f086eb0c82 0x1e4c3cb872f0e6a 0x1df63be821e8f27))) (q (q (w 0x1cbe001871d0e3e 0x1c7638f871d0005 0x1e4a3cdc7390f35 0x1a142c547938cf2) (w 0x1f8613181ea9057 0x26e6131825d0719 0x26ee15386490915 0x1894314841f0c09)) (q (w 0x26fe2e183e0937b 0x4824e0c13b02cd 0xac0e049c380b6 0x26fe03089be938b) (q (w 0xad240ac7831029 0x1cdc3bb49c7852a 0x1e8e39b87a28eef 0xa9a4e4c1df044d) (w 0x272e06482e30516 0x21fa3ccc7370f31 0xef24e6c3a5073e 0xbec4c649cf8846)))))) (q (q (q (q (w 0x1e4e3c982a4931b 0x122a4e8c647058d 0x18dc31d86e70fba 0x190437349d38cf2) (w 0x18fc2be49d58916 0x1f1e3e3840093af 0x1baa4ecc34d044d 0x1f6c41484870c82)) (q (w 0x1cb43ac49db8e5a 0x277e09189dd8f22 0x1dc24f0c02b0779 0x90415b49e3914e) (w 0x1a0406482a693cb 0x268e34189a293cf 0x1d6c3dfc7330f7d 0x212e064884a93d3))) (q (q (w 0xaea4f4c9e90245 0xbec4e349eb8512 0x27be17d82da93db 0xa4f8c8ed0eb1) (w 0x122a38ac7170e2a 0x1dca3edc72d0fb6 0x27d63ad89f38e66 0x279a4fbc1790a9d)) (q (w 0x27c408e49f98f32 0x26dc44b49fb8916 0x27f602d8838936f 0x21ca4ffc0f90241) (q (w 0x1b4c3834a0185ce 0xb3431e82c49407 0x1f863f08a02859b 0x1f82162c30110e5) (w 0x1a0c36089a30602 0x169402386a1136e 0xeec2c849b78b4e 0x268e06281228777))))) (q (q (q (w 0x1f860d485c303fd 0x1baa502c9b50cd5 0x1e4441482a50c86 0x2dc08e47918e5a) (w 0x281e36c84089053 0x1f82504c06110f5 0x193c3824a0b80c2 0x283e40385f4941b)) (q (w 0x1b041e884471419 0x169c2d280470d42 0x1b22506c9b7060e 0x16944db83070992) (w 0x27142c54a0d941a 0x1ce639c876e938b 0x1c12508c4c90d7d 0x284e26483d1088e))) (q (q (w 0x19ec1a380cf0f25 0x29e05381648f27 0x28462238a1107a1 0x14d420088db0fd1) (w 0x236e034800a8fd3 0x284a4ecc35513b1 0xc6c36086c70c9e 0x169402386a103d6)) (q (w 0x2842509c9b70b4e 0x98c383870d0c9e 0x26dc5068a13008e 0x26de35085a50b4e) (q (w 0xf42506c4c711a9 0x130c4474a13888e 0x1afc50ac3d11423 0x1c1c386864f088e) (w 0xc5c02381eb04c6 0x169c35085a5136e 0x111c50a4a178602 0x1b04363864f0e0a)))))))) (q (q (q (q (q (q (w 0x169402386a1142e 0x1e4a2d3c9b70b4e 0x191c2bf47938a12 0x107c31245a5854e) (w 0x8e40e14a178c52 0xadc15a839501ca 0xb52072c19706ae 0xb7c32a86c786ea)) (q (w 0xbb44334a158d46 0x6f407280ec9433 0xadc4e38027014a 0x12e414a89d9044e) (w 0x1a8c1b683730d86 0x286414a82d905aa 0xb7c0f986a3142a 0x118c2044a158226))) (q (q (w 0xe3c13c89d89433 0x161c15a40ed8726 0x1b0c32b865d0df2 0x1b022c3c6890d92) (w 0x8e415a4a1b8bb2 0x8fe11f86f90cc6 0x21ca50ec27b0725 0x26250ac2e7142a)) (q (w 0x122a50fc279010a 0x285444a4a218a12 0x12e43614a1585e6 0xa640874a238d0e) (q (w 0x24c2512c98d0572 0x140864a2786da 0xa540874a29800e 0x1a2412082b70532) (w 0x71651481c50386 0x46a3fdc9750ff5 0x5b406187330eb6 0xd5c0fe88510ee6))))) (q (q (q (w 0x29451282b70342 0x3bc0898853021a 0x46e12e89d8944b 0x28940c68393071e) (w 0xa540e4804305a2 0x221c36085b10942 0x130c43d80610972 0x1222168c6a30d86)) (q (w 0x1bfc3ef88970a12 0xe743b985610e66 0x22440fe839510a2 0x68411c80b301ca) (w 0x27b415b8245037a 0x98c1b689d9044e 0x21ec03082d113de 0x12e426185b1110e))) (q (q (w 0x7cc36186c10942 0x219c14a86a30392 0x285417682df134a 0xe5411c82b2942b) (w 0xbcc50a889485a3 0x18402d8836942b 0xe4c2ad870c906f 0x27b61ba82d693df)) (q (w 0x3961a7835b044d 0x1c220fec52f0e11 0xa041ca47738a7e 0x123633e848c944b) (q (w 0x243a087c8bd0acd 0x70c15a490f8d12 0xe52515c223052e 0x28544394a2d832e) (w 0x111c1e94a1585ce 0x28be14088a4888f 0x28ce1c78a31872a 0x23e251ac46d07f1)))))) (q (q (q (q (w 0x173c3644a378986 0x28ee2b985aa9473 0xb7c36484c71085 0xd1c284848e947b) (w 0xdcc072448f819e 0x268251fc393072a 0xa0413d822701ca 0x290e0cb8a41947e)) (q (w 0xb54522c6630e0d 0x292613d89d8948f 0x1bba525c51f1201 0x1fec2bf4a4d8fba) (w 0x19dc2f881a50dde 0x293e1ac88668ff7 0xe3c1ca82811195 0x200e399880294a3))) (q (q (w 0x1fea529c9a50d85 0x131c52947fb8692 0x29044394a5385be 0x1f7c3ca848f10a2) (w 0x6a44cf87fd0e66 0xb840cd82df073a 0x1c1c30f8392933f 0x267c4484a5586ea)) (q (w 0x267c2b78890933f 0x1a0c3368a53112e 0xb7c26386c30d0a 0x1ce639c880094a7) (q (w 0x21941708a5510e1 0x193c0cd8a3d14a6 0x1a7c36186890d0e 0xb7c50a8843098e) (w 0xb8452a886e94a7 0x66c35585e31106 0xb7c26386c30c9e 0x267e12e81ec9003))))) (q (q (q (w 0xb5c12e810703d9 0x294c4004a5785aa 0x285451e88430d3e 0xb8452a8876947b) (w 0x1b0c327868910d6 0xb7c26386c90336 0x285451e88450d3e 0x2116227856a947b)) (q (w 0x21ae16f84c71471 0xdd438385a305a9 0x1f7c3ca848e8b47 0x21ae4358a3c891f) (w 0xe4a3fec7330ff9 0xd544ec88cb04ba 0xe5413f88ca947b 0x2141354a55871e))) (q (q (w 0x276451e88cb04f2 0xb5a51eca5506aa 0x9ec072408581de 0x294e0f382d490ef) (w 0x21ae50a886b1085 0x25d637589751041 0x9744f748218d66 0xdcc35382d504ca)) (q (w 0x4ee09d833884bb 0xb6a363c6a70d8d 0x285442149ef8d4e 0x66c16f838e942b) (q (w 0xb7c08d83929003 0x2202400c8010336 0x1be208dc5c50b76 0xdd44394a598bee) (w 0x2006400889505d2 0xba443982950d8d 0x236252dc2df112a 0xa5c1ca88d984be))))))) (q (q (q (q (q (w 0x296a15ec2b7057a 0x38c24d48019002 0x29761aa88a494b7 0xf02435c86b1001) (w 0x197c38348018846 0x27644528a1c94bf 0x199c15a4a1d86aa 0x28745194a618ca2)) (q (w 0x1c163058704943b 0x28ce32886670571 0x18a2531c41f0ad5 0xa532c5db08da) (w 0x99c31347298e52 0xf92533c27b0726 0x19344d94a6980be 0xd5449849b38c9e))) (q (q (w 0x24c61ca8393069a 0x29761c98a5d0729 0xb7c435826d0336 0x184c30581ec90d7) (w 0x29ae353870705aa 0xae21b6c36d066a 0xb52536c693037e 0x15bc2cd4a6f84ca)) (q (w 0x294e3548a5294e3 0x70a539c6a905b5 0xae253ac6270bf2 0x1408849e593ca) (q (w 0x289c16d4a77800e 0x29ee2b7859c94f3 0x279453cc6a714f1 0x28a453a4a7d852a) (w 0x1c3415c855d117a 0xd544ec82651366 0x1b1c498838d031a 0x9b40f983750d4e))))) (q (q (q (w 0x27641c64a75852a 0x10c0c6810c94ff 0x29d405286c71262 0x27ba53ac29504da) (w 0x29d653a89ef86ea 0xa541ba825d14fd 0xba453a883e84bb 0x21ac50a82df05e6)) (q (w 0x29fe4da870694eb 0xb7c44a825d121d 0x29d44358a1504da 0x2856465839294eb) (w 0x2804421425d831a 0x280a435c86b14ea 0xebc2c54a758d4e 0x41c16b4a018bf2))) (q (q (w 0x9ec113829b06da 0xdb61c9823b06ea 0x2a061ae8351044d 0x2a0e34080cf1441) (w 0xd96110822506c9 0x2a1654082611405 0xdd41b6c36d071d 0x2a1e0cd82df03e6)) (q (w 0x5760ae815f0291 0x2a1a0afc27b1501 0x21ac4334a878d4e 0x2a26170887290d7) (q (w 0x2a22545c35b1149 0x21b2544c86b150e 0x211a436c83d05e6 0x21b643682ef05da) (w 0x2a2443582ed1085 0x1c2430989b49513 0x262c3d8486b8e1a 0x248a4c5c3a90802)))))) (q (q (q (q (w 0x2892498c9311492 0x197c2c94a2586aa 0xd6415e838e9493 0x1c2c32b870c857b) (w 0xa5414c81108e17 0x9412181c28223 0x1136226808a8e1b 0x27ba4c6c6891319)) (q (w 0x37445649ef85ea 0x22a617188a8915b 0x2592477c67511dd 0x1a044e549658612) (w 0x25ee348897a9397 0x243a1ddc6910775 0x1a5452d490f861a 0x288633c8a2094b7))) (q (q (w 0x8fa247c679091d 0x62452a423f86c2 0x168e35385a294ab 0xa51ec1891479) (w 0x1c6400147258e4a 0xe39080028e33 0x87a00dc7310035 0x1e94196421f8ef2)) (q (w 0x1f0e3e18400865b 0x10023e4c7c90801 0x1f3420047cb8f96 0x1fd63fa85708f9b) (q (w 0x192a40cc8190c95 0x1cb440c464b9036 0x1cce399801a8e5b 0x1d723a1c7350e85) (w 0x1cdc3b3475d8e6a 0x1cde39b87448ecf 0x1eda3a6c7170e99 0x1c5c3f347b78e2e))))) (q (q (q (w 0x203e38b880e8fcf 0x1f0a10fc717043d 0x1c6c39f47178e2e 0x1d2638d87488e7f) (w 0x20223d4c71b0f51 0x1c6c38c48098e36 0x1c7e38f87b08e37 0xa3eac7230fa9)) (q (w 0x1c8c3e440038e46 0x1ece39387b28f93 0x1c923ebc7270fad 0x1c9c3e547258e4e) (w 0x1e36395878c8f97 0x22da11fc68f047d 0xdf454248b7880a 0x16960d485a4950b))) (q (q (w 0x160a395c6110811 0x14ec20447278352 0x17142e0887e8e47 0xa3c146872e8f63) (w 0x1c6615582a5034e 0x78c2d6c6a90b59 0x17e423486228f87 0x1cd612386fa8e8b)) (q (w 0x1ad400dc4910549 0x245a40cc2e50516 0x41c48b481b944e 0x15c6327865514d6) (q (w 0x100623685e707ed 0x1e9633986711115 0x160411784131215 0x182c31247798afe) (w 0x6dc15c47318ba6 0x19bc338889e8e43 0x14ec2318562913f 0x19c433a88688117))))))))) (q (q (q (q (q (q (q (w 0x17ec0ef89b490d3 0x182c39887070b56 0x211e2ee85730d4a 0x2a1e3ca87fd0afd) (w 0x2a14546c3790725 0xdcc1c94a859502 0x2a16542838e951f 0xa5c548c0270569)) (q (w 0x97c1138a2b9456 0xaf41ca838f047e 0x2a563d783a69527 0x2a5e23a84731305) (w 0xf9254cc0c30911 0x27c424449e993d2 0x160254dc12313e3 0x2cc32282b30342))) (q (q (w 0x229c33e8489090e 0x14454b4a9d91da 0x23b44a882a4953f 0x74c39749519252) (w 0x1b4c38441cd839a 0xd643478a929543 0x9c12281c29527 0x1bec33182b5056e)) (q (w 0x28ac15b40278dfe 0x9e41134a2b852e 0x3cc38e427f84fe 0x2a8e05f812284f3) (q (w 0x153a552c1d114e1 0x2a5c2454aa78a62 0x40400187509553 0x2a7a556c0351557) (w 0x30c091848b00ae 0x1ca254fc4a709fe 0x31c05c8aaf81f2 0x1ca2558c1230242))))) (q (q (q (w 0x31c05c8ab381ea 0x2ade4f98822956b 0x2a9a55cc1cb0ef9 0x3c408e4aa789e6) (w 0xbd44e34abb8172 0x192431d82c8957b 0x1d5c47688af0916 0x2afe07b811d0eb2)) (q (w 0x482560c0030e95 0x2fc5564ac381ee 0x48c0908201016a 0x1af2556c7770ebe) (w 0x51a35dc6bb0c5a 0x2d408e4147816a 0x7442ce40b581e6 0x1841ce83e48d7b))) (q (q (w 0x2b1e1bd8390958b 0x15c06383a50e65 0x3d409047338356 0x3bc4f74ac980a2) (w 0x9e607c82789597 0x20d2566c0610241 0xb22567c1930302 0x2fc5574ad181ee)) (q (w 0x2abe09180b50242 0xd2a569c4fd0aa9 0xc9456ac21f0f4e 0x1fa256bc6f10dce) (q (w 0x1baa56cc6eb0d9a 0x1da21a0c3410d9e 0x17fc47947698e4a 0x260a56ec8a515b7) (w 0x2cc0914adf81ea 0x2b8e3e287d095c3 0x144090803503fd 0x2292572c7770ebe)))))) (q (q (q (q (w 0x2b8c22e4ae78bfe 0x2ba60c08ac695c7 0x9d42fa88090f0d 0x283a404c22f081e) (w 0x87c3c24a0f8e2e 0x5c2c14aeb84ea 0x2bbe11785f495db 0x5c1d387290f69)) (q (w 0xa5417a82b695e3 0x4840fb82ca95e7 0x27aa57ac75f0f46 0x15fc3968af78342) (w 0x1ca43dd4af9914e 0xe341aa886a95f7 0x1fa257ec2f506ea 0x9341664adf95be))) (q (q (w 0x269c22e4aff849e 0x1b9c29a85ef08e6 0x1e2c36787e70fae 0x10cc13a8aeb0f0a) (w 0x17c411686f08fcf 0xe743ea845c8a6b 0x11cc1a584870f56 0x1d7c3f48ad9153e)) (q (w 0x155421988b3104e 0x207c47688250fe2 0x1fa625986710d76 0x1fe62f783a30ff1) (q (w 0x23b43f3821d0fd1 0x1fc42aa88b30a6a 0x1aec40f87f9104a 0x276a3f3c4b30ce2) (w 0x117410e839d0696 0x1e143d387cf04ea 0x2a7c3f38aa70e2e 0x22cc29a88270ebe))))) (q (q (q (w 0x20943f885550866 0x1aec40f87f911da 0x205a54fc4b30ce2 0x7fc55582c30d36) (w 0x121c2bd857715ca 0x2b5c3668473154e 0x1ccc06180b915be 0x23413781230242)) (q (w 0x20743fc8a9f00b6 0x209c3bb875f1046 0x207c459853511da 0x1fc42aa84330ce2) (w 0x2a7e25986bb104a 0x26fc34d8aa50795 0x14c400083a10202 0x4843e2809f01aa))) (q (q (w 0x17bc22e80610246 0x203c3eb86e70c12 0xd043a4874d0f6e 0x1e1c3c2878b0d9e) (w 0x209c3af827515d6 0x14d43e0881d129e 0x10cc338881f1166 0x1aec41287f10aaa)) (q (w 0x51c1a547858966 0x1cfc3d4871b00f2 0x15c028845d0fa2 0x62456347d180c2) (q (w 0x102c4eb86e68e7f 0x2b0406a49d78bde 0x1ea601b859c9583 0x51e128824d14e1) (w 0x1d2602b80c70245 0x15fc3a6c7fd1045 0x19c434c856f0d72 0x12241d18a968f6f))))))) (q (q (q (q (q (w 0x10f42cc43a38916 0xdd41c64437886e 0x1ea601a87a8887b 0x4843ebc75f104d) (w 0x20242bf47c58d72 0x2bd457f81f90c8e 0x20263af87a30242 0x9d412789eb058d)) (q (w 0x7d40d5871d0f12 0x18a20fac1a10456 0x15bc2be47898c16 0x2bb60d58aec93d7) (w 0x6347835911e5 0xe8607880f50e39 0xffe1ff83fd08b9 0x160a404c05b1011))) (q (q (w 0xb6a208c411082e 0x198c37d42db85ea 0x13dc06a44178576 0x121457844f389e6) (w 0x13ec2818ac0890b 0xc3a584f30f9a 0x48c07980f90e52 0x1ae4413875f0242)) (q (w 0x1aea3a5c4b30d36 0x1a3c20b44f38fae 0x140e305870a882f 0xa4c03084850b01) (q (w 0x2bd4090811d0c8e 0x10462088ae50ebe 0x2b9634c856f0f51 0xf8a53dc69914f5) (w 0x27c5604af580c2 0x121622d83e49583 0x27fa27bc5ff0385 0x540ff49ff80a2))))) (q (q (q (w 0x2e4051848a81ab 0x6ac02b82028b07 0x40634c8a7087fb 0x48409180351581) (w 0x2adc1014ac18402 0x2363e08824956f 0x89a399c8a50721 0x1e40a54ad784f6)) (q (w 0x1ca43e6874109b6 0x1154228845b0e3a 0x153c01a809f034a 0xff410182010aaa) (w 0x1d9c3f881210246 0x209c412875f0eee 0x52e03084b30d76 0x2b6410083491571))) (q (q (w 0x1f1c22e853100b6 0x27fc05a871d0fa6 0x10cc41387770ebe 0x20943f885550a9e) (w 0x1aec40f88b30682 0xdd438440b58966 0x2e438e87d295b3 0x14402d83a308ba)) (q (w 0x13642bd86e688bb 0x1c7454b87c7090e 0x80c1008583006a 0x10cc3a4845d0242) (q (w 0xe4403e88a488bb 0x13662988ade80fb 0xb2a2bdc05b15c5 0x72c55647d381ee) (w 0xd043e687810a62 0x2be255cc7770402 0x1df419d832509ae 0x207c338814b0f9a)))))) (q (q (q (q (w 0x155422a854f0866 0x80c0d280b30fe2 0x48c04f871d0e52 0x8043af8121006a) (w 0x1ddc1fe882500c2 0x15e425986bb104e 0x7440e583cb137e 0x1c6c3dc8aad0d36)) (q (w 0x1ca43928ab90bea 0x207c459854f0866 0x27c38a88070ce2 0x1d7c09080350246) (w 0x11541fe87c10402 0x69441287f10aaa 0x209c3bb80610406 0x1f4a55cc4b30d76))) (q (q (w 0x14aa57bc1fb15ee 0x208a556c49b0842 0x2b6a1e5c6b91006 0x228a56dc68f06c2) (w 0xe42205c40b081e 0xdec0c0886b0502 0x2b2455d89829147 0x17ca564c749154e)) (q (w 0x121a3e5c7cb1016 0xdc5558a970e96 0x114422a83e11592 0x19c43a48ac5073a) (q (w 0x1fc43e0881f11da 0x484091809f104a 0x1aec413875f00c2 0x16aa3a4c4b30b82) (w 0x21421f0c60f03ce 0x13f427f88971272 0x224c34d8aa49273 0x289c303860b10e6))))) (q (q (q (w 0x2b262e08aa11302 0x3dc09081f90821 0x1d7c1368ae910a6 0x64c03e815883f3) (w 0x2b0402d8839050e 0x21cc34d81f907fa 0x1d7c3bb88a715e6 0x209c40f835701ce)) (q (w 0x1c4428286bb10a2 0x238444388970d2a 0x12cc14f84f11272 0x48249cc6710b82) (w 0x21cc29880f70af6 0x39c5748af310a6 0x10cc413875f06ae 0x1fc42aa89d70a9e))) (q (q (w 0x207c45388b3104a 0x24e438884b30d76 0x221c34a85c10ce2 0x136c3e886ea8a63) (w 0x1d9c02d857b0d9a 0x22cc4eb8433104e 0x1704338881f114e 0x1df413783fe8ecf)) (q (w 0x27fc557871d0fb2 0x2fc4f78adf10e6 0x48409180ef013e 0x14c442883410ece) (q (w 0x10cc413875f053e 0x1fc42aa89d70a9e 0x14d413688a7104a 0x1aec40f88b31272) (w 0x19c425985c10e22 0x1a6c4ff81f48a6b 0x27bc4ec81ff10e6 0x2cc04f824b049a)))))))) (q (q (q (q (q (q (w 0x484091878501de 0x1a5429a806108b6 0x1e8c14f8a9f110e 0x153c41387770ebe) (w 0x1aec41287f10aaa 0x1c4444889390b82 0x136455c4a9f8966 0x4840918ac1013e)) (q (w 0x10cc3af829f00c2 0x20943f885550a9e 0x1aec413877707fa 0x1a5424085c10966) (w 0x16c14388388867 0xa7c4288ac10a62 0x209c3bb83fd0ebe 0x15544eb84330902))) (q (q (w 0x229c45988250fe2 0x19c425986bb103e 0x2b0649c87110b82 0xdd457e828110d5) (w 0x2d45604afd8d4e 0x22cc2aa89d70866 0xff4338881f114e 0x2bf443988270eee)) (q (w 0x20943f8854f0a5e 0x12cc38885c10d76 0x1d2422e43fd9272 0x275c54f83fd110e) (q (w 0x22cc3f8854f0aaa 0x1d7c3bb88ed114e 0x1aec413881f104a 0x1704259829f0e22) (w 0x275e44889390ce2 0x1a943038aa51125 0x1a6c2e08ac90e16 0x3dc40481209593))))) (q (q (q (w 0x1534204854310a6 0x1fc4564852f09be 0x20943af88a7129e 0x1ae4413881f103a) (w 0xe3417a88730d36 0x19c42e084b304da 0x109c56d88a51272 0x2384347835911e6)) (q (w 0xf2c5644939912e 0x2bf443588730d2e 0x2b6c45286710b82 0x4740598af68797) (w 0x3dc3d1875f0eee 0x224c439882703a2 0x1a5c35286a70d72 0x150c30888530e0e))) (q (q (w 0x24e41e584df0812 0x2b6c47988a5084e 0x1a3c1ac88e10da6 0x170425989d7112e) (w 0x214a4ebc8910ce2 0x21441ab817315d2 0x5f441c828702f2 0x121a4ebc89513ae)) (q (w 0x1a74552493988e6 0x1a5e452886a8797 0xa0413d88a514fd 0x16044f181fe94ff) (q (w 0x2bca4f1c56f03a2 0x2bde34a835701ce 0x1022564c1d103fd 0x6241c848098daa) (w 0x10e42ce4a9f850e 0x1a742b785b7154a 0x182c50b43fd83a2 0x1d263058a7f0ba2)))))) (q (q (q (q (w 0xdac30481a51029 0xb3455281ff0522 0x22bc4a789f30fa6 0x1a7407b87570eb6) (w 0x2bec1e44aa583a2 0x1184233840895f7 0x126c21083be88bb 0x10ce00380db0932)) (q (w 0xb3205ac6d70df1 0x1dba458c1211162 0x173c35f479b8f36 0x1e843ae81189583) (w 0x27d64fa81208a63 0x276226cc0c3157d 0x295451e80ed04ce 0x13f42a74a558312))) (q (q (w 0x3b622c8554947b 0x229256bc28115ad 0x2b5c1c64adb95b6 0x2a7419d89da9573) (w 0x1af634e86bc93b7 0xfde1fb802107dd 0x126a1e0c3c107dd 0x2a4415b402181b6)) (q (w 0x26be30889ae9523 0x14d62fe8525117d 0x26344f281c51035 0xbee17d82950d12) (q (w 0x23124f1c39713c5 0x1a2447e498d897a 0x4320e2c9d7061a 0x58402182fb01b6) (w 0x133457e89ef0d8e 0x1a8c14a89310d86 0x1a240f985470226 0x275c0e285e3061a))))) (q (q (q (w 0x6844f1849c85f7 0x39c15b82b30cd2 0x1414443885106ae 0x39e33b84f109fa) (w 0x22c44f1c0f710a5 0x29fa458c36706f6 0xd5c52847858c3e 0x5e40b9885110a6)) (q (w 0x28ac55c424d82d6 0x1d7c57082b883eb 0x153400287f30386 0x20e4469845b03de) (w 0x16c40738a5502c6 0x14bc1a68ad70726 0x1c1c33183550d2e 0x7cc0fa89d90c26))) (q (q (w 0x173c44981d11162 0x178c43d84b100c2 0x1a24186824d0d3e 0x22440e282fb10e6) (w 0x2a9409040e793ae 0x214c2a280f7085e 0x184c38386d901ce 0x7d41aa89d90d2e)) (q (w 0x21cc0e8869f1162 0x224c258806105f6 0x16c42f185cf10f6 0x22440f98547038a) (q (w 0x275c344830d049a 0x2a4427b82b4849b 0x2a4632b865d0df2 0x225c1ac8adb03e9) (w 0xc3434481f3049a 0x17424249d793ae 0x9360618a20890b 0x15f240ac8150c11))))))) (q (q (q (q (q (w 0xe6e33b839b0bde 0x9e249ac27d1269 0x108c1df41f5802a 0x71621b855289ef) (w 0x242a01cc0390791 0x31c39245ef8bde 0x22c60eb82ca85f7 0x1e043be872504f2)) (q (w 0x10d4218859881cf 0x18220e2c1c5086b 0xdcc16a4aa59022 0x19dc4ed416383b6) (w 0x19de299855293b7 0x234e1d280c70911 0x166a073c69d01cd 0x190441041ef8c0e))) (q (q (w 0x252435948218c76 0x153c4c387ed0c6e 0x16a42d385aa95c3 0x11450945a78d3e) (w 0x2fe3f888248ecf 0x154a47cc4bd11f1 0x15a256fc17d08b6 0x143c204445f88be)) (q (w 0x1f661328706955f 0x8c21481510105 0x8e04a8099047a 0xb46452835505a1) (q (w 0x1bda15ec68f0579 0x16e435944298bee 0xffe345842882a3 0x2a161ba86a71509) (w 0x24fc359882d12f1 0x1aca4bcc8ed103e 0x1a14464457b8952 0x9ec12e44db898e))))) (q (q (q (w 0x28965128a5113b2 0x29fa3e8c5fb1149 0x10220fcc6a50c16 0x17e4315407d88d2) (w 0xe3430d88f28823 0x1d2e50186131502 0x1b0a405c5ff0dfd 0x4d22b8c6a30ae2)) (q (w 0xea22f9c1310076 0x1bc23d7c7150f5e 0x27940e148b5916a 0x11e424e43a98572) (w 0xd862978aa09307 0x15e62fd81bd0b19 0x16aa55cc2251571 0x269a4dbc5a9136e))) (q (q (w 0x15cc2c649a78cfa 0x17242b9882a8297 0x28f62538a3c9057 0x1d2a537c26714dd) (w 0x2a62192c6a706ea 0x183c5234a99873a 0x10c0f64a4783ce 0x1b1c16b8a6f15f3)) (q (w 0x1b2434384cc89af 0x72416945778d82 0x286e3428a1a8fcf 0x1a3c19247178d3e) (q (w 0x1e9e34186c0864b 0xe3c385826101c9 0x1f3e1f3818106f6 0x1c2c3848a6f1369) (w 0x19f41d14a6f944e 0x12dc1d984948747 0x1f5628d86fe8fd3 0x2a62580c46d0c55)))))) (q (q (q (q (w 0xe742444a998956 0xc2447f4b038946 0xe3c19b88d8960b 0x5c45614b07872a) (w 0x22bc40e4ac380b6 0x27c64f8811c9613 0x472585c19b0ac9 0x24b41524b0d8182)) (q (w 0x2c3e309870a925b 0x2c46385826902d1 0x15f2468c4bb11a1 0x159a3a6c6b50e9a) (w 0xf342d44b1388e2 0x1a9438243cd8c1a 0x2c5604083328e0b 0x28624a3c465128d))) (q (q (w 0x2c5e2b38a1988d2 0x184458cc53b0e15 0x15a422281689637 0x29663458a58888b) (w 0xa92583cb070565 0x9140e04b1d819e 0x2c861af86fe963f 0xe42591c35f0df5)) (q (w 0xc241594b2583f2 0xecc24d4b278372 0x2cae0fc87889653 0x1c2a596c5d108da) (q (w 0xf022a1c6110a86 0xd7437c43c187ee 0x180e301868b0da6 0x15cc4bd4b2f914a) (w 0x17a618d85e892f7 0xb22598c7990ffd 0xa2c07b8b3385c6 0x1264210849a966b))))) (q (q (q (w 0x2ab65568498966f 0x286a13fc27f0721 0x1a845604b398636 0x2cee0cb85669583) (w 0x15aa59ec519093d 0x1740904b3f88d2 0x257e275895e9683 0x17a2141c2830c51)) (q (w 0xc5410c45e98992 0x1a445944b4380ca 0xb2458486b69653 0x2d1634d86430c5e) (w 0xe4247ac8f50591 0x139424c461b8c36 0x298c37f4b4789da 0x2d2614582a494c7))) (q (q (w 0xe3c1c9827701c9 0x2d3628e89029697 0x2c125a7c53f0acd 0x1b4c2144b5186b2) (w 0x38c1d9849e8853 0xba42e086b896a7 0x26d4452833896ab 0x84c131839296af)) (q (w 0x17dc05a4b5984ee 0x2d5634d8b54816b 0x2976142830914b9 0x13ba5adc47b1651) (q (w 0x1c2a277c5370db2 0x1592221c4410886 0x1b4c52c48b99172 0x1b4c1b18a5896bb) (w 0x2d86230862896bf 0x236a5b1c6150c49 0x12fc5a948db80ca 0x2d960c2838e96a7)))))))))) (q (q (q (q (q (q (q (q (w 0x286a5b3c0ef0595 0x2c7c2c54b698602 0x2c7e32986650b22 0x15ea5adc0d916b5) (w 0x207c35c457b8ce6 0x2db617f8a8496d7 0x1822214c68b0851 0x1d446b425784ae)) (q (w 0x1a1c26086c296df 0x2dce28d88be96e3 0xae216cc1e305b1 0x1aea5bac0e30d2a) (w 0x289c4354b77903e 0x2dee133822696f3 0x1a4c0dc80d70571 0x17ec13e8b0081af))) (q (q (w 0x2dfe0cd813496fb 0x2dae17788a716d5 0x16325c0c2430381 0xfdc4004b838bf6) (w 0x118c4d743f787de 0x1fc0aa49af8806 0xa5c15a41558a42 0x77c4b448018372)) (q (w 0x2e1635482d492d3 0xfe4224803f07a5 0x1a942d44b8787de 0x265e35489969713) (q (w 0x1f0a471c4b911c5 0x18b41644b8b8ae6 0x344394462d8c6a 0x36c4c94b8d817a) (w 0x294053499388f6 0xcde19b8140814f 0x1ae253aca2714e9 0x2c320a0c2f10cea))))) (q (q (q (w 0xd1c4bb4b0d82da 0x1d425f813492ef 0x116c0ba8552971f 0x4c403884ca9723) (w 0x17345c544cb825e 0x23c628c88f09717 0x1c608e87d70d71 0x27625c9c5cf1339)) (q (w 0x3a43904b9582c6 0x10c4f74b978d2a 0xe742c04b998d8e 0x2e763eb81229737) (w 0x28ea5cfc17d0aa5 0x16c0914a3b83ce 0x2e8e2fe88f29743 0x2e963cf88030b35))) (q (q (w 0x2c125d3c6690571 0x232a5d4c3590336 0x8fe1ca838f047e 0x2eae30586a51405) (w 0x263a484c9351211 0x263e15982b70366 0x1b025d6c52f0e15 0x7bc3854baf8bca)) (q (w 0x276c40f857a83df 0xef24edc39d0b7e 0x15ee2c685910bf2 0x20024c7c9d9131d) (q (w 0x20061848693069a 0x28725d8c1770245 0x25fc3044bb38616 0x1a441d9849c92ff) (w 0x211c3e88730976b 0x65c2b54847850a 0x2ede23684b70a3a 0x26325b0c61116c1)))))) (q (q (q (q (w 0x64c1c8498d8d0e 0x256e236895a9773 0x15a428c850d0e45 0x2eee23687238ad6) (w 0x1ae25dec60b0b4d 0xc1447e4bbf85ca 0x2f0e26186be9783 0x26861ca89a11269)) (q (w 0xa8a481c4c51205 0x12725e2c8270f32 0x1fc44024bc78cc2 0x2d9618a8b64900b) (w 0x15aa5e4c4410ad5 0x28ea5e5c46d096e 0x19442d34a3b8d52 0x2f362e7860b0d82))) (q (q (w 0x15cc5dec5cf1779 0x298e28f8a62979f 0x280a557c51f155d 0xd7454088a50c26) (w 0x2f4e14d8ad697a3 0x2d6a5eac68311e5 0x1a945e64b5b897e 0x29ee2d98a7a979b)) (q (w 0x2b92080c5b30201 0xa1c39f4ae58b66 0x26de35089b68e7f 0x1fa25aac67116a9) (q (w 0x1a2c05a47e98d22 0x25a62e98968816b 0x35a0aac19502a9 0x144c45b430f861e) (w 0x1c9e33f8726916f 0x10ca3dbc5b30f6d 0xb9c4ff44338d2a 0x1216258848493ff))))) (q (q (q (w 0x24c256fc4b115bd 0x1a6c40c493185ea 0x254634089509033 0x1d22562c5c31589) (w 0x19e43fc47498d4a 0x25e633789788ff3 0x2a42410c6331041 0x1a3c0134a918c9a)) (q (w 0x291e3548a46804f 0x102a2d2c67f0b49 0x1a9c537440b8cf2 0x2b863378ae094df) (w 0xc3a4edc4a913b5 0x16dc1e5430f8532 0x10ce23d84328797 0x2b1240cc6751031))) (q (q (w 0x141c3fc4ac58956 0x291e1b98a468ff3 0x2b82205c5070815 0x170444e4ae18e22) (w 0x19fc2c0489d8b76 0x2dac319c56f0352 0x207a5b5c6990b66 0xbc400d495192a2)) (q (w 0x1cba00dc6750282 0x93c190809f0f52 0xb2c0fd82a70546 0x1e8c3bb87991322) (q (w 0x35e0e8869d0516 0x35c0fd822d0545 0x74414587770f32 0x96c3cd81fa81af) (w 0x74434e85b7028e 0x27c392479b8796 0x160416580170f52 0x24a445388af054e))))))) (q (q (q (q (q (w 0xa2c33f87710ede 0x16dc0d4869d0ade 0x3c153422d83a2 0x35e145879901ae) (w 0xe9c36684750c95 0xf642098aef0e4a 0x16042bf87790026 0x7ec01980d70ffe)) (q (w 0x1ecc403822d03fe 0xff433f8781043e 0x1a740e885b70b3a 0x6a4145879b0ade) (w 0x1b4423b864a8f37 0xe9c54b864a88ef 0x1f1c507871f0d9e 0x11cc54a4a0f8826))) (q (q (w 0x1b4423b864b0e2a 0x104c117879b141e 0x1ffc2c0857f07b2 0x7ec1fe867f01ae) (w 0x16dc2ce81ff0066 0xf662b7869d03a2 0x283e06880cd0695 0x7fa368c1af054d)) (q (w 0xb2a0e9c1d300a2 0x60c0a1447783a2 0x70c0ab8159000e 0x145c49241c38e1a) (q (w 0x17943d349258daa 0xf8e22783e28a2f 0x2f024f0c42113c1 0x2cc42c04bc18bca) (w 0x1342598c67f054e 0x55e2b2856708da 0x192437587dd1441 0xb1a3eec6790c86))))) (q (q (q (w 0x166a0c1c3210646 0x93e128824f13a2 0x2cdc0158589077d 0x296e071869514b6) (w 0xae23684b70ac5 0x274635980bf0aa9 0x3dc35c8b090591 0x6c611581b08287)) (q (w 0x27425bfc4bb16fd 0x1f644ec464b88b6 0x1a41bf838b0422 0x6dc15986630cba) (w 0x1f661858b9701c6 0x276449a82650421 0x198c32e8706952b 0x29dc1bd8297152a))) (q (q (w 0x6dc1598b97052a 0x38c03487d9025e 0xefc24e47d98616 0xc2c0938a1c972f) (w 0x2a541bf870694ef 0x198c0058065025e 0xc3c0dc82b90cba 0x1f6418580e30d2a)) (q (w 0xf3a54aca77069a 0x9a402485a10892 0x2c0ee8b430e0e 0x1222d0c65b0cc2) (q (w 0x9a61348615079e 0x151420284df172d 0x9a413580890e16 0x2c4b481dd0d2a) (w 0x24d44ec84bf0b42 0x61454a834d0fb2 0x29dc185812f06fe 0x13945cb45a181c6)))))) (q (q (q (q (w 0x11ec4c9813f080a 0x4bc0c285a11327 0x1f6418580e30d2a 0x29dc1ab834d097e) (w 0x1a544c945a1952a 0x4fe34d88729327 0x1940058a151325 0x2a5449a85a1025a)) (q (w 0xd541a6835714ee 0x12fc3ec830b01c6 0x2a5609f889494ef 0x6cc15b82971211) (w 0x38c53b830b0566 0x18542a24a778d2a 0x19ac383870908f2 0x842484c6610cca))) (q (q (w 0x17a444a41dd83ba 0x19a459b849b077e 0x1a5459382b70cba 0x2422593c30b01c6) (w 0x89c2f38a5b0cb6 0x83409a818506fe 0xd5418580e30d2a 0x29dc59382ad069a)) (q (w 0x2d0c00542ad8fb2 0x82c09a4b438fb2 0x1d4219420b8716 0x82c0dc82191686) (q (w 0x2d0e071830b14ee 0x10ce11382651379 0x6e4156820b1686 0xd641aa830b01c6) (w 0x1f6453b8b27069a 0x24d40ee8226855b 0x77614c800b00ca 0xd541a682ad0572))))) (q (q (q (w 0xc2c0718695164e 0x772593ca770fb2 0xacc15c8355069a 0x1f6418580e30d2a) (w 0xd641a6843283bb 0x82410281b30372 0x44415b420983ba 0x4cc0c280430412)) (q (w 0x38c34a8207026a 0x81e0ee8a770616 0x2cdc0dc88d7077d 0x126c0058065040e) (w 0xadc14c8a770cd2 0x38c0ee87d90616 0x196c0fe47d98d2a 0x12bc57041fd8cc2))) (q (q (w 0x214444b887b0a0a 0x235c52d81fd077f 0xd641ab833b111e 0xdfc0b585b1164e) (w 0x1f645a1820d026a 0xc2c07181dd040e 0x5ec4244a7794ee 0x5d44194835906a)) (q (w 0x21ea41ac83502de 0x2f242b24175895e 0x11a429085669793 0x1dce1bd877283bb) (q (w 0x1ada2d2c8a70b49 0xd407f497592ea 0x59201ac2c9058e 0xa3437e41658316) (w 0x1944332849c8dfb 0x154c206854e8ccb 0x81e26f8544881b 0x20265318bc91011)))))))) (q (q (q (q (q (q (w 0x130644a84c11085 0x1db6392876d03b1 0x224a3e4c7c90fc9 0x25ee43d889112f6) (w 0x1f9635584c1110d 0x15cc0f185cd0b55 0x22440d488588b9b 0x18c38a873a8fb3)) (q (w 0x17f4233862280c7 0x28b60728a2c8e77 0x253c16586470b35 0x2d0e413881d0f46) (w 0x83650b84430811 0xa9a593c5f70c55 0x1a6c5df4a5b8352 0x1b3636685ee977f))) (q (q (w 0x17be10c801f0425 0x271a436c86d10b1 0x76c4cd49c785ee 0x1a8c16982d71337) (w 0x266c40d4305860a 0xbe453642d385a6 0x12a444342f981be 0x1aa416c481b90f6)) (q (w 0x38425f849e85b3 0x741f840e1876a 0x2e4a1dac3b5093e 0xb9c4eb4b938d42) (q (w 0x1e6447689ba8d43 0x17324ddc827103e 0xfc1e845cd8d52 0x266e2e385aa803b) (w 0xb320fec1d11321 0x482099c1d101ee 0x32408f420982e2 0x81634f87068223))))) (q (q (q (w 0x10ce17481d10401 0xb5a156c0b715e1 0xb52105c2d515f2 0xb6e14a82db15f2) (w 0x2be63cb875d1619 0x1c1a484c19d0ad5 0x27142c645e98d4a 0x16860598818938b)) (q (w 0x15fa544ca8910b1 0x732118c231046a 0x18ca0e6c28d051e 0x19c435a4a15873a) (w 0x2e5e03082029327 0x1ce64cc873914e1 0xa8a272c68311f9 0xab24b4c1a90cfe))) (q (q (w 0xdd404242ad8192 0x2eb65d68552810b 0x1df2134c0b701cd 0x3cc08e426b84f2) (w 0xf3e27e89da8113 0x2aa216dc2f505b5 0xa8a1cfc399073e 0x13e449c4aa9851a)) (q (w 0xe942c04939873a 0x73c38e41ab8356 0x1141e840498efa 0x27de28289f68e3f) (q (w 0x1c6227dc4fb0aa9 0x148c59047198346 0xe9e03a84009643 0x3b210fc4710c4d) (w 0x96c2cd40ed8a02 0x35c0ff47b384a6 0x23aa06bc1a90ade 0x1f2428548eb873a)))))) (q (q (q (q (w 0x159c09e89468a17 0x251e0c6853f02ce 0x10223e4c5210811 0x16c101480783ba) (w 0x8b6028811e8407 0x2c9a583cb0702a5 0x6fc0054b278bb6 0x7fc0d8820082a7)) (q (w 0x1de635382dc8363 0x228e451835b10d5 0x1592435c35f119d 0xdec0c6894709a2) (w 0xbfc48c49478a7e 0x2bbe1ac83949233 0x3524f6c2ff13d9 0x9bc3be40d5801e))) (q (q (w 0xc2c0cd8aee84df 0x182c2b98b8895df 0x1a9c4f64b898b8e 0x6460c8890293db) (w 0x2aa2137c27104dd 0x1bd42c94aa9867e 0x69c47742718d16 0xca440b4bd781a2)) (q (w 0x190c3734329858e 0x29561858a5497b3 0x25625edc30b0565 0x945c04bdd898a) (q (w 0x2a825c0c593004b 0x8025efc6a706ea 0x182c2f44be18096 0x15cc305899a97c7) (w 0x1a9c56c499b8d4a 0x2f960e8859e95b3 0x162a5f3c2ff0d8d 0xb441c74be98b8e))))) (q (q (q (w 0x2fa2168c30b0336 0xa4440b4be98ae6 0xca61488328902f 0x205a5f5c357071d) (w 0x9b40fd48178d9e 0x1f9c0ff4bed8342 0x2a461ac8a908fcf 0x2606352860d1301)) (q (w 0x20ce0c481811065 0x281a5f7c61313b1 0xdd45a54bf1942e 0xe325f9c2fd1697) (w 0x2a2c1ca4bef97de 0x28d2545c2850726 0x3925fac0750bce 0xa143858ae90c26))) (q (q (w 0x6d45c14bf786f6 0x1940f84b838bba 0x86c109873100cb 0x2de63538b7897f3) (w 0x1b161ac8adb0d89 0x23fc1ae83511221 0x2a3a5fdc19b1223 0x26841a88a81126a)) (q (w 0x2a3e2b7857e9343 0x198c14b890d0e1d 0x1bac32182a28e1f 0xe9e26283a6921b) (q (w 0x95e466825714f5 0x16025fac4c517e9 0xddc5884bfd8ade 0x20ec067883c9623) (w 0x181c385484b9096 0xdde2f38b009077 0x24425ffc3151515 0x6e44e34911862a))))))) (q (q (q (q (q (w 0xa141c849c78d26 0x300e2f383f49803 0xb4a602c16b1439 0x9841a942d3944e) (w 0x119c39d86f90c56 0x189a39dc68f0bfa 0x183c5014c078c26 0x179c3144c098d4a)) (q (w 0xa7416c4c0b88da 0x2ffe0cd8bfe981b 0xb62607c8bb0ac9 0x199c3e14c11852a) (w 0x2e1c60547c385b2 0x862609c2850bce 0x23ec5b24c15926a 0xd4449a825c91f7))) (q (q (w 0x189247dc8fb06ba 0x31c394425d8bba 0x61c47d4b658172 0x8ce11982a291f7) (w 0x1cba0c3c4630acd 0x1f0a397c0bd01a2 0x63c5a547c38ba6 0x14241a38a4c9697)) (q (w 0x130c4724a4d9506 0x84411d8a26982f 0xfc260cc6a705aa 0x2e5260dc4650762) (q (w 0x7410c4b95852a 0x30761e983f2803b 0x16aa60fc2770425 0x2fbc3854c218c1e) (w 0x11c42b54bef850a 0x309630a86269847 0x23f2613c5e51419 0x30a634488fd8bca))))) (q (q (q (w 0x1a2415c865d0d81 0x2502615c1b90bc2 0xa44e749418bca 0x2eba014c5910b1a) (w 0x6e461580290cb2 0x13f44fd45e18bc2 0x17fc5ea4c2b8cf2 0x30a61888c28975f)) (q (w 0x273e309827714c9 0x30b62fc83af0b1d 0x178634483110bc1 0x3941ad86131379) (w 0x89c4e48c208623 0x112449a801c9393 0xb643e1829b0b2a 0x14c08f42d983c6))) (q (q (w 0xfe421f83d28f87 0x258c5fa43f587ea 0x27021d3c46d074e 0x119c31549c186de) (w 0x2566261895886df 0x2ef2462c6851189 0x65c54546518ca2 0x63c07288fe9517)) (q (w 0x63c072839497eb 0x16560c78a4087f3 0x2fd41bc82770725 0x17bc0e34bf5831e) (q (w 0x63c18888fe803b 0x308618d895291ff 0x22e2617c94f07b1 0x30ba45cc4f114c6) (w 0x15fc3ff87f70eee 0x1fde145856f0352 0x2a82194c8af0651 0x112e36987070896)))))) (q (q (q (q (w 0x9a4cec5e31339 0x2a4e1ac8a930ac2 0x2e824e1c17d1385 0xbb442c4ba182fa) (w 0x2a461868a90804f 0xb5616a89b90415 0x2f0a495c92b0811 0x130c43745df8bbe)) (q (w 0x277408f44c390ea 0x26e656e8baa9787 0x182c5d58ae70c49 0x6fc2c84ae783f2) (w 0x11843154561876e 0x1b5456b83af0812 0xbbc42c458b8b16 0x2d432f858a875f))) (q (q (w 0x162e2fb868b14b2 0x27cc40181ab07b1 0x19f43ce879f114e 0x30be14581a90ade) (w 0x2a041ae88a51811 0x162e2ed858a9813 0x18d43188ba50595 0x1b1618486c48c63)) (q (w 0x302a593c46d164d 0x14f42224ba58c1e 0x2d605a8ad6888b 0x27225a4c2e51691) (q (w 0x30bc0fe49c98d4a 0x2a3e2db8a8e9863 0x29644e282410b19 0x17dc34586570cb2) (w 0x171c0a54c338bb2 0x2e8e3418ba28297 0x303a485c24b1215 0x183c51d4c359792))))) (q (q (q (w 0x30de0d182a29477 0xce405784ed08fd 0xbe24cbc29b132e 0xbdc60842f9852a) (w 0x30b62ed8c2c9823 0x2efa319c5b70c65 0x1a142ef4bbf8cea 0x158634985608bbf)) (q (w 0xf825a4c6751691 0x17441e643e18d52 0x2dae3388b6a879b 0x1bf2368c67f0da1) (w 0x16ec21946fd8d02 0x28562e18a148867 0x7f2099c2e70265 0x1a745f241fd8d3a))) (q (q (w 0x6ae33e81aa97cb 0x2e5249cc67d1271 0xc545fa4b958612 0x2d2e17f8b4a97eb) (w 0xe9a4d0c2fd1341 0xb843cd43a7898a 0x1f7628487dc8f37 0x2fba4ddc6811375)) (q (w 0x19743874bef8612 0x293633d8a4c8e1f 0x18c2617c2e1185d 0x19bc4ba46318d3a) (q (w 0x93e0ea824e92eb 0x1ce2499c67d1265 0x1c441e747398b6e 0x228e1bd88a2879f) (w 0x30aa3fbc5b70fed 0x174c16c4c2b894e 0xf660d483d885b3 0x24820fec2e103f9))))))))) (q (q (q (q (q (q (q (w 0xc5447d492185fa 0x30be2db8c2e91f7 0x1fda127c69d049d 0xb841ec47f78cfe) (w 0xc461af831087b3 0x1e9a246c39d0919 0x1b5c49347a78bc6 0xf62493c6fb0dfe)) (q (w 0xb7219cc94f13e6 0x1c7a32bc6570cc6 0x17345c582d90892 0x4f609e81668b9b) (w 0x117e557853b08bd 0x178c46a4c35986a 0x137c38544c98992 0x1cec312852904be))) (q (q (w 0x2d7c1ff85f70bb6 0x1b4c52c83530c26 0x172430685a696bf 0x9140e145c98ae6) (w 0x249437f84170dae 0x2496291896106c6 0x218e42680cf10c5 0x217a20bc7b110a9)) (q (w 0x227644e885d0b66 0x1ec420b85bf10b9 0xf361e684088f63 0x11b41a986130c45) (q (w 0x17dc3698b5f14b2 0x1024287842896bf 0x52c12089c486a7 0x1f5c08e49c58ae6) (w 0x199c14d89c88c47 0x8e40f18a27170a 0x102210bc2170432 0x24a42d24219875a))))) (q (q (q (w 0x8e61ba844a8b4b 0x233a51fc193147d 0x13cc09149c99812 0x105e03085c509e7) (w 0x1a343698735117d 0x21762e085a48e6b 0x14f629e808702d1 0x84c2f78245038d)) (q (w 0xcf41a187808bdf 0x217e009858082d3 0x26e252dc67f14b5 0x19d435b49b99812) (w 0x70e1dc84088daf 0x1512306c5cf15cd 0x34a2d3c403080a 0x30323a3c7150e8e))) (q (q (w 0x1f2181c3030206 0x240c2b58bc9116e 0x1c92606c4bb0a36 0x5a60b480bb0196) (w 0x25a20a5c68b0295 0x1a9c11c40bb8516 0x1e6e4a7879a8473 0x1252065c0cb0da1)) (q (w 0x1a3428980d388f2 0x110622086268e77 0x2dba294c1ad01cd 0xc541c64b6f862a) (q (w 0x171c4e2425f850a 0xe3246ac5f7138b 0x1ae20b3c2850612 0xad2318c6311686) (w 0x22925a1c3090366 0x2ebe34f8bd1175e 0x296a5c5c2e110b1 0x1ffc3bb879901aa)))))) (q (q (q (q (w 0x16dc0d487f7151e 0x1fde0e8828b0cfe 0x2c8a4bec5e312f9 0x2392591c68d0a4e) (w 0x161c54844bd897a 0x2a461ac830d0d86 0x309245dc8bb0e15 0x30961a88a8115ae)) (q (w 0x22aa2c3c5370e09 0x2a0449340e381c6 0x22ae1bd8542924f 0x2d8e1428b631501) (w 0x185630a83791631 0x2d2258cc1771681 0xde445d45278182 0x146c49385350c26))) (q (q (w 0x146c49386150d1a 0x12ec04548bb8d1a 0xb66145801a8117 0x3aa38fc6151501) (w 0x11942b140af814a 0xc043614465896e 0x9b45f0447f8d46 0x10f617e843c97c3)) (q (w 0x10f24c0c53b1301 0x13b6353828517a2 0x10a4479871f155d 0x2fea38fc5f70d16) (q (w 0x74406b4bfb862a 0xc043d340d78eee 0x14dc4954c398d46 0x8e45ef8bd1155e) (w 0x57c593492b8d4e 0x14ec2b44b278b16 0xe9e0cd83a682bf 0x8a20bc2f3082d))))) (q (q (q (w 0x17b43db4023810e 0x2c240fe4c3b8dfe 0xecc25f8494987b 0x2e160f48b84987f) (w 0x1e22551c0571545 0x2fc35d4c418ba6 0x268c0d7885e9887 0x311600c857c90bf)) (q (w 0x1c2623c2e50dad 0x1d2a624c2f10182 0x26b42d4474b975e 0x197c36c86db07c2) (w 0xdd430581f90bd2 0xbdc60c82b287c3 0x6de14a81e3036e 0xe7459886491265))) (q (q (w 0x29b2499c1a90b86 0x19544f64c1981d2 0x312e5ce86b8935b 0x472626c68308fd) (w 0x122627c4a70192 0x106403c40498396 0x7ec0e682a28833 0x16a402381ea80f3)) (q (w 0x239c37741eb8b56 0x19ec0678509054a 0x24b454148e7868e 0x1f3a496c679019e) (q (w 0x11b445b47cf8a7e 0x237e28788de916f 0x20fa585c50f1615 0x218241fc2f105ca) (w 0x20fe41f883d05d6 0x210625684a91081 0x27a241ecb0b1085 0x21ec02e85bf073a))))))) (q (q (q (q (q (w 0x20e4448886705e2 0x231c0cb884b107a 0x5ac36a83ff08e2 0x143c2b1844f0aca) (w 0x237e46f8b0b1082 0x1bec31083890d91 0x1b5428786830dee 0x143c2b18565112a)) (q (w 0x22dc44348df91be 0x237e46f850f0ac6 0x268c3e680f11565 0x24ee17e893a9567) (w 0x202a078c7d70d6d 0xbc444a435d86ba 0x14dc56c480b9086 0x22de1ce89ea8ac7))) (q (q (w 0x312a36aca991121 0x2a1c52d46f79016 0x50431cc63d0c72 0x2242543c85d103e) (w 0x16c10446fb8bee 0x22542e088908413 0x2c244c8462190b2 0x19cc33a88649617)) (q (w 0x2106256807090cb 0x1ae21ffc4ad1895 0x18d45ec48c7895a 0x1bb431786f097b3) (q (w 0x149e1a385268ddb 0x18be090800f0239 0x474091802f0745 0x67404c46f191a6) (w 0x126c270852a9097 0x266a24dc695093e 0x290a270cb89008e 0xd1461b483d85fe))))) (q (q (q (w 0x19543348b36986f 0x6fc51983ba8cd3 0x27a62f686ec9467 0x48401880330b39) (w 0x18ec35b4ae595ca 0x1fb44768949090e 0xcc42d147eb8fd6 0xe3c11d8227136a)) (q (w 0x291e1ba8a470726 0xe4a183c3070b29 0x25122cac20b17a6 0xc244c749458bca) (w 0x24cc322848c931f 0x1ee4194877a8477 0x7ea1e4c3c9152e 0x1ddc0d28a8f045e))) (q (q (w 0x8be40f88a7104e 0x204416582910ef5 0x19cc1e486090f52 0x209c3d1881d0d36) (w 0xcc0508afa8793 0x1ecc21982cd058e 0x744174869b049e 0xf24019c7770f46)) (q (w 0x52e2fb814a8793 0xf7621a83c507b9 0x1a740eb83c70b3d 0x2bee2dd86b88b3f) (q (w 0x122a480c5191201 0x32411d48219042 0x125e17284968477 0xe62cd80390b31) (w 0x27522ccc2f313ad 0x1adc40f88ed1166 0x2dda4e9c66f13a6 0x1e525bbc3af10ba)))))) (q (q (q (q (w 0xce6145878f0672 0x8ea60bc317182d 0x93c073423b8956 0x20863398820849f) (w 0x44217dc0b905f5 0xa2c599411180c2 0x29bc29f810c9667 0x136a53cc29514f2)) (q (w 0xbb408844db8632 0x29be32189748223 0x270a484c4711211 0x19bc35b49d581ee) (w 0xbd45cc40a18d36 0x1a40db4b99852a 0xc0c083800b01be 0x304634c88931822))) (q (q (w 0x12ec474839d110d 0x22cc48643038a8e 0xd1c496490d9252 0x229c4758486925b) (w 0x25f2475c67d11da 0xecc58f497d8d0e 0x2da63518b68963f 0x2be258fcb1f1651)) (q (w 0x30417888ef01ee 0x2b260308ac895f3 0x27d603089f50fc1 0x82598c56f1661) (q (w 0x146459f40218d2a 0x6de17e88d6967f 0x122010c47b0041 0x14143254811867e) (w 0x2adc35a464b8cde 0x1c440bd864a956f 0x2cc60d48b308c97 0x84a566c4b11599))))) (q (q (q (w 0xb2a3dcc309050a 0x36c24c415d82ba 0x2932194c69508f6 0x239a526c6430c92) (w 0xbc4526892d0c82 0x10543d74a4d895a 0x12242c1805100c2 0x4745518123029e)) (q (w 0x30c3ae8765127e 0x1adc31b86e68b07 0x1fb43f589490826 0x13f433c840b0aaa) (w 0xdbe300836e8817 0x1fb62fc85dd0c55 0x14ae20184070a55 0x2cf2569c4a715a5))) (q (q (w 0x148458a43b98772 0x19244d34b15880a 0x1fae00280ea967b 0x1afa328c6511581) (w 0x2dea028c6850bb2 0xcbc3158629048e 0x105e25a841696f7 0x297e34f8a5f136d)) (q (w 0xe32148c2910091 0x2a341fc49b797a6 0x2cc08c4a8d831e 0xd6c30789bc87f3) (q (w 0x21dc528460f81ca 0x2b021f3c3e70302 0x21de25c8ac18d0e 0xf221f0c6a907c1) (w 0x1c4451e43c987fa 0x1046233841094a3 0x2d613d8a810169 0x286650c815f0811)))))))) (q (q (q (q (q (q (w 0x1c72257c4af0c95 0x1552325c05900a6 0x13841e84c439886 0x3c4090415f9712) (w 0x300e0238c0281e3 0x208210bc1e3042d 0x1ea4458497992f2 0x22c6540858a8f53)) (q (w 0x121c24580171315 0xec4040842c9317 0x11bc2f382829043 0x2ee61438bb88507) (w 0x1faa10fc287043d 0x5f45a047eb8012 0x19de22886769683 0x24520a1c4b30285))) (q (q (w 0xbac4d180c50022 0x78e2e286ba8023 0x17e43488b810859 0x210c06088509703) (w 0x80220ac867008f 0xf440e4843f1362 0x2e24270899b0c16 0x12ec421443f8b8e)) (q (w 0x138e23e84e29363 0x172c34985730af1 0x1a4c2b981bd0af6 0x102450083d08af7) (q (w 0x1a4c2b985ad0892 0xada004c47d0012 0xb3e14a832f059e 0x163421183cd0779) (w 0x265c53982af0b22 0x1c34985730d52 0x11f4056847b0cc2 0xb3c00485aa88fb))))) (q (q (q (w 0x15cc35480a908fa 0x15cc14a8a050d26 0x88c11286930d52 0x79c2bc82268447) (w 0x15e611186930ae6 0x2a416e87010cd5 0x16ac3498295014a 0x15e635485730af2)) (q (w 0x6f42c682470575 0x28ec113458d8d26 0x15cc11185790b1a 0xa45364223852a) (w 0x158634981bf0ac2 0x15ec0058a271709 0xa5417a85610446 0xeec00545618ae6))) (q (q (w 0x16ac0f4815382a6 0x1aa42b082230ae6 0x163424985908b57 0x1c04513866b037a) (w 0x7a42d6804505ba 0x1a4c14a857302a6 0x16ac35485610446 0x12d443d45ab8b8e)) (q (w 0x2af22b0c8950d53 0x1a4c51389d9037a 0x1e4c06787dc8d27 0x225c3c988508fbb) (q (w 0x10b23c9c88710ce 0xd6411f4abd804a 0x3045d8423f831a 0x88e17886d69763) (w 0x17dc5f489e10295 0x52e452870a97d3 0x58a12bc69904ad 0x8dc20c416385fa)))))) (q (q (q (q (w 0x237e29b88de8833 0x38a49dc3731275 0xb843fb40e38d2a 0x2d0e1aa8b4285c3) (w 0x119229ec18b0a79 0x1a4461f44658a32 0x3a60748a32987f 0x158a478c4b711e1)) (q (w 0xc5c4a245638db2 0x10462ed8410928b 0x21721b9c3730d25 0x1a0c548485d85de) (w 0x235634588d49523 0x22da57dc69915f5 0xbb411d48b78cfa 0x231e33988c68477))) (q (q (w 0x30da33ec67d1735 0x1c58a4c378cf6 0x3046608813e962b 0x2dea088c4ab0221) (w 0x12c45a04b7b86fa 0x1f761a387dc9683 0x2d7a1ecc28b07b1 0x1a0c3a54b5f8bb6)) (q (w 0x8be2db822e8e97 0x24324eac2e713a9 0x16f4564490d8cf6 0x23ae1ce88ea9593) (q (w 0x30c2598c5b71661 0x1a743184c318d3a 0x312633a8c488c63 0x2dda1ffc67307fd) (w 0x19cc4204b778b82 0x1ea634e87a89083 0x102a06bc5b701ad 0x19fc42f440b8e22))))) (q (q (q (w 0x2a1e3388a868cff 0x30b2572c5b315c9 0x2f7255ec5f9157a 0x1b642c3485f8336) (w 0x217c26f89028b0f 0x144459d45b78336 0x2e6e45584089677 0x10222e6c2fd0b99)) (q (w 0x115427d42ed942e 0x1ca45b2808889f7 0x2ac6558805900a6 0xa2c171867b0549) (w 0x3044257883880a7 0x374447887b10a2 0x59a06ec1990336 0x3742d88965114a))) (q (q (w 0xd1c46140dd8252 0xedc2c848c38cf6 0xebc3ee45cb8b96 0xc8c19082c8876f) (w 0x17dc5248a588647 0x12a435c4a498d16 0xc0452043218ce6 0x2fae1868bea9483)) (q (w 0x2d9602b80c7023d 0x10220cac1951845 0x2e0c1134c2391be 0x2672333c6670536) (q (w 0x5fc09e499d8d3e 0x1b0a5c1c54102ff 0x17240af43138626 0xfbc21083c08b93) (w 0x296c06283d887df 0x200c4f9879d1252 0xc3451243c18f3e 0x28ac46c82b2944b))))))) (q (q (q (q (q (w 0x27e25f5cbeb072a 0x8ec49987e30c8e 0x8ee25580c90352 0xbde14a82f70e41) (w 0x1fa623c850d0fd1 0x1c860e8869d0e71 0x24ce14283150725 0xce20ddc1bb0435)) (q (w 0x182c52f49f9874a 0x1b642a0870894bf 0x2dfe46d8b7e91b3 0x23ba361c5d107a5) (w 0xb9433a898902d2 0x11e428688d082d3 0x2e9e3298ba691a3 0x1d321cfc39f0911))) (q (q (w 0x1d3633885b30ade 0x33c1458b8b1661 0x14246028a9a8ca7 0x22656b8394980b) (w 0x15d40cb83571456 0x8ec43384558d12 0x13440f984cd1512 0x1a4e1ea84810226)) (q (w 0x8ec43385751525 0x44c26681f31512 0x225c18683d50902 0x1334544823b10ce) (q (w 0x120408984d103e6 0x30144284a9387aa 0x1284549830d0d26 0x219c2688061073a) (w 0x44c2668a890476 0x2a4e0f9848107aa 0xd5c344830d17d5 0x1c345834beb832e))))) (q (q (q (w 0x2c1e1ab85750566 0x8ac57f808f04e9 0x2ac40e7820103fe 0x1f3438e82790f1a) (w 0x2b144df84310f8e 0x23b43fc87c11272 0x20943d1875f0eee 0x21cc5aa8827103e)) (q (w 0x2fac44a8b0705ea 0x223c0cb8925112e 0x170c2ba81f313ae 0x2cc03084ab073a) (w 0x32443380b9018e 0x2bca05cc0c310a2 0xbcc43988950d12 0x2cc1ab80b905ce))) (q (q (w 0x30c42880c910ce 0x10c422b850a8173 0x123456289bf08e6 0x1d643ad88ed0f7e) (w 0x12ac1ce81231536 0x7cc544854700c2 0x5ac4048960937f 0x51405c8a93137e)) (q (w 0x8ec43383630a46 0xd8e44b81f31512 0x148c1b181951071 0xd8e44b80b91526) (q (w 0xb9c44a8c4d10e5 0x8ea626c9d70b32 0x122211dc1f3004e 0x5b447688531172) (w 0x2d541ff881f02d6 0x21cc5488895152a 0xe742e183591256 0x7cc54480610956)))))) (q (q (q (q (w 0x3134447836310a2 0x2e4549823b10ce 0x2252626c575112e 0x2114562490f921e) (w 0x22541868454908b 0x21143e088250642 0x13c42848851032e 0x7cc24684890c76)) (q (w 0x3134255839d0b86 0x219c2ba89d7111e 0x214a626ca930476 0x2d5407b8895144a) (w 0x47c0b5893110e6 0x23b43af881f0246 0x1842558c4d0fc6 0x219c2ba89d7111e))) (q (q (w 0x243c4394c4d8476 0x2a4c62682e705e6 0x2e605c823b10ce 0x2e42549c5ab1125) (w 0x225443d8151017e 0x174c2f285e71126 0x924215860482a3 0x2f2e0c68bca8493)) (q (w 0x199a0d8c7690361 0x13438e46678caa 0x1da62e383e0809b 0x192c0918ab50241) (q (w 0x19dc55d87cd0f8e 0x1b9a27dcaa709f6 0x1406280854b081e 0x24ee49d866705ad) (w 0xd20ddc06d0375 0x2ada01ac64908ea 0x13ea333c0130032 0xa1462044fb82e6))))) (q (q (q (w 0x86c01e81f09883 0x9f42ee81b50426 0x6d623487ec84fb 0x23b41cf80f90f85) (w 0x1f0e413881f0ebe 0xf602e81710f89 0xbee17d87ad0695 0x210c41c8a5510a5)) (q (w 0x153c0bc817b02de 0x214427f84a50fe2 0x28ac56b417b911e 0x2bbc5a8816f816a) (q (w 0x66c185868f06b2 0xd64347816e95df 0x2b6c1c6416f850a 0x5be185835902de) (w 0x2f6c094893d01b9 0xa1418588a50366 0x22525edc16f112e 0x97c5828bdb1852)))) (q (q (w 0x30540968392960b 0x17844de826504ce 0x13242f28a770d92 0x1786142830b184e) (w 0x5ec312882d13d1 0x2fbc309852f02a2 0x141438888871142 0xdfc4298a771072)) (q (w 0x6140cd81991286 0xd5c428833b050a 0x178444a866f1822 0x2c141a689d906aa) (q (w 0xc2c50e816f112e 0x178646d821a960b 0x225454a86991525 0x2e6e28c8b9a9527) (w 0x22e2b5808b00f9 0x22e04585191431 0x143423c895f09dd 0x206c447895f8116))))))))))) (q (q (q (q (q (q (q (q (q (w 0x22a277c4a102ea 0x2cc598408b8b6e 0x10a424c83971122 0x1a3428984790e76) (w 0x309661286f88e77 0x17b42fb82e11121 0x1cec2048461184a 0x21cc42c88930516)) (q (w 0x244429a88671372 0x1b4c0b7868d16da 0x22c4478711112e 0x22e27786b10942) (w 0xe4c53f861f170d 0x187e1ba86a705fe 0x22bc3b2815d058d 0xa2c5a4878f0f2e))) (q (q (w 0xd1c30f887303a2 0x21445d98867019e 0x148421088971126 0x14ec204851f0e92) (w 0x13c423685b717ba 0x1ac41d388591206 0x256c42988870d5a 0x1284277808b1142)) (q (w 0x292e5258c3489df 0x1aac2b084a11775 0x12b444384b3111e 0x308a277c4ef1086) (q (w 0x12dc2b58bc9083e 0x214a28dc51b16e6 0x2dce1b3837b15a2 0x238419d88a910cd) (w 0x1e64204851f14c6 0xc84268882711be 0x24ac09f86ab0902 0xcec16c48df85d6))))) (q (q (q (w 0x2384467841510ce 0x221c557868d126e 0x24ac09f887311be 0x1b5246fc84310f6) (w 0x110c4768851165e 0x15a440f84f10a46 0x221c26883210aca 0x14ec30a8a8111ee)) (q (w 0x1aac42182eb11be 0x21ec495813f10e6 0xb1c59e889091bf 0xe7a59ec367165e) (w 0xc2c2cf8867019e 0x2cf4385838f0c0e 0x10bc29d86151502 0x148c28f88510812))) (q (q (w 0x74454484f10a1e 0x24ac4398bfb10b2 0xcec0678b48967b 0x21ac467859f90a2) (w 0x1b56606888690d7 0x17b4448839d0e4d 0x1bfc597886705b3 0x14dc2878aa111c2)) (q (w 0x302447b88870d4a 0x1a2c16c4aa19126 0x23844e486ff10ce 0x229c55084090a3e) (q (w 0x21645448321103e 0x221c4c0892b027e 0x21ec4498c0911ee 0x2b9c2d885d10ba6) (w 0x10a44484c099126 0x229c4a78a15167a 0x207c40e87a311da 0x21944438afb104e)))))) (q (q (q (q (w 0x303442c8a8910ce 0x21ec46f8bfb15de 0x237e604892b027e 0x29ec1e580330c11) (w 0x229c4a781ab07fa 0x2bec413881f103a 0x15bc42c8a8903a2 0x6c45289a88357)) (q (w 0x210c4b3828b0192 0x24442f3828510ce 0x22443d281ab16a2 0x146c2368b27110e) (w 0x4fc43988df07aa 0x22c246fcc091256 0x224442c887b139e 0x22c62d985bb0b72))) (q (q (w 0x20c44078c0911be 0x1b742a384ef0e26 0x61e29d81868e27 0x1c9c418cbb310cd) (w 0x203e240839d09a2 0x2cc158885d10cd 0x229c4078887093a 0x16ba407c87b0d56)) (q (w 0x2a540f387790ece 0x26d4407881f0d72 0x193c32f86610cc6 0x22942f483910726) (q (w 0x2a242f686010846 0x310431387b110b2 0x1a9430581f90e92 0x15ac2b388910d56) (w 0x247c54447b188d2 0xda4134491f85be 0x2cd45a4828b0f66 0xe4443981ad0676))))) (q (q (q (w 0x2974142892110ce 0x1ece2d9856f0d32 0xff412d83691029 0x24c443983cb0266) (w 0x21643ec81a510ce 0xc0c00c88430f66 0x1e64453894f0afa 0x209c40f881d0f46)) (q (w 0x229448f86b90f6e 0x15bc34c85ed0c02 0x20e23d9c8910b66 0xf2c1048607043e) (w 0x210c498887301ee 0x15f43ec830310ce 0x22442d9856f0f6e 0x207c45388270ebe))) (q (q (w 0x216457d881d129e 0x2b0c41c457d9512 0x181c5d9821f1086 0x1d7c06b83cb10ce) (w 0x1c741378838843f 0x3140e9807f00f2 0xaac2168843082a 0xe5c181828f051a)) (q (w 0x219c5b589690fb2 0x17c410f88731262 0x1e644a7857d0dc6 0x2bec413881d0eee) (q (w 0x22442d988591512 0x214c3d888930f66 0x11a42b585670a7e 0x13bc38988970cde) (w 0x1e6429388508afb 0xe44413884301ca 0x184c3818bbf1266 0x2484433862710e6))))))) (q (q (q (q (q (w 0x1ecc2be8a5d050a 0x214c3d888930b66 0x11a42b3856b0a7e 0x1c4c44b866f09de) (w 0x187418847b19122 0x2dcc428870b0722 0x1876172828b0a4e 0x6bc3708a97134d)) (q (w 0x2ff44f583dd110e 0x187442183030976 0x253c3e0839b0f52 0x1e8c3cc88ed114e) (w 0x209c40f881d104a 0x219c1458bbf05ca 0x19bc2778a5d050a 0x158c09f88730aca))) (q (q (w 0x16cc2b78713112e 0x21ec44885871126 0x102429b856708da 0x25fa2b2c7b1030e) (w 0xe6c1e583fd028e 0x1ddc453894f0402 0x17c413881f103a 0x21645448afb03a2)) (q (w 0x15bc2d9887b0aca 0x21cc09f883908da 0x158c58985671126 0x102426985370b0e) (q (w 0x19bc27787b1030e 0x1ec64488713112e 0x2a2457d808d14d1 0xd1c4a8408d90b2) (w 0x219c5df82e5019e 0x21441ce808d14ba 0x1444443889310e6 0x16fc28685870ac6))))) (q (q (q (w 0x11c443d84091072 0x113c2368463083a 0x26c42b4441d8cde 0x1024428853b1186) (w 0x26c628c850d0a3a 0x2fd42b48c0b09a1 0x1024296853b0c22 0xd1c5a4408d850a)) (q (w 0x232269c0cf12a3 0x134c42885210a22 0x209c3cc89b1110e 0x16cc1458bbf05ca) (w 0x2484449886710e6 0x10743558c4114ba 0x23ac47449b1912e 0x2d54516881f063a))) (q (q (w 0xdd41b8887315ae 0x184430a85690e16 0x148428884090a76 0x216427885470d56) (w 0x18f431d892c811b 0x214406789bb0d72 0x1074278866f011a 0x21ca046c29f1512)) (q (w 0x12ec1ba884315f2 0x14ec30885690e16 0x2e6c204885110a6 0x221c28c850d0a3a) (q (w 0x188420e87d9011a 0x225c44887b11362 0x23635584ef0e26 0x15a409084b71411) (w 0x214c29d816d01ee 0x14745cd840910a2 0x2a2420e85190a1a 0x209c3af8bb31086)))))) (q (q (q (q (w 0x219c498887316aa 0x1ec44d88859011a 0x22442778713112e 0xf2c1e486bc883b) (w 0x20744a7882703a2 0x161c3a4852c8793 0x19143fd83c91126 0x2144061848b0c82)) (q (w 0x13c447688d30cde 0x225c5aa881f0ff2 0x1fe644380b910f6 0x17441b381331125) (w 0x22ac4d7870b10a6 0x1444204853b0c22 0x2e443d87f90a42 0x209c3d1841d110e))) (q (q (w 0x2ecc439884316aa 0x188404688671262 0x1ec44d888591512 0x1c4c27786ab1122) (w 0x2d84517870a8f63 0x1042517c53b0c22 0x7ba5f6cc2d17da 0x122c324864516e6)) (q (w 0x159c42884f10186 0x2fb420485371676 0x176c517846d03a2 0x1e8c3bb88ed129e) (q (w 0x16ec413881f103a 0x224c175869b15f6 0x2cae23685db1656 0xe4452680e510a1) (w 0x219c58088a50bda 0x297414289cf16fa 0x19bc2ed8b2b10b2 0x2c065b983909657))))) (q (q (q (w 0x6c413833b0f46 0x16e4064828b118e 0x2974142889310ce 0x2936175869b108e) (w 0xd9c1bd813310a5 0x5b429f8852945f 0x184c28485830e16 0xcec1ab89d910a2)) (q (w 0x28bc1c98391063a 0x10fc449843304da 0x209c41287a30eee 0x21642e28061118e) (w 0xbac595887b149a 0x15d433786ab0226 0x201a595c69b057e 0x2e0e455853f1706))) (q (q (w 0x3f43be8bd70e39 0x214c1b4836b01f6 0x30dc07788511706 0x1e640fe82cb09a6) (w 0x2bec0e888270f46 0xa2c172869b0cde 0x284a269cbb310ce 0x2e24270850314ca)) (q (w 0x224c270c60b03f2 0x134e595884309a6 0x182c2b985c703d5 0x30f457d4a658d4a) (q (w 0xd9c1bc8a651126 0xafc33781f309a6 0x210c5d9886705ca 0x9f44524bb39656) (w 0x211c499831506f2 0x2cac4218bb310b2 0x2f4c52b4b2b857e 0x214a5e9c2ff0726)))))))) (q (q (q (q (q (q (w 0x16c3b98c4b02e2 0xa1c56b88390db6 0x39421c890a94af 0x141c27c859b0b3a) (w 0x2a0c24581cd10a2 0x191c32481a3034e 0xcec00d82ab0dfa 0x210c0648a570722)) (q (w 0x1e64476894f17a6 0x16ec413881f103a 0x2164449869915f6 0x1a9c3b48867123e) (w 0x21cc49883751242 0x164a595c66f1656 0x197c0e184090bf2 0x181c38587070a76))) (q (q (w 0x68c0d381cd0b36 0x6c15586470342 0x164e2dd86990d22 0x102433284691701) (w 0x105428e81870386 0x26a42c946658166 0x1e644a7866514ae 0x16ec4218827103a)) (q (w 0x224c5e9869915f6 0x1a9c3b4856310ce 0x1da642c891f1262 0x1f4c42887cf10a5) (q (w 0xa7c1458527063a 0x210c09f88730d56 0xa1c4fe84328f9f 0x12ec4af49fd84da) (w 0x1ec4595888712bf 0x19962778713112e 0xe4452bc9d910cd 0x1ddc3cc89fd0f9e))))) (q (q (q (w 0x21cc41381d10f46 0x19bc42c876915f6 0x247c4218b2b110e 0x6a48fc4e11126) (w 0x1fa420a887b0b72 0xa2c204833b01ca 0x219c0da839110e6 0x247c52e82851242)) (q (w 0x2cac44386130c22 0x138444986991086 0x189c13d891e9657 0x11a43a285f90bba) (w 0x1c2c29b853b0812 0x2c2457d4b2b9656 0x216453288930266 0x20e2584c87305d6))) (q (q (w 0x21ec23885b9007a 0x17745be88930c56 0x3dc1758b09108e 0x4fc4298ad70bf6) (w 0xdec1b888a510e6 0x2cac1b3837906ea 0x19bc3d886651086 0x1c4e2778713112e)) (q (w 0x210c44985b30285 0x4fc1b389110e62 0xdc456b837b10a6 0x17fc597889110d2) (q (w 0x219c14582e5114a 0x50e1ba887315b6 0x23ac57385d110f5 0x2d54618881f1126) (w 0x50c42c86210fb2 0x1bfc34684f1110e 0x22442ff86f905ca 0x2294540887310ce)))))) (q (q (q (q (w 0xde41ba8adb165e 0x2b6e36986ab06ce 0x275a585cb0b177d 0x5bc1ac884314b2) (w 0x110c0e1888686b3 0x189c067827109be 0x214432c81a10e16 0x2f444c48b490c26)) (q (w 0x296419d8a8106be 0x22442fb80b50852 0x20743cc894f01ae 0x219c33a8bbf104e) (w 0x16ec36982e906b2 0x80a32ccbab1126 0xa1c41388390eee 0xe440a087d904da))) (q (q (w 0x210c5e8886714b2 0x2db435382f505be 0x16ec32c8873150a 0x224c34c86d310b2) (w 0x1892542cadb1756 0x6c2d885b30df6 0x2a041af8613082a 0x21cc1c8828b0676)) (q (w 0x2684142884310ce 0x1a6454289110d8a 0x225c56d8bab1126 0x13bc389888f0e22) (q (w 0x6d45b1835289df 0xd4456b85f70bba 0x105406786d496c7 0x21ea36ac851053e) (w 0x16cc2df8893174a 0x2b5c5408b631122 0x2c9c08d435186a2 0xd44310885911aa))))) (q (q (q (w 0x2d24494881f0d72 0x1aac19d835f0daa 0x21cc1728675053e 0x74458543519256) (w 0x2fa41b385c51126 0xa843ea839110f6 0x1a2c2fb80b5164e 0xd44495887305ca)) (q (w 0x1a345e38b228d17 0x21ec0c888429647 0x2c8c443839d13ce 0x2c842f68727072e) (w 0x296c05986d50a46 0x209c40f8799114e 0x224431087d916aa 0xb9435588590d16))) (q (q (w 0x1a2e49588730516 0x30c42088b11811 0x4fc0cb885102d6 0x63442980f705d6) (w 0x21cc277819b1086 0x22ec44348419256 0x3dc62448419082 0x128424c48bb8966)) (q (w 0x207c5a486b90166 0xb943ff88a70f32 0x4ac00d88428fff 0x127424a80b30942) (q (w 0xa2c3ff89eb072e 0x1a642d9865b10e6 0x224c19d8bd114ea 0x26e446785ed0c26) (w 0x1a3439a88bf124e 0x21a4448886709de 0x219a39ac8e10852 0x2e1a435c8e110d6))))))) (q (q (q (q (q (w 0xe5c12f85e7099e 0x216445b89eb10f6 0x22de443859701ae 0x186445b8bab1125) (w 0x17b42ff88a50e0e 0x21ac3268bd10dfe 0x20743cc88a7129e 0xb945df8827103e)) (q (w 0x224443386d30d56 0x221c470842910d2 0x30ec44948699142 0x2eac3ec83af17a2) (w 0x219c1ba84ed0d4e 0x30ee214889111c2 0x16c42d98ae71125 0x228461d887310d2))) (q (q (w 0x210421488910e6a 0x1bcc22082068853 0x182c0fc870506f6 0x1c163698bab1372) (w 0x214443d80cf1605 0x210c0e48bf516de 0x1a6c1b38b731616 0x209c3d1828b05ca)) (q (w 0x2c2e5df881f11da 0x2fd612f8bf50b3d 0x23cc2a6864d06c1 0x3cc031833b08a6) (q (w 0x22a433f86f11606 0x210c064811d0246 0x35c42c8b0b17ea 0x229c4a787f10f52) (w 0x1e8c3af879911da 0x209c40f881d104a 0x219c172828b177e 0x13c4277816b0002))))) (q (q (q (w 0x16cc44386731142 0x10a438288930ade 0x1532000c841111e 0x1fc43788435086e) (w 0x20943af88ed129e 0x324413881f103a 0x219c421883f177e 0x196442c86c504be)) (q (w 0x42ff86f5114a 0x13bc0b585b30ade 0x10a4382889309e2 0x221c34d82bf111e) (w 0x972000c8411142 0x196454088590c26 0x17dc05a8b2f14b2 0x1b4c45080011122))) (q (q (w 0x210a000c841111e 0x1b1412f88671176 0x214434d84ef02d6 0x1bd44558853126e) (w 0x30942fb88910b66 0x144c20486d30886 0x224c000868d0a4a 0x210444784290e0a)) (q (w 0xb841ac88668deb 0x224437a885905d2 0x110c61285ed0bee 0x223c38288930da6) (q (w 0x144c204868d1082 0x144e21480010a4a 0x1a34289837f15b9 0xffa000c4ef0002) (w 0x105441c888700b6 0xb6c292884310da 0x10240c2873f0302 0x137c10385bb0c26)))))) (q (q (q (q (w 0x2f7c42c8bd10e0e 0xdd427686a70472 0x224c000869910e6 0x210436984290e0a) (w 0x2106277816b0d56 0x19bc256850909b1 0x6f431044d985d6 0xa2434a82b51686)) (q (w 0x22bc2938ad110ce 0x4743ac87571252 0xbac33786ab00e2 0x2b4626c888701ee) (w 0x21cc02d8531145d 0x252c015453186ea 0xddc30887030c02 0x224c29888591816))) (q (q (w 0x1aac5688561165a 0xe0c1bf819d1072 0xbac09f88a5070a 0x21cc26c888701ee) (w 0x634429836706ea 0x210c447819710a2 0x210444b87111286 0x224a1c2c4ef02d6)) (q (w 0x27cc59681ff03a2 0x2dcc3e2879f0ac2 0x6f4144805b0c42 0xacc15b88590342) (q (w 0x2cc20a8695131e 0x3dc26c8887070a 0x2294439813f05d6 0xdfc1c1837906ea) (w 0x19bc0b586ab06ce 0x65c42889431086 0x67441c818d10a6 0x210444b8711111e))))) (q (q (q (w 0x143439544d989de 0xae01584650e16 0x156429d8219093d 0x158410cc02b0a6e) (w 0x12dc10c449f8942 0xf62dc803c8433 0x221c24f821910f6 0x19bc35580b30186)) (q (w 0x67441c819710a2 0x3dc175869909b2 0x210c447818d10a6 0x210444b87111286) (w 0x158401e421989de 0xbac34c86ab10f6 0x2004433403d81ee 0x273c29382271003))) (q (q (w 0x2164448892916fa 0x16c42dd85b30eb2 0x21440b58071023a 0x3dc1758699032e) (w 0x67441c803d0432 0x210c447818d10a6 0x19bc27787111286 0x304a038c841112e)) (q (w 0xff45524c1388da 0x8ac448877b0b36 0x2fb41b4836b0c8e 0x4cc3e9843303fe) (q (w 0x1d6c457894f13e6 0x16c0e881190eae 0x10241d68c1310b2 0x221c01585370a76) (w 0x1c425086af095a 0xbac07b8219007a 0x250c421866f02d6 0x67441c818d10a6))))))))) (q (q (q (q (q (q (q (w 0x210444b8711111e 0x1a642cb84d909de 0x36c1108a788433 0x1a9c17a82db1732) (w 0xfc41da807694f3 0x304c53c87eb07a6 0x156429d8409075a 0x12b4443849f0056)) (q (w 0x6740cb86ab0942 0x136427789431086 0x86443985630b2e 0x225c388888f08da) (w 0x27bc20a449f9082 0x16ec3e28c4b01de 0x210c42c8a8900b6 0x156c60947c58d32))) (q (q (w 0x91c2048b790846 0xddc2f3843d16c2 0x5ac24f87c5050a 0x20e40cb89430cde) (w 0x158c2cb84ef033a 0x1c44447821910e6 0x1bda24fc841112e 0x10f45ca8867082a)) (q (w 0x16e402e87c5050a 0x1a9c24f887b0ac2 0x1aac34c821910e6 0x210c0cb866f02d6) (q (w 0x223c0ce88391286 0x13bc42088970e22 0x2e424a88868433 0x189c20488590846) (w 0x21ec32786611882 0x15742ac855b0a76 0x140c59685e91122 0x161c30581f909c2))))) (q (q (q (w 0x210c26c82191126 0x225c388888f1286 0x293a277c4ef1082 0x1054029435186a2) (w 0x44c4ec80e510ce 0x19043ed48418676 0x30c0508975103e 0x1f6e284866f095a)) (q (w 0x81a05cc0b9110d 0x18b435c44d98a56 0x1d5c3ae88af104a 0x12b448946b98d36) (w 0x23d2489c69b1152 0x1d5c3ae88af104a 0xa4c14848f58d36 0xdd418c85708523))) (q (q (w 0x866355892e8ae3 0x1b242b8c5e50ae1 0xce22c3c3190432 0xd1c32982a9139a) (w 0xa2c0d4884d10c6 0x220c546888510f2 0x237433686890d0e 0x21bc464869f0f0a)) (q (w 0x176442a887f0b0e 0x28e436488810bca 0x132410c83190d56 0x219c1868a1c8993) (q (w 0x296c4fc8b30861b 0x98c4ca49f98516 0x2dec1f688d7128a 0x23941c98395065e) (w 0xcbe2f18317050a 0x224c20a80f70a61 0x20e442c885310e6 0x9c14f8bcd06ea)))))) (q (q (q (q (w 0x22941ad837b106a 0xe4c1ca8b7b08de 0x21c25bdc32f0bc6 0x82c44686070e42) (w 0x1c5c5e682051116 0x2242390c8570d3e 0x9c449885913f2 0x2f3410588730192)) (q (w 0x1c8413d869f0e2e 0xdc41c783350662 0x2dec136827b15ae 0x23e647c832f004e) (w 0x11bc1c887d10c55 0x186c10247d1850e 0x16442fd865f114a 0x16c54d83970b1e))) (q (q (w 0x178c3e8883902fa 0x1f64342832f10b2 0x14c4e5833b0342 0xcbc27e80c9004e) (w 0x1bbc19d8b008fa3 0xa1c237862b0bda 0x122c41c863b0c82 0x1d7449f882f1742)) (q (w 0x1e3c3cb8799115e 0x2164162828b0fa2 0xcbc01385e309fa 0x2f52340c0c90d02) (q (w 0x2ebc5e88a030c36 0x1a0444b8baf8d3e 0x263247cc8f9110e 0x132447c86818bc6) (w 0xd1407348f9861a 0x1d5c49488af1152 0xda423a83a50eb2 0x27ec4f88c4f06d6))))) (q (q (q (w 0xa2c0b980f7157e 0x165255fc4fd0192 0x183a4f8c36506ea 0x27745d8460f870e) (w 0x23e443d43a59186 0x186e4c6888691f3 0x23e443d84a70bc6 0x165247cc4c91086)) (q (w 0xf844f8459586ca 0x1a7c1808a411246 0x111c01f8a3493e3 0x19444b1c46d12c6) (w 0x15ac46283ef12b2 0x2262462c5e308da 0x324028889b13f2 0x222442d869f0ca2))) (q (q (w 0x284419782e3118a 0x21ea508c84310f6 0xc3447c8a110d02 0x12e423f4a118992) (w 0x1a1c340887d10de 0xdd45e685948d03 0xc0452089231242 0x21be437869f175e)) (q (w 0xcbc2f18c3913e1 0x15ac4b183ee865f 0x11b44ac8b2d0bbe 0x1a7c19788750986) (q (w 0x2844340886f0bc6 0x23e647c830d053e 0x224a508c55b15b1 0x216444889f91372) (w 0x1a0c01380c910e6 0x186e2f1861b1872 0x30cc2c583890f4d 0x214a30dc29f0c36))))))) (q (q (q (q (q (w 0x11d402481810fa6 0xcfc0d388510c76 0x272c4618c370916 0x24a447688af00a6) (w 0xa2c33d87590eae 0x62442947578192 0x4745d080f71072 0x223c06484fd0eae)) (q (w 0x225c42c8873110e 0x25f42ef86bf0942 0x1a1401385e302d6 0x21ec30d869f16d2) (w 0x197c1024b6991f2 0x2f345de860b0706 0x221c06489f91126 0x2da401388731122))) (q (q (w 0xcaa5dec85911f2 0x313c61587590c92 0x1f6444780850192 0x1a8c180802702d6) (w 0x19543368897110e 0xc043518a370d82 0x21ec30d85e3177a 0x178c4c68b6911f2)) (q (w 0x25b4302498d90f6 0x186623383ed0c32 0x1403381c71289 0xc140b0819e838f) (q (w 0xdd456c80e5048e 0x1cc03381f1087a 0x108c1f941f1982e 0x1a5c30281c7088e) (w 0x9940f88945048a 0xa1430c85ef0c52 0x1c5c34f88e50bc6 0xc5c47e864f179a))))) (q (q (q (w 0x39446c819e8c33 0x11bc452838d08ba 0x224c1718abe88bb 0x21cc4488887111e) (w 0x10f41c6837b10a6 0x184c4a2845d0482 0x1864315862507da 0x19ec34f8717179a)) (q (w 0x239425084e5112e 0x305c18b8285097a 0x132443d85e3131a 0x1324421829f11f2) (w 0x43406d83a88993 0xa544f78b991452 0x219c4ce887a81b7 0x65c5a644c98992))) (q (q (w 0x95628c8254969b 0x219a5abcb57044d 0x18f4537499d9732 0x12cc46183470a0a) (w 0x2ec43eb822294df 0x88c2488a6e8faf 0x219a537c4b305e2 0x175c10b43a985ea)) (q (w 0x26dc16a45d785fa 0x26de34c889285ab 0xeda1b7c28106dd 0x13bc4438851095a) (q (w 0x5642e8860e876f 0x2a1c3db80b3111a 0xbc442b888b0352 0x2164543889090af) (w 0xbc442b80c90fb2 0x65c236856b0942 0x215c596889c90af 0x2044108abd0bda)))))) (q (q (q (q (w 0x11b417e83b70a42 0xa7c49588970762 0x1b42eb8c1c8103 0xec420180050bce) (w 0x20452183b6983b 0x24ac44b846d183a 0x28d43618c1a983b 0x100c00284c500d6)) (q (w 0x12b444343b18762 0x30c02d8b9c80d7 0x216442888390d6e 0x2e7603584ef110e) (w 0x24c40c68a2913dd 0xec44218c1d10ce 0xed43a483d28763 0x100c1d884b70a32))) (q (q (w 0x1022002c00508da 0xec61ba85631636 0x24c44334005800a 0x95625b8254876b) (w 0x43260ecb2d1125 0x66c05280af1732 0x146448082551796 0x2e725e5c4b7176e)) (q (w 0x15ac484816b032e 0x10041f88a890842 0xdbc5bc440188da 0x2bf443343eb87d6) (q (w 0xfac1f985b11892 0x5ac0cb855b10a2 0x19bc200806b08da 0x20e2200c92b112e) (w 0x1ac42988590412 0x212e143884a87d7 0x1d7441284ef0d6d 0xfce035869907d6))))) (q (q (q (w 0x219c178884b036e 0xec42184011262 0x42c02280430082 0x19bc077846d020e) (w 0x1a6634c892b112e 0x55449883b710cd 0x19bc54483f3033a 0x2de21f9c92b112e)) (q (w 0xddc1b783f70ab6 0xa142f387ed1242 0x2ac052884307e6 0x2c1e981030212) (w 0x11b460e85970d32 0x2f2e5e580ef0806 0xbf42f3836f05a5 0x17b4124885685fb))) (q (q (w 0xe4407286130c4e 0xedc0cb85211486 0x11b41ba89ef10ce 0x2274208892b112e) (w 0x72439c489d8822 0x30b43bc88591122 0x2b5c0e086070536 0x2274136828114fe)) (q (w 0x1a9c54489b71126 0xbf44f7886706ea 0x187a44ec7491796 0x131448184210e92) (q (w 0x11b444e88430336 0x7b413289b2913b 0xbf43a4877911e2 0x3ac3f5829d08f6) (w 0x9540cd837513de 0x227425b8bb71202 0x1600283b11796 0x18a431385f90bd5)))))))) (q (q (q (q (q (q (w 0x16002887a8bd7 0x219a523ca4707c1 0x2bdc43343b1943a 0x18f431b897295ef) (w 0xbc6178871114de 0x213e27e8505109d 0x267a537c4f11769 0x267e1c6816703f2)) (q (w 0x189c2ed85a70c09 0x261a31ec46f0c52 0x1c4455688a1109e 0x225c09281270cde) (w 0x18f40cf412582d6 0x198436584e9024a 0x29ac4d9852f02c2 0xbd450e8afd13de))) (q (q (w 0x289c1ab833b052a 0x76c1a68ad706aa 0x223c4ec826503ca 0x276614a82f50d8e) (w 0xdd45cc899f0d8d 0xbd443d800513b2 0xbd41928867052a 0x104c15642f590ce)) (q (w 0x74c54784b31742 0x1f6442188390c66 0xebc33a88591122 0x22443ec8a8e83a7) (q (w 0x104c5784a8f90b2 0x4f62a0813c95e3 0x123a156c3d50991 0x277c52d43258ffa) (w 0x27662e783e093bf 0x224443d823b1085 0x27664ec88728477 0x307a5ccc2470c09))))) (q (q (q (w 0x28344474c1f83be 0xc645e64a0d9086 0xc6618c884283cb 0xa4616482910599) (w 0xf7a189c6890625 0xc4c43343df8786 0x20461a288108627 0x20420f2c1e51085)) (q (w 0x2162344c0bd01a2 0x76e44786a18d42 0x26404a823d0105 0x2e605c88908133) (w 0x219a0edc1db10cd 0x12e44474b939726 0x268c4ee86d08973 0x1844ef405980b2))) (q (q (w 0x166062805893bf 0x22bc52d81150595 0x1f843b8876f1252 0x1f8603082e30516) (w 0x15c5e1cbc314b5 0x1742644057818a 0x1cf426e86ef0832 0x3400187150ec6)) (q (w 0x52407b80f301f2 0x20bc091811d12d6 0x1e5c3cc875d0eca 0x19ec46183470a0a) (q (w 0x3044ec82e30516 0x20be0f281791726 0xc9c4c8823b03b1 0x10640a68139043a) (w 0x1c6c3a087610ed6 0x17b441589cd04f2 0x1904239839711ce 0x142449684890c76)))))) (q (q (q (q (w 0x3dc07980f9110e 0x44c2cb83a5023e 0x22bc1a380c1055a 0x24fc3b2875d0f1e) (w 0x183444b88c30f2e 0x27645c982e30516 0x1db44c843a583ca 0x106410e832700b6)) (q (w 0x53c3a087610272 0x3e408b82790292 0x22bc1a380c101ee 0x230c3cb87650f1e) (w 0x13223b2c2e30516 0xc4129876d00c2 0x239c3b282cb1666 0x190423984750026))) (q (q (w 0x142449684890c76 0x1e3c45780c10b2e 0xa2c4618797127e 0x7944ec8b9305c6) (w 0x183444b83a5110e 0x221c255887a874b 0xe961d281e5055a 0xe961d284b91582)) (q (w 0x21ec44b84b1105d 0xe94156860d03ca 0x2f0e0308bc2874b 0x2f0c4fa80b71021) (q (w 0xb8c14580f702e6 0x2f0c49480ba9787 0x307a3accacd0eb2 0x8840ef8277003a) (w 0x2b3c419884883bf 0x47409180f700ba 0x15c3ac4acf82d6 0xb8c14580f702e6))))) (q (q (q (w 0x77c1428a2c80af 0x2e442c85d5062e 0x2e4c1d28851053e 0xab443d81e510ee) (w 0x21622e4c2ad0b92 0xdec18b885300ae 0x27642e78a5f179a 0x12c430688971726)) (q (w 0x21ec0f285c9111e 0x2f3e5e78891055a 0x19ec1a282330dd1 0x8ce1ab8866868b) (w 0x2ca6594865b0e11 0xab633086d91559 0x14cc571804d0f8d 0x2b4c27d8aa71576))) (q (q (w 0x18bc0b9871114a2 0x5cc07b81210816 0x22cc47688270ebe 0x1adc41287f1103e) (w 0x1c44337869b094a 0xd5c48988668e23 0xe8441444a58676 0x14cc3e687c70e52)) (q (w 0x20a656b8ae88743 0xe441c983570639 0x118c4a68c0e86af 0x303e59f87238e46) (q (w 0x219a3c8c67b0f21 0x1b1443342998532 0xc2e18588668d8b 0x219a0d9c1b310cd) (w 0xae443348ad915a 0xade15b88668573 0x219a1aac35510cd 0xacc43342bb8576))))))) (q (q (q (q (q (w 0x37e06f88668567 0x219a347c68f10cd 0xc2443346958d2a 0xa5614a88668613) (w 0x219a14bc29710cd 0x6f443341b98372 0x6fe0df8866837b 0x219a18ec29f0639)) (q (w 0x27bc433496592ca 0x27964f2886693df 0xd92530ca6110cd 0x28ac4334365853e) (w 0xaf615e88669457 0x219a54eca9d10cd 0x2d4c43348e191c2 0x2306460886696a7))) (q (q (w 0x219a5bacb7510cd 0x29dc433430f861e 0x276e4ed886694ef 0x219a16dc2db10cd) (w 0xf3c43342f985f2 0xb461688866879f 0x219a387c70f10cd 0x2b2c4334b95972a)) (q (w 0x271e4e388669597 0x219a52eca5d10cd 0x2ea44334b5196a2 0x30ce14f8c329753) (q (w 0x219a071c0e310cd 0xa7c4e24b5f96be 0x59e0b38866938b 0x17ba5a1cb4310cd) (w 0x3a443345ef853e 0x263e4c7886681d3 0x219a24dc49b10cd 0x166443343298652))))) (q (q (q (w 0x1ee63dc88668b33 0x92010c02110cd 0x16ac4334025853e 0xdce1b988668b57) (w 0x219a11fc23f10cd 0x25044334a7d94fa 0x1e4e14f87929283 0x219a60ccc1910cd)) (q (w 0x2e9c43348d191a2 0xbde17b8866974f 0x219a0bdc17b10cd 0x5bc4334a939526) (w 0x2c16582886682df 0x2c7a4cfc99f10cd 0x36c4334b1f853e 0x219e350886681b7))) (q (q (w 0x278c311c6230d6d 0x22542778a9510e6 0x2c761458b1c952b 0x214c0b680c31529) (w 0x3ec0d388108d43 0x125c4c88b49122a 0x217c4aa8902853f 0x12b4421819b1036)) (q (w 0x12845254955910e 0x12b4421881b0336 0x29944494a4b910e 0x299c4a6c5bb0c42) (q (w 0x14b41a384271032 0x1aac0678a4b112e 0x11b44aa885109de 0x21642db819b1206) (w 0x12b4421881b074e 0x221c254800510e6 0x12b4421819b0762 0x16ec60e44a9910e)))))) (q (q (q (q (w 0x206c27783471032 0xbfc439831510b2 0x210c254830b019e 0x225a254c887095a) (w 0x240c4ab84a91496 0x210c0cd881b10be 0xaf2256c887095a 0x206e05980cf0616)) (q (w 0x1ada42fc2eb0d41 0x19cc06182eb0f86 0x73c5b384448f87 0x23ec01a885906ce) (w 0x56e324884302b6 0xb2c0eb89811125 0x1d540ad885301fa 0xe6432484730f9a))) (q (q (w 0x1f0c1cf84890916 0x2abc217845f10f6 0x21cc278852310a2 0x207c47688270f46) (w 0x13bc44386730d6e 0xe66256892b027e 0xe6454482e51751 0x21ec3e188431036)) (q (w 0x12b444384ef08be 0x13c4495813f10e6 0x2abc217852310a2 0x2a241728b5088bf) (q (w 0xaf401688c08f87 0x206c474830b073e 0x8b607c822c9037 0x5dc02580231071) (w 0x209c3af8623023e 0x8c5ce48e98d6e 0x221c339804b022e 0x5940538336822f))))) (q (q (q (w 0x5dc41c853d010e 0x23a407781170246 0x19cc35b88270ebe 0x23a644388510186) (w 0x25c12182990575 0x5941c088cb066e 0x2e7229ec53d010e 0x221c339883902ee)) (q (w 0x6fc2b985ca973b 0xe8c04c88931122 0xb2c5b2804b03a2 0x21c29e80ef023e) (w 0x192411688e9173a 0x30c350848b047e 0x216440d884309a2 0x151c5a8868f149e))) (q (q (w 0x209c3af87a30d56 0x1f0c35b881f11da 0x13bc443867310e6 0x13c4256892b027e) (w 0x148c428851f0a1e 0x157c2ab8aaf085e 0x22ac350455f88be 0x2abc35584c51086)) (q (w 0x1f0c291885108be 0x12b4495867310e6 0x2924448445f910e 0x12241cb81a1073a) (q (w 0x292422f887a9493 0x33c4dd8b1d0676 0x13c429188510abe 0x207c47688270f32) (w 0x19cc43987c30d6e 0x24ac09f84ef110e 0xa1439947c3895a 0x12b41a8868b06ba)))))))))) (q (q (q (q (q (q (q (q (w 0x23843e1892b027e 0x217c42847c38f86 0x66c0cb818d1086 0x1aac49588730f86) (w 0x1f0e25688870ce6 0x294c44985b90009 0xcec1bf8a5712f2 0xa541d485090186)) (q (w 0x63435586730d42 0x13bc3ee819b1086 0x65c4288887095a 0x124bcc7c3112e) (w 0x2e744e3889113b6 0x1a841d48509033a 0x210c0c686ab0ce6 0x12b427787dd0336))) (q (q (w 0x225c0cb8851110e 0x27ea4bcc9790f86 0x1a844bc863b1596 0x19cc27786ab0fba) (w 0x30c0c6816b095a 0x2144284819b1086 0x221c3e18897032e 0x1b1c5ca899e8d43)) (q (w 0xa541ba86a7133a 0xbac4058873133b 0x210c35082df1512 0x2974350c6ab0336) (q (w 0x2a243508920933f 0x21cc1728a5c92f3 0x25e63508a8912f2 0x1f0c1458bff0f25) (w 0x12b44bc84ef133e 0x2dcc600499f90e6 0x1a8414589130676 0x1adc41387a310e6))))) (q (q (q (w 0x13bc4438673027e 0x267c42184ad12f2 0x21ea4cfc6a114ba 0x266c448839d165a) (w 0x20a44f14913910e 0x122405982d11086 0x7240e888931226 0xcfc191818310a2)) (q (w 0x1f0c44b831f0682 0x23b441387a310e6 0x4fc35b881f1166 0x25e427788870ce6) (w 0xcec4cf8859095a 0x11d40668048863f 0x2b5448984870912 0x4fc35b881f11da))) (q (q (w 0x25e427788870ce6 0x72411a831f095a 0x21cc0e888930396 0x9e2489c99f10b2) (w 0x122c48a8035034e 0x225c4898689053e 0x209c3cc87a30f86 0x4fc35b881f11da)) (q (w 0x25e427788870ce6 0x1e043a9877d095a 0x21cc4cf88590396 0x28823a9c31f046a) (q (w 0xa4456a8649141e 0x1eac3a984970592 0x1f0c44b81cb0efe 0x23b441387a310e6) (w 0x19cc09f86b7103e 0x12b44bc84ef110e 0x8d418f899f10b2 0x30c07c82fa8eff)))))) (q (q (q (q (w 0x122c05982d11086 0x264416382cd0c92 0x1e8c43982350efe 0x1adc40f88ed104e) (w 0x13bc4438673027e 0xc7c19d84ad12f2 0x210c3b989e2863f 0x1a2444982d10d4a)) (q (w 0x2d1405982c703a2 0x1b9c4e98bd90d96 0x21cc3e18897063e 0x207c45988270f46) (w 0x221c339813f0d6e 0x2164256897909de 0x278a18fc33b133e 0x251e0778843128e))) (q (q (w 0x1cb2168c91d05a1 0xa7c3fa874f006a 0x1a245bb87830ef6 0x44c1688345067e) (w 0x1e8c35582c3128e 0x207c45988270f32 0x13bc339813f0d6e 0x13c419d84ad12f2)) (q (w 0x142442886e50dbe 0x221c3e18897063e 0x267c42c81cb03a2 0x229459246e590e6) (q (w 0x125c1918ad50452 0x7440e588930dca 0x209c3d188730d42 0x13bc339813f0d6e) (w 0x267c42c84ad12f2 0x225c18f85090676 0x251a372c8870f86 0x1b944c882cd05a2))))) (q (q (q (w 0xc7c278850910a2 0x1f0c44b86ab0676 0x1adc41387a310e6 0x13bc4438673027e) (w 0x20a218fc4ad12f2 0x1f6c29f88511382 0x221c277884313c6 0x25e435087c3112e)) (q (w 0x20c40778873027e 0x17a444948298d42 0xb1c1c981d104c2 0x210c32186cb0616) (w 0xde428487db0dd6 0x20a41198a5710a2 0x21cc35087c3112e 0x207c45988270f46))) (q (q (w 0x221c339813f0d6e 0x2164256897909de 0x25d2414c31f133e 0x1fd436788170906) (w 0x2ec0e787290092 0x2d2406880bd186e 0x2074145899103fa 0x1adc41387990f46)) (q (w 0x2cb40af48178ce6 0x17c43e68891085e 0x210c5b282910e52 0x224c428823305a2) (q (w 0x74428484f90a0e 0x25d43748293039e 0x20a45a282c9059a 0x1f0c44b831f102e) (w 0x209c3af87a310e6 0x4fc35b881f1166 0x25e427788870ce6 0xc7e4cf8859095a))))))) (q (q (q (q (q (w 0x205e0e881f91125 0x2ee436d813b07d5 0xb2c14483eb95ae 0xb441c88843102e) (w 0x225c28488510466 0x1e8c43986a10f86 0x4fc35b88270ebe 0x25e427788870ce6)) (q (w 0xd9c4cf8859095a 0x2f8c44942d1863e 0x190c36582cb03a2 0x1f0c44b82d10dd6) (w 0x22cc41387a310e6 0x19cc09f86b7103e 0x12b44bc84ef110e 0xc7c1b3899f10b2))) (q (q (w 0x1fd4241872c85a3 0x7443678b8d12ea 0x2ec1658049039e 0x2d2406880bd186e) (w 0x1f0c44b82d10516 0x1e643d1881f10e6 0x19cc09f86b7104e 0x12b44bc84ef110e)) (q (w 0x21ca168c99f10b2 0xe444cf8859102e 0xc7c1b382d10676 0xfac42848178d42) (q (w 0xa2c1858843049a 0x205c16582890c92 0xb4419d838f0722 0x21cc35087c3112e) (w 0x23b4413875f0f46 0x19cc09f86b7103e 0x12b44bc84ef110e 0xb4618f8367133e))))) (q (q (q (w 0x210c0fc89fd1125 0x1a841c783910616 0x1adc413877710e6 0x13bc4438673027e) (w 0x267c42c84ad12f2 0x210a40bc31f06ce 0x8cc42887db1062 0x1f0c44b88170676)) (q (w 0x221c09f88730d42 0x4ba40bc97909de 0x1e02097c39317c2 0x1d4407f836906d6) (w 0x9fa001c0030e4a 0x2c444e0844d01ca 0x214c29f891b0e16 0xb6077802d01fa))) (q (q (w 0x44c252831d071d 0x2c5a252c6730d56 0x214c278853f02fe 0x2f405180fb0916) (w 0x1adc077881f11da 0x12944218673027e 0x12b416882c10f26 0xc7c1b388170f86)) (q (w 0x1a844bc8873133e 0x245205ec4ef110e 0x2f400180d1034e 0x1e4c61b802d094a) (q (w 0xd9c16882c1102e 0x1e644cf8859063e 0x4fc43986b7104e 0x12b4443867309de) (w 0x25e435087c3112e 0x102429c8852933f 0x2f2441c846902e2 0x44c0ab89090ad6)))))) (q (q (q (q (w 0x158c58d87c882af 0x1714279815706ea 0x134442c80610192 0x214441e8bf31086) (w 0x141da83d50fba 0x225c3508979133e 0x1aac44384ad0f86 0x92c38c44ad89de)) (q (w 0x2ee419d80e50556 0x47c0b880f51072 0x5c603084ef082e 0x301e0728387180d) (w 0x1e145cb858f0fb1 0x94603839104da 0x216416f84250856 0x13dc4d9849c884b))) (q (q (w 0x301c23d86130bf2 0x10940ac833301ca 0x214c0b880b3162a 0x10240ee84690a7e) (w 0xdd42b186a7030e 0x24ac44b866f07aa 0x20f442184ad0a3a 0x1d7c0cb8bf310b2)) (q (w 0x1aec41387990eee 0x142778a4305be 0x2ec602e8bb09487 0x118e23185630811) (q (w 0x2a24405819b1241 0x12ec391480b8d56 0x43a391c4ad0336 0x1e4441c84f1033a) (w 0x1c8c42180471762 0x225c428834708c6 0x207c413875f1256 0x24ae277880b0d76))))) (q (q (q (w 0x2164429816d082d 0x20e40ce8921169e 0x13bc42180471762 0x12ec59f4bb190a2) (w 0x14642348bb10336 0x1aec413875f1256 0x142778a431016 0x17344484a43895a)) (q (w 0x17142df889310b2 0x303a2dcc3d50b72 0x128425a88430336 0x12b400285b91486) (w 0x68407787e69487 0x279415c8b19144e 0x209c059875f0eee 0xa5417981e3082e))) (q (q (w 0x216202ec05d0752 0x1aa441c805d133a 0x5ac0cd819d1086 0x2bdc1da83a910a2) (w 0xf542dc8a430d2a 0x1625684ef000a 0x302c46b8265131d 0x21ec02580b30d2a)) (q (w 0x2c64090811d161a 0x293c44b4b19850a 0xd9c11180a102ce 0x2c643ae88f5104a) (q (w 0x20e4428885313c6 0x5ac0ce8197031a 0xbac09f84ad09de 0x210258cc00510e6) (w 0x284413879906f2 0xe4c1ca8351112e 0x4fc27782eb1632 0x2c66142800510e6)))))))) (q (q (q (q (q (q (w 0x257e256819b12bd 0x1e8c14582eb16e5 0x2c641848c47104e 0x4fc439895f1086) (w 0x2fda1cac4ef000a 0x1e8c59a88530a7e 0x1e6419d8b49008e 0x2c641848c47104e)) (q (w 0x1443984ef027e 0xe541c8895f1086 0x224a5fbc859050a 0x310444883690a52) (w 0x14fc23481b510a6 0xa2c1428b0f117a 0x2dc4208bf70496 0x26245a48897002a))) (q (q (w 0xe541c8833b06a2 0x1e8c33a82eb050a 0xc2462388270f32 0x21644af88431632) (w 0x13bc002813f10e6 0x6340238a94872b 0x19d41ca816b032e 0x210c1758b190612)) (q (w 0x21cc355885912be 0x2b24264495f800a 0x2e8a58cc79513e6 0x112c46c840917a2) (q (w 0xb7c3e98a2f10a6 0x74434e89ab0516 0x224c18b8859058a 0x2d72225c69f179e) (w 0x112c1e0889117a2 0x26ac14582df0d3e 0x224c18b8859058a 0xb7c58c444b979e))))) (q (q (q (w 0x2f3c449831710b2 0x106c2c74b19858a 0x8042fc826d0c56 0x150c2de80610812) (w 0x1a7c46c84c90bb2 0x214c58c81a10fb2 0x27cc4c887d306ce 0xb7c3c78795115e)) (q (w 0x74434e89ab0516 0x224c18b8859058a 0x184c176478f979e 0xe4442088d90a86) (w 0x230c428818106ce 0xa2c22588970f1e 0x9b416f82c51356 0x1524471888e85db))) (q (q (w 0x22a437486ef110e 0x232c31f83910676 0x181c2f685fb0b36 0x1a7422786290c56) (w 0x13242de867b03a2 0x2f3c449831710b2 0x1e3c46188510302 0x26ac145844b112e)) (q (w 0x22cc2ec82df058a 0x1e763cf88030f3a 0x15b42cd82510c11 0x2bd41cb83c50b22) (q (w 0x1efc401879d07ca 0x204c17681fd0f3e 0x1a740d081a704f2 0x2f3c44985bd03a2) (w 0xc5c42c84c900c2 0x1a1416289ab13c6 0x9b402884a10bb2 0x22bc4a7824e85db)))))) (q (q (q (q (w 0x2b24153876f018a 0x30dc33d82ed1552 0x225c16f828b0f1e 0x13242de89ab0896) (w 0x2f3c449831710b2 0x24a176c2c501e6 0x223c41c825908b6 0x4544718a9f01ce)) (q (w 0xa9c443833b018a 0x19ec55489cb0546 0x225c145878f186e 0x1d0c07989e30896) (w 0x22bc4c883670eea 0x16f403082010ede 0x74434e82df0992 0x224c18b8859058a))) (q (q (w 0x163a3bac9ab179e 0x14fc2fc84cd0386 0x23642a188a30812 0x26441b387750342) (w 0xbb4100876f115e 0x74434e811300a2 0x225c3c788c310a2 0xb7c4d5828b0896)) (q (w 0x2f3c44985bd07aa 0xc5c42c84c900c2 0x1a7c2ec82c513c6 0x2aa43cd876e85db) (q (w 0x74444887d91416 0x21641458c370cf6 0x92c0728ae88cf7 0x2d040b98aeb10a6) (w 0x238c250888f0242 0x230c4288c3700a2 0x27cc100826d0bb2 0x221c2de80610f3e))))) (q (q (q (w 0xb2c3d0875d0222 0xbb40e8869d0516 0x112c44b878f0cf6 0x2f3c44982df058a) (w 0xc5c42c84c91356 0x1c6c1e38af495d7 0x9d442987870f3a 0x4845a080b702e6)) (q (w 0x1284447821d023e 0x1a7c02888e315d6 0x4440d3826d110e 0x1efc3ae8ac90402) (w 0xb2c3cf87a113e6 0x18433d85d905da 0x74434e84c90b7a 0x1e3c61b8bcf1126))) (q (q (w 0x225c16f82c50516 0x26ac18b88590896 0xd7c02382a49357 0x1c5c3ec435f8676) (w 0x286a152c1f31356 0x296c44b88911866 0xf9c42880471186 0x1dbc45787d310a6)) (q (w 0x26ac08984c91592 0x7cc171828b0d3a 0xa945e7889303a2 0x2a6438b8890854b) (q (w 0x230c3cb893f0a12 0x225c4d582e30516 0x1444742e3910e 0x131c2b88a0c8f2f) (w 0x223c0898797112a 0xbe617c896e8f2f 0x253c16386470d79 0x1af6413881d0f46))))))) (q (q (q (q (q (w 0xbbc35a890d103d 0x20c2177c66f068e 0x124405d490d8332 0xa2c17282ca8923) (w 0x1c7420687c68ae3 0x1662062c0c5022a 0x197415c45998b56 0x1a7435e465d8c9a)) (q (w 0x20ec5f246bd83a2 0x207435e894f06ce 0x73c07e82ca8d7b 0x86c0328212839f) (w 0x84e27786ba80cb 0x1ad2450c4ad1141 0x19d42d2881f0c72 0x20da2d2c1a90b82))) (q (q (w 0x2f9c2e888431772 0xd1c428837507c2 0x1ca4449880d0bea 0x199c0e48031039a) (w 0xa243bb8ab71332 0xaac118833b051e 0x160420988ef10e6 0x209c3cc8a5b0c8e)) (q (w 0x6a44c9881f114e 0xebc2d286750b82 0x10f22d2c4ef10b2 0x7c58f443d850a) (q (w 0x12844bd887b026a 0x18842e085c50b76 0x1aac35a8c470b62 0x216433a869b09de) (w 0x26ae4d583188b83 0x29da4f7c96f13dd 0xc2c483830f16fe 0xee430a840896ff))))) (q (q (q (w 0x234648388d10976 0x126432e84df0e11 0x102424d84790b12 0x293c15683790616) (w 0x295c46882330d22 0x15143844499920e 0x196c00585f3030a 0x10143348b371832)) (q (w 0xab41bc830b0932 0x23441198691149e 0x2e9a24cc90714ae 0x101c24d8aad0b12) (w 0x241c34884990806 0x234452782330616 0x243441c449994ae 0x190c23b490d895e))) (q (q (w 0x25d444980ef0f46 0xba435280b1104e 0x138c5a385c50d66 0x21ec0ba88730b0a) (w 0x27bc2958b750386 0xa640108b5b08f6 0x216448380070652 0x223c282833b16fe)) (q (w 0x8cc4288a5711a2 0x225433784ef1526 0x225c18586911192 0x13645944007949e) (q (w 0x241c34882ad16a6 0x21ec2e284ae855b 0x6140cc8839055a 0x1264074800b0be6) (w 0x232444a8a93000e 0x216418589070d22 0x8cc428837916fe 0x23444478a4f112e)))))) (q (q (q (q (w 0x1714486400794ae 0x130425f8a9310f6 0x225c44780070fca 0x8cc52788d110a2) (w 0x2164240811314ae 0x2ae41134b7f96fe 0xadc0de8297114a 0x241c3488b7f0566)) (q (w 0x12bc42849078616 0x20e25bfc18f1286 0x5ac0cc855508b6 0x5d42e28c42856f) (w 0xb7c4d5889509de 0xdac39742df90f6 0x73c4fc85f106d2 0x2a241708c2f1862))) (q (q (w 0x1dcc4298c2710b2 0x193c44b828b110e 0x232446e83131446 0x21cc2d8869d0d3e) (w 0x22443cb89ab141a 0x151c5e788930226 0x225426d8895098e 0x23044b781e089b7)) (q (w 0x29f2460c29501be 0x269446082f712de 0x2f0444a48c18636 0x123c3fe8bfc9783) (q (w 0x25141ce85b50342 0x22545e788930992 0x123c5a58850891f 0x22444d6896f00d2) (w 0x24143428887112e 0x23045e0866d0d0e 0x6844a248c1912a 0x2c0c3ef87fd0b02))))) (q (q (q (w 0x224c2b7839d0b6a 0x19e627e8679179e 0x23fa59ccb391129 0x2d6403248ff850a) (w 0x2d640d0867c96b3 0x19e43ef812d0ffa 0x23fc42880cf0912 0x16d458282850bca)) (q (w 0x1f9449784fd073a 0x136c44781130942 0x22442b786dd0636 0x308444a8bcf1126) (w 0x230644a88c11672 0xc6c4608517112d 0xc6e44a869f112a 0x225c34f89ab0e95))) (q (q (w 0xdfc38748c1912a 0x2a7415c852f06aa 0x6842a680b3134a 0x23ac3f78b03142a) (w 0x1ef43df88ed114e 0x116c251839d14d2 0x286c26488910b7a 0x1a7c0b58bcf1126)) (q (w 0x20e4443884f1356 0x26ac0c7819916e2 0xc6c42c84db111e 0x230646088950d3e) (q (w 0x296c319801707b1 0x230418646338516 0x1f94464430d912a 0x26ac44386870226) (w 0xe7419247e5912a 0x225c44887d9142a 0x2f3c4498baf0e2e 0x1f9426489ab10b2))))))))) (q (q (q (q (q (q (q (w 0x2254460831b061a 0x8cc14b8088861b 0x7f24d2c9a5115a 0x8041b3876f115e) (w 0x20e41a7805f071e 0x16f4136828715ae 0x26945c58a8d03a2 0x224c264830710e6)) (q (w 0x230418d8859179e 0xc3442888951356 0xcfc367832c861b 0x244430187d8867f) (w 0x22840678793122a 0xb9414584ef110e 0xcfa067c851061a 0x2cbc0248897026e))) (q (q (w 0x3ec0b487d9034e 0x264424b81cf0396 0x209c4a487a30f32 0xd9c34d88590b82) (w 0xdec42988a50452 0x170618682e50516 0x253642c86ab1299 0xafc27785c10b42)) (q (w 0xd6c06788510676 0x22941bc8a3114ae 0x16c410d45c1861a 0x2cc06c881911b6) (q (w 0x2fe206cc30d09de 0x12bc4474bf98b62 0x4c403784bb1072 0x125c0e480ef0422) (w 0x1ad441387a31322 0x3645c7887b17f2 0x214406788970b82 0x91c120867505ca))))) (q (q (q (w 0x295c1ad837d1502 0x22941bc8a310676 0x1a6c15f84ef06ce 0xd6e4998a31861a) (w 0x1ddc2b880ef025d 0x74405988270f46 0x253444988190d6a 0xe3c13d81f90676)) (q (w 0x1a6c15f84ef0726 0x19d442c82e91462 0xec61d8835b061a 0x37c4f7835b90e6) (w 0x241c25686ab0996 0xd6a265c199061a 0x132e0cc84cb05f2 0xa541b982f9122d))) (q (q (w 0xc3c49a85e0852b 0x16c442c88010372 0x13bc35b86b305d2 0x221c33986ab1526) (w 0x21cc18689071142 0xd243e54a93852a 0x262c32086eb0dce 0x21ec22c8b5f112e)) (q (w 0xadc2aa8aa70a66 0x23b445987f102f6 0x13fc549881f104a 0x63c0c2885110a6) (q (w 0xa5443983b102d6 0x228444784cb1072 0x241c4438673095a 0x241e2ba830d09de) (w 0xa2c439810513d9 0x2f144c949ed8512 0x22443ec86210676 0x7240fc899b158e)))))) (q (q (q (q (w 0x1aac0fe82c71126 0x21641d7867509de 0x1244448499b8d36 0x285c2d885c70d6a) (w 0x150456384090676 0x13bc28181f90c16 0x1a6c33a88ab06f6 0x5d41f185ea8923)) (q (w 0x223c2048bed10f6 0x2f9429f85410c0e 0xc01780370d7a 0xa8c06a809f0346) (w 0x44c19d83871032 0x1f041d888ab0d56 0x15c44f6899b104a 0x18cc44881d10f46))) (q (q (w 0x1ddc3cc881f114e 0x1ad440e894f104e 0x13bc33a869b0b76 0x20c41d784911126) (w 0xdec4998859061a 0x4f44284387830a 0x30b404f840912a2 0x13c0d0887b0006)) (q (w 0x7ec61b805f00aa 0x20e413688970866 0xe1c39f8ac716ba 0x15c431980ef1122) (q (w 0x1e64453894f1336 0x207c40e87a30eee 0x7442dd86b5104e 0x44c34d84911126) (w 0xebc33a88ab09de 0xdec4998859061a 0x27b60c2883113da 0x21cc35382ff06d9))))) (q (q (q (w 0x6141bd893313da 0xe3419d83be830b 0x16c42e8816b031e 0x291c0fc8bab0a5e) (w 0x1e5c186850307c2 0xbba281c2ff06ea 0x179c2ed88590fb2 0x20142a842ef89de)) (q (w 0x18ac0e4844f0b36 0x22445cc89190ade 0x1c1c61f896f0c0e 0x81c36c84e701c2) (w 0x169c57088a10a8a 0x1e5c0c284ef0a5e 0x140c4db889306ea 0x2f4444b833b061a))) (q (q (w 0x10222d3cb610d4e 0x2b645bc86d906de 0xbd41778b610b4e 0x225c5bf850510f6) (w 0x143cb838b17a2 0xc3428189b70d4e 0x20e40c7885102d6 0x97c16a47978332)) (q (w 0x6ec4b74bd185fe 0x216443d88911276 0x16c42dd85b90b66 0xbfc186838b0f2e) (q (w 0x1a9c2818bd11126 0x24845e94bd186ea 0xdd4353850317a2 0x3540d180028a07) (w 0xa2c33a88190546 0x154001481985ca 0x225c2198839186e 0xe445ae826d050e))))))) (q (q (q (q (q (w 0x3ec44888190676 0x7f42b881cf0c66 0x1ddc3cc88a7129e 0x209c40f881d0f46) (w 0x13bc0e885bb0d6a 0x18ce172828b0cea 0x1ba43ec85ed1389 0x207c3cc88b30546)) (q (w 0x1e22151c33b104e 0xa8c35a85b1041a 0x225c32786cb0db2 0x182c5d585e90722) (w 0x13bc319889303f2 0x2164172828b0cea 0x16bc1ef887a8c67 0x189c2b685d1089e))) (q (q (w 0x5c2f685810c4a 0x1c12007c00f15da 0x225c240835d095a 0x3a408c8110e8e) (w 0x296c0b488110d4a 0x299444887d90176 0x3ec0e481cb0c16 0x73c16482c71126)) (q (w 0x1e6445387c103fa 0x209c40f88250f46 0xe041bc894d0d6a 0x21643198367114a) (q (w 0x19d414582e5062a 0x13bc08988310762 0x4fc439818510a6 0x1f640b44831861a) (w 0xde41638a650396 0x2164174813f06ce 0x25da532c8730516 0x2eac2f488970d96))))) (q (q (q (w 0x1e6445981cf14ca 0x1ad4413881f0f46 0x4fc27786750516 0x182c439885905d2) (w 0x88453081ea94cb 0x18944de8b99048a 0x2dfc43d87490ba2 0xc2c0b78907112e)) (q (w 0x7e4352860b14ca 0xc3409f818510a6 0x20e40c788511286 0x2742532c8310332) (w 0x17b44508627089e 0xb1c1448bd901c6 0x227c44b838d06ce 0x22cc41387a302de))) (q (q (w 0x241c4488993103e 0xb1e18684ef0616 0x2b5c53f864d1455 0xc3442c82e9058e) (w 0x1b32163c30b120e 0x295c37586ed0496 0xff430382c70676 0x22cc4a7834114e2)) (q (w 0x264c117881f103a 0x225c448889f0a0a 0x13bc185816f120e 0x21640e8830d05d2) (q (w 0x68c0d380028617 0x73c1b580fb02d2 0x1e8c3cc81fd0ae2 0x19d414586b5104e) (w 0x299444981d10616 0x61442984ef0226 0x21444a1816b027e 0x21641748831031e)))))) (q (q (q (q (w 0x17a2174c30d10e6 0x9ec309897117e2 0x17144498b8906f2 0x16c42dd8621129a) (w 0xc34355885905d2 0x86c03a817485d3 0x9141a38505116a 0x17b45738605112e)) (q (w 0x1cc42e98a17089e 0x13bc30588471882 0x2c1433a8285062a 0x3ec0014c41861a) (w 0x7240d689910ae2 0x18942f685ef0afe 0x52a2f7c2e50cea 0x225c278852f06ba))) (q (q (w 0x2dfc22d82b70aa6 0x17bc2f3887b02ea 0x253c3f880cb0f52 0x20943d18799114e) (w 0x1ad4413881f103a 0x44c44885b30ade 0x20e40c2885309de 0x19d414283150332)) (q (w 0xc3458282e50516 0x63c4288c411126 0x34a089c16b1286 0x102410386910766) (q (w 0x110c25088a102ea 0xd1c28288b50e16 0x17ec2278897114a 0x18a450b85ed0bee) (w 0x13bc08985dd0c4a 0x250c0cd816b030a 0x19d4142818f10a2 0xfd20cdc30d160a))))) (q (q (q (w 0xecc5b780751806 0x311c25088a102ea 0xcec4c48929103e 0x19445281a104be) (w 0x4fc27785dd04fa 0xb9433a8285062a 0x3104439830d160a 0x20c40b5818f10a2)) (q (w 0x185c45f888684bf 0x19444b84f109fe 0x5d40d08b7f056e 0x7545b7816910f6) (w 0x1fc408087a90392 0x20943d18799129e 0x15bc35a8827103a 0x184c12f88910b66))) (q (q (w 0x3104449819b0c0e 0xa1433a828b05ca 0x20e41748315160a 0x250c0c7819910a2) (w 0x21cc09f883102d6 0xc3618684ef0a06 0x2b3c19e834304d5 0xa2c175801b023a)) (q (w 0x278c5a0401b82d6 0x11c0c981811072 0x13bc0b580110036 0x21cc42182eb027e) (q (w 0x21041af88968023 0x2dcc00883911083 0x1e643af87a30516 0x21cc17586b5104e) (w 0x46277813f1086 0x221c14486951685 0xe341e788a516e6 0x1b141848a57112e)))))))) (q (q (q (q (q (q (w 0x15844af888f0022 0xa140f986ab10f6 0xbac35a88270f46 0x19c409f884310e6) (w 0x6cc452456189de 0xc2452b87b9071a 0x2dc57847b9850a 0x279c2bf88ef17fa)) (q (w 0x15bc2d9867105d6 0x5dc03d49e78516 0x10d421d80930122 0x1eec139803907f6) (w 0x1c74394878b0e82 0x20e4005809d0e4a 0x12c036807300ce 0x6840d681af042a))) (q (q (w 0xf542f387b913ce 0x7240ea81d70ac2 0x229c4a78101119a 0x207c40e87990e6e) (w 0x16cc2b786b5104e 0xbac09f84ef0ce2 0x7cc186884310e6 0x224c3098607050a)) (q (w 0x210442146718c16 0x11e45da48418516 0x104405984090a2a 0xf42598623110e) (q (w 0x214c4f1888f0e22 0x64c0c081971072 0x5ac44b88c310a2 0x2dcc420839116ba) (w 0x4fc27787a30f32 0xa2c33a884305d6 0x304c44748c390e6 0x1aa403584b30766))))) (q (q (q (w 0x1b5a609c8430942 0x4fc27788c3104e 0x230e421887305d6 0xc24400827d044d) (w 0x19c44488c131186 0x184430586131126 0x2eb2338c285061a 0x223c41288a50fe2)) (q (w 0x257c05085fb089e 0x177460986250c52 0x210c17584ef108e 0x1b1444b828503e6) (w 0xefa423ca5d02d6 0x179c297833b0466 0x22944de870b02ce 0x29740b586c5050a))) (q (q (w 0xdec0598a9482cf 0x6cc1aa838d0566 0x1aac4af888f02ce 0xa140f9887305d6) (w 0x19bc52e816b0612 0x223a52ec6c5112e 0x210c35484b31816 0x1a9453085a89817)) (q (w 0x21ec12383e90366 0x18a44de89651126 0x16c42d985bf0c4a 0xc24423889114ba) (q (w 0x302c43988430d8a 0x281c2f446c5850a 0x285c449887b08c2 0x16c42d985bf0c52) (w 0x20e42278b9e8b67 0x179e2f382830c52 0x10240b9854110a5 0x113c141c4430aa6)))))) (q (q (q (q (w 0x1c2c2978629142e 0x113c2358282942f 0x287c420446b8a5e 0xe4c1c88853041e) (w 0xa14421816b02e6 0x3c413c881282e7 0x7141eb83db04ae 0x15bc3a687b70032)) (q (w 0x21cc175813f0b66 0x20e423586270bda 0x1c2c297855315be 0x177444845b389de) (w 0x224c23581730b66 0x2b7c41c8a170ba6 0x1c2c29785e710f6 0x1e644a787f116e6))) (q (q (w 0x209c40e88250f46 0x1b1433a828b0dae 0x19c4605895f111e 0x4fc27781f3050a) (w 0xc34421887305d6 0xd7c1b2884083e7 0xc741c9838d0326 0x21cc17586ab0cea)) (q (w 0x7d43e341939086 0x2b24566841708a2 0x225c449887b09ea 0x76c47085c70bb6) (q (w 0x1d7c42c82eb09de 0x13c627885470eee 0x225c05b84f50189 0xd7c5d089c308a6) (w 0xbac27781931072 0x19d442c884310e6 0xa2c355831d071a 0x154c206854f09e2))))) (q (q (q (w 0x1e64277870b0a5e 0x21644ff88250fe2 0xbac10988270ebe 0x27fe2d8884310e6) (w 0x2dcc2fd828b10cd 0x2142433c2eb114a 0x27fc0b5817906ae 0x189c09f86ab10ce)) (q (w 0xbac10988270f46 0x18a42d8884310e6 0x12c0b680f090cf 0x6741ab809b10a2) (w 0x10ac104889f1072 0x214c4f185f90bfa 0x1aac385853f117a 0x189c42c813f09de))) (q (q (w 0xbac10988270ebe 0x18a42d8884310e6 0x15fa433c867111e 0x278c1488891188a) (w 0x8a42fd86350c8e 0xd9c4528b7306f6 0x207c3d188a710ce 0xbac09f8213104e)) (q (w 0x16c442c884310e6 0x219e31385ed0c52 0x954025816d07f1 0x22f41f8885313c6) (q (w 0x29ec38583c30a7e 0x1e8c3af894f145e 0x2144413881d072e 0x2d344c981d10e9a) (w 0x174444788911126 0x1aa403584b30bb6 0x16c42f688670942 0x4fc27786290c4e))))))) (q (q (q (q (q (w 0x2164421887305d6 0x12cc236888e8c53 0x2752236c8430d52 0x154c42987f30ebe) (w 0x20e4204817d0a82 0x14bc227846f08ce 0x11ac56f8838889f 0x21ec0f188250fe2)) (q (w 0x110c17584ef089e 0x257444744438a5e 0x76a221c70b0886 0x11c459a862d1612) (w 0x82441388390f46 0x278c4a686b90426 0xd9c1bd837910a6 0xbac09f846d0886))) (q (q (w 0x110e42c884310e6 0x224444b871f111d 0x1aec4c9866f0966 0x27f44f988230d6a) (w 0x9ec0fc894d1126 0x21cc175813f09de 0x1c7c44b49fd90b2 0x1ad44c9866f1122)) (q (w 0x104445e46b589de 0x28bc1e5802b1122 0x209c40e87a3129e 0x184c449894d0d6a) (q (w 0x223c3148b2d0c0e 0x1aa403584b308da 0x216443982eb027e 0x18a209fc84313fa) (w 0x18a642189fd0886 0x20e4551805b0361 0x2ba439f816b10a2 0x22444618a570722))))) (q (q (q (w 0x1ddc4a7837b0796 0x278c07c80f30ebe 0x84c3188827103a 0x184c449894d03a2) (w 0x18a430386110c16 0x7cc42c89fd027e 0xc34421887305d6 0x102428a898285d7)) (q (w 0x121443d83b30822 0x3d439487b50756 0x1a4444b885301da 0x3944438b5d15d2) (w 0x2cc02380c9016e 0x5f45d089c31346 0x15d62ba884300b6 0x268e44b82f110a1))) (q (q (w 0x268a5aecb5d1772 0x20e2540ca8101ca 0x12cc277857516ba 0x15d64218a8105e6) (w 0x2aac16f84d50741 0xf5422d8adf016e 0x20e40e98ba11386 0xbcc2b7867f09de)) (q (w 0x19d454784130b76 0x12cc42c889116d6 0x7dc2d24b6b9086 0x2dac5dc804709e6) (q (w 0x22442b78a7115ca 0xb541c8816b0aea 0x253c3e087f11502 0x20943af8777114e) (w 0x1b5c413881f103a 0x224c4db82db0b76 0x13bc30386110c16 0x12cc3538375057e)))))) (q (q (q (q (w 0xafe421885905e6 0x13d402d8ab31385 0x153c41c885308a6 0x2ee457485010aa6) (w 0x1d7c45987f102d6 0x207c412839110a2 0x2bec54082f1104e 0xdd4277889305b6)) (q (w 0x216417984b30d4e 0x1fc456f43918cde 0x21ec5dc88251072 0x16c42e888510426) (w 0x16641f08a8105e2 0x14bc44b86cb0722 0xafc3858a030e0e 0x12cc353837509de))) (q (q (w 0xafe421885905e6 0x13ac428813b0a89 0x2a0402d8b570fae 0xb6c41c8b790c22) (w 0x29fc14d86db136e 0x2b5c0fc82870502 0x1a9c1ba84ef057e 0x2164179888f0966)) (q (w 0x29bc44342bf9086 0x153c059887b03a6 0x5f45d08adf147a 0x1d7c2dd84ef1072) (q (w 0x207c45388270eee 0x12cc57d88250fe2 0x210c42c82f30cde 0xcec4c28c06914f) (w 0xdd45dc846b147e 0x27dc428881f1166 0x27de29788250fe2 0x20e44538adf05e9))))) (q (q (q (w 0x2bec41287f113ee 0xbcc44784b309de 0x14bc13d884310b2 0x1c1c3658661161e) (w 0xdd400282bf0c26 0x195a337c66f0d4e 0x79c2e885af0ece 0x197c337889307c2)) (q (w 0x2c3c53a8707112e 0xc3415f82210c26 0xbac3538375000a 0x184c5228162857f) (q (w 0xafc21e8b951502 0x141ba86a7111e 0xbae186884305d6 0xb8c4398a111241) (w 0x1a1c2bb8a8b10a2 0x23f42f289530c9e 0x1d2c1ea88431282 0x277a3a5c9ab0d3e)))) (q (q (w 0x3941448027008e 0x210c30984d714ae 0x27d2309c37510b2 0x3bc0b080db004e) (w 0x198c36382d70392 0x5ac30982050e16 0x2f3c1ba838d0726 0x1e1446484a11122)) (q (w 0x216405c86870d82 0x26ac42187170e96 0x16419c46c18d3e 0x74414582a50fc2) (q (w 0x21cc173869d03b6 0x288c46484a10d82 0x1d2c42c80b90d0e 0x1c5c34f88931122) (w 0x22545e789ab0992 0x186884305d6 0x0 0x0))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2379928 : (runProg 6 (evenMask 217) (s2379928,get4 s2379928 0) p2379928).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Zfa:= m.sepC 26 (by decide)
  have Zga:= m.upC 30 1 [31,26,62] (by decide)
  have Zha:= m.sepC 31 (by decide)
  have Zia:= m.pinC 36 0 (by decide)
  have Zja:= m.pinC 36 1 (by decide)
  have Zka:= m.pinC 56 0 (by decide)
  have Zla:= m.pinC 56 1 (by decide)
  have Zma:= m.sepC 62 (by decide)
  have Zna:= m.upC 63 1 [62,59,31] (by decide)
  have Zoa:= m.unitC 4 0 (by decide)
  have Zpa:= m.unitC 4 1 (by decide)
  have Zqa:= m.upC 0 0 [1,2] (by decide)
  have Zra:= m.lowC 26 1 [27,24,30,10,58] (by decide)
  have Zsa:= m.upC 50 0 [54,34,18] (by decide)
  have Zta:= m.bitC 49 0 (by decide)
  have Zua:= m.upC 9 0 [8,25,41] (by decide)
  have Zva:= m.upC 34 0 [38,50,2] (by decide)
  have Zwa:= m.upC 54 1 [55,50,38] (by decide)
  have Zxa:= m.pairC 13 0 25 0 (by decide)
  have Zya:= m.upC 15 0 [14,13,11] (by decide)
  have Zza:= m.upC 40 0 [41,44,56] (by decide)
  have ZAa:= m.lowC 59 1 [58,57,63,51,43] (by decide)
  have ZBa:= m.pairC 32 0 41 0 (by decide)
  have ZCa:= m.upC 20 1 [16,28] (by decide)
  have ZDa:= m.upC 45 0 [47,37,61] (by decide)
  have ZEa:= m.bitC 10 5 (by decide)
  have ZFa:= m.upC 1 0 [0,9,33] (by decide)
  have ZGa:= m.upC 29 1 [28,25,61] (by decide)
  have ZHa:= m.upC 51 0 [50,49,35] (by decide)
  have ZIa:= m.bitC 55 2 (by decide)
  have ZJa:= m.upC 9 1 [1,25,41] (by decide)
  have ZKa:= m.lowC 36 0 [37,38,32,44,52,4] (by decide)
  have ZLa:= m.lowC 55 0 [53,51,63,39,23] (by decide)
  have ZMa:= m.pairC 14 0 32 0 (by decide)
  have ZNa:= m.upC 15 1 [7,31,47] (by decide)
  have ZOa:= m.lowC 41 1 [40,43,45,33,57] (by decide)
  have ZPa:= m.upC 61 0 [60,45,29] (by decide)
  have ZQa:= m.pairC 35 0 41 0 (by decide)
  have ZRa:= m.upC 22 0 [23,20,18] (by decide)
  have ZSa:= m.lowC 45 1 [44,47,41,37,61] (by decide)
  have ZTa:= m.bitC 19 1 (by decide)
  have ZUa:= m.upC 2 1 [0,6,10] (by decide)
  have ZVa:= m.lowC 31 1 [30,27,23,15,63] (by decide)
  have ZWa:= m.upC 52 0 [53,36,20] (by decide)
  have ZXa:= m.pairC 7 0 16 0 (by decide)
  have ZYa:= m.upC 10 1 [2,26,42] (by decide)
  have ZZa:= m.upC 37 1 [36,39,53] (by decide)
  have Zab:= m.upC 56 0 [60,24] (by decide)
  have Zbb:= m.pairC 16 1 35 0 (by decide)
  have Zcb:= m.upC 17 1 [21,25,49] (by decide)
  have Zdb:= m.lowC 42 1 [43,40,46,58,10] (by decide)
  have Zeb:= m.lowC 62 1 [63,60,58,54,46] (by decide)
  have Zfb:= m.pairC 41 0 61 0 (by decide)
  have Zgb:= m.upC 23 1 [22,31,7] (by decide)
  have Zhb:= m.upC 46 1 [42,38,62] (by decide)
  have Zib:= m.bitC 33 0 (by decide)
  have Zjb:= m.lowC 6 0 [4,2,14,22,38] (by decide)
  have Zkb:= m.lowC 33 0 [32,35,37,41,1] (by decide)
  have Zlb:= m.upC 53 1 [55,49,61] (by decide)
  have Zmb:= m.pairC 11 0 25 0 (by decide)
  have Znb:= m.sepC 13 (by decide)
  have Zob:= m.sepC 39 (by decide)
  have Zpb:= m.upC 57 0 [56,61,49] (by decide)
  have Zqb:= m.pairC 16 0 61 0 (by decide)
  have Zrb:= m.upC 19 0 [18,23,27] (by decide)
  have Zsb:= m.upC 43 1 [42,35,59] (by decide)
  have Ztb:= m.conC 5 (by decide)
  have Zub:= m.pairC 49 0 52 1 (by decide)
  have Zvb:= m.upC 25 0 [27,17,9] (by decide)
  have Zwb:= m.lowC 47 1 [46,43,39,63,15] (by decide)
  have Zxb:= m.bitC 41 2 (by decide)
  have Zyb:= m.upC 0 1 [1,2] (by decide)
  have Zzb:= m.upC 28 1 [29,20,60] (by decide)
  have ZAb:= m.lowC 50 0 [51,54,58,34,18] (by decide)
  have ZBb:= m.bitC 49 4 (by decide)
  have ZCb:= m.upC 9 0 [11,1,25] (by decide)
  have ZDb:= m.upC 34 1 [38,42,50] (by decide)
  have ZEb:= m.upC 54 1 [50,62,38] (by decide)
  have ZFb:= m.pairC 13 0 41 0 (by decide)
  have ZGb:= m.upC 15 0 [14,11,47] (by decide)
  have ZHb:= m.upC 40 1 [41,42,56] (by decide)
  have ZIb:= m.sepC 60 (by decide)
  have ZJb:= m.pairC 32 0 47 0 (by decide)
  have ZKb:= m.upC 21 0 [20,23,53] (by decide)
  have ZLb:= m.upC 45 1 [44,47,61] (by decide)
  have ZMb:= m.bitC 11 3 (by decide)
  have ZNb:= m.upC 1 1 [0,5,33] (by decide)
  have ZOb:= m.upC 29 1 [31,25,61] (by decide)
  have ZPb:= m.upC 51 0 [50,35,19] (by decide)
  have ZQb:= m.bitC 56 0 (by decide)
  have ZRb:= m.sepC 10 (by decide)
  have ZSb:= m.upC 36 1 [38,32] (by decide)
  have ZTb:= m.lowC 55 1 [54,53,51,63,23] (by decide)
  have ZUb:= m.pairC 14 0 42 0 (by decide)
  have ZVb:= m.upC 16 0 [18,20,0] (by decide)
  have ZWb:= m.lowC 41 1 [40,45,33,57,9] (by decide)
  have ZXb:= m.lowC 61 0 [60,63,57,53,45] (by decide)
  have ZYb:= m.pairC 35 0 50 0 (by decide)
  have ZZb:= m.upC 22 1 [23,20,18] (by decide)
  have Zac:= m.upC 46 0 [47,44,42] (by decide)
  have Zbc:= m.bitC 19 5 (by decide)
  have Zcc:= m.upC 2 1 [0,18,34] (by decide)
  have Zdc:= m.upC 32 0 [36,48,0] (by decide)
  have Zec:= m.upC 52 1 [53,36,20] (by decide)
  have Zfc:= m.pairC 7 0 35 0 (by decide)
  have Zgc:= m.lowC 11 0 [10,9,15,3,27] (by decide)
  have Zhc:= m.upC 37 1 [36,53,5] (by decide)
  have Zic:= m.lowC 56 0 [57,58,60,48,40,24] (by decide)
  have Zjc:= m.pairC 16 1 42 0 (by decide)
  have Zkc:= m.lowC 17 1 [16,19,25,1,49] (by decide)
  have Zlc:= m.upC 43 0 [42,41,47] (by decide)
  have Zmc:= m.upC 63 0 [61,55,47] (by decide)
  have Znc:= m.pairC 42 0 52 0 (by decide)
  have Zoc:= m.upC 23 1 [31,7,55] (by decide)
  have Zpc:= m.sepC 47 (by decide)
  have Zqc:= m.bitC 35 1 (by decide)
  have Zrc:= m.upC 7 1 [6,5,23] (by decide)
  have Zsc:= m.upC 33 1 [35,41,49] (by decide)
  have Ztc:= m.upC 53 1 [49,61,37] (by decide)
  have Zuc:= m.pairC 11 0 41 0 (by decide)
  have Zvc:= m.upC 13 1 [15,9,5] (by decide)
  have Zwc:= m.upC 39 0 [37,47,55] (by decide)
  have Zxc:= m.upC 57 0 [56,49,25] (by decide)
  have Zyc:= m.pairC 25 0 35 0 (by decide)
  have Zzc:= m.upC 19 0 [23,27,3] (by decide)
  have ZAc:= m.lowC 43 1 [42,41,47,35,11] (by decide)
  have ZBc:= m.conC 10 (by decide)
  have ZCc:= m.pairC 50 0 55 0 (by decide)
  have ZDc:= m.lowC 25 0 [24,27,29,9,57] (by decide)
  have ZEc:= m.upC 48 1 [49,50,56] (by decide)
  have ZFc:= m.bitC 42 0 (by decide)
  have ZGc:= m.upC 0 1 [2,16] (by decide)
  have ZHc:= m.upC 29 0 [28,25,61] (by decide)
  have ZIc:= m.upC 50 1 [51,34,18] (by decide)
  have ZJc:= m.bitC 50 3 (by decide)
  have ZKc:= m.upC 9 0 [1,25,41] (by decide)
  have ZLc:= m.lowC 35 0 [34,33,39,43,51] (by decide)
  have ZMc:= m.upC 55 0 [54,53,63] (by decide)
  have ZNc:= m.pairC 13 0 50 0 (by decide)
  have ZOc:= m.upC 15 0 [13,7,47] (by decide)
  have ZPc:= m.sepC 41 (by decide)
  have ZQc:= m.upC 60 1 [61,62,56] (by decide)
  have ZRc:= m.pairC 32 0 50 0 (by decide)
  have ZSc:= m.upC 21 1 [20,23,53] (by decide)
  have ZTc:= m.upC 45 1 [47,41,61] (by decide)
  have ZUc:= m.bitC 13 1 (by decide)
  have ZVc:= m.sepC 2 (by decide)
  have ZWc:= m.upC 29 1 [25,21,13] (by decide)
  have ZXc:= m.upC 51 0 [55,35,19] (by decide)
  have ZYc:= m.bitC 61 1 (by decide)
  have ZZc:= m.upC 10 0 [11,14,42] (by decide)
  have Zad:= m.lowC 36 1 [37,38,32,44,52,4] (by decide)
  have Zbd:= m.upC 56 0 [57,40] (by decide)
  have Zcd:= m.pairC 14 0 52 0 (by decide)
  have Zdd:= m.upC 16 1 [18,20,0] (by decide)
  have Zed:= m.upC 42 0 [34,58,10] (by decide)
  have Zfd:= m.lowC 61 0 [60,57,53,45,29] (by decide)
  have Zgd:= m.pairC 35 0 61 0 (by decide)
  have Zhd:= m.upC 22 1 [20,6,54] (by decide)
  have Zid:= m.upC 46 0 [47,38,14] (by decide)
  have Zjd:= m.bitC 20 5 (by decide)
  have Zkd:= m.upC 3 0 [1,11,35] (by decide)
  have Zld:= m.upC 32 1 [36,48,0] (by decide)
  have Zmd:= m.sepC 53 (by decide)
  have Znd:= m.pairC 7 0 49 0 (by decide)
  have Zod:= m.lowC 11 0 [10,15,3,27,43] (by decide)
  have Zpd:= m.upC 38 0 [36,34,6] (by decide)
  have Zqd:= m.upC 56 1 [57,24] (by decide)
  have Zrd:= m.pairC 16 1 49 0 (by decide)
  have Zsd:= m.lowC 18 0 [16,22,26,2,50] (by decide)
  have Ztd:= m.upC 43 0 [42,47,11] (by decide)
  have Zud:= m.conC 1 (by decide)
  have Zvd:= m.pairC 47 0 49 0 (by decide)
  have Zwd:= m.upC 24 0 [25,8,56] (by decide)
  have Zxd:= m.lowC 47 0 [46,45,43,63,15] (by decide)
  have Zyd:= m.bitC 35 5 (by decide)
  have Zzd:= m.upC 8 0 [10,0,40] (by decide)
  have ZAd:= m.lowC 33 1 [32,35,37,49,1] (by decide)
  have ZBd:= m.lowC 53 1 [52,55,61,37,21] (by decide)
  have ZCd:= m.pairC 11 0 50 0 (by decide)
  have ZDd:= m.lowC 13 1 [12,15,5,29,45] (by decide)
  have ZEd:= m.upC 39 0 [47,55,7] (by decide)
  have ZFd:= m.upC 57 1 [56,59,41] (by decide)
  have ZGd:= m.pairC 25 0 49 0 (by decide)
  have ZHd:= m.lowC 19 0 [18,23,27,3,51] (by decide)
  have ZId:= m.lowC 44 1 [45,46,40,60,12] (by decide)
  have ZJd:= m.bitC 5 4 (by decide)
  have ZKd:= m.pairC 52 0 61 0 (by decide)
  have ZLd:= m.lowC 25 1 [24,27,29,17,9] (by decide)
  have ZMd:= m.lowC 49 0 [48,51,57,33,17] (by decide)
  have ZNd:= m.bitC 42 5 (by decide)
  have ZOd:= m.lowC 0 1 [1,2,4,8,16,32] (by decide)
  have ZPd:= m.upC 29 1 [28,31,25] (by decide)
  have ZQd:= m.lowC 50 1 [51,48,58,34,18] (by decide)
  have ZRd:= m.bitC 53 5 (by decide)
  have ZSd:= m.upC 9 1 [8,25,41] (by decide)
  have ZTd:= m.lowC 35 0 [33,39,43,51,3] (by decide)
  have ZUd:= m.lowC 55 0 [54,53,51,63,23] (by decide)
  have ZVd:= m.pairC 13 0 61 0 (by decide)
  have ZWd:= m.upC 15 1 [14,7,31] (by decide)
  have ZXd:= m.lowC 41 0 [40,43,33,57,9] (by decide)
  have ZYd:= m.upC 60 1 [62,56,28] (by decide)
  have ZZd:= m.pairC 32 0 55 0 (by decide)
  have Zae:= m.upC 21 1 [20,29,53] (by decide)
  have Zbe:= m.upC 45 1 [41,37,61] (by decide)
  have Zce:= m.bitC 18 2 (by decide)
  have Zde:= m.upC 2 0 [0,10,18] (by decide)
  have Zee:= m.lowC 29 1 [28,25,21,13,61] (by decide)
  have Zfe:= m.upC 51 1 [49,55,59] (by decide)
  have Zge:= m.bitC 61 5 (by decide)
  have Zhe:= m.upC 10 1 [8,14,26] (by decide)
  have Zie:= m.upC 37 0 [36,33,53] (by decide)
  have Zje:= m.upC 56 0 [58,40] (by decide)
  have Zke:= m.pairC 16 1 25 0 (by decide)
  have Zle:= m.upC 17 0 [19,21,25] (by decide)
  have Zme:= m.lowC 42 0 [43,40,34,58,10] (by decide)
  have Zne:= m.lowC 61 1 [60,63,57,45,29] (by decide)
  have Zoe:= m.pairC 41 0 50 0 (by decide)
  have Zpe:= m.upC 23 0 [21,19,7] (by decide)
  have Zqe:= m.upC 46 1 [47,42,62] (by decide)
  have Zre:= m.bitC 25 2 (by decide)
  have Zse:= m.upC 3 0 [11,19,35] (by decide)
  have Zte:= m.upC 33 0 [35,41,1] (by decide)
  have Zue:= m.upC 53 0 [55,61,21] (by decide)
  have Zve:= m.pairC 11 0 13 0 (by decide)
  have Zwe:= m.lowC 12 0 [14,8,4,28,44] (by decide)
  have Zxe:= m.upC 38 1 [36,34,54] (by decide)
  have Zye:= m.upC 56 1 [48,24] (by decide)
  have Zze:= m.pairC 16 1 52 0 (by decide)
  have ZAe:= m.lowC 18 1 [19,16,22,2,50] (by decide)
  have ZBe:= m.upC 43 0 [41,35,11] (by decide)
  have ZCe:= m.conC 3 (by decide)
  have ZDe:= m.pairC 47 0 55 0 (by decide)
  have ZEe:= m.upC 24 1 [26,28,56] (by decide)
  have ZFe:= m.upC 47 1 [46,43,15] (by decide)
  have ZGe:= m.bitC 36 4 (by decide)
  have ZHe:= m.lowC 8 1 [9,10,12,24,40] (by decide)
  have ZIe:= m.upC 34 0 [35,42,50] (by decide)
  have ZJe:= m.upC 54 0 [55,50,22] (by decide)
  have ZKe:= m.pairC 11 0 61 0 (by decide)
  have ZLe:= m.upC 14 1 [12,10,46] (by decide)
  have ZMe:= m.upC 39 1 [35,47,7] (by decide)
  have ZNe:= m.upC 57 1 [56,61,25] (by decide)
  have ZOe:= m.pairC 25 0 55 0 (by decide)
  have ZPe:= m.upC 20 1 [21,22] (by decide)
  have ZQe:= m.upC 45 0 [44,41,61] (by decide)
  have ZRe:= m.bitC 7 4 (by decide)
  have ZSe:= m.lowC 25 1 [27,29,17,9,57] (by decide)
  have ZTe:= m.lowC 49 1 [48,51,53,57,33] (by decide)
  have ZUe:= m.bitC 47 3 (by decide)
  have ZVe:= m.upC 0 0 [2,16] (by decide)
  have ZWe:= m.lowC 26 1 [27,30,18,10,58] (by decide)
  have ZXe:= m.lowC 50 0 [51,48,54,58,34] (by decide)
  have ZYe:= m.bitC 49 1 (by decide)
  have ZZe:= m.upC 9 0 [11,13,1] (by decide)
  have Zaf:= m.upC 34 0 [42,50,2] (by decide)
  have Zbf:= m.upC 54 1 [55,50,22] (by decide)
  have Zcf:= m.pairC 13 0 32 0 (by decide)
  have Zdf:= m.upC 15 0 [14,13,7] (by decide)
  have Zef:= m.upC 40 0 [41,56,8] (by decide)
  have Zff:= m.lowC 59 1 [58,57,63,51,27] (by decide)
  have Zgf:= m.pairC 32 1 41 0 (by decide)
  have Zhf:= m.lowC 20 1 [21,22,16,28,4,52] (by decide)
  have Zif:= m.upC 45 0 [47,61,13] (by decide)
  have Zjf:= m.bitC 11 0 (by decide)
  have Zkf:= m.upC 1 0 [0,17,33] (by decide)
  have Zlf:= m.upC 29 1 [28,13,61] (by decide)
  have Zmf:= m.upC 51 0 [50,49,19] (by decide)
  have Znf:= m.bitC 55 3 (by decide)
  have Zof:= m.lowC 9 1 [8,11,13,1,25] (by decide)
  have Zpf:= m.upC 36 1 [37,38] (by decide)
  have Zqf:= m.upC 55 1 [54,53,23] (by decide)
  have Zrf:= m.pairC 14 0 32 1 (by decide)
  have Zsf:= m.lowC 15 1 [14,13,11,7,47] (by decide)
  have Ztf:= m.lowC 41 1 [40,43,45,33,9] (by decide)
  have Zuf:= m.upC 61 0 [63,53,29] (by decide)
  have Zvf:= m.pairC 35 0 42 0 (by decide)
  have Zwf:= m.upC 22 0 [20,18,6] (by decide)
  have Zxf:= m.lowC 45 1 [44,47,41,37,13] (by decide)
  have Zyf:= m.bitC 19 2 (by decide)
  have Zzf:= m.upC 2 1 [0,6,18] (by decide)
  have ZAf:= m.upC 32 0 [33,36,0] (by decide)
  have ZBf:= m.upC 52 0 [54,36,20] (by decide)
  have ZCf:= m.pairC 7 0 16 1 (by decide)
  have ZDf:= m.lowC 10 1 [11,8,14,2,42] (by decide)
  have ZEf:= m.upC 37 1 [36,33,45] (by decide)
  have ZFf:= m.upC 56 0 [48,40] (by decide)
  have ZGf:= m.pairC 16 0 41 0 (by decide)
  have ZHf:= m.upC 17 1 [25,1,49] (by decide)
  have ZIf:= m.lowC 42 1 [43,40,34,58,10] (by decide)
  have ZJf:= m.lowC 62 1 [63,60,58,54,30] (by decide)
  have ZKf:= m.pairC 42 0 47 0 (by decide)
  have ZLf:= m.upC 23 1 [22,31,55] (by decide)
  have ZMf:= m.upC 46 1 [42,62,14] (by decide)
  have ZNf:= m.bitC 33 2 (by decide)
  have ZOf:= m.upC 6 1 [7,14,38] (by decide)
  have ZPf:= m.lowC 33 0 [32,35,37,49,1] (by decide)
  have ZQf:= m.upC 53 1 [55,61,37] (by decide)
  have ZRf:= m.pairC 11 0 32 0 (by decide)
  have ZSf:= m.lowC 13 0 [12,15,9,5,45] (by decide)
  have ZTf:= m.upC 39 0 [38,35,47] (by decide)
  have ZUf:= m.upC 57 0 [56,61,41] (by decide)
  have ZVf:= m.pairC 16 1 61 0 (by decide)
  have ZWf:= m.upC 19 0 [18,27,3] (by decide)
  have ZXf:= m.upC 43 1 [41,47,59] (by decide)
  have ZYf:= m.conC 7 (by decide)
  have ZZf:= m.pairC 49 0 55 0 (by decide)
  have Zag:= m.upC 25 0 [29,17,9] (by decide)
  have Zbg:= m.lowC 47 1 [45,43,39,63,15] (by decide)
  have Zcg:= m.bitC 41 3 (by decide)
  have Zdg:= m.upC 0 1 [1,8] (by decide)
  have Zeg:= m.lowC 28 1 [29,30,24,12,60] (by decide)
  have Zfg:= m.upC 50 1 [51,48,18] (by decide)
  have Zgg:= m.bitC 49 5 (by decide)
  have Zhg:= m.upC 9 0 [11,1,41] (by decide)
  have Zig:= m.upC 34 1 [42,50,2] (by decide)
  have Zjg:= m.upC 54 1 [50,62,22] (by decide)
  have Zkg:= m.pairC 13 0 42 0 (by decide)
  have Zlg:= m.upC 15 0 [14,7,47] (by decide)
  have Zmg:= m.upC 40 1 [41,44,56] (by decide)
  have Zng:= m.upC 60 0 [61,56,44] (by decide)
  have Zog:= m.pairC 32 1 47 0 (by decide)
  have Zpg:= m.upC 21 0 [20,17,5] (by decide)
  have Zqg:= m.upC 45 1 [44,41,61] (by decide)
  have Zrg:= m.bitC 11 4 (by decide)
  have Zsg:= m.upC 1 1 [0,9,17] (by decide)
  have Ztg:= m.upC 29 1 [31,21,13] (by decide)
  have Zug:= m.upC 51 0 [49,55,35] (by decide)
  have Zvg:= m.bitC 56 1 (by decide)
  have Zwg:= m.upC 10 0 [11,8,14] (by decide)
  have Zxg:= m.upC 36 1 [38,44] (by decide)
  have Zyg:= m.lowC 55 1 [54,51,63,39,23] (by decide)
  have Zzg:= m.pairC 14 0 47 0 (by decide)
  have ZAg:= m.upC 16 0 [20,24,0] (by decide)
  have ZBg:= m.lowC 41 1 [43,45,33,57,9] (by decide)
  have ZCg:= m.lowC 61 0 [60,63,57,53,29] (by decide)
  have ZDg:= m.pairC 35 0 52 0 (by decide)
  have ZEg:= m.upC 22 1 [23,20,54] (by decide)
  have ZFg:= m.upC 46 0 [47,44,14] (by decide)
  have ZGg:= m.bitC 20 0 (by decide)
  have ZHg:= m.upC 3 0 [2,11,19] (by decide)
  have ZIg:= m.upC 32 1 [33,36,0] (by decide)
  have ZJg:= m.upC 52 1 [54,36,20] (by decide)
  have ZKg:= m.pairC 7 0 41 0 (by decide)
  have ZLg:= m.lowC 11 0 [10,9,15,3,43] (by decide)
  have ZMg:= m.upC 38 0 [39,36,34] (by decide)
  have ZNg:= m.upC 56 1 [57,60] (by decide)
  have ZOg:= m.pairC 16 0 47 0 (by decide)
  have ZPg:= m.sepC 18 (by decide)
  have ZQg:= m.upC 43 0 [42,41,35] (by decide)
  have ZRg:= m.bitC 0 0 (by decide)
  have ZSg:= m.pairC 42 0 52 1 (by decide)
  have ZTg:= m.lowC 23 1 [22,21,19,7,55] (by decide)
  have ZUg:= m.upC 47 0 [46,45,15] (by decide)
  have ZVg:= m.bitC 35 2 (by decide)
  have ZWg:= m.lowC 7 1 [6,5,3,15,39] (by decide)
  have ZXg:= m.upC 33 1 [35,41,1] (by decide)
  have ZYg:= m.upC 53 1 [49,61,21] (by decide)
  have ZZg:= m.pairC 11 0 42 0 (by decide)
  have Zah:= m.upC 13 1 [15,9,29] (by decide)
  have Zbh:= m.upC 39 0 [35,47,55] (by decide)
  have Zch:= m.upC 57 0 [56,41,25] (by decide)
  have Zdh:= m.pairC 25 0 41 0 (by decide)
  have Zeh:= m.lowC 19 0 [18,17,23,27,51] (by decide)
  have Zfh:= m.upC 44 0 [46,40,36] (by decide)
  have Zgh:= m.conC 11 (by decide)
  have Zhh:= m.pairC 50 0 61 0 (by decide)
  have Zih:= m.lowC 25 0 [24,27,17,9,57] (by decide)
  have Zjh:= m.sepC 49 (by decide)
  have Zkh:= m.bitC 42 1 (by decide)
  have Zlh:= m.upC 0 1 [2,32] (by decide)
  have Zmh:= m.upC 29 0 [25,21,13] (by decide)
  have Znh:= m.upC 50 1 [54,34,18] (by decide)
  have Zoh:= m.bitC 50 4 (by decide)
  have Zph:= m.lowC 9 0 [8,11,13,1,41] (by decide)
  have Zqh:= m.lowC 35 0 [34,33,39,51,3] (by decide)
  have Zrh:= m.upC 55 0 [54,63,39] (by decide)
  have Zsh:= m.pairC 13 0 52 0 (by decide)
  have Zth:= m.upC 15 0 [11,7,47] (by decide)
  have Zuh:= m.lowC 41 0 [40,43,45,33,57] (by decide)
  have Zvh:= m.upC 60 1 [61,56,44] (by decide)
  have Zwh:= m.pairC 32 1 50 0 (by decide)
  have Zxh:= m.upC 21 1 [20,17,29] (by decide)
  have Zyh:= m.upC 45 1 [47,41,13] (by decide)
  have Zzh:= m.bitC 13 4 (by decide)
  have ZAh:= m.upC 2 0 [3,0,10] (by decide)
  have ZBh:= m.upC 29 1 [25,21,61] (by decide)
  have ZCh:= m.upC 51 1 [50,49,59] (by decide)
  have ZDh:= m.bitC 61 2 (by decide)
  have ZEh:= m.upC 10 0 [11,2,42] (by decide)
  have ZFh:= m.upC 37 0 [36,39,33] (by decide)
  have ZGh:= m.upC 56 0 [57,24] (by decide)
  have ZHh:= m.pairC 14 0 55 0 (by decide)
  have ZIh:= m.upC 16 1 [20,24,0] (by decide)
  have ZJh:= m.lowC 42 0 [43,40,46,34,58] (by decide)
  have ZKh:= m.lowC 61 0 [63,57,53,45,29] (by decide)
  have ZLh:= m.pairC 41 0 42 0 (by decide)
  have ZMh:= m.sepC 23 (by decide)
  have ZNh:= m.upC 46 0 [44,42,14] (by decide)
  have ZOh:= m.bitC 23 0 (by decide)
  have ZPh:= m.upC 3 0 [7,11,19] (by decide)
  have ZQh:= m.sepC 33 (by decide)
  have ZRh:= m.upC 53 0 [55,49,61] (by decide)
  have ZSh:= m.pairC 7 0 50 0 (by decide)
  have ZTh:= m.lowC 11 0 [9,15,3,27,43] (by decide)
  have ZUh:= m.upC 38 1 [39,36,34] (by decide)
  have ZVh:= m.upC 56 1 [60,48] (by decide)
  have ZWh:= m.pairC 16 0 50 0 (by decide)
  have ZXh:= m.upC 18 1 [22,26,2] (by decide)
  have ZYh:= m.upC 43 0 [42,35,11] (by decide)
  have ZZh:= m.bitC 0 2 (by decide)
  have Zai:= m.pairC 47 0 50 0 (by decide)
  have Zbi:= m.upC 24 1 [25,26,56] (by decide)
  have Zci:= m.lowC 47 0 [46,43,39,63,15] (by decide)
  have Zdi:= m.bitC 36 0 (by decide)
  have Zei:= m.upC 8 1 [9,10,0] (by decide)
  have Zfi:= m.sepC 34 (by decide)
  have Zgi:= m.lowC 53 1 [52,49,61,37,21] (by decide)
  have Zhi:= m.pairC 11 0 52 0 (by decide)
  have Zii:= m.sepC 14 (by decide)
  have Zji:= m.upC 39 1 [38,35,47] (by decide)
  have Zki:= m.upC 57 1 [56,59,25] (by decide)
  have Zli:= m.pairC 25 0 50 0 (by decide)
  have Zmi:= m.lowC 19 0 [17,23,27,3,51] (by decide)
  have Zni:= m.sepC 45 (by decide)
  have Zoi:= m.bitC 5 5 (by decide)
  have Zpi:= m.pairC 52 1 61 0 (by decide)
  have Zqi:= m.lowC 25 1 [24,27,29,17,57] (by decide)
  have Zri:= m.lowC 49 0 [51,53,57,33,17] (by decide)
  have Zsi:= m.bitC 47 0 (by decide)
  have Zti:= m.upC 1 0 [0,3,5] (by decide)
  have Zui:= m.upC 29 1 [28,31,13] (by decide)
  have Zvi:= m.lowC 50 1 [48,54,58,34,18] (by decide)
  have Zwi:= m.bitC 54 1 (by decide)
  have Zxi:= m.upC 9 1 [13,1,25] (by decide)
  have Zyi:= m.upC 35 1 [34,43,51] (by decide)
  have Zzi:= m.lowC 55 0 [54,53,51,39,23] (by decide)
  have ZAi:= m.pairC 14 0 16 0 (by decide)
  have ZBi:= m.upC 15 1 [14,31,47] (by decide)
  have ZCi:= m.lowC 41 0 [40,45,33,57,9] (by decide)
  have ZDi:= m.sepC 61 (by decide)
  have ZEi:= m.pairC 32 1 55 0 (by decide)
  have ZFi:= m.upC 21 1 [20,5,53] (by decide)
  have ZGi:= m.upC 45 1 [41,37,13] (by decide)
  have ZHi:= m.bitC 18 4 (by decide)
  have ZIi:= m.upC 2 0 [0,18,34] (by decide)
  have ZJi:= m.lowC 31 1 [30,29,27,23,15] (by decide)
  have ZKi:= m.upC 51 1 [49,59,35] (by decide)
  have ZLi:= m.pairC 7 0 11 0 (by decide)
  have ZMi:= m.upC 10 1 [8,26,42] (by decide)
  have ZNi:= m.upC 37 0 [36,33,5] (by decide)
  have ZOi:= m.upC 56 0 [58,24] (by decide)
  have ZPi:= m.pairC 16 0 32 1 (by decide)
  have ZQi:= m.upC 17 0 [19,25,1] (by decide)
  have ZRi:= m.lowC 42 0 [43,46,34,58,10] (by decide)
  have ZSi:= m.lowC 61 1 [60,63,53,45,29] (by decide)
  have ZTi:= m.pairC 41 0 52 0 (by decide)
  have ZUi:= m.upC 23 0 [21,19,55] (by decide)
  have ZVi:= m.upC 46 1 [47,62,14] (by decide)
  have ZWi:= m.bitC 25 3 (by decide)
  have ZXi:= m.lowC 3 0 [2,1,7,11,35] (by decide)
  have ZYi:= m.upC 33 0 [35,49,1] (by decide)
  have ZZi:= m.upC 53 0 [49,61,37] (by decide)
  have Zaj:= m.pairC 11 0 14 0 (by decide)
  have Zbj:= m.upC 12 1 [13,14,8] (by decide)
  have Zcj:= m.upC 38 1 [36,46,54] (by decide)
  have Zdj:= m.upC 56 1 [40,24] (by decide)
  have Zej:= m.pairC 16 1 52 1 (by decide)
  have Zfj:= m.upC 19 0 [18,17,23] (by decide)
  have Zgj:= m.upC 43 0 [47,35,11] (by decide)
  have Zhj:= m.bitC 0 4 (by decide)
  have Zij:= m.pairC 47 0 61 0 (by decide)
  have Zjj:= m.upC 24 1 [26,8,56] (by decide)
  have Zkj:= m.upC 47 1 [45,43,15] (by decide)
  have Zlj:= m.bitC 36 5 (by decide)
  have Zmj:= m.sepC 9 (by decide)
  have Znj:= m.upC 34 0 [35,42,2] (by decide)
  have Zoj:= m.lowC 54 0 [55,52,62,38,22] (by decide)
  have Zpj:= m.pairC 13 0 14 0 (by decide)
  have Zqj:= m.lowC 14 1 [15,12,10,6,30] (by decide)
  have Zrj:= m.lowC 39 1 [38,37,35,47,55] (by decide)
  have Zsj:= m.upC 57 1 [56,49,25] (by decide)
  have Ztj:= m.pairC 25 0 61 0 (by decide)
  have Zuj:= m.upC 20 1 [21,28] (by decide)
  have Zvj:= m.upC 45 0 [44,61,13] (by decide)
  have Zwj:= m.bitC 7 5 (by decide)
  have Zxj:= m.upC 26 1 [24,18,10] (by decide)
  have Zyj:= m.lowC 49 1 [48,51,57,33,17] (by decide)
  have Zzj:= m.bitC 47 4 (by decide)
  have ZAj:= m.upC 0 0 [8,16] (by decide)
  have ZBj:= m.upC 27 0 [25,19,11] (by decide)
  have ZCj:= m.lowC 50 0 [51,48,54,58,18] (by decide)
  have ZDj:= m.bitC 49 2 (by decide)
  have ZEj:= m.upC 9 0 [11,13,25] (by decide)
  have ZFj:= m.upC 34 1 [35,38,42] (by decide)
  have ZGj:= m.upC 54 1 [55,62,38] (by decide)
  have ZHj:= m.pairC 13 0 32 1 (by decide)
  have ZIj:= m.upC 15 0 [14,13,47] (by decide)
  have ZJj:= m.upC 40 0 [42,44,56] (by decide)
  have ZKj:= m.lowC 59 1 [58,57,63,43,27] (by decide)
  have ZLj:= m.pairC 32 0 42 0 (by decide)
  have ZMj:= m.upC 21 0 [20,23,17] (by decide)
  have ZNj:= m.upC 45 0 [41,37,61] (by decide)
  have ZOj:= m.bitC 11 1 (by decide)
  have ZPj:= m.upC 1 1 [0,3,33] (by decide)
  have ZQj:= m.upC 29 1 [31,25,21] (by decide)
  have ZRj:= m.upC 51 0 [50,55,35] (by decide)
  have ZSj:= m.bitC 55 4 (by decide)
  have ZTj:= m.lowC 9 1 [8,11,13,1,41] (by decide)
  have ZUj:= m.upC 36 1 [37,32] (by decide)
  have ZVj:= m.upC 55 1 [54,51,39] (by decide)
  have ZWj:= m.pairC 14 0 35 0 (by decide)
  have ZXj:= m.sepC 16 (by decide)
  have ZYj:= m.lowC 41 1 [40,43,45,57,9] (by decide)
  have ZZj:= m.upC 61 0 [63,45,29] (by decide)
  have Zak:= m.pairC 35 0 47 0 (by decide)
  have Zbk:= m.upC 22 0 [20,18,54] (by decide)
  have Zck:= m.lowC 45 1 [44,47,37,61,13] (by decide)
  have Zdk:= m.bitC 19 3 (by decide)
  have Zek:= m.upC 2 1 [0,10,18] (by decide)
  have Zfk:= m.upC 32 0 [34,36,0] (by decide)
  have Zgk:= m.upC 52 0 [48,36,20] (by decide)
  have Zhk:= m.pairC 7 0 25 0 (by decide)
  have Zik:= m.upC 11 0 [9,3,27] (by decide)
  have Zjk:= m.upC 37 1 [36,33,53] (by decide)
  have Zkk:= m.upC 56 0 [48,24] (by decide)
  have Zlk:= m.pairC 16 1 41 0 (by decide)
  have Zmk:= m.lowC 17 1 [16,19,21,25,1] (by decide)
  have Znk:= m.lowC 42 1 [40,46,34,58,10] (by decide)
  have Zok:= m.lowC 62 1 [63,60,58,46,30] (by decide)
  have Zpk:= m.pairC 42 0 49 0 (by decide)
  have Zqk:= m.upC 23 1 [21,31,7] (by decide)
  have Zrk:= m.upC 46 1 [38,62,14] (by decide)
  have Zsk:= m.bitC 33 5 (by decide)
  have Ztk:= m.lowC 6 1 [4,2,14,22,38] (by decide)
  have Zuk:= m.lowC 33 0 [32,37,41,49,1] (by decide)
  have Zvk:= m.upC 53 1 [55,61,21] (by decide)
  have Zwk:= m.pairC 11 0 32 1 (by decide)
  have Zxk:= m.lowC 13 0 [12,15,9,29,45] (by decide)
  have Zyk:= m.upC 39 0 [38,47,55] (by decide)
  have Zzk:= m.upC 57 0 [56,61,25] (by decide)
  have ZAk:= m.pairC 25 0 32 0 (by decide)
  have ZBk:= m.upC 19 0 [17,23,27] (by decide)
  have ZCk:= m.upC 43 1 [41,35,59] (by decide)
  have ZDk:= m.conC 8 (by decide)
  have ZEk:= m.pairC 49 0 61 0 (by decide)
  have ZFk:= m.lowC 25 0 [24,27,29,17,9] (by decide)
  have ZGk:= m.upC 48 0 [49,50,56] (by decide)
  have ZHk:= m.bitC 41 4 (by decide)
  have ZIk:= m.upC 0 1 [1,32] (by decide)
  have ZJk:= m.sepC 29 (by decide)
  have ZKk:= m.upC 50 1 [51,54,34] (by decide)
  have ZLk:= m.bitC 50 0 (by decide)
  have ZMk:= m.upC 9 0 [11,25,41] (by decide)
  have ZNk:= m.lowC 34 1 [35,32,38,50,2] (by decide)
  have ZOk:= m.lowC 54 1 [55,52,50,38,22] (by decide)
  have ZPk:= m.pairC 13 0 47 0 (by decide)
  have ZQk:= m.upC 15 0 [13,11,7] (by decide)
  have ZRk:= m.upC 40 1 [41,56,8] (by decide)
  have ZSk:= m.upC 60 0 [61,56,28] (by decide)
  have ZTk:= m.pairC 32 0 49 0 (by decide)
  have ZUk:= m.upC 21 1 [20,23,17] (by decide)
  have ZVk:= m.upC 45 1 [44,41,13] (by decide)
  have ZWk:= m.bitC 11 5 (by decide)
  have ZXk:= m.upC 1 1 [0,9,33] (by decide)
  have ZYk:= m.upC 29 1 [31,21,61] (by decide)
  have ZZk:= m.upC 51 0 [49,55,19] (by decide)
  have Zal:= m.bitC 60 5 (by decide)
  have Zbl:= m.upC 10 0 [11,8,42] (by decide)
  have Zcl:= m.upC 36 1 [32,44] (by decide)
  have Zdl:= m.upC 56 0 [57,58] (by decide)
  have Zel:= m.pairC 14 0 49 0 (by decide)
  have Zfl:= m.upC 16 0 [20,0,48] (by decide)
  have Zgl:= m.sepC 42 (by decide)
  have Zhl:= m.lowC 61 0 [60,63,57,45,29] (by decide)
  have Zil:= m.pairC 35 0 52 1 (by decide)
  have Zjl:= m.upC 22 1 [20,18,6] (by decide)
  have Zkl:= m.upC 46 0 [47,42,38] (by decide)
  have Zll:= m.bitC 20 2 (by decide)
  have Zml:= m.upC 3 0 [2,11,35] (by decide)
  have Znl:= m.upC 32 1 [34,36,0] (by decide)
  have Zol:= m.upC 52 1 [48,36,20] (by decide)
  have Zpl:= m.pairC 7 0 42 0 (by decide)
  have Zql:= m.lowC 11 0 [10,9,15,27,43] (by decide)
  have Zrl:= m.upC 38 0 [39,36,46] (by decide)
  have Zsl:= m.upC 56 1 [57,48] (by decide)
  have Ztl:= m.pairC 16 1 47 0 (by decide)
  have Zul:= m.upC 18 0 [19,22,50] (by decide)
  have Zvl:= m.upC 43 0 [42,41,11] (by decide)
  have Zwl:= m.conC 0 (by decide)
  have Zxl:= m.pairC 42 0 55 0 (by decide)
  have Zyl:= m.sepC 24 (by decide)
  have Zzl:= m.lowC 47 0 [46,45,43,39,63] (by decide)
  have ZAl:= m.bitC 35 3 (by decide)
  have ZBl:= m.lowC 7 1 [6,5,3,23,39] (by decide)
  have ZCl:= m.upC 33 1 [37,41,49] (by decide)
  have ZDl:= m.lowC 53 1 [52,55,49,61,37] (by decide)
  have ZEl:= m.pairC 11 0 47 0 (by decide)
  have ZFl:= m.upC 13 1 [15,9,45] (by decide)
  have ZGl:= m.upC 39 0 [35,47,7] (by decide)
  have ZHl:= m.upC 57 1 [56,59,61] (by decide)
  have ZIl:= m.pairC 25 0 42 0 (by decide)
  have ZJl:= m.lowC 19 0 [18,17,23,3,51] (by decide)
  have ZKl:= m.upC 44 1 [45,46,36] (by decide)
  have ZLl:= m.conC 6 (by decide)
  have ZMl:= m.pairC 52 0 55 0 (by decide)
  have ZNl:= m.lowC 25 0 [24,29,17,9,57] (by decide)
  have ZOl:= m.lowC 49 0 [48,51,53,57,33] (by decide)
  have ZPl:= m.bitC 42 3 (by decide)
  have ZQl:= m.upC 0 1 [8,16] (by decide)
  have ZRl:= m.upC 29 0 [25,21,61] (by decide)
  have ZSl:= m.lowC 50 1 [51,48,54,58,34] (by decide)
  have ZTl:= m.bitC 50 5 (by decide)
  have ZUl:= m.upC 9 1 [8,13,25] (by decide)
  have ZVl:= m.lowC 35 0 [34,33,43,51,3] (by decide)
  have ZWl:= m.upC 55 0 [53,63,23] (by decide)
  have ZXl:= m.pairC 13 0 52 1 (by decide)
  have ZYl:= m.upC 15 1 [14,13,7] (by decide)
  have ZZl:= m.lowC 41 0 [40,43,45,33,9] (by decide)
  have Zam:= m.upC 60 1 [61,56,28] (by decide)
  have Zbm:= m.pairC 32 1 52 0 (by decide)
  have Zcm:= m.upC 21 1 [20,17,53] (by decide)
  have Zdm:= m.upC 45 1 [47,37,61] (by decide)
  have Zem:= m.bitC 13 5 (by decide)
  have Zfm:= m.upC 2 0 [3,0,34] (by decide)
  have Zgm:= m.upC 29 1 [25,13,61] (by decide)
  have Zhm:= m.upC 51 1 [50,55,59] (by decide)
  have Zim:= m.bitC 61 3 (by decide)
  have Zjm:= m.lowC 10 0 [11,8,14,2,26] (by decide)
  have Zkm:= m.upC 37 0 [36,39,45] (by decide)
  have Zlm:= m.upC 56 0 [58,60] (by decide)
  have Zmm:= m.pairC 14 0 61 0 (by decide)
  have Znm:= m.upC 16 1 [20,0,48] (by decide)
  have Zom:= m.lowC 42 0 [43,40,46,34,10] (by decide)
  have Zpm:= m.lowC 61 1 [60,63,57,53,45] (by decide)
  have Zqm:= m.pairC 41 0 47 0 (by decide)
  have Zrm:= m.upC 23 0 [22,19,7] (by decide)
  have Zsm:= m.upC 46 0 [42,38,14] (by decide)
  have Ztm:= m.bitC 25 0 (by decide)
  have Zum:= m.upC 3 0 [7,11,35] (by decide)
  have Zvm:= m.upC 33 0 [35,37,49] (by decide)
  have Zwm:= m.upC 53 0 [55,49,37] (by decide)
  have Zxm:= m.pairC 7 0 55 0 (by decide)
  have Zym:= m.upC 12 0 [13,14,28] (by decide)
  have Zzm:= m.upC 38 1 [39,36,46] (by decide)
  have ZAm:= m.upC 56 1 [60,40] (by decide)
  have ZBm:= m.pairC 16 1 50 0 (by decide)
  have ZCm:= m.upC 18 1 [22,26,50] (by decide)
  have ZDm:= m.upC 43 0 [41,47,35] (by decide)
  have ZEm:= m.conC 2 (by decide)
  have ZFm:= m.pairC 47 0 52 0 (by decide)
  have ZGm:= m.upC 24 1 [25,28,56] (by decide)
  have ZHm:= m.lowC 47 0 [45,43,39,63,15] (by decide)
  have ZIm:= m.bitC 36 1 (by decide)
  have ZJm:= m.upC 8 1 [9,0,40] (by decide)
  have ZKm:= m.upC 34 0 [35,38,42] (by decide)
  have ZLm:= m.sepC 54 (by decide)
  have ZMm:= m.pairC 11 0 52 1 (by decide)
  have ZNm:= m.upC 14 0 [10,6,46] (by decide)
  have ZOm:= m.upC 39 1 [37,35,47] (by decide)
  have ZPm:= m.upC 57 1 [56,61,49] (by decide)
  have ZQm:= m.pairC 25 0 52 0 (by decide)
  have ZRm:= m.upC 20 0 [16,28] (by decide)
  have ZSm:= m.upC 45 0 [44,47,41] (by decide)
  have ZTm:= m.bitC 6 2 (by decide)
  have ZUm:= m.pairC 55 0 61 0 (by decide)
  have ZVm:= m.lowC 25 1 [24,27,29,9,57] (by decide)
  have ZWm:= m.upC 49 1 [51,53,17] (by decide)
  have ZXm:= m.bitC 47 1 (by decide)
  have ZYm:= m.upC 1 0 [0,3,33] (by decide)
  have ZZm:= m.upC 29 1 [28,31,61] (by decide)
  have Zan:= m.sepC 51 (by decide)
  have Zbn:= m.bitC 54 5 (by decide)
  have Zcn:= m.upC 9 1 [13,1,41] (by decide)
  have Zdn:= m.upC 35 1 [39,43,51] (by decide)
  have Zen:= m.lowC 55 0 [54,53,63,39,23] (by decide)
  have Zfn:= m.pairC 14 0 16 1 (by decide)
  have Zgn:= m.upC 15 1 [13,7,31] (by decide)
  have Zhn:= m.lowC 41 0 [43,45,33,57,9] (by decide)
  have Zin:= m.upC 61 0 [60,63,45] (by decide)
  have Zjn:= m.pairC 32 0 61 0 (by decide)
  have Zkn:= m.lowC 21 1 [23,17,29,5,53] (by decide)
  have Zln:= m.upC 45 1 [41,61,13] (by decide)
  have Zmn:= m.bitC 18 5 (by decide)
  have Znn:= m.upC 2 1 [3,0,10] (by decide)
  have Zon:= m.lowC 31 1 [30,29,27,23,63] (by decide)
  have Zpn:= m.upC 51 1 [55,59,35] (by decide)
  have Zqn:= m.pairC 7 0 13 0 (by decide)
  have Zrn:= m.upC 10 1 [14,2,26] (by decide)
  have Zsn:= m.upC 37 0 [36,45,53] (by decide)
  have Ztn:= m.upC 56 0 [60,48] (by decide)
  have Zun:= m.pairC 16 1 32 1 (by decide)
  have Zvn:= m.upC 17 0 [19,25,49] (by decide)
  have Zwn:= m.upC 42 1 [43,46,10] (by decide)
  have Zxn:= m.lowC 61 1 [63,57,53,45,29] (by decide)
  have Zyn:= m.pairC 41 0 52 1 (by decide)
  have Zzn:= m.upC 23 0 [19,7,55] (by decide)
  have ZAn:= m.upC 46 1 [44,42,62] (by decide)
  have ZBn:= m.bitC 25 4 (by decide)
  have ZCn:= m.lowC 5 0 [4,7,1,21,37] (by decide)
  have ZDn:= m.upC 33 0 [37,41,49] (by decide)
  have ZEn:= m.upC 53 0 [49,61,21] (by decide)
  have ZFn:= m.pairC 11 0 16 0 (by decide)
  have ZGn:= m.upC 12 1 [13,14,28] (by decide)
  have ZHn:= m.upC 38 1 [36,46,6] (by decide)
  have ZIn:= m.lowC 56 1 [57,58,60,48,40,24] (by decide)
  have ZJn:= m.pairC 16 0 55 0 (by decide)
  have ZKn:= m.upC 19 0 [18,17,27] (by decide)
  have ZLn:= m.upC 43 1 [42,41,59] (by decide)
  have ZMn:= m.conC 4 (by decide)
  have ZNn:= m.pairC 49 0 50 0 (by decide)
  have ZOn:= m.sepC 25 (by decide)
  have ZPn:= m.lowC 47 1 [46,45,43,39,63] (by decide)
  have ZQn:= m.bitC 41 0 (by decide)
  have ZRn:= m.upC 9 0 [8,11,25] (by decide)
  have ZSn:= m.upC 34 0 [35,50,2] (by decide)
  have ZTn:= m.lowC 54 0 [52,50,62,38,22] (by decide)
  have ZUn:= m.pairC 13 0 16 0 (by decide)
  have ZVn:= m.lowC 14 1 [15,10,6,30,46] (by decide)
  have ZWn:= m.sepC 40 (by decide)
  have ZXn:= m.upC 57 1 [56,41,25] (by decide)
  have ZYn:= m.pairC 32 0 35 0 (by decide)
  have ZZn:= m.upC 20 1 [21,52] (by decide)
  have Zao:= m.upC 45 0 [47,41,61] (by decide)
  have Zbo:= m.bitC 9 0 (by decide)
  have Zco:= m.lowC 26 1 [27,24,30,18,10] (by decide)
  have Zdo:= m.lowC 49 1 [48,53,57,33,17] (by decide)
  have Zeo:= m.bitC 47 5 (by decide)
  have Zfo:= m.lowC 0 0 [1,2,4,8,16,32] (by decide)
  have Zgo:= m.upC 28 1 [29,24,20] (by decide)
  have Zho:= m.lowC 50 0 [51,48,58,34,18] (by decide)
  have Zio:= m.bitC 49 3 (by decide)
  have Zjo:= m.upC 9 0 [11,13,41] (by decide)
  have Zko:= m.upC 34 1 [35,42,50] (by decide)
  have Zlo:= m.upC 54 1 [55,62,22] (by decide)
  have Zmo:= m.pairC 13 0 35 0 (by decide)
  have Zno:= m.upC 15 0 [14,11,7] (by decide)
  have Zoo:= m.upC 40 0 [42,56,8] (by decide)
  have Zpo:= m.lowC 59 1 [58,63,51,43,27] (by decide)
  have Zqo:= m.pairC 32 1 42 0 (by decide)
  have Zro:= m.upC 21 0 [20,23,29] (by decide)
  have Zso:= m.upC 45 0 [41,61,13] (by decide)
  have Zto:= m.bitC 11 2 (by decide)
  have Zuo:= m.upC 1 1 [0,5,17] (by decide)
  have Zvo:= m.upC 29 1 [31,25,13] (by decide)
  have Zwo:= m.upC 51 0 [50,55,19] (by decide)
  have Zxo:= m.bitC 55 5 (by decide)
  have Zyo:= m.lowC 9 1 [8,11,1,25,41] (by decide)
  have Zzo:= m.upC 36 1 [37,44] (by decide)
  have ZAo:= m.upC 55 1 [54,51,23] (by decide)
  have ZBo:= m.pairC 14 0 41 0 (by decide)
  have ZCo:= m.upC 16 0 [17,20,0] (by decide)
  have ZDo:= m.lowC 41 1 [40,43,33,57,9] (by decide)
  have ZEo:= m.upC 61 0 [53,45,29] (by decide)
  have ZFo:= m.pairC 35 0 49 0 (by decide)
  have ZGo:= m.upC 22 0 [20,6,54] (by decide)
  have ZHo:= m.sepC 46 (by decide)
  have ZIo:= m.bitC 19 4 (by decide)
  have ZJo:= m.upC 2 1 [0,10,34] (by decide)
  have ZKo:= m.upC 32 0 [36,40,0] (by decide)
  have ZLo:= m.upC 52 0 [60,36,20] (by decide)
  have ZMo:= m.pairC 7 0 32 1 (by decide)
  have ZNo:= m.upC 11 0 [15,3,27] (by decide)
  have ZOo:= m.upC 37 1 [36,45,53] (by decide)
  have ZPo:= m.upC 56 0 [40,24] (by decide)
  have ZQo:= m.pairC 16 0 42 0 (by decide)
  have ZRo:= m.lowC 17 1 [16,19,21,1,49] (by decide)
  have ZSo:= m.sepC 43 (by decide)
  have ZTo:= m.lowC 62 1 [63,58,54,46,30] (by decide)
  have ZUo:= m.pairC 42 0 50 0 (by decide)
  have ZVo:= m.upC 23 1 [21,31,55] (by decide)
  have ZWo:= m.lowC 46 1 [47,44,42,38,14] (by decide)
  have ZXo:= m.bitC 35 0 (by decide)
  have ZYo:= m.lowC 7 0 [6,3,15,23,39] (by decide)
  have ZZo:= m.upC 33 1 [35,37,49] (by decide)
  have Zap:= m.upC 53 1 [55,37,21] (by decide)
  have Zbp:= m.pairC 11 0 35 0 (by decide)
  have Zcp:= m.lowC 13 0 [15,9,5,29,45] (by decide)
  have Zdp:= m.upC 39 0 [37,35,47] (by decide)
  have Zep:= m.upC 57 0 [56,49,41] (by decide)
  have Zfp:= m.pairC 25 0 32 1 (by decide)
  have Zgp:= m.upC 19 0 [17,27,3] (by decide)
  have Zhp:= m.upC 43 1 [47,35,59] (by decide)
  have Zip:= m.conC 9 (by decide)
  have Zjp:= m.pairC 50 0 52 0 (by decide)
  have Zkp:= m.lowC 25 0 [24,27,29,17,57] (by decide)
  have Zlp:= m.lowC 48 0 [49,50,52,32,16] (by decide)
  have Zmp:= m.bitC 41 5 (by decide)
  have Znp:= m.upC 0 1 [2,8] (by decide)
  have Zop:= m.upC 29 0 [28,25,13] (by decide)
  have Zpp:= m.upC 50 1 [51,54,18] (by decide)
  have Zqp:= m.bitC 50 1 (by decide)
  have Zrp:= m.upC 9 0 [13,25,41] (by decide)
  have Zsp:= m.sepC 35 (by decide)
  have Ztp:= m.sepC 55 (by decide)
  have Zup:= m.pairC 13 0 49 0 (by decide)
  have Zvp:= m.upC 15 0 [13,11,47] (by decide)
  have Zwp:= m.lowC 40 1 [41,42,44,32,8] (by decide)
  have Zxp:= m.lowC 60 0 [61,62,52,44,28] (by decide)
  have Zyp:= m.pairC 32 1 49 0 (by decide)
  have Zzp:= m.upC 21 1 [20,23,29] (by decide)
  have ZAp:= m.upC 45 1 [44,61,13] (by decide)
  have ZBp:= m.bitC 12 3 (by decide)
  have ZCp:= m.upC 1 1 [0,17,33] (by decide)
  have ZDp:= m.upC 29 1 [31,13,61] (by decide)
  have ZEp:= m.upC 51 0 [49,35,19] (by decide)
  have ZFp:= m.bitC 61 0 (by decide)
  have ZGp:= m.upC 10 0 [11,14,2] (by decide)
  have ZHp:= m.upC 36 1 [44,52] (by decide)
  have ZIp:= m.upC 56 0 [57,60] (by decide)
  have ZJp:= m.pairC 14 0 50 0 (by decide)
  have ZKp:= m.upC 16 1 [17,20,0] (by decide)
  have ZLp:= m.upC 42 0 [46,34,10] (by decide)
  have ZMp:= m.lowC 61 0 [60,63,53,45,29] (by decide)
  have ZNp:= m.pairC 35 0 55 0 (by decide)
  have ZOp:= m.upC 22 1 [20,18,54] (by decide)
  have ZPp:= m.upC 46 0 [47,42,14] (by decide)
  have ZQp:= m.bitC 20 4 (by decide)
  have ZRp:= m.upC 3 0 [1,11,19] (by decide)
  have ZSp:= m.upC 32 1 [36,40,0] (by decide)
  have ZTp:= m.upC 52 1 [60,36,20] (by decide)
  have ZUp:= m.pairC 7 0 47 0 (by decide)
  have ZVp:= m.lowC 11 0 [10,9,3,27,43] (by decide)
  have ZWp:= m.upC 38 0 [39,36,54] (by decide)
  have ZXp:= m.upC 56 1 [57,40] (by decide)
  have ZYp:= m.pairC 16 0 49 0 (by decide)
  have ZZp:= m.upC 18 0 [19,2,50] (by decide)
  have Zaq:= m.upC 43 0 [42,47,35] (by decide)
  have Zbq:= m.bitC 0 1 (by decide)
  have Zcq:= m.pairC 42 0 61 0 (by decide)
  have Zdq:= m.upC 24 0 [25,28,56] (by decide)
  have Zeq:= m.lowC 47 0 [46,45,43,39,15] (by decide)
  have Zfq:= m.bitC 35 4 (by decide)
  have Zgq:= m.upC 8 0 [9,10,0] (by decide)
  have Zhq:= m.upC 33 1 [41,49,1] (by decide)
  have Ziq:= m.lowC 53 1 [52,55,49,37,21] (by decide)
  have Zjq:= m.pairC 11 0 49 0 (by decide)
  have Zkq:= m.lowC 13 1 [12,15,9,5,45] (by decide)
  have Zlq:= m.upC 39 0 [35,55,7] (by decide)
  have Zmq:= m.upC 57 1 [56,59,49] (by decide)
  have Znq:= m.pairC 25 0 47 0 (by decide)
  have Zoq:= m.lowC 19 0 [18,17,27,3,51] (by decide)
  have Zpq:= m.upC 44 1 [46,36,12] (by decide)
  have Zqq:= m.bitC 3 0 (by decide)
  have Zrq:= m.pairC 52 1 55 0 (by decide)
  have Zsq:= m.lowC 25 0 [27,29,17,9,57] (by decide)
  have Ztq:= m.lowC 49 0 [48,51,53,57,17] (by decide)
  have Zuq:= m.bitC 42 4 (by decide)
  have Zvq:= m.upC 0 1 [8,32] (by decide)
  have Zwq:= m.upC 29 0 [25,13,61] (by decide)
  have Zxq:= m.lowC 50 1 [51,48,54,58,18] (by decide)
  have Zyq:= m.bitC 53 2 (by decide)
  have Zzq:= m.upC 9 1 [8,13,41] (by decide)
  have ZAq:= m.lowC 35 0 [34,39,43,51,3] (by decide)
  have ZBq:= m.lowC 55 0 [54,53,51,63,39] (by decide)
  have ZCq:= m.pairC 13 0 55 0 (by decide)
  have ZDq:= m.upC 15 1 [14,13,31] (by decide)
  have ZEq:= m.lowC 41 0 [40,43,45,57,9] (by decide)
  have ZFq:= m.upC 60 1 [62,56,44] (by decide)
  have ZGq:= m.pairC 32 1 52 1 (by decide)
  have ZHq:= m.upC 21 1 [20,29,5] (by decide)
  have ZIq:= m.upC 45 1 [47,61,13] (by decide)
  have ZJq:= m.bitC 18 1 (by decide)
  have ZKq:= m.upC 2 0 [0,6,18] (by decide)
  have ZLq:= m.upC 29 1 [21,13,61] (by decide)
  have ZMq:= m.upC 51 1 [50,59,35] (by decide)
  have ZNq:= m.bitC 61 4 (by decide)
  have ZOq:= m.lowC 10 0 [8,14,2,26,42] (by decide)
  have ZPq:= m.upC 37 0 [36,33,45] (by decide)
  have ZQq:= m.upC 56 0 [58,48] (by decide)
  have ZRq:= m.pairC 16 0 25 0 (by decide)
  have ZSq:= m.sepC 17 (by decide)
  have ZTq:= m.lowC 42 0 [43,40,46,58,10] (by decide)
  have ZUq:= m.lowC 61 1 [60,63,57,53,29] (by decide)
  have ZVq:= m.pairC 41 0 49 0 (by decide)
  have ZWq:= m.upC 23 0 [22,19,55] (by decide)
  have ZXq:= m.upC 46 1 [47,44,62] (by decide)
  have ZYq:= m.bitC 25 1 (by decide)
  have ZZq:= m.upC 3 0 [7,19,35] (by decide)
  have Zar:= m.upC 33 0 [35,41,49] (by decide)
  have Zbr:= m.upC 53 0 [55,61,37] (by decide)
  have Zcr:= m.pairC 7 0 61 0 (by decide)
  have Zdr:= m.upC 12 0 [13,14,44] (by decide)
  have Zer:= m.upC 38 1 [36,34,46] (by decide)
  have Zfr:= m.upC 56 1 [60,24] (by decide)
  have Zgr:= m.pairC 16 0 52 1 (by decide)
  have Zhr:= m.upC 18 1 [26,2,50] (by decide)
  have Zir:= m.upC 43 0 [41,47,11] (by decide)
  have Zjr:= m.bitC 0 3 (by decide)
  have Zkr:= m.pairC 47 0 52 1 (by decide)
  have Zlr:= m.upC 24 1 [25,8,56] (by decide)
  have Zmr:= m.upC 47 1 [46,45,43] (by decide)
  have Znr:= m.bitC 36 2 (by decide)
  have Zor:= m.upC 8 1 [10,0,40] (by decide)
  have Zpr:= m.upC 34 0 [35,38,50] (by decide)
  have Zqr:= m.upC 54 0 [55,50,38] (by decide)
  have Zrr:= m.pairC 11 0 55 0 (by decide)
  have Zsr:= m.upC 14 1 [15,10,46] (by decide)
  have Ztr:= m.upC 39 1 [35,47,55] (by decide)
  have Zur:= m.upC 57 1 [56,61,41] (by decide)
  have Zvr:= m.pairC 25 0 52 1 (by decide)
  have Zwr:= m.lowC 20 0 [21,22,16,28,4,52] (by decide)
  have Zxr:= m.upC 45 0 [44,47,61] (by decide)
  have Zyr:= m.bitC 6 4 (by decide)
  have Zzr:= m.lowC 25 1 [24,27,17,9,57] (by decide)
  have ZAr:= m.upC 49 1 [51,33,17] (by decide)
  have ZBr:= m.bitC 47 2 (by decide)
  have ZCr:= m.upC 1 0 [0,5,17] (by decide)
  have ZDr:= m.upC 29 1 [28,25,13] (by decide)
  have ZEr:= m.upC 51 0 [50,49,55] (by decide)
  have ZFr:= m.bitC 55 1 (by decide)
  have ZGr:= m.upC 9 1 [13,25,41] (by decide)
  have ZHr:= m.lowC 35 1 [34,33,39,43,51] (by decide)
  have ZIr:= m.lowC 55 0 [54,51,63,39,23] (by decide)
  have ZJr:= m.pairC 14 0 25 0 (by decide)
  have ZKr:= m.upC 15 1 [13,31,47] (by decide)
  have ZLr:= m.upC 41 1 [43,45,9] (by decide)
  have ZMr:= m.upC 61 0 [60,53,45] (by decide)
  have ZNr:= m.pairC 32 1 61 0 (by decide)
  have ZOr:= m.sepC 22 (by decide)
  have ZPr:= m.upC 45 1 [37,61,13] (by decide)
  have ZQr:= m.bitC 19 0 (by decide)
  have ZRr:= m.upC 2 1 [3,0,18] (by decide)
  have ZSr:= m.lowC 31 1 [30,29,27,15,63] (by decide)
  have ZTr:= m.lowC 51 1 [50,49,55,35,19] (by decide)
  have ZUr:= m.pairC 7 0 14 0 (by decide)
  have ZVr:= m.upC 10 1 [14,26,42] (by decide)
  have ZWr:= m.upC 37 1 [36,39,45] (by decide)
  have ZXr:= m.upC 56 0 [60,40] (by decide)
  have ZYr:= m.pairC 16 0 35 0 (by decide)
  have ZZr:= m.upC 17 0 [25,1,49] (by decide)
  have Zas:= m.lowC 42 1 [43,40,46,34,58] (by decide)
  have Zbs:= m.upC 62 1 [60,54,46] (by decide)
  have Zcs:= m.pairC 41 0 55 0 (by decide)
  have Zds:= m.lowC 23 0 [22,21,31,7,55] (by decide)
  have Zes:= m.upC 46 1 [44,62,14] (by decide)
  have Zfs:= m.bitC 25 5 (by decide)
  have Zgs:= m.lowC 5 1 [4,1,13,21,37] (by decide)
  have Zhs:= m.upC 33 0 [41,49,1] (by decide)
  have Zis:= m.lowC 53 0 [52,55,61,37,21] (by decide)
  have Zjs:= m.pairC 11 0 16 1 (by decide)
  have Zks:= m.upC 12 1 [13,14,44] (by decide)
  have Zls:= m.upC 38 1 [36,54,6] (by decide)
  have Zms:= m.sepC 57 (by decide)
  have Zns:= m.pairC 16 1 55 0 (by decide)
  have Zos:= m.upC 19 0 [18,17,3] (by decide)
  have Zps:= m.upC 43 1 [42,47,59] (by decide)
  have Zqs:= m.bitC 0 5 (by decide)
  have Zrs:= m.pairC 49 0 52 0 (by decide)
  have Zss:= m.upC 25 0 [27,29,9] (by decide)
  have Zts:= m.lowC 47 1 [46,45,39,63,15] (by decide)
  have Zus:= m.bitC 41 1 (by decide)
  have Zvs:= m.upC 9 0 [8,11,41] (by decide)
  have Zws:= m.upC 34 0 [38,42,50] (by decide)
  have Zxs:= m.upC 54 1 [55,50,62] (by decide)
  have Zys:= m.pairC 13 0 16 1 (by decide)
  have Zzs:= m.sepC 15 (by decide)
  have ZAs:= m.upC 40 0 [41,42,56] (by decide)
  have ZBs:= m.upC 58 0 [56,50,42] (by decide)
  have ZCs:= m.pairC 32 1 35 0 (by decide)
  have ZDs:= m.upC 20 1 [22,28] (by decide)
  have ZEs:= m.upC 45 0 [47,41,13] (by decide)
  have ZFs:= m.bitC 10 3 (by decide)
  have ZGs:= m.lowC 26 1 [27,24,30,18,58] (by decide)
  have ZHs:= m.sepC 50 (by decide)
  have ZIs:= m.bitC 48 0 (by decide)
  have ZJs:= m.pairC 31 0 42 0 (by decide)
  have ZKs:= m.pairC 42 0 62 0 (by decide)
  have ZLs:= m.upC 63 1 [62,55,31] (by decide)
  have ZMs:= m.upC 5 1 [1,13,37] (by decide)
  have ZNs:= m.upC 27 1 [26,31,59] (by decide)
  have ZOs:= m.upC 62 1 [60,54,30] (by decide)
  have ZPs:= m.upC 31 1 [30,27,23] (by decide)
  have ZQs:= m.bitC 59 2 (by decide)
  have ZRs:= m.upC 55 1 [53,51,39] (by decide)
  have ZSs:= m.upC 8 0 [10,0,24] (by decide)
  have ZTs:= m.upC 58 1 [59,56,50] (by decide)
  have ZUs:= m.upC 28 0 [29,30,20] (by decide)
  have ZVs:= m.upC 45 1 [47,37,13] (by decide)
  have ZWs:= m.bitC 26 4 (by decide)
  have ZXs:= m.upC 26 0 [24,30,10] (by decide)
  have ZYs:= m.upC 43 1 [41,59,11] (by decide)
  have ZZs:= m.lowC 12 1 [13,8,4,28,44] (by decide)
  have Zat:= m.upC 29 0 [28,13,61] (by decide)
  have Zbt:= m.bitC 5 2 (by decide)
  have Zct:= m.lowC 33 1 [32,37,41,49,1] (by decide)
  have Zdt:= m.upC 51 0 [49,59,19] (by decide)
  have Zet:= m.pairC 25 0 26 0 (by decide)
  have Zft:= m.upC 39 1 [38,35,55] (by decide)
  have Zgt:= m.upC 9 1 [11,1,41] (by decide)
  have Zht:= m.upC 27 0 [26,25,19] (by decide)
  have Zit:= m.upC 44 1 [45,40,36] (by decide)
  have Zjt:= m.upC 61 0 [63,53,45] (by decide)
  have Zkt:= m.bitC 12 2 (by decide)
  have Zlt:= m.upC 18 1 [19,26,2] (by decide)
  have Zmt:= m.upC 51 1 [49,59,19] (by decide)
  have Znt:= m.bitC 53 1 (by decide)
  have Zot:= m.upC 19 1 [18,17,51] (by decide)
  have Zpt:= m.upC 6 1 [2,22,38] (by decide)
  have Zqt:= m.upC 27 1 [25,31,19] (by decide)
  have Zrt:= m.upC 31 1 [29,27,15] (by decide)
  have Zst:= m.bitC 23 2 (by decide)
  have Ztt:= m.sepC 21 (by decide)
  have Zut:= m.upC 37 1 [36,45,5] (by decide)
  have Zvt:= m.upC 43 0 [41,35,59] (by decide)
  have Zwt:= m.upC 58 1 [56,50,26] (by decide)
  have Zxt:= m.upC 11 1 [9,15,3] (by decide)
  have Zyt:= m.upC 28 0 [30,20,60] (by decide)
  have Zzt:= m.bitC 29 1 (by decide)
  have ZAt:= m.lowC 2 1 [3,6,10,18,34] (by decide)
  have ZBt:= m.lowC 26 0 [27,24,30,10,58] (by decide)
  have ZCt:= m.upC 43 1 [35,59,11] (by decide)
  have ZDt:= m.lowC 59 1 [57,63,51,43,27] (by decide)
  have ZEt:= m.upC 29 0 [21,13,61] (by decide)
  have ZFt:= m.upC 47 0 [45,39,63] (by decide)
  have ZGt:= m.bitC 9 1 (by decide)
  have ZHt:= m.lowC 34 0 [35,32,38,42,2] (by decide)
  have ZIt:= m.bitC 36 3 (by decide)
  have ZJt:= m.upC 3 1 [1,11,19] (by decide)
  have ZKt:= m.upC 39 1 [37,47,55] (by decide)
  have ZLt:= m.upC 27 0 [26,19,59] (by decide)
  have ZMt:= m.upC 44 1 [46,36,60] (by decide)
  have ZNt:= m.upC 30 0 [28,26,14] (by decide)
  have ZOt:= m.bitC 17 4 (by decide)
  have ZPt:= m.upC 35 1 [34,39,3] (by decide)
  have ZQt:= m.upC 51 1 [59,35,19] (by decide)
  have ZRt:= m.bitC 46 1 (by decide)
  have ZSt:= m.upC 1 0 [0,3,17] (by decide)
  have ZTt:= m.lowC 19 1 [18,17,23,27,3] (by decide)
  have ZUt:= m.lowC 7 0 [6,5,3,23,39] (by decide)
  have ZVt:= m.upC 24 0 [26,28,56] (by decide)
  have ZWt:= m.upC 57 1 [56,49,41] (by decide)
  have ZXt:= m.lowC 10 1 [8,14,2,26,42] (by decide)
  have ZYt:= m.upC 27 1 [25,19,59] (by decide)
  have ZZt:= m.upC 45 1 [44,47,13] (by decide)
  have Zau:= m.upC 63 0 [61,59,47] (by decide)
  have Zbu:= m.upC 15 1 [13,11,47] (by decide)
  have Zcu:= m.lowC 31 1 [30,29,23,15,63] (by decide)
  have Zdu:= m.upC 2 0 [3,0,18] (by decide)
  have Zeu:= m.bitC 63 0 (by decide)
  have Zfu:= m.upC 21 0 [20,17,29] (by decide)
  have Zgu:= m.upC 56 0 [57,48] (by decide)
  have Zhu:= m.upC 25 1 [27,29,9] (by decide)
  have Ziu:= m.upC 59 0 [63,43,27] (by decide)
  have Zju:= m.lowC 11 1 [10,9,15,27,43] (by decide)
  have Zku:= m.bitC 1 3 (by decide)
  have Zlu:= m.lowC 17 0 [16,21,25,1,49] (by decide)
  have Zmu:= m.upC 33 1 [35,37,1] (by decide)
  have Znu:= m.upC 22 0 [23,20,54] (by decide)
  have Zou:= m.upC 26 1 [30,18,10] (by decide)
  have Zpu:= m.lowC 43 1 [42,41,35,59,11] (by decide)
  have Zqu:= m.upC 60 0 [56,44,28] (by decide)
  have Zru:= m.upC 13 1 [9,5,45] (by decide)
  have Zsu:= m.lowC 47 0 [46,45,39,63,15] (by decide)
  have Ztu:= m.upC 18 0 [19,26,50] (by decide)
  have Zuu:= m.lowC 34 1 [35,32,38,42,2] (by decide)
  have Zvu:= m.upC 51 1 [50,55,35] (by decide)
  have Zwu:= m.bitC 39 1 (by decide)
  have Zxu:= m.upC 3 1 [7,11,35] (by decide)
  have Zyu:= m.pairC 26 0 41 0 (by decide)
  have Zzu:= m.upC 39 1 [47,55,7] (by decide)
  have ZAu:= m.upC 57 0 [56,59,49] (by decide)
  have ZBu:= m.upC 27 0 [25,11,59] (by decide)
  have ZCu:= m.upC 30 1 [31,28,62] (by decide)
  have ZDu:= m.lowC 18 1 [16,22,26,2,50] (by decide)
  have ZEu:= m.lowC 35 1 [34,33,39,43,3] (by decide)
  have ZFu:= m.lowC 19 1 [18,23,27,3,51] (by decide)
  have ZGu:= m.upC 37 0 [36,53,5] (by decide)
  have ZHu:= m.upC 55 1 [54,53,39] (by decide)
  have ZIu:= m.lowC 7 1 [6,3,15,23,39] (by decide)
  have ZJu:= m.upC 58 0 [59,56,50] (by decide)
  have ZKu:= m.upC 27 1 [31,11,59] (by decide)
  have ZLu:= m.upC 45 1 [47,41,37] (by decide)
  have ZMu:= m.upC 15 1 [11,7,31] (by decide)
  have ZNu:= m.upC 33 0 [35,37,41] (by decide)
  have ZOu:= m.upC 38 0 [36,34,54] (by decide)
  have ZPu:= m.lowC 59 0 [58,57,51,43,27] (by decide)
  have ZQu:= m.upC 46 1 [47,44,14] (by decide)
  have ZRu:= m.upC 17 1 [19,25,49] (by decide)
  have ZSu:= m.upC 51 0 [50,59,35] (by decide)
  have ZTu:= m.bitC 34 1 (by decide)
  have ZUu:= m.pairC 19 0 42 0 (by decide)
  have ZVu:= m.upC 22 0 [20,30,6] (by decide)
  have ZWu:= m.upC 39 0 [37,47,7] (by decide)
  have ZXu:= m.upC 56 1 [58,48] (by decide)
  have ZYu:= m.upC 9 1 [8,11,41] (by decide)
  have ZZu:= m.lowC 26 1 [27,24,18,10,58] (by decide)
  have Zav:= m.upC 44 0 [46,36,60] (by decide)
  have Zbv:= m.lowC 13 1 [15,9,5,29,45] (by decide)
  have Zcv:= m.upC 47 1 [46,45,15] (by decide)
  have Zdv:= m.lowC 18 0 [19,16,22,2,50] (by decide)
  have Zev:= m.upC 35 0 [34,33,3] (by decide)
  have Zfv:= m.bitC 39 5 (by decide)
  have Zgv:= m.upC 10 0 [11,2,26] (by decide)
  have Zhv:= m.upC 27 1 [26,25,11] (by decide)
  have Ziv:= m.upC 30 1 [31,22,62] (by decide)
  have Zjv:= m.upC 49 0 [48,33,17] (by decide)
  have Zkv:= m.upC 19 0 [17,23,3] (by decide)
  have Zlv:= m.lowC 35 1 [33,39,43,51,3] (by decide)
  have Zmv:= m.upC 53 1 [55,49,37] (by decide)
  have Znv:= m.pairC 35 0 59 0 (by decide)
  have Zov:= m.upC 23 1 [19,31,7] (by decide)
  have Zpv:= m.upC 41 0 [40,45,9] (by decide)
  have Zqv:= m.upC 10 1 [11,8,26] (by decide)
  have Zrv:= m.upC 27 1 [26,19,11] (by decide)
  have Zsv:= m.upC 45 0 [47,37,13] (by decide)
  have Ztv:= m.upC 62 1 [54,46,30] (by decide)
  have Zuv:= m.upC 15 1 [14,13,47] (by decide)
  have Zvv:= m.upC 31 1 [30,27,15] (by decide)
  have Zwv:= m.upC 1 1 [0,5,9] (by decide)
  have Zxv:= m.bitC 59 3 (by decide)
  have Zyv:= m.lowC 55 1 [54,53,51,63,39] (by decide)
  have Zzv:= m.upC 58 1 [59,56,26] (by decide)
  have ZAv:= m.upC 28 0 [29,24,20] (by decide)
  have ZBv:= m.bitC 26 5 (by decide)
  have ZCv:= m.upC 21 1 [20,17,5] (by decide)
  have ZDv:= m.upC 38 1 [39,36,54] (by decide)
  have ZEv:= m.upC 26 0 [24,18,10] (by decide)
  have ZFv:= m.lowC 12 1 [14,8,4,28,44] (by decide)
  have ZGv:= m.lowC 3 0 [2,1,7,19,35] (by decide)
  have ZHv:= m.upC 22 1 [20,18,30] (by decide)
  have ZIv:= m.upC 39 1 [38,47,55] (by decide)
  have ZJv:= m.upC 9 1 [11,25,41] (by decide)
  have ZKv:= m.upC 27 0 [26,25,11] (by decide)
  have ZLv:= m.upC 44 1 [45,36,60] (by decide)
  have ZMv:= m.upC 14 1 [15,6,46] (by decide)
  have ZNv:= m.upC 18 1 [19,26,50] (by decide)
  have ZOv:= m.bitC 53 4 (by decide)
  have ZPv:= m.upC 19 1 [17,23,3] (by decide)
  have ZQv:= m.lowC 6 1 [7,4,2,22,38] (by decide)
  have ZRv:= m.upC 24 0 [25,26,56] (by decide)
  have ZSv:= m.upC 27 1 [25,31,11] (by decide)
  have ZTv:= m.lowC 45 0 [44,47,37,61,13] (by decide)
  have ZUv:= m.lowC 62 1 [63,60,54,46,30] (by decide)
  have ZVv:= m.upC 15 1 [14,7,47] (by decide)
  have ZWv:= m.upC 31 1 [29,23,15] (by decide)
  have ZXv:= m.bitC 23 4 (by decide)
  have ZYv:= m.lowC 55 1 [53,51,63,39,23] (by decide)
  have ZZv:= m.upC 8 1 [10,12,0] (by decide)
  have Zaw:= m.sepC 59 (by decide)
  have Zbw:= m.upC 11 1 [9,15,43] (by decide)
  have Zcw:= m.upC 28 0 [20,12,60] (by decide)
  have Zdw:= m.upC 17 0 [19,1,49] (by decide)
  have Zew:= m.bitC 29 3 (by decide)
  have Zfw:= m.sepC 3 (by decide)
  have Zgw:= m.upC 9 0 [13,1,25] (by decide)
  have Zhw:= m.lowC 26 0 [27,24,18,10,58] (by decide)
  have Ziw:= m.lowC 43 1 [42,41,47,35,59] (by decide)
  have Zjw:= m.lowC 13 0 [12,15,5,29,45] (by decide)
  have Zkw:= m.lowC 29 0 [28,31,25,21,13] (by decide)
  have Zlw:= m.bitC 9 3 (by decide)
  have Zmw:= m.upC 18 0 [19,22,26] (by decide)
  have Znw:= m.lowC 34 0 [32,38,42,50,2] (by decide)
  have Zow:= m.upC 51 1 [50,49,35] (by decide)
  have Zpw:= m.upC 3 1 [1,11,35] (by decide)
  have Zqw:= m.lowC 22 1 [23,18,30,6,54] (by decide)
  have Zrw:= m.upC 39 1 [37,55,7] (by decide)
  have Zsw:= m.upC 27 0 [26,11,59] (by decide)
  have Ztw:= m.upC 30 0 [26,22,14] (by decide)
  have Zuw:= m.lowC 18 1 [19,16,22,26,2] (by decide)
  have Zvw:= m.upC 35 1 [33,43,51] (by decide)
  have Zww:= m.lowC 51 1 [50,49,59,35,19] (by decide)
  have Zxw:= m.bitC 54 2 (by decide)
  have Zyw:= m.lowC 19 1 [18,17,23,27,51] (by decide)
  have Zzw:= m.upC 24 0 [26,8,56] (by decide)
  have ZAw:= m.upC 41 1 [40,33,9] (by decide)
  have ZBw:= m.sepC 11 (by decide)
  have ZCw:= m.upC 27 1 [25,11,59] (by decide)
  have ZDw:= m.lowC 63 0 [62,61,55,47,31] (by decide)
  have ZEw:= m.upC 21 0 [20,17,53] (by decide)
  have ZFw:= m.upC 43 0 [47,59,11] (by decide)
  have ZGw:= m.lowC 59 0 [58,57,63,51,43] (by decide)
  have ZHw:= m.lowC 11 1 [10,9,3,27,43] (by decide)
  have ZIw:= m.upC 28 1 [29,20,12] (by decide)
  have ZJw:= m.upC 17 1 [19,21,25] (by decide)
  have ZKw:= m.upC 51 0 [50,49,59] (by decide)
  have ZLw:= m.bitC 33 4 (by decide)
  have ZMw:= m.upC 22 0 [20,18,30] (by decide)
  have ZNw:= m.upC 39 0 [38,47,7] (by decide)
  have ZOw:= m.sepC 44 (by decide)
  have ZPw:= m.lowC 13 1 [12,15,9,5,29] (by decide)
  have ZQw:= m.bitC 10 4 (by decide)
  have ZRw:= m.lowC 34 1 [32,38,42,50,2] (by decide)
  have ZSw:= m.upC 51 1 [50,55,19] (by decide)
  have ZTw:= m.bitC 39 2 (by decide)
  have ZUw:= m.upC 3 1 [7,19,35] (by decide)
  have ZVw:= m.pairC 26 0 42 0 (by decide)
  have ZWw:= m.lowC 23 0 [22,21,19,31,55] (by decide)
  have ZXw:= m.upC 57 0 [56,59,41] (by decide)
  have ZYw:= m.upC 10 0 [11,8,26] (by decide)
  have ZZw:= m.upC 27 0 [19,11,59] (by decide)
  have Zax:= m.upC 61 1 [57,53,45] (by decide)
  have Zbx:= m.upC 30 1 [31,26,22] (by decide)
  have Zcx:= m.lowC 35 1 [34,33,39,51,3] (by decide)
  have Zdx:= m.lowC 53 0 [52,55,49,37,21] (by decide)
  have Zex:= m.lowC 1 0 [3,5,9,17,33] (by decide)
  have Zfx:= m.bitC 56 5 (by decide)
  have Zgx:= m.lowC 19 1 [17,23,27,3,51] (by decide)
  have Zhx:= m.upC 37 1 [36,39,33] (by decide)
  have Zix:= m.lowC 7 1 [5,3,15,23,39] (by decide)
  have Zjx:= m.upC 58 0 [59,56,26] (by decide)
  have Zkx:= m.upC 27 1 [19,11,59] (by decide)
  have Zlx:= m.upC 15 1 [11,31,47] (by decide)
  have Zmx:= m.bitC 26 0 (by decide)
  have Znx:= m.upC 9 0 [8,13,25] (by decide)
  have Zox:= m.lowC 25 1 [24,29,17,9,57] (by decide)
  have Zpx:= m.upC 43 1 [41,47,11] (by decide)
  have Zqx:= m.lowC 59 0 [58,63,51,43,27] (by decide)
  have Zrx:= m.upC 46 1 [47,38,62] (by decide)
  have Zsx:= m.upC 17 1 [19,1,49] (by decide)
  have Ztx:= m.upC 51 0 [50,59,19] (by decide)
  have Zux:= m.bitC 34 5 (by decide)
  have Zvx:= m.pairC 19 0 47 0 (by decide)
  have Zwx:= m.upC 22 0 [20,30,54] (by decide)
  have Zxx:= m.upC 56 1 [58,40] (by decide)
  have Zyx:= m.upC 44 0 [46,36,12] (by decide)
  have Zzx:= m.upC 18 1 [19,22,26] (by decide)
  have ZAx:= m.upC 35 0 [33,39,3] (by decide)
  have ZBx:= m.upC 51 1 [49,55,35] (by decide)
  have ZCx:= m.lowC 5 0 [4,1,13,21,37] (by decide)
  have ZDx:= m.upC 10 0 [8,14,26] (by decide)
  have ZEx:= m.upC 27 1 [26,25,59] (by decide)
  have ZFx:= m.upC 45 0 [47,41,37] (by decide)
  have ZGx:= m.upC 30 1 [31,14,62] (by decide)
  have ZHx:= m.upC 49 0 [53,33,17] (by decide)
  have ZIx:= m.bitC 20 1 (by decide)
  have ZJx:= m.upC 36 0 [37,38] (by decide)
  have ZKx:= m.upC 53 1 [55,49,21] (by decide)
  have ZLx:= m.upC 19 1 [18,17,23] (by decide)
  have ZMx:= m.upC 6 1 [7,14,22] (by decide)
  have ZNx:= m.upC 23 1 [19,31,55] (by decide)
  have ZOx:= m.upC 41 0 [45,33,9] (by decide)
  have ZPx:= m.upC 10 1 [11,14,26] (by decide)
  have ZQx:= m.upC 27 1 [26,19,59] (by decide)
  have ZRx:= m.upC 15 1 [14,11,31] (by decide)
  have ZSx:= m.upC 31 1 [30,23,15] (by decide)
  have ZTx:= m.upC 49 1 [48,33,17] (by decide)
  have ZUx:= m.bitC 59 4 (by decide)
  have ZVx:= m.upC 37 1 [36,33,5] (by decide)
  have ZWx:= m.upC 43 0 [41,47,59] (by decide)
  have ZXx:= m.upC 58 1 [56,62,50] (by decide)
  have ZYx:= m.upC 11 1 [10,9,15] (by decide)
  have ZZx:= m.upC 28 0 [29,20,60] (by decide)
  have Zay:= m.upC 17 0 [19,21,49] (by decide)
  have Zby:= m.bitC 28 2 (by decide)
  have Zcy:= m.upC 38 1 [39,36,6] (by decide)
  have Zdy:= m.lowC 26 0 [27,24,30,18,10] (by decide)
  have Zey:= m.upC 43 1 [47,35,11] (by decide)
  have Zfy:= m.lowC 59 1 [58,57,51,43,27] (by decide)
  have Zgy:= m.upC 51 0 [59,35,19] (by decide)
  have Zhy:= m.upC 3 1 [2,11,19] (by decide)
  have Ziy:= m.upC 56 1 [48,40] (by decide)
  have Zjy:= m.upC 27 0 [26,25,59] (by decide)
  have Zky:= m.upC 44 1 [45,36,12] (by decide)
  have Zly:= m.lowC 14 1 [15,12,10,6,46] (by decide)
  have Zmy:= m.lowC 47 1 [46,45,43,63,15] (by decide)
  have Zny:= m.upC 51 1 [55,59,19] (by decide)
  have Zoy:= m.bitC 45 3 (by decide)
  have Zpy:= m.upC 19 1 [17,3,51] (by decide)
  have Zqy:= m.upC 7 0 [5,23,39] (by decide)
  have Zry:= m.upC 27 1 [25,31,59] (by decide)
  have Zsy:= m.upC 45 1 [44,47,41] (by decide)
  have Zty:= m.lowC 49 1 [48,51,53,57,17] (by decide)
  have Zuy:= m.bitC 23 5 (by decide)
  have Zvy:= m.lowC 37 1 [39,33,45,53,5] (by decide)
  have Zwy:= m.upC 25 1 [24,29,17] (by decide)
  have Zxy:= m.upC 43 0 [41,59,11] (by decide)
  have Zyy:= m.upC 59 0 [58,63,43] (by decide)
  have Zzy:= m.upC 11 1 [15,3,43] (by decide)
  have ZAy:= m.lowC 28 0 [29,30,24,12,60] (by decide)
  have ZBy:= m.lowC 45 1 [44,41,37,61,13] (by decide)
  have ZCy:= m.upC 17 0 [21,25,49] (by decide)
  have ZDy:= m.upC 33 1 [35,37,41] (by decide)
  have ZEy:= m.bitC 29 4 (by decide)
  have ZFy:= m.upC 3 0 [2,7,11] (by decide)
  have ZGy:= m.upC 56 1 [57,58] (by decide)
  have ZHy:= m.upC 9 0 [13,1,41] (by decide)
  have ZIy:= m.lowC 26 0 [27,30,18,10,58] (by decide)
  have ZJy:= m.lowC 13 0 [12,9,5,29,45] (by decide)
  have ZKy:= m.bitC 10 0 (by decide)
  have ZLy:= m.upC 34 1 [35,38,50] (by decide)
  have ZMy:= m.upC 51 1 [50,49,19] (by decide)
  have ZNy:= m.upC 3 1 [1,19,35] (by decide)
  have ZOy:= m.pairC 25 0 59 0 (by decide)
  have ZPy:= m.upC 44 1 [40,36,12] (by decide)
  have ZQy:= m.upC 30 1 [31,28,26] (by decide)
  have ZRy:= m.sepC 48 (by decide)
  have ZSy:= m.upC 35 1 [39,43,3] (by decide)
  have ZTy:= m.upC 1 0 [0,9,17] (by decide)
  have ZUy:= m.lowC 19 1 [18,17,23,3,51] (by decide)
  have ZVy:= m.upC 54 1 [55,38,22] (by decide)
  have ZWy:= m.pairC 42 0 59 0 (by decide)
  have ZXy:= m.upC 11 0 [10,9,15] (by decide)
  have ZYy:= m.upC 27 1 [31,19,11] (by decide)
  have ZZy:= m.upC 15 1 [13,7,47] (by decide)
  have Zaz:= m.lowC 31 1 [29,27,23,15,63] (by decide)
  have Zbz:= m.lowC 49 1 [51,53,57,33,17] (by decide)
  have Zcz:= m.upC 21 0 [20,29,53] (by decide)
  have Zdz:= m.upC 9 0 [8,11,13] (by decide)
  have Zez:= m.upC 43 0 [35,59,11] (by decide)
  have Zfz:= m.lowC 59 0 [58,57,63,51,27] (by decide)
  have Zgz:= m.lowC 11 1 [9,15,3,27,43] (by decide)
  have Zhz:= m.lowC 46 0 [44,42,38,62,14] (by decide)
  have Ziz:= m.upC 17 1 [19,21,49] (by decide)
  have Zjz:= m.upC 3 0 [1,7,19] (by decide)
  have Zkz:= m.pairC 19 0 35 0 (by decide)
  have Zlz:= m.lowC 9 0 [8,13,1,25,41] (by decide)
  have Zmz:= m.upC 44 0 [45,46,36] (by decide)
  have Znz:= m.upC 18 0 [22,26,50] (by decide)
  have Zoz:= m.upC 51 1 [50,59,19] (by decide)
  have Zpz:= m.bitC 39 3 (by decide)
  have Zqz:= m.upC 3 1 [11,19,35] (by decide)
  have Zrz:= m.pairC 26 0 47 0 (by decide)
  have Zsz:= m.upC 57 0 [56,59,25] (by decide)
  have Ztz:= m.upC 27 1 [26,25,31] (by decide)
  have Zuz:= m.upC 61 1 [53,45,29] (by decide)
  have Zvz:= m.lowC 35 1 [34,33,43,51,3] (by decide)
  have Zwz:= m.bitC 48 5 (by decide)
  have Zxz:= m.upC 1 1 [0,3,9] (by decide)
  have Zyz:= m.bitC 59 0 (by decide)
  have Zzz:= m.upC 20 0 [22,28] (by decide)
  have ZAz:= m.sepC 8 (by decide)
  have ZBz:= m.upC 58 0 [56,50,26] (by decide)
  have ZCz:= m.lowC 27 1 [26,25,19,11,59] (by decide)
  have ZDz:= m.bitC 26 1 (by decide)
  have ZEz:= m.upC 21 1 [20,23,5] (by decide)
  have ZFz:= m.upC 38 0 [36,46,54] (by decide)
  have ZGz:= m.lowC 59 0 [57,63,51,43,27] (by decide)
  have ZHz:= m.upC 46 1 [47,38,14] (by decide)
  have ZIz:= m.bitC 5 0 (by decide)
  have ZJz:= m.lowC 33 1 [32,35,37,41,1] (by decide)
  have ZKz:= m.pairC 19 0 49 0 (by decide)
  have ZLz:= m.lowC 39 0 [38,37,35,55,7] (by decide)
  have ZMz:= m.upC 56 1 [58,24] (by decide)
  have ZNz:= m.upC 9 1 [11,13,25] (by decide)
  have ZOz:= m.lowC 26 1 [24,30,18,10,58] (by decide)
  have ZPz:= m.upC 44 0 [36,60,12] (by decide)
  have ZQz:= m.upC 14 0 [15,10,30] (by decide)
  have ZRz:= m.upC 47 1 [46,39,15] (by decide)
  have ZSz:= m.upC 18 1 [19,22,2] (by decide)
  have ZTz:= m.upC 51 1 [49,55,19] (by decide)
  have ZUz:= m.upC 5 1 [7,13,21] (by decide)
  have ZVz:= m.upC 23 1 [21,19,31] (by decide)
  have ZWz:= m.upC 40 1 [44,56,8] (by decide)
  have ZXz:= m.upC 10 0 [14,2,26] (by decide)
  have ZYz:= m.upC 27 1 [26,31,19] (by decide)
  have ZZz:= m.upC 31 1 [30,29,23] (by decide)
  have ZaA:= m.upC 36 0 [37,44] (by decide)
  have ZbA:= m.bitC 53 0 (by decide)
  have ZcA:= m.upC 19 1 [18,17,3] (by decide)
  have ZdA:= m.upC 10 1 [11,2,26] (by decide)
  have ZeA:= m.upC 27 1 [26,11,59] (by decide)
  have ZfA:= m.upC 15 1 [14,11,47] (by decide)
  have ZgA:= m.upC 31 1 [29,27,23] (by decide)
  have ZhA:= m.bitC 23 1 (by decide)
  have ZiA:= m.bitC 59 5 (by decide)
  have ZjA:= m.lowC 55 1 [54,53,63,39,23] (by decide)
  have ZkA:= m.upC 8 1 [9,12,0] (by decide)
  have ZlA:= m.upC 58 1 [56,62,26] (by decide)
  have ZmA:= m.upC 11 1 [10,15,43] (by decide)
  have ZnA:= m.upC 28 0 [30,20,12] (by decide)
  have ZoA:= m.bitC 29 0 (by decide)
  have ZpA:= m.pairC 11 0 59 0 (by decide)
  have ZqA:= m.lowC 26 0 [27,24,30,18,58] (by decide)
  have ZrA:= m.upC 43 1 [47,59,11] (by decide)
  have ZsA:= m.lowC 17 1 [16,21,25,1,49] (by decide)
  have ZtA:= m.upC 51 1 [50,49,55] (by decide)
  have ZuA:= m.upC 3 1 [2,19,35] (by decide)
  have ZvA:= m.upC 22 1 [20,30,54] (by decide)
  have ZwA:= m.upC 39 1 [37,35,55] (by decide)
  have ZxA:= m.upC 27 0 [26,19,11] (by decide)
  have ZyA:= m.upC 44 1 [46,40,36] (by decide)
  have ZzA:= m.lowC 14 1 [15,12,10,30,46] (by decide)
  have ZAA:= m.sepC 30 (by decide)
  have ZBA:= m.upC 35 1 [34,39,43] (by decide)
  have ZCA:= m.upC 51 1 [55,35,19] (by decide)
  have ZDA:= m.bitC 46 0 (by decide)
  have ZEA:= m.upC 1 0 [0,3,9] (by decide)
  have ZFA:= m.bitC 54 0 (by decide)
  have ZGA:= m.upC 19 1 [27,3,51] (by decide)
  have ZHA:= m.upC 37 0 [36,39,53] (by decide)
  have ZIA:= m.upC 7 0 [15,23,39] (by decide)
  have ZJA:= m.lowC 10 1 [11,8,14,26,42] (by decide)
  have ZKA:= m.upC 27 1 [25,19,11] (by decide)
  have ZLA:= m.lowC 62 1 [60,58,54,46,30] (by decide)
  have ZMA:= m.upC 15 1 [13,11,31] (by decide)
  have ZNA:= m.lowC 49 1 [48,51,53,33,17] (by decide)
  have ZOA:= m.sepC 38 (by decide)
  have ZPA:= m.upC 8 1 [12,0,40] (by decide)
  have ZQA:= m.upC 25 1 [27,29,17] (by decide)
  have ZRA:= m.upC 43 0 [47,35,59] (by decide)
  have ZSA:= m.upC 59 0 [63,51,43] (by decide)
  have ZTA:= m.lowC 11 1 [10,9,15,3,27] (by decide)
  have ZUA:= m.upC 28 1 [29,30,20] (by decide)
  have ZVA:= m.upC 3 0 [2,7,19] (by decide)
  have ZWA:= m.upC 22 0 [23,20,30] (by decide)
  have ZXA:= m.upC 26 1 [27,30,18] (by decide)
  have ZYA:= m.lowC 43 1 [42,41,47,59,11] (by decide)
  have ZZA:= m.bitC 10 1 (by decide)
  have ZaB:= m.upC 18 0 [19,26,2] (by decide)
  have ZbB:= m.lowC 34 1 [35,32,38,42,50] (by decide)
  have ZcB:= m.bitC 39 0 (by decide)
  have ZdB:= m.upC 3 1 [7,11,19] (by decide)
  have ZeB:= m.pairC 26 0 35 0 (by decide)
  have ZfB:= m.upC 39 1 [35,55,7] (by decide)
  have ZgB:= m.upC 57 0 [56,59,61] (by decide)
  have ZhB:= m.upC 27 0 [25,19,59] (by decide)
  have ZiB:= m.upC 30 1 [31,28,14] (by decide)
  have ZjB:= m.lowC 18 1 [19,16,26,2,50] (by decide)
  have ZkB:= m.lowC 19 1 [18,17,27,3,51] (by decide)
  have ZlB:= m.upC 55 1 [54,53,51] (by decide)
  have ZmB:= m.lowC 7 1 [6,5,15,23,39] (by decide)
  have ZnB:= m.sepC 58 (by decide)
  have ZoB:= m.upC 11 0 [10,15,3] (by decide)
  have ZpB:= m.upC 27 1 [31,19,59] (by decide)
  have ZqB:= m.upC 2 0 [0,10,34] (by decide)
  have ZrB:= m.upC 21 0 [20,5,53] (by decide)
  have ZsB:= m.upC 38 0 [36,34,46] (by decide)
  have ZtB:= m.upC 43 1 [41,47,35] (by decide)
  have ZuB:= m.lowC 59 0 [58,57,63,43,27] (by decide)
  have ZvB:= m.upC 28 1 [30,20,12] (by decide)
  have ZwB:= m.upC 17 1 [19,25,1] (by decide)
  have ZxB:= m.upC 33 1 [35,49,1] (by decide)
  have ZyB:= m.bitC 34 0 (by decide)
  have ZzB:= m.pairC 19 0 41 0 (by decide)
  have ZAB:= m.upC 39 0 [37,35,7] (by decide)
  have ZBB:= m.upC 56 1 [58,60] (by decide)
  have ZCB:= m.upC 9 1 [8,11,25] (by decide)
  have ZDB:= m.lowC 13 1 [12,9,5,29,45] (by decide)
  have ZEB:= m.upC 18 0 [26,2,50] (by decide)
  have ZFB:= m.upC 35 0 [34,33,39] (by decide)
  have ZGB:= m.upC 51 1 [50,35,19] (by decide)
  have ZHB:= m.bitC 39 4 (by decide)
  have ZIB:= m.lowC 3 1 [2,1,7,11,19] (by decide)
  have ZJB:= m.pairC 26 0 50 0 (by decide)
  have ZKB:= m.upC 23 1 [22,19,31] (by decide)
  have ZLB:= m.upC 40 0 [44,56,8] (by decide)
  have ZMB:= m.upC 10 0 [11,14,26] (by decide)
  have ZNB:= m.upC 27 1 [26,25,19] (by decide)
  have ZOB:= m.upC 45 0 [44,47,13] (by decide)
  have ZPB:= m.upC 30 1 [31,22,14] (by decide)
  have ZQB:= m.upC 49 0 [48,53,33] (by decide)
  have ZRB:= m.upC 19 0 [18,23,3] (by decide)
  have ZSB:= m.lowC 35 1 [34,39,43,51,3] (by decide)
  have ZTB:= m.upC 1 1 [0,3,17] (by decide)
  have ZUB:= m.bitC 59 1 (by decide)
  have ZVB:= m.upC 58 1 [59,56,62] (by decide)
  have ZWB:= m.sepC 28 (by decide)
  have ZXB:= m.bitC 26 3 (by decide)
  have ZYB:= m.upC 2 1 [3,0,34] (by decide)
  have ZZB:= m.pairC 11 0 26 0 (by decide)
  have ZaC:= m.upC 43 1 [41,35,11] (by decide)
  have ZbC:= m.lowC 12 1 [13,14,4,28,44] (by decide)
  have ZcC:= m.bitC 5 1 (by decide)
  have ZdC:= m.upC 51 0 [49,59,35] (by decide)
  have ZeC:= m.pairC 19 0 50 0 (by decide)
  have ZfC:= m.upC 22 1 [23,20,30] (by decide)
  have ZgC:= m.upC 9 1 [11,1,25] (by decide)
  have ZhC:= m.sepC 27 (by decide)
  have ZiC:= m.upC 14 0 [12,10,30] (by decide)
  have ZjC:= m.upC 47 1 [45,43,39] (by decide)
  have ZkC:= m.upC 18 1 [19,22,50] (by decide)
  have ZlC:= m.upC 5 1 [7,13,37] (by decide)
  have ZmC:= m.lowC 10 0 [11,8,14,2,42] (by decide)
  have ZnC:= m.upC 27 1 [26,31,11] (by decide)
  have ZoC:= m.upC 15 1 [14,13,11] (by decide)
  have ZpC:= m.upC 31 1 [30,29,15] (by decide)
  have ZqC:= m.bitC 20 3 (by decide)
  have ZrC:= m.upC 36 0 [38,44] (by decide)
  refine ⟨?_,?_⟩
  · intro h20 h76 h91 h92 h96 h123 h124 h127
    have u20:= posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
    have u76:= negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
    have u91:= posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
    have u92:= negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
    have u96:= posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
    have u123:= negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
    have u124:= posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
    have u127:= posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
    have u1:= Zaa
    have u65:= Zba
    have u84:= (R u20 Zca 20)
    have u21:= Zda
    have u85:= Zea
    have u27:= (R u91 Zfa 91)
    have u95:= (R u127 (R u91 (R u96 Zga 96) 91) 127)
    have u32:= (R u96 Zha 96)
    have u37:= Zia
    have u101:= Zja
    have u57:= Zka
    have u121:= Zla
    have u63:= (R u127 Zma 127)
    have u128:= (R u96 (R u124 (R u127 Zna 127) 124) 96)
    have u5:= Zoa
    have u69:= Zpa
    have good : Claims4 f s2755201 := ⟨⟨⟨⟨⟨(R u1 Zqa 1),(R (R (R (R u91 Zra 91) u92 92) u95 95) u123 123),Zsa,Zta⟩,⟨Zua,Zva,Zwa,Zxa⟩,⟨Zya,(R u57 Zza 57),(R (R (R u124 ZAa 124) u123 123) u128 128),ZBa⟩,⟨(R u85 ZCa 85),ZDa,ZEa,(R u1 Zqa 1)⟩⟩,⟨⟨(R u1 ZFa 1),ZGa,ZHa,ZIa⟩,⟨ZJa,(R (R u37 ZKa 37) u5 5),ZLa,ZMa⟩,⟨(R u96 ZNa 96),ZOa,ZPa,ZQa⟩,⟨(R u21 ZRa 21),ZSa,ZTa,(R u1 Zqa 1)⟩⟩,⟨⟨(R u65 ZUa 65),(R (R (R (R u96 ZVa 96) u95 95) u92 92) u128 128),(R u21 (R u37 ZWa 37) 21),ZXa⟩,⟨(R u91 ZYa 91),(R u101 ZZa 101),(R u57 Zab 57),Zbb⟩,⟨Zcb,(R Zdb u123 123),(R (R (R u127 Zeb 127) u128 128) u123 123),Zfb⟩,⟨(R u96 Zgb 96),(R u127 Zhb 127),Zib,(R u1 Zqa 1)⟩⟩,⟨⟨(R Zjb u5 5),Zkb,Zlb,(R Zmb u76 76)⟩,⟨Znb,Zob,(R u57 Zpb 57),Zqb⟩,⟨(R u20 Zrb 20),(R u124 Zsb 124),Ztb,Zub⟩,⟨Zvb,(R Zwb u128 128),Zxb,(R u1 Zqa 1)⟩⟩⟩,⟨⟨⟨(R u65 Zyb 65),(R u85 Zzb 85),ZAb,ZBb⟩,⟨ZCb,ZDb,(R u127 ZEb 127),ZFb⟩,⟨ZGb,(R u121 ZHb 121),ZIb,ZJb⟩,⟨(R u21 ZKb 21),ZLb,ZMb,(R u1 Zqa 1)⟩⟩,⟨⟨(R u65 ZNb 65),(R u96 ZOb 96),(R u20 ZPb 20),ZQb⟩,⟨ZRb,(R u101 ZSb 101),(R ZTb u128 128),ZUb⟩,⟨(R u1 (R u21 ZVb 21) 1),ZWb,ZXb,ZYb⟩,⟨(R u85 ZZb 85),Zac,Zbc,(R u1 Zqa 1)⟩⟩,⟨⟨(R u65 Zcc 65),(R u1 (R u37 Zdc 37) 1),(R u85 (R u101 Zec 101) 85),Zfc⟩,⟨Zgc,(R u101 Zhc 101),(R u57 Zic 57),Zjc⟩,⟨(R Zkc u84 84),Zlc,Zmc,Znc⟩,⟨(R u96 Zoc 96),Zpc,Zqc,(R u1 Zqa 1)⟩⟩,⟨⟨Zrc,Zsc,Ztc,(R Zuc u76 76)⟩,⟨Zvc,Zwc,(R u57 Zxc 57),Zyc⟩,⟨(R u20 Zzc 20),(R ZAc u76 76),ZBc,ZCc⟩,⟨ZDc,(R u121 ZEc 121),ZFc,(R u1 Zqa 1)⟩⟩⟩,⟨⟨⟨(R u65 ZGc 65),ZHc,ZIc,ZJc⟩,⟨ZKc,ZLc,ZMc,ZNc⟩,⟨ZOc,ZPc,(R u121 (R u127 ZQc 127) 121),ZRc⟩,⟨(R u85 ZSc 85),ZTc,ZUc,(R u1 Zqa 1)⟩⟩,⟨⟨ZVc,ZWc,(R u20 ZXc 20),ZYc⟩,⟨ZZc,(R (R u101 Zad 101) u69 69),(R u57 Zbd 57),Zcd⟩,⟨(R u65 (R u85 Zdd 85) 65),Zed,Zfd,Zgd⟩,⟨(R u85 Zhd 85),Zid,Zjd,(R u1 Zqa 1)⟩⟩,⟨⟨Zkd,(R u65 (R u101 Zld 101) 65),Zmd,Znd⟩,⟨Zod,(R u37 Zpd 37),(R u121 Zqd 121),Zrd⟩,⟨(R Zsd u27 27),Ztd,Zud,Zvd⟩,⟨(R u57 Zwd 57),Zxd,Zyd,(R u1 Zqa 1)⟩⟩,⟨⟨(R u1 Zzd 1),ZAd,ZBd,(R ZCd u76 76)⟩,⟨ZDd,ZEd,(R u124 (R u121 ZFd 121) 124),ZGd⟩,⟨(R u20 ZHd 20),ZId,ZJd,ZKd⟩,⟨(R ZLd u92 92),ZMd,ZNd,(R u1 Zqa 1)⟩⟩⟩,⟨⟨⟨(R (R u65 ZOd 65) u69 69),(R u96 ZPd 96),(R ZQd u123 123),ZRd⟩,⟨ZSd,ZTd,ZUd,ZVd⟩,⟨(R u96 ZWd 96),ZXd,(R u121 (R u127 ZYd 127) 121),ZZd⟩,⟨(R u85 Zae 85),Zbe,Zce,(R u1 Zqa 1)⟩⟩,⟨⟨(R u1 Zde 1),Zee,(R u124 Zfe 124),Zge⟩,⟨(R u91 Zhe 91),(R u37 Zie 37),(R u57 Zje 57),Zke⟩,⟨(R u20 Zle 20),Zme,(R Zne u128 128),Zoe⟩,⟨(R u20 Zpe 20),(R u127 Zqe 127),Zre,(R u1 Zqa 1)⟩⟩,⟨⟨(R u20 Zse 20),Zte,Zue,(R Zve u76 76)⟩,⟨(R Zwe u5 5),(R u101 Zxe 101),(R u121 Zye 121),Zze⟩,⟨(R ZAe u84 84),ZBe,ZCe,ZDe⟩,⟨(R u121 (R u91 ZEe 91) 121),ZFe,ZGe,(R u1 Zqa 1)⟩⟩,⟨⟨ZHe,ZIe,ZJe,(R ZKe u76 76)⟩,⟨ZLe,ZMe,(R u121 ZNe 121),ZOe⟩,⟨(R u85 ZPe 85),ZQe,ZRe,(R u1 Zqa 1)⟩,⟨(R ZSe u92 92),ZTe,ZUe,(R u1 Zqa 1)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 ZVe 1),(R (R (R (R u91 ZWe 91) u92 92) u95 95) u123 123),ZXe,ZYe⟩,⟨ZZe,Zaf,Zbf,Zcf⟩,⟨Zdf,(R u57 Zef 57),(R (R (R (R u124 Zff 124) u123 123) u128 128) u92 92),Zgf⟩,⟨(R (R u85 Zhf 85) u69 69),Zif,Zjf,(R u1 Zqa 1)⟩⟩,⟨⟨(R u1 Zkf 1),Zlf,(R u20 Zmf 20),Znf⟩,⟨(R Zof u76 76),(R u101 Zpf 101),Zqf,Zrf⟩,⟨(R Zsf u76 76),Ztf,Zuf,Zvf⟩,⟨(R u21 Zwf 21),Zxf,Zyf,(R u1 Zqa 1)⟩⟩,⟨⟨(R u65 Zzf 65),(R u1 (R u37 ZAf 37) 1),(R u21 (R u37 ZBf 37) 21),ZCf⟩,⟨(R ZDf u76 76),(R u101 ZEf 101),(R u57 ZFf 57),ZGf⟩,⟨ZHf,(R ZIf u123 123),(R (R (R (R u127 ZJf 127) u128 128) u123 123) u95 95),ZKf⟩,⟨(R u96 ZLf 96),(R u127 ZMf 127),ZNf,(R u1 Zqa 1)⟩⟩,⟨⟨ZOf,ZPf,ZQf,(R ZRf u76 76)⟩,⟨ZSf,ZTf,(R u57 ZUf 57),ZVf⟩,⟨(R u20 ZWf 20),(R u124 ZXf 124),ZYf,ZZf⟩,⟨Zag,(R Zbg u128 128),Zcg,(R u1 Zqa 1)⟩⟩⟩,⟨⟨⟨(R u65 Zdg 65),(R Zeg u95 95),Zfg,Zgg⟩,⟨Zhg,Zig,(R u127 Zjg 127),Zkg⟩,⟨Zlg,(R u121 Zmg 121),(R u57 Zng 57),Zog⟩,⟨(R u21 Zpg 21),Zqg,Zrg,(R u1 Zqa 1)⟩⟩,⟨⟨(R u65 Zsg 65),(R u96 Ztg 96),Zug,Zvg⟩,⟨Zwg,(R u101 Zxg 101),(R Zyg u128 128),Zzg⟩,⟨(R u1 (R u21 ZAg 21) 1),ZBg,ZCg,ZDg⟩,⟨(R u85 ZEg 85),ZFg,ZGg,(R u1 Zqa 1)⟩⟩,⟨⟨(R u20 ZHg 20),(R u65 (R u101 ZIg 101) 65),(R u85 (R u101 ZJg 101) 85),ZKg⟩,⟨ZLg,(R u37 ZMg 37),(R u121 ZNg 121),ZOg⟩,⟨ZPg,ZQg,ZRg,ZSg⟩,⟨(R ZTg u84 84),ZUg,ZVg,(R u1 Zqa 1)⟩⟩,⟨⟨ZWg,ZXg,ZYg,(R ZZg u76 76)⟩,⟨Zah,Zbh,(R u57 Zch 57),Zdh⟩,⟨(R u20 Zeh 20),(R u37 Zfh 37),Zgh,Zhh⟩,⟨Zih,Zjh,Zkh,(R u1 Zqa 1)⟩⟩⟩,⟨⟨⟨(R u65 Zlh 65),Zmh,Znh,Zoh⟩,⟨Zph,Zqh,Zrh,Zsh⟩,⟨Zth,Zuh,(R u121 Zvh 121),Zwh⟩,⟨(R u85 Zxh 85),Zyh,Zzh,(R u1 Zqa 1)⟩⟩,⟨⟨(R u1 ZAh 1),ZBh,(R u124 ZCh 124),ZDh⟩,⟨ZEh,(R u37 ZFh 37),(R u57 ZGh 57),ZHh⟩,⟨(R u65 (R u85 ZIh 85) 65),ZJh,ZKh,ZLh⟩,⟨ZMh,ZNh,ZOh,(R u1 Zqa 1)⟩⟩,⟨⟨(R u20 ZPh 20),ZQh,ZRh,ZSh⟩,⟨ZTh,(R u101 ZUh 101),(R u121 ZVh 121),ZWh⟩,⟨(R u91 ZXh 91),ZYh,ZZh,Zai⟩,⟨(R u121 (R u91 Zbi 91) 121),Zci,Zdi,(R u1 Zqa 1)⟩⟩,⟨⟨(R u65 Zei 65),Zfi,Zgi,(R Zhi u76 76)⟩,⟨Zii,Zji,(R u124 (R u121 Zki 121) 124),Zli⟩,⟨(R u20 Zmi 20),Zni,Zoi,Zpi⟩,⟨(R Zqi u92 92),Zri,Zsi,(R u1 Zqa 1)⟩⟩⟩,⟨⟨⟨(R u1 Zti 1),(R u96 Zui 96),(R Zvi u123 123),Zwi⟩,⟨Zxi,Zyi,Zzi,ZAi⟩,⟨(R u96 ZBi 96),ZCi,ZDi,ZEi⟩,⟨(R u85 ZFi 85),ZGi,ZHi,(R u1 Zqa 1)⟩⟩,⟨⟨(R u1 ZIi 1),(R (R (R u96 ZJi 96) u95 95) u92 92),(R u124 ZKi 124),(R ZLi u76 76)⟩,⟨(R u91 ZMi 91),(R u37 ZNi 37),(R u57 ZOi 57),ZPi⟩,⟨(R u20 ZQi 20),ZRi,(R ZSi u128 128),ZTi⟩,⟨(R u20 ZUi 20),(R u127 ZVi 127),ZWi,(R u1 Zqa 1)⟩⟩,⟨⟨ZXi,ZYi,ZZi,(R Zaj u76 76)⟩,⟨Zbj,(R u101 Zcj 101),(R u121 Zdj 121),Zej⟩,⟨(R u20 Zfj 20),Zgj,Zhj,Zij⟩,⟨(R u121 (R u91 Zjj 91) 121),Zkj,Zlj,(R u1 Zqa 1)⟩⟩,⟨⟨Zmj,Znj,(R Zoj u63 63),Zpj⟩,⟨(R Zqj u95 95),Zrj,(R u121 Zsj 121),Ztj⟩,⟨(R u85 Zuj 85),Zvj,Zwj,(R u1 Zqa 1)⟩,⟨(R u91 Zxj 91),Zyj,Zzj,(R u1 Zqa 1)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 ZAj 1),(R u20 ZBj 20),ZCj,ZDj⟩,⟨ZEj,ZFj,(R u127 ZGj 127),ZHj⟩,⟨ZIj,(R u57 ZJj 57),(R (R (R (R u124 ZKj 124) u123 123) u128 128) u92 92),ZLj⟩,⟨(R u21 ZMj 21),ZNj,ZOj,(R u1 Zqa 1)⟩⟩,⟨⟨(R u65 ZPj 65),(R u96 ZQj 96),ZRj,ZSj⟩,⟨(R ZTj u76 76),(R u101 ZUj 101),ZVj,ZWj⟩,⟨ZXj,ZYj,ZZj,Zak⟩,⟨(R u21 Zbk 21),Zck,Zdk,(R u1 Zqa 1)⟩⟩,⟨⟨(R u65 Zek 65),(R u1 (R u37 Zfk 37) 1),(R u21 (R u37 Zgk 37) 21),Zhk⟩,⟨Zik,(R u101 Zjk 101),(R u57 Zkk 57),Zlk⟩,⟨(R Zmk u84 84),(R Znk u123 123),(R (R (R (R u127 Zok 127) u128 128) u123 123) u95 95),Zpk⟩,⟨(R u96 Zqk 96),(R u127 Zrk 127),Zsk,(R u1 Zqa 1)⟩⟩,⟨⟨(R Ztk u69 69),Zuk,Zvk,(R Zwk u76 76)⟩,⟨Zxk,Zyk,(R u57 Zzk 57),ZAk⟩,⟨(R u20 ZBk 20),(R u124 ZCk 124),ZDk,ZEk⟩,⟨ZFk,(R u57 ZGk 57),ZHk,(R u1 Zqa 1)⟩⟩⟩,⟨⟨⟨(R u65 ZIk 65),ZJk,ZKk,ZLk⟩,⟨ZMk,ZNk,ZOk,ZPk⟩,⟨ZQk,(R u121 ZRk 121),(R u57 ZSk 57),ZTk⟩,⟨(R u85 ZUk 85),ZVk,ZWk,(R u1 Zqa 1)⟩⟩,⟨⟨(R u65 ZXk 65),(R u96 ZYk 96),(R u20 ZZk 20),Zal⟩,⟨Zbl,(R u101 Zcl 101),(R u57 Zdl 57),Zel⟩,⟨(R u1 (R u21 Zfl 21) 1),Zgl,Zhl,Zil⟩,⟨(R u85 Zjl 85),Zkl,Zll,(R u1 Zqa 1)⟩⟩,⟨⟨Zml,(R u65 (R u101 Znl 101) 65),(R u85 (R u101 Zol 101) 85),Zpl⟩,⟨Zql,(R u37 Zrl 37),(R u121 Zsl 121),Ztl⟩,⟨(R u20 Zul 20),Zvl,Zwl,Zxl⟩,⟨Zyl,Zzl,ZAl,(R u1 Zqa 1)⟩⟩,⟨⟨ZBl,ZCl,ZDl,(R ZEl u76 76)⟩,⟨ZFl,ZGl,(R u124 (R u121 ZHl 121) 124),ZIl⟩,⟨(R u20 ZJl 20),(R u101 ZKl 101),ZLl,ZMl⟩,⟨ZNl,ZOl,ZPl,(R u1 Zqa 1)⟩⟩⟩,⟨⟨⟨(R u65 ZQl 65),ZRl,(R ZSl u123 123),ZTl⟩,⟨ZUl,ZVl,ZWl,ZXl⟩,⟨ZYl,ZZl,(R u121 Zam 121),Zbm⟩,⟨(R u85 Zcm 85),Zdm,Zem,(R u1 Zqa 1)⟩⟩,⟨⟨(R u1 Zfm 1),Zgm,(R u124 Zhm 124),Zim⟩,⟨(R Zjm u27 27),(R u37 Zkm 37),(R u57 Zlm 57),Zmm⟩,⟨(R u65 (R u85 Znm 85) 65),Zom,(R Zpm u128 128),Zqm⟩,⟨(R u20 Zrm 20),Zsm,Ztm,(R u1 Zqa 1)⟩⟩,⟨⟨Zum,Zvm,Zwm,Zxm⟩,⟨Zym,(R u101 Zzm 101),(R u121 ZAm 121),ZBm⟩,⟨(R u91 ZCm 91),ZDm,ZEm,ZFm⟩,⟨(R u121 ZGm 121),ZHm,ZIm,(R u1 Zqa 1)⟩⟩,⟨⟨(R u65 ZJm 65),ZKm,ZLm,(R ZMm u76 76)⟩,⟨ZNm,ZOm,(R u121 ZPm 121),ZQm⟩,⟨(R u21 ZRm 21),ZSm,ZTm,ZUm⟩,⟨(R ZVm u92 92),ZWm,ZXm,(R u1 Zqa 1)⟩⟩⟩,⟨⟨⟨(R u1 ZYm 1),(R u96 ZZm 96),Zan,Zbn⟩,⟨Zcn,Zdn,Zen,Zfn⟩,⟨(R u96 Zgn 96),Zhn,Zin,Zjn⟩,⟨Zkn,Zln,Zmn,(R u1 Zqa 1)⟩⟩,⟨⟨(R u65 Znn 65),(R (R (R (R u96 Zon 96) u95 95) u92 92) u128 128),(R u124 Zpn 124),Zqn⟩,⟨(R u91 Zrn 91),(R u37 Zsn 37),(R u57 Ztn 57),Zun⟩,⟨(R u20 Zvn 20),Zwn,(R Zxn u128 128),Zyn⟩,⟨(R u20 Zzn 20),(R u127 ZAn 127),ZBn,(R u1 Zqa 1)⟩⟩,⟨⟨(R ZCn u5 5),ZDn,ZEn,(R ZFn u76 76)⟩,⟨ZGn,(R u101 ZHn 101),(R (R u121 ZIn 121) u123 123),ZJn⟩,⟨(R u20 ZKn 20),(R u124 ZLn 124),ZMn,ZNn⟩,⟨ZOn,(R ZPn u128 128),ZQn,(R u1 Zqa 1)⟩⟩,⟨⟨ZRn,ZSn,(R ZTn u63 63),ZUn⟩,⟨(R ZVn u95 95),ZWn,(R u121 ZXn 121),ZYn⟩,⟨(R u85 ZZn 85),Zao,Zbo,(R u1 Zqa 1)⟩,⟨(R (R (R u91 Zco 91) u92 92) u95 95),Zdo,Zeo,(R u1 Zqa 1)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Zfo 1) u5 5),(R u85 Zgo 85),Zho,Zio⟩,⟨Zjo,Zko,(R u127 Zlo 127),Zmo⟩,⟨Zno,(R u57 Zoo 57),(R (R (R (R u124 Zpo 124) u123 123) u128 128) u92 92),Zqo⟩,⟨(R u21 Zro 21),Zso,Zto,(R u1 Zqa 1)⟩⟩,⟨⟨(R u65 Zuo 65),(R u96 Zvo 96),(R u20 Zwo 20),Zxo⟩,⟨(R Zyo u76 76),(R u101 Zzo 101),ZAo,ZBo⟩,⟨(R u1 (R u21 ZCo 21) 1),ZDo,ZEo,ZFo⟩,⟨(R u21 ZGo 21),ZHo,ZIo,(R u1 Zqa 1)⟩⟩,⟨⟨(R u65 ZJo 65),(R u1 (R u37 ZKo 37) 1),(R u21 (R u37 ZLo 37) 21),ZMo⟩,⟨ZNo,(R u101 ZOo 101),(R u57 ZPo 57),ZQo⟩,⟨(R ZRo u84 84),ZSo,(R (R (R (R u127 ZTo 127) u128 128) u123 123) u95 95),ZUo⟩,⟨(R u96 ZVo 96),ZWo,ZXo,(R u1 Zqa 1)⟩⟩,⟨⟨ZYo,ZZo,Zap,(R Zbp u76 76)⟩,⟨Zcp,Zdp,(R u57 Zep 57),Zfp⟩,⟨(R u20 Zgp 20),(R u124 Zhp 124),Zip,Zjp⟩,⟨Zkp,Zlp,Zmp,(R u1 Zqa 1)⟩⟩⟩,⟨⟨⟨(R u65 Znp 65),Zop,Zpp,Zqp⟩,⟨Zrp,Zsp,Ztp,Zup⟩,⟨Zvp,Zwp,(R Zxp u63 63),Zyp⟩,⟨(R u85 Zzp 85),ZAp,ZBp,(R u1 Zqa 1)⟩⟩,⟨⟨(R u65 ZCp 65),(R u96 ZDp 96),(R u20 ZEp 20),ZFp⟩,⟨ZGp,(R u101 ZHp 101),(R u57 ZIp 57),ZJp⟩,⟨(R u65 (R u85 ZKp 85) 65),ZLp,ZMp,ZNp⟩,⟨(R u85 ZOp 85),ZPp,ZQp,(R u1 Zqa 1)⟩⟩,⟨⟨(R u20 ZRp 20),(R u65 (R u101 ZSp 101) 65),(R u85 (R u101 ZTp 101) 85),ZUp⟩,⟨ZVp,(R u37 ZWp 37),(R u121 ZXp 121),ZYp⟩,⟨(R u20 ZZp 20),Zaq,Zbq,Zcq⟩,⟨(R u57 Zdq 57),Zeq,Zfq,(R u1 Zqa 1)⟩⟩,⟨⟨(R u1 Zgq 1),Zhq,Ziq,(R Zjq u76 76)⟩,⟨Zkq,Zlq,(R u124 (R u121 Zmq 121) 124),Znq⟩,⟨(R u20 Zoq 20),(R u101 Zpq 101),Zqq,Zrq⟩,⟨Zsq,Ztq,Zuq,(R u1 Zqa 1)⟩⟩⟩,⟨⟨⟨(R u65 Zvq 65),Zwq,(R Zxq u123 123),Zyq⟩,⟨Zzq,ZAq,ZBq,ZCq⟩,⟨(R u96 ZDq 96),ZEq,(R u121 (R u127 ZFq 127) 121),ZGq⟩,⟨(R u85 ZHq 85),ZIq,ZJq,(R u1 Zqa 1)⟩⟩,⟨⟨(R u1 ZKq 1),ZLq,(R u124 ZMq 124),ZNq⟩,⟨(R ZOq u27 27),(R u37 ZPq 37),(R u57 ZQq 57),ZRq⟩,⟨ZSq,ZTq,(R ZUq u128 128),ZVq⟩,⟨(R u20 ZWq 20),(R u127 ZXq 127),ZYq,(R u1 Zqa 1)⟩⟩,⟨⟨(R u20 ZZq 20),Zar,Zbr,Zcr⟩,⟨Zdr,(R u101 Zer 101),(R u121 Zfr 121),Zgr⟩,⟨(R u91 Zhr 91),Zir,Zjr,Zkr⟩,⟨(R u121 Zlr 121),Zmr,Znr,(R u1 Zqa 1)⟩⟩,⟨⟨(R u65 Zor 65),Zpr,Zqr,(R Zrr u76 76)⟩,⟨Zsr,Ztr,(R u121 Zur 121),Zvr⟩,⟨(R (R u21 Zwr 21) u5 5),Zxr,Zyr,(R u1 Zqa 1)⟩,⟨(R Zzr u92 92),ZAr,ZBr,(R u1 Zqa 1)⟩⟩⟩,⟨⟨⟨(R u1 ZCr 1),ZDr,ZEr,ZFr⟩,⟨ZGr,ZHr,ZIr,ZJr⟩,⟨(R u96 ZKr 96),ZLr,ZMr,ZNr⟩,⟨ZOr,ZPr,ZQr,(R u1 Zqa 1)⟩⟩,⟨⟨(R u65 ZRr 65),(R (R (R (R u96 ZSr 96) u95 95) u92 92) u128 128),(R ZTr u84 84),ZUr⟩,⟨(R u91 ZVr 91),(R u101 ZWr 101),(R u57 ZXr 57),ZYr⟩,⟨ZZr,(R Zas u123 123),(R u127 Zbs 127),Zcs⟩,⟨(R Zds u32 32),(R u127 Zes 127),Zfs,(R u1 Zqa 1)⟩⟩,⟨⟨(R Zgs u69 69),Zhs,Zis,(R Zjs u76 76)⟩,⟨Zks,(R u101 Zls 101),Zms,Zns⟩,⟨(R u20 Zos 20),(R u124 Zps 124),Zqs,Zrs⟩,⟨Zss,(R Zts u128 128),Zus,(R u1 Zqa 1)⟩⟩,⟨⟨Zvs,Zws,(R u127 Zxs 127),Zys⟩,⟨Zzs,(R u57 ZAs 57),(R u57 ZBs 57),ZCs⟩,⟨(R u85 ZDs 85),ZEs,ZFs,(R u1 Zqa 1)⟩,⟨(R (R (R (R u91 ZGs 91) u92 92) u95 95) u123 123),ZHs,ZIs,(R u1 Zqa 1)⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (init4 good) p2755201 ok2755201)
  · intro h32 h43 h56 h63 h107
    have u32:= negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
    have u43:= negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
    have u56:= negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
    have u63:= negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
    have u107:= negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
    have u1:= Zaa
    have u65:= Zba
    have u21:= Zda
    have u85:= Zea
    have u37:= Zia
    have u101:= Zja
    have u57:= Zka
    have u121:= Zla
    have u5:= Zoa
    have u69:= Zpa
    have u17:= (R (R ZQo u43 43) u107 107)
    have u81:= (R (R Zjc u43 43) u107 107)
    have u96:= (R (R (R ZJs u32 32) u43 43) u107 107)
    have u33:= (R (R ZLj u43 43) u107 107)
    have u97:= (R (R Zqo u43 43) u107 107)
    have u53:= (R (R Znc u43 43) u107 107)
    have u117:= (R (R ZSg u43 43) u107 107)
    have u120:= (R (R (R Zxl u43 43) u107 107) u56 56)
    have u127:= (R (R (R ZKs u43 43) u107 107) u63 63)
    have u128:= (R u96 (R u120 (R u127 ZLs 127) 120) 96)
    have good : Claims4 f s2379928 := ⟨⟨⟨⟨⟨⟨(R u1 Zqa 1),ZLk,(R u1 Zqa 1),(R u1 Zqa 1)⟩,ZHd,(R (R (R (R u37 ZKa 37) u33 33) u53 53) u5 5),(R u120 Zap 120)⟩,⟨⟨ZMs,ZYb,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u120 (R u96 ZVo 96) 120),ZPc,(R u57 Zch 57)⟩,⟨(R ZOq u43 43),(R u96 ZNs 96),ZDa,(R u127 ZOs 127)⟩,⟨(R u96 ZDq 96),(R u96 ZPs 96),ZMd,ZQp⟩⟩,⟨⟨⟨(R u65 ZPj 65),ZQs,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u85 ZPe 85),(R u101 ZEf 101),(R u120 ZRs 120)⟩,⟨(R u1 ZSs 1),ZFk,ZSo,(R u121 ZTs 121)⟩,⟨Zod,(R u21 ZUs 21),ZVs,Zjr⟩,⟨ZSq,ZYi,ZKk,ZWs⟩⟩,⟨⟨⟨(R u65 ZUa 65),Zbp,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u85 Zxh 85),(R u101 Zzm 101),(R u57 ZXr 57)⟩,⟨ZEj,ZXs,ZYs,(R Zff u128 128)⟩,⟨(R ZZs u69 69),Zat,(R u127 Zes 127),Zbt⟩,⟨(R Zmk u81 81),(R Zct u97 97),Zdt,Zfq⟩⟩,⟨⟨⟨Zse,Zet,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u85 ZEg 85),(R u120 Zft 120),(R u121 ZAm 121)⟩,⟨Zgt,Zht,(R u101 Zit 101),Zjt⟩,⟨Zsr,ZBh,Zkj,Zkt⟩,⟨Zlt,ZVl,Zmt,ZHk⟩⟩⟩,⟨⟨⟨⟨(R u65 Znp 65),Znt,(R u1 Zqa 1),(R u1 Zqa 1)⟩,Zot,(R (R (R (R u101 Zad 101) u97 97) u117 117) u69 69),(R (R (R Zoj u56 56) u53 53) u63 63)⟩,⟨⟨Zpt,Zqm,(R u1 Zqa 1),(R u1 Zqa 1)⟩,Zyl,ZZl,(R u121 Zki 121)⟩,⟨Zhe,(R u96 Zqt 96),Zso,(R (R u127 Zok 127) u128 128)⟩,⟨(R u96 ZWd 96),(R u96 Zrt 96),ZAr,Zst⟩⟩,⟨⟨⟨(R u65 ZXk 65),ZYc,(R u1 Zqa 1),(R u1 Zqa 1)⟩,Ztt,(R u101 Zut 101),(R (R u120 Zyg 120) u128 128)⟩,⟨(R u65 ZJm 65),ZNl,Zvt,(R u121 Zwt 121)⟩,⟨Zxt,(R u21 Zyt 21),Zxf,Zqs⟩,⟨Zvn,(R ZPf u33 33),ZSl,Zzt⟩⟩,⟨⟨⟨ZAt,Zpj,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u85 ZFi 85),(R u101 Zxe 101),(R u57 ZPo 57)⟩,⟨ZMk,ZBt,ZCt,(R ZDt u128 128)⟩,⟨Zxk,ZEt,ZFt,ZGt⟩,⟨ZPg,(R (R ZHt u33 33) u43 43),ZCh,ZIt⟩⟩,⟨⟨⟨ZJt,ZGd,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u85 Zhd 85),(R u120 ZKt 120),(R u121 Zdj 121)⟩,⟨ZJa,ZLt,(R u101 ZMt 101),ZCg⟩,⟨ZVn,ZNt,(R Zwb u128 128),ZOt⟩,⟨Zhr,ZPt,ZQt,ZRt⟩⟩⟩,⟨⟨⟨⟨(R u1 ZSt 1),Zwi,(R u1 Zqa 1),(R u1 Zqa 1)⟩,ZTt,(R u37 ZPq 37),(R u127 (R u120 ZGj 120) 127)⟩,⟨⟨ZUt,(R (R Zpk u43 43) u107 107),(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u57 ZVt 57),Zhn,(R u121 ZWt 121)⟩,⟨(R ZXt u107 107),ZYt,ZZt,Zau⟩,⟨Zbu,(R (R u96 Zcu 96) u128 128),Zyj,ZYq⟩⟩,⟨⟨⟨(R u1 Zdu 1),Zeu,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u21 Zfu 21),(R u37 ZMg 37),(R u57 Zgu 57)⟩,⟨ZHe,Zhu,Zgj,Ziu⟩,⟨Zju,(R u85 Zgo 85),ZFg,Zku⟩,⟨(R Zlu u17 17),Zmu,Zan,ZNf⟩⟩,⟨⟨⟨ZHg,(R (R Zkg u43 43) u107 107),(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u21 Znu 21),ZTf,(R u121 Zsl 121)⟩,⟨ZKc,Zou,(R Zpu u107 107),(R u57 Zqu 57)⟩,⟨Zru,(R u96 ZZm 96),Zsu,ZFs⟩,⟨Ztu,(R (R Zuu u97 97) u107 107),(R u120 Zvu 120),Zwu⟩⟩,⟨⟨⟨Zxu,Zyu,(R u1 Zqa 1),(R u1 Zqa 1)⟩,Zpe,(R u120 Zzu 120),(R u57 ZAu 57)⟩,⟨Zwg,ZBu,Zni,ZKh⟩,⟨Zno,(R u127 (R u96 ZCu 96) 127),(R (R (R Zlp u53 53) u33 33) u17 17),ZTa⟩,⟨(R ZDu u81 81),ZEu,ZEn,Zzj⟩⟩⟩,⟨⟨⟨⟨(R u1 Zkf 1),Zvg,(R u1 Zqa 1),(R u1 Zqa 1)⟩,ZFu,(R u37 ZGu 37),(R u120 ZHu 120)⟩,⟨⟨ZIu,Zvd,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u121 Zlr 121),ZYj,(R u57 ZJu 57)⟩,⟨Zgc,(R u96 ZKu 96),ZLu,Zbq⟩,⟨(R u96 ZMu 96),ZNu,ZXe,Zfs⟩⟩,⟨⟨⟨(R u1 ZIi 1),(R (R Zpl u43 43) u107 107),(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u85 ZUk 85),(R u37 ZOu 37),(R u57 ZQq 57)⟩,⟨Zvs,Zzr,ZXf,ZPu⟩,⟨(R Zwe u5 5),Zeg,ZQu,ZLl⟩,⟨ZRu,ZCl,ZSu,ZTu⟩⟩,⟨⟨⟨Zkd,(R (R ZUu u43 43) u107 107),(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u21 ZVu 21),ZWu,(R u121 ZXu 121)⟩,⟨ZYu,ZZu,(R u37 Zav 37),(R u121 (R u127 ZFq 127) 121)⟩,⟨Zbv,(R u96 ZOb 96),Zcv,ZOj⟩,⟨(R Zdv u17 17),Zev,(R u120 Zfe 120),Zfv⟩⟩,⟨⟨⟨(R ZCn u5 5),ZQa,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u96 Zgb 96),(R u121 Zmg 121),(R u57 ZUf 57)⟩,⟨Zgv,Zhv,ZQe,(R ZUq u128 128)⟩,⟨Zvp,(R u127 (R u96 Ziv 96) 127),Zjv,ZGg⟩,⟨Zkv,Zlv,(R u120 Zmv 120),ZYe⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Zfo 1) u5 5) u17 17) u33 33),ZJc,(R u1 Zqa 1),(R u1 Zqa 1)⟩,Zmi,(R u101 Zpf 101),ZYg⟩,⟨⟨(R Zgs u69 69),Znv,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u96 Zov 96),Zpv,(R u121 ZHl 121)⟩,⟨Zqv,Zrv,Zsv,(R u127 Ztv 127)⟩,⟨Zuv,(R u96 Zvv 96),Zri,Zjd⟩⟩,⟨⟨⟨(R u65 Zwv 65),Zxv,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u85 Zuj 85),(R u101 Zjk 101),(R (R u120 Zyv 120) u128 128)⟩,⟨(R u1 Zzd 1),Zkp,ZDm,(R u121 Zzv 121)⟩,⟨ZTh,(R u21 ZAv 21),ZIq,ZCe⟩,⟨Zle,ZDn,Zpp,ZBv⟩⟩,⟨⟨⟨(R u65 Zek 65),(R (R ZZg u43 43) u107 107),(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u85 ZCv 85),(R u101 ZDv 101),(R u57 Zab 57)⟩,⟨Zjo,ZEv,Zhp,(R ZKj u128 128)⟩,⟨(R ZFv u69 69),Zmh,(R u127 Zrk 127),ZRe⟩,⟨(R ZRo u81 81),Zfi,ZEp,Zdi⟩⟩,⟨⟨⟨ZGv,Zyc,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u85 ZHv 85),(R u120 ZIv 120),(R u121 Zfr 121)⟩,⟨ZJv,ZKv,(R u101 ZLv 101),Zuf⟩,⟨ZMv,Zgm,(R ZPn u128 128),ZBp⟩,⟨ZNv,ZAq,(R u120 Zpn 120),Zmp⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 ZOd 65) u69 69) u81 81) u97 97),ZOv,(R u1 Zqa 1),(R u1 Zqa 1)⟩,ZPv,(R u37 ZFh 37),(R u127 (R u120 Zxs 120) 127)⟩,⟨⟨(R ZQv u69 69),ZVq,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u57 ZRv 57),ZEq,(R u121 ZPm 121)⟩,⟨Zrn,(R u96 ZSv 96),ZTv,(R (R u127 ZUv 127) u128 128)⟩,⟨ZVv,(R u96 ZWv 96),ZTe,ZXv⟩⟩,⟨⟨⟨(R u65 ZCp 65),ZDh,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u21 ZMj 21),(R u101 Zhc 101),(R (R u120 ZYv 120) u128 128)⟩,⟨(R u65 ZZv 65),Zsq,ZBe,Zaw⟩,⟨Zbw,(R u21 Zcw 21),Zck,Ztb⟩,⟨Zdw,(R Zuk u33 33),Zxq,Zew⟩⟩,⟨⟨⟨Zfw,Zxa,(R u1 Zqa 1),(R u1 Zqa 1)⟩,ZOr,(R u101 Zcj 101),(R u57 Zic 57)⟩,⟨Zgw,Zhw,(R Ziw u107 107),ZIb⟩,⟨Zjw,(R Zkw u32 32),Zzl,Zlw⟩,⟨Zmw,(R (R Znw u33 33) u43 43),Zow,ZGe⟩⟩,⟨⟨⟨Zpw,Zli,(R u1 Zqa 1),(R u1 Zqa 1)⟩,Zqw,(R u120 Zrw 120),(R u121 ZIn 121)⟩,⟨Zof,Zsw,(R u101 Zpq 101),Zhl⟩,⟨Zzs,Ztw,(R Zbg u128 128),ZJq⟩,⟨(R Zuw u81 81),Zvw,Zww,ZXm⟩⟩⟩,⟨⟨⟨⟨(R u1 ZYm 1),Zxw,(R u1 Zqa 1),(R u1 Zqa 1)⟩,Zyw,(R u37 Zie 37),(R u127 (R u120 Zlo 120) 127)⟩,⟨⟨ZYo,(R (R ZUo u43 43) u107 107),(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u57 Zzw 57),ZAw,(R u121 Zsj 121)⟩,⟨ZBw,ZCw,Zqg,(R (R (R ZDw u63 63) u56 56) u32 32)⟩,⟨(R u96 Zgn 96),(R (R u96 ZVa 96) u128 128),Zdo,Zre⟩⟩,⟨⟨⟨(R u1 Zfm 1),Zqn,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u21 ZEw 21),(R u37 Zrl 37),(R u57 Zbd 57)⟩,⟨Zmj,ZLd,ZFw,ZGw⟩,⟨ZHw,(R u85 ZIw 85),Zid,Zip⟩,⟨ZJw,Zsc,ZKw,ZLw⟩⟩,⟨⟨⟨Zml,(R (R ZUb u43 43) u107 107),(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u21 ZMw 21),ZNw,(R u121 ZXp 121)⟩,⟨Zph,Zco,ZOw,(R u121 (R u127 ZQc 127) 121)⟩,⟨ZPw,ZGa,Zci,ZQw⟩,⟨ZZp,(R (R ZRw u97 97) u107 107),(R u120 ZSw 120),ZTw⟩⟩,⟨⟨⟨ZUw,(R (R ZVw u43 43) u107 107),(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R (R ZWw u32 32) u56 56),(R u57 Zza 57),(R u57 ZXw 57)⟩,⟨ZYw,ZZw,ZSm,Zax⟩,⟨ZGb,(R u96 Zbx 96),(R u121 ZEc 121),Zdk⟩,⟨Zca,Zcx,(R (R Zdx u53 53) u56 56),Zeo⟩⟩⟩,⟨⟨⟨⟨Zex,Zfx,(R u1 Zqa 1),(R u1 Zqa 1)⟩,Zgx,(R u101 Zhx 101),(R u120 Zqf 120)⟩,⟨⟨Zix,Zai,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u121 ZEe 121),ZDo,(R u57 Zjx 57)⟩,⟨ZLg,Zkx,ZTc,Zud⟩,⟨(R u96 Zlx 96),Zvm,ZCj,Zmx⟩⟩,⟨⟨⟨(R u65 Znn 65),Zve,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u85 Zzp 85),(R u37 Zpd 37),(R u57 Zje 57)⟩,⟨Znx,Zox,Zpx,Zqx⟩,⟨ZGn,ZJk,(R u127 Zrx 127),Zqq⟩,⟨Zsx,Zhq,Ztx,Zux⟩⟩,⟨⟨⟨ZPh,Zvx,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u21 Zwx 21),ZGl,(R u121 Zxx 121)⟩,⟨ZSd,ZWe,(R u37 Zyx 37),(R u121 (R u127 ZYd 127) 121)⟩,⟨Zii,(R u96 Ztg 96),ZFe,ZMb⟩,⟨Zzx,ZAx,(R u120 ZBx 120),Zus⟩⟩,⟨⟨⟨(R ZCx u5 5),(R (R Zvf u43 43) u107 107),(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u120 (R u96 ZLf 96) 120),(R u121 ZRk 121),(R u57 Zzk 57)⟩,⟨ZDx,ZEx,ZFx,(R Zne u128 128)⟩,⟨ZOc,(R u127 (R u96 ZGx 96) 127),ZHx,ZIx⟩,⟨Zeh,(R u37 ZJx 37),(R u120 ZKx 120),ZDj⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Zyb 65),Zoh,(R u1 Zqa 1),(R u1 Zqa 1)⟩,ZLx,(R u101 Zzo 101),(R Zgi u117 117)⟩,⟨⟨ZMx,Zgd,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u120 (R u96 ZNx 96) 120),ZOx,(R u121 Zmq 121)⟩,⟨ZPx,ZQx,Zif,(R (R u127 Zeb 127) u128 128)⟩,⟨(R u96 ZRx 96),(R u96 ZSx 96),ZTx,ZOh⟩⟩,⟨⟨⟨(R u65 Zuo 65),ZUx,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u85 ZDs 85),(R u101 ZVx 101),(R (R u120 ZTb 120) u128 128)⟩,⟨(R u65 Zei 65),ZDc,ZWx,(R u127 (R u121 ZXx 121) 127)⟩,⟨ZYx,(R u21 ZZx 21),Zbe,Zhj⟩,⟨Zay,Zhs,ZIc,Zby⟩⟩,⟨⟨⟨(R u65 ZJo 65),ZCd,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u85 Zcm 85),(R u101 Zcy 101),(R u57 ZFf 57)⟩,⟨ZCb,Zdy,Zey,Zfy⟩,⟨Znb,ZRl,(R ZWo u107 107),Zwj⟩,⟨(R Zkc u81 81),Zpr,Zgy,ZIm⟩⟩,⟨⟨⟨Zhy,Zdh,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u85 ZOp 85),ZOm,(R u121 Ziy 121)⟩,⟨Zxi,Zjy,(R u101 Zky 101),ZEo⟩,⟨Zly,Zee,(R Zmy u128 128),Zzh⟩,⟨ZXh,ZTd,(R u120 Zny 120),Zoy⟩⟩⟩,⟨⟨⟨⟨(R u1 Zti 1),ZRd,(R u1 Zqa 1),(R u1 Zqa 1)⟩,Zpy,(R u37 Zkm 37),(R u120 Zwa 120)⟩,⟨⟨Zqy,Zoe,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u57 Zdq 57),ZXd,(R u121 Zur 121)⟩,⟨(R ZDf u107 107),(R u96 Zry 96),Zsy,(R (R u127 ZTo 127) u128 128)⟩,⟨(R u96 ZBi 96),(R (R u96 Zon 96) u128 128),Zty,Zuy⟩⟩,⟨⟨⟨ZVc,ZNq,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u21 Zro 21),Zvy,(R u57 Zdl 57)⟩,⟨(R u65 Zor 65),Zwy,Zxy,Zyy⟩,⟨Zzy,ZAy,ZBy,ZYf⟩,⟨ZCy,ZDy,ZQd,ZEy⟩⟩,⟨⟨⟨ZFy,Zmo,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u21 ZRa 21),(R u101 Zls 101),(R u121 ZGy 121)⟩,⟨ZHy,ZIy,(R ZAc u107 107),(R u57 Zng 57)⟩,⟨ZJy,(R u96 ZPd 96),Zeq,ZKy⟩,⟨Zul,ZLy,ZMy,Zlj⟩⟩,⟨⟨⟨ZNy,ZOy,(R u1 Zqa 1),(R u1 Zqa 1)⟩,ZMh,(R u120 Ztr 120),Zms⟩,⟨ZTj,ZBj,(R u101 ZPy 101),ZMp⟩,⟨Zya,(R u96 ZQy 96),ZRy,ZHi⟩,⟨(R ZAe u81 81),ZSy,Zmd,ZBr⟩⟩⟩,⟨⟨⟨⟨(R u1 ZTy 1),Zbn,(R u1 Zqa 1),(R u1 Zqa 1)⟩,ZUy,(R u37 ZNi 37),(R u120 ZVy 120)⟩,⟨⟨ZWg,(R (R ZWy u43 43) u107 107),(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u121 Zbi 121),ZOa,(R u121 ZXn 121)⟩,⟨ZXy,(R u96 ZYy 96),ZVk,ZRg⟩,⟨ZZy,(R (R u96 Zaz 96) u128 128),Zbz,ZWi⟩⟩,⟨⟨⟨(R u1 Zde 1),ZUr,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u21 Zcz 21),(R u37 ZWp 37),(R u57 ZGh 57)⟩,⟨Zdz,Zqi,Zez,Zfz⟩,⟨Zgz,(R u85 Zzb 85),(R (R Zhz u43 43) u63 63),ZBc⟩,⟨Ziz,ZXg,ZHa,Zsk⟩⟩,⟨⟨⟨Zjz,Zkz,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u21 Zwf 21),Zdp,(R u121 Zqd 121)⟩,⟨Zlz,ZGs,(R u37 Zmz 37),(R u121 Zvh 121)⟩,⟨Zkq,(R u96 ZQj 96),ZHm,ZEa⟩,⟨Znz,Zsp,Zoz,Zpz⟩⟩,⟨⟨⟨Zqz,Zrz,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R (R Zds u32 32) u56 56),(R u57 Zef 57),(R u57 Zsz 57)⟩,⟨ZGp,(R u96 Ztz 96),Zxr,Zuz⟩,⟨Zlg,(R u127 (R u96 Zga 96) 127),Zjh,ZIo⟩,⟨Zfj,Zvz,(R (R Zis u53 53) u56 56),Zwz⟩⟩⟩,⟨⟨⟨⟨(R u65 Zxz 65),Zyz,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u21 Zzz 21),(R u101 ZWr 101),(R u120 ZVj 120)⟩,⟨⟨ZAz,ZNn,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u121 Zjj 121),ZWb,(R u57 ZBz 57)⟩,⟨Zql,ZCz,Zyh,ZZh⟩,⟨(R u96 ZNa 96),Zar,Zho,ZDz⟩⟩,⟨⟨⟨(R u65 ZRr 65),Zmb,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u85 ZEz 85),(R u37 ZFz 37),(R u57 ZOi 57)⟩,⟨Zua,ZSe,ZCk,ZGz⟩,⟨Zks,Zop,ZHz,ZIz⟩,⟨Zcb,(R ZJz u97 97),ZPb,Zqc⟩⟩,⟨⟨⟨Zum,ZKz,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u85 ZZb 85),(R ZLz u56 56),(R u121 ZMz 121)⟩,⟨ZNz,ZOz,(R u37 ZPz 37),ZDi⟩,⟨ZQz,(R u96 ZYk 96),ZRz,Zrg⟩,⟨ZSz,ZLc,(R u120 ZTz 120),Zxb⟩⟩,⟨⟨⟨ZUz,Zak,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u96 ZVz 96),(R u121 ZWz 121),(R u57 Zep 57)⟩,⟨ZXz,(R u96 ZYz 96),Zao,(R ZSi u128 128)⟩,⟨Zth,(R u96 ZZz 96),ZOl,Zll⟩,⟨ZJl,(R u37 ZaA 37),(R u120 ZQf 120),Zio⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Zdg 65),ZbA,(R u1 Zqa 1),(R u1 Zqa 1)⟩,ZcA,(R u101 Zxg 101),ZLm⟩,⟨⟨ZOf,(R (R ZLh u43 43) u107 107),(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u120 (R u96 Zoc 96) 120),Zuh,(R u121 ZFd 121)⟩,⟨ZdA,ZeA,ZNj,(R (R u127 ZJf 127) u128 128)⟩,⟨ZfA,(R u96 ZgA 96),ZWm,ZhA⟩⟩,⟨⟨⟨(R u65 Zsg 65),ZiA,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R (R (R (R u85 Zhf 85) u81 81) u69 69) u117 117),(R u101 ZOo 101),(R (R u120 ZjA 120) u128 128)⟩,⟨(R u65 ZkA 65),Zih,Zir,(R u127 (R u121 ZlA 121) 127)⟩,⟨ZmA,(R u21 ZnA 21),Zln,ZMn⟩,⟨ZQi,(R Zkb u33 33),Znh,ZoA⟩⟩,⟨⟨⟨(R u65 Zcc 65),ZpA,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u85 Zae 85),(R u101 Zer 101),(R u57 Zkk 57)⟩,⟨Zhg,ZqA,ZrA,(R Zpo u128 128)⟩,⟨ZSf,Zwq,Zpc,Zbo⟩,⟨(R ZsA u81 81),ZSn,(R u120 ZtA 120),Znr⟩⟩,⟨⟨⟨ZuA,(R (R ZIl u43 43) u107 107),(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u85 ZvA 85),(R u120 ZwA 120),(R u121 Zye 121)⟩,⟨ZGr,ZxA,(R u101 ZyA 101),ZXb⟩,⟨ZzA,ZAA,(R Zts u128 128),Zem⟩,⟨ZCm,ZBA,(R u120 ZCA 120),ZDA⟩⟩⟩,⟨⟨⟨⟨(R u1 ZEA 1),ZFA,(R u1 Zqa 1),(R u1 Zqa 1)⟩,ZGA,(R u37 ZHA 37),(R u120 Zbf 120)⟩,⟨⟨ZIA,(R (R ZKf u43 43) u107 107),(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u57 Zwd 57),ZCi,(R u121 ZNe 121)⟩,⟨(R ZJA u107 107),ZKA,ZLb,(R u127 ZLA 127)⟩,⟨(R u96 ZMA 96),(R (R u96 ZSr 96) u128 128),ZNA,Ztm⟩⟩,⟨⟨⟨(R u1 ZAh 1),Zge,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u21 ZKb 21),ZOA,(R u57 ZIp 57)⟩,⟨(R u65 ZPA 65),ZQA,ZRA,ZSA⟩,⟨ZTA,(R u85 ZUA 85),ZHo,ZDk⟩,⟨ZZr,ZZo,Zvi,Zib⟩⟩,⟨⟨⟨ZVA,ZFb,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u21 ZWA 21),Zob,(R u121 ZNg 121)⟩,⟨Zrp,ZXA,(R ZYA u107 107),(R u57 ZSk 57)⟩,⟨Zcp,(R u96 Zui 96),Zxd,ZZA⟩,⟨ZaB,(R (R ZbB u97 97) u107 107),(R u120 Zhm 120),ZcB⟩⟩,⟨⟨⟨ZdB,ZeB,(R u1 Zqa 1),(R u1 Zqa 1)⟩,Zrm,(R u120 ZfB 120),(R u57 ZgB 57)⟩,⟨ZRb,ZhB,ZId,Zfd⟩,⟨ZIj,(R u96 ZiB 96),(R u57 ZGk 57),ZQr⟩,⟨(R ZjB u81 81),ZHr,ZZi,ZUe⟩⟩⟩,⟨⟨⟨⟨(R u1 ZFa 1),ZQb,(R u1 Zqa 1),(R u1 Zqa 1)⟩,ZkB,(R u37 Zsn 37),(R u120 ZlB 120)⟩,⟨⟨ZmB,(R (R Zcq u43 43) u107 107),(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u121 ZGm 121),Ztf,ZnB⟩,⟨ZoB,(R u96 ZpB 96),ZAp,Zwl⟩,⟨(R u96 ZKr 96),ZQh,ZHs,ZBn⟩⟩,⟨⟨⟨(R u1 ZqB 1),Zfc,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u21 ZrB 21),(R u37 ZsB 37),(R u57 Zlm 57)⟩,⟨ZRn,ZVm,ZtB,ZuB⟩,⟨Zym,(R u85 ZvB 85),(R u127 ZXq 127),Zgh⟩,⟨ZwB,ZxB,Zmf,ZyB⟩⟩,⟨⟨⟨ZRp,ZzB,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u21 Zbk 21),ZAB,(R u121 ZBB 121)⟩,⟨ZCB,Zra,(R u37 Zfh 37),(R u121 Zam 121)⟩,⟨ZDB,(R u96 Zvo 96),Zmr,Zjf⟩,⟨ZEB,ZFB,ZGB,ZHB⟩⟩,⟨⟨⟨ZIB,ZJB,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u96 ZKB 96),(R u57 ZLB 57),(R u57 Zpb 57)⟩,⟨ZMB,ZNB,ZOB,(R Zpm u128 128)⟩,⟨ZQk,(R u96 ZPB 96),ZQB,Zbc⟩,⟨ZRB,ZSB,(R u120 Zlb 120),Zta⟩⟩⟩,⟨⟨⟨⟨(R u65 ZTB 65),ZUB,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R (R (R (R u21 Zwr 21) u17 17) u5 5) u53 53),(R u101 ZZa 101),(R u120 ZAo 120)⟩,⟨⟨(R u1 Zgq 1),ZEk,(R u1 Zqa 1),(R u1 Zqa 1)⟩,ZOn,ZBg,(R u127 (R u121 ZVB 121) 127)⟩,⟨ZVp,ZWB,Zdm,ZEm⟩,⟨Zsf,Zte,ZAb,ZXB⟩⟩,⟨⟨⟨(R u65 ZYB 65),ZZB,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u85 ZSc 85),(R u101 ZUh 101),(R u57 Ztn 57)⟩,⟨ZZe,Zfa,ZaC,(R ZAa u128 128)⟩,⟨(R ZbC u69 69),ZHc,(R u127 ZVi 127),ZcC⟩,⟨ZHf,(R ZAd u97 97),ZdC,ZAl⟩⟩,⟨⟨⟨ZZq,ZeC,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u85 ZfC 85),Zji,(R u121 ZVh 121)⟩,⟨ZgC,ZhC,(R u101 ZKl 101),ZPa⟩,⟨ZiC,(R u96 ZDp 96),ZjC,ZWk⟩,⟨ZkC,Zqh,ZKi,Zcg⟩⟩,⟨⟨⟨ZlC,ZFo,(R u1 Zqa 1),(R u1 Zqa 1)⟩,(R u96 Zqk 96),(R (R Zwp u107 107) u97 97),(R u57 Zxc 57)⟩,⟨(R ZmC u43 43),(R u96 ZnC 96),ZEs,(R Zxn u128 128)⟩,⟨ZoC,(R u96 ZpC 96),Ztq,ZqC⟩,⟨Zoq,(R u37 ZrC 37),(R u120 Zvk 120),Zgg⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (init4 good) p2379928 ok2379928)
