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
private def s2749050 : Store4 := (node (node (node (node (node (node (lf 141838207991812) (lf 3375385) (lf 141838207991812) (lf 141838207991812)) (lf 86441664369562718342168607) (lf 87422919958719) (lf 12912856002472232829023)) (node (node (lf 900803498022584457) (lf 3424585) (lf 141838207991812) (lf 141838207991812)) (lf 127005875364007) (lf 5018559341922958753993) (lf 109416642584807)) (node (node (lf 335749141) (lf 3506545) (lf 141838207991812) (lf 141838207991812)) (lf 16040190127) (lf 101553901350686513361961041) (lf 7674998583726968783089)) (node (lf 119306206765209) (lf 9076473715481422217399) (lf 1678434393) (lf 121511941726461))) (node (node (node (lf 13221568645) (lf 3440927) (lf 141838207991812) (lf 141838207991812)) (lf 9347526811681) (lf 5167980613) (lf 10672005343)) (node (node (lf 112710479028365) (lf 3391829) (lf 141838207991812) (lf 141838207991812)) (lf 10920940870398569119782) (lf 6241689677) (lf 598121)) (node (node (lf 30237845037079) (lf 85763787259928) (lf 141838207991812) (lf 141838207991812)) (lf 131951060435121) (lf 79729694154961) (lf 13650815839612991127670)) (node (lf 10447441076251) (lf 8254906427) (lf 83576307319001) (lf 855814787594928384))) (node (node (node (lf 13355786375) (lf 3440941) (lf 141838207991812) (lf 141838207991812)) (lf 79725130408097) (lf 3855203622983) (lf 88525518921953)) (node (node (lf 26938638966801) (lf 3293535) (lf 141838207991812) (lf 141838207991812)) (lf 4093943853) (lf 6376005711) (lf 95121515094253)) (node (node (lf 84023517546395085306003479) (lf 1753174) (lf 141838207991812) (lf 141838207991812)) (lf 11363284454386738544693) (lf 1410048089) (lf 6567986770423941349620)) (node (lf 1286173) (lf 3020333117) (lf 15949428908125) (lf 3187075))) (node (node (node (lf 4898988041) (lf 3277117) (lf 141838207991812) (lf 141838207991812)) (lf 434213) (lf 603608808267776199) (lf 843875)) (node (node (lf 5570224147) (lf 3424615) (lf 141838207991812) (lf 141838207991812)) (lf 2617647151) (lf 5239947295703906779343) (lf 11745943791)) (node (lf 118209782210711) (lf 12647001481271) (lf 103363969765253282903294039) (lf 2072827)) (node (lf 77525570298013) (lf 139098758488253) (lf 139101980074205) (lf 3383707)))) (node (node (node (node (lf 9798992004) (lf 3490073) (lf 141838207991812) (lf 141838207991812)) (lf 105013495160991) (lf 711664410851492031) (lf 113813883723999)) (node (node (lf 24740957921293) (lf 3162443) (lf 141838207991812) (lf 141838207991812)) (lf 126452831207591) (lf 745549) (lf 7306018669554367791335)) (node (node (lf 3556810773) (lf 3539315) (lf 141838207991812) (lf 141838207991812)) (lf 1141235761) (lf 132504641724625) (lf 6494190803421314793713)) (node (lf 101714020704409) (lf 450617) (lf 4899741785) (lf 8117630376101862654205))) (node (node (node (lf 13221798021) (lf 3375401) (lf 141838207991812) (lf 141838207991812)) (lf 53327455051809) (lf 41029) (lf 18147378454625)) (node (node (lf 25840603766799) (lf 3539285) (lf 141838207991812) (lf 141838207991812)) (lf 385069) (lf 873308237) (lf 13423739113)) (node (node (lf 47830836387863) (lf 86863433138204) (lf 141838207991812) (lf 141838207991812)) (lf 3959857203) (lf 5313743280297913991377) (lf 1728757)) (node (lf 10404224876248192745499) (lf 16845873339) (lf 5570814043) (lf 855805990965002490))) (node (node (node (lf 11208417415) (lf 3391797) (lf 141838207991812) (lf 141838207991812)) (lf 123704790212769) (lf 118211393167559) (lf 88527934841057)) (node (node (lf 82209907429036952245092369) (lf 3440993) (lf 141838207991812) (lf 141838207991812)) (lf 90673421021893292659703853) (lf 7449665615) (lf 94571692261613)) (node (node (lf 118207366242455) (lf 2064508) (lf 141838207991812) (lf 141838207991812)) (lf 90722125897909) (lf 12543876079504612589650) (lf 3691700343)) (node (lf 33536514203677) (lf 8388976701) (lf 5168177245) (lf 3252619))) (node (node (node (lf 4899151881) (lf 3326271) (lf 141838207991812) (lf 141838207991812)) (lf 8859779237) (lf 99135754527527676150333513) (lf 2483921001)) (node (node (lf 14161191059) (lf 3178861) (lf 141838207991812) (lf 141838207991812)) (lf 4228177967) (lf 9350748430417) (lf 26945350656113)) (node (lf 1253401) (lf 93696104550835242372890679) (lf 109416373969111) (lf 1532155)) (node (lf 8117414150536747499677) (lf 1564735) (lf 1135019271317569757) (lf 3244301)))) (node (node (node (node (lf 2483101701) (lf 3293467) (lf 141838207991812) (lf 141838207991812)) (lf 8191210130731902959775) (lf 2214993981) (lf 87425067786463)) (node (node (lf 9887797121271134715917) (lf 3293515) (lf 141838207991812) (lf 141838207991812)) (lf 604381223) (lf 1794253) (lf 6125210880453694472423)) (node (node (lf 99516339609749) (lf 3441021) (lf 141838207991812) (lf 141838207991812)) (lf 7583670321) (lf 79730767945937) (lf 680055)) (node (lf 119309427875993) (lf 204857) (lf 12691468048692090159193) (lf 6936966693391561605373))) (node (node (node (lf 2617319431) (lf 3506473) (lf 141838207991812) (lf 141838207991812)) (lf 1141088289) (lf 8860041413) (lf 18147378438241)) (node (node (lf 96217938927759) (lf 3473751) (lf 141838207991812) (lf 141838207991812)) (lf 1532077) (lf 14832672973) (lf 3020824685)) (node (node (lf 30238650294295) (lf 123151746056222) (lf 141838207991812) (lf 141838207991812)) (lf 12282405043) (lf 155731) (lf 1728759)) (node (lf 80824776237211) (lf 16845594811) (lf 14967087323) (lf 6510583937))) (node (node (node (lf 1122313) (lf 3522869) (lf 141838207991812) (lf 141838207991812)) (lf 123704790163617) (lf 74231464927431) (lf 88527934726369)) (node (node (lf 7674566185379739844753) (lf 3375461) (lf 141838207991812) (lf 141838207991812)) (lf 12684927149) (lf 14966989007) (lf 1648342757620449391)) (node (lf 100614374891671) (lf 5460974939523358539957) (lf 1531234872986402904) (lf 14430298359)) (node (lf 85837127663770810016071709) (lf 68721423327293) (lf 15951308005469) (lf 3318163))) (node (node (node (lf 110511187353737) (lf 3473729) (lf 141838207991812) (lf 141838207991812)) (lf 6912598055) (lf 99132212824727516806152265) (lf 1603301263117451362)) (node (node (lf 1220629) (lf 3211631) (lf 141838207991812) (lf 141838207991812)) (lf 12819243183) (lf 62127306547281) (lf 111222946652335306103947377)) (node (lf 84628054252186993632133145) (lf 83024336593079) (lf 5534915056898970157271) (lf 33542420570237)) (node (lf 1302559) (lf 2080825407) (lf 47834863509599) (lf 3375377)))) (node (node (node (node (lf 4630683653) (lf 3490077) (lf 141838207991812) (lf 141838207991812)) (lf 13745841758241) (lf 11806492685521824219198) (lf 10672103647)) (node (node (lf 95118293082253) (lf 3244369) (lf 141838207991812) (lf 141838207991812)) (lf 604446757) (lf 4631175245) (lf 843881)) (node (node (lf 99514729078933) (lf 85763787194384) (lf 141838207991812) (lf 141838207991812)) (lf 132500883366065) (lf 132506252320977) (lf 417915)) (node (lf 7969822176950686498969) (lf 10202022073) (lf 84126130249945) (lf 12819751169))) (node (node (node (lf 4765048839) (lf 3244331) (lf 141838207991812) (lf 141838207991812)) (lf 53327455002657) (lf 56630687899719) (lf 106386653294212823728767073)) (node (node (lf 113811198828687) (lf 3359067) (lf 141838207991812) (lf 141838207991812)) (lf 2483429421) (lf 9464291533) (lf 3020922989)) (node (node (lf 47829225824279) (lf 123151746252854) (lf 141838207991812) (lf 141838207991812)) (lf 9866502323) (lf 9866764499) (lf 1466619)) (node (lf 120409073885339) (lf 1946640445) (lf 5682723190073005408475) (lf 15101468929))) (node (node (node (lf 4899004425) (lf 3506487) (lf 141838207991812) (lf 141838207991812)) (lf 1351717) (lf 74232538718407) (lf 5904111139455638421729)) (node (node (lf 7674638256167648854161) (lf 3506533) (lf 141838207991812) (lf 141838207991812)) (lf 15906349229) (lf 9598197967) (lf 96222771552495)) (node (lf 118208171499671) (lf 9002677730887683424437) (lf 103367511323955846357647447) (lf 6107930747)) (node (lf 121506035359901) (lf 139100369150141) (lf 105177579882629007613313117) (lf 3449251))) (node (node (node (lf 110511187435657) (lf 3227975) (lf 141838207991812) (lf 141838207991812)) (lf 56628540203047) (lf 75332184645833) (lf 108201443931164866220195943)) (node (node (lf 3556925461) (lf 3375473) (lf 141838207991812) (lf 141838207991812)) (lf 9597935791) (lf 62128917127249) (lf 97322417381617)) (node (lf 119307012071577) (lf 9076545786268794421431) (lf 5535131216487749664983) (lf 14019795771379120291965)) (node (lf 52231030366239) (lf 11732264364160487735359) (lf 17047732625503) (lf 3178773))))) (node (node (node (node (node (lf 1106053) (lf 3408153) (lf 141838207991812) (lf 141838207991812)) (lf 83023531090079) (lf 11745550527) (lf 118212198670559)) (node (node (lf 900803498022568073) (lf 3457353) (lf 141838207991812) (lf 141838207991812)) (lf 127002654138535) (lf 5018559341923764060361) (lf 109417447891175)) (node (node (lf 3556974613) (lf 3539313) (lf 141838207991812) (lf 141838207991812)) (lf 8781289794697579331759) (lf 101550359575824361128050769) (lf 6494406963009557479665)) (node (lf 119309427990681) (lf 1515577) (lf 40138684686425) (lf 121511941775613))) (node (node (node (lf 11074117765) (lf 3522847) (lf 141838207991812) (lf 141838207991812)) (lf 1677975585) (lf 598085) (lf 5830098986477832372447)) (node (node (lf 112711552966797) (lf 3424597) (lf 141838207991812) (lf 141838207991812)) (lf 10920940870399105990694) (lf 7315431501) (lf 110517093720297)) (node (node (lf 47830031081495) (lf 86863433105432) (lf 141838207991812) (lf 141838207991812)) (lf 131951060418737) (lf 79730767896785) (lf 2023669)) (node (lf 32437673631771) (lf 94905177962423457608597563) (lf 1794139) (lf 855805991501906176))) (node (node (node (lf 10134610055) (lf 3457325) (lf 141838207991812) (lf 141838207991812)) (lf 123705595519137) (lf 12027304204940626952263) (lf 114913529553121)) (node (node (lf 44532435591185) (lf 3342687) (lf 141838207991812) (lf 141838207991812)) (lf 7315169325) (lf 7449747535) (lf 95121515192557)) (node (node (lf 84023517546395086111260695) (lf 1835104) (lf 141838207991812) (lf 141838207991812)) (lf 11363284441192599011381) (lf 1409851481) (lf 12148777205)) (node (lf 51129505505309) (lf 1946591293) (lf 8389353565) (lf 3195139))) (node (node (node (lf 1677860873) (lf 3326269) (lf 141838207991812) (lf 141838207991812)) (lf 40997) (lf 603608808267825351) (lf 1884387)) (node (node (lf 82814444134824463330082835) (lf 3457383) (lf 141838207991812) (lf 141838207991812)) (lf 4228259887) (lf 1712209) (lf 11745747183)) (node (lf 118209782014103) (lf 93692562848043878316441655) (lf 103363969765253282903244887) (lf 14698914043)) (node (lf 121505498439837) (lf 139098758422717) (lf 86325421940957) (lf 3178761)))) (node (node (node (node (lf 1089541) (lf 3522841) (lf 141838207991812) (lf 141838207991812)) (lf 7010402341630424383647) (lf 2215092287) (lf 14430249183)) (node (node (lf 42333143965709) (lf 3195211) (lf 141838207991812) (lf 141838207991812)) (lf 3288637479) (lf 745551) (lf 6125427048836956487911)) (node (node (lf 83417800032822872131125269) (lf 3309947) (lf 141838207991812) (lf 141838207991812)) (lf 7583686705) (lf 79728083591377) (lf 6494190803421314777329)) (node (lf 119306206748825) (lf 1678172217) (lf 1678516313) (lf 6937038755384451350781))) (node (node (node (lf 7231862348606289805445) (lf 3408169) (lf 141838207991812) (lf 141838207991812)) (lf 6509813793) (lf 73131282211013) (lf 44536194375777)) (node (node (lf 43432789811215) (lf 3359063) (lf 141838207991812) (lf 141838207991812)) (lf 483373) (lf 13222158541) (lf 1941613)) (node (node (lf 30237039730711) (lf 100059183284252) (lf 141838207991812) (lf 141838207991812)) (lf 1275502643) (lf 1728595) (lf 1466613)) (node (lf 10404369013426501156891) (lf 12014051515) (lf 8255168603) (lf 2105473))) (node (node (node (lf 13355901063) (lf 3424565) (lf 141838207991812) (lf 141838207991812)) (lf 79724861956257) (lf 127007486189767) (lf 114913529536737)) (node (node (lf 82209907429036952245075985) (lf 3473761) (lf 141838207991812) (lf 141838207991812)) (lf 11074412717) (lf 1007214671) (lf 1957999)) (node (lf 74227706437783) (lf 90722394382517) (lf 1531234874596982866) (lf 1892599)) (node (lf 51131384602653) (lf 8388845629) (lf 8389402717) (lf 3260675))) (node (node (node (lf 79791760533807327124439049) (lf 3375425) (lf 141838207991812) (lf 141838207991812)) (lf 1368103) (lf 99132212824723117954351177) (lf 2483593325)) (node (node (lf 10403111059) (lf 3244397) (lf 141838207991812) (lf 141838207991812)) (lf 7449403439) (lf 62128917176401) (lf 111224127460115611757953137)) (node (lf 4950017105945) (lf 93696104550835243178197047) (lf 83028094902487) (lf 2072701)) (node (lf 8117414146138700988573) (lf 3691470911) (lf 702673707090002141) (lf 3293453)))) (node (node (node (node (lf 4630585349) (lf 3326235) (lf 141838207991812) (lf 141838207991812)) (lf 8191210130731634524319) (lf 11806060348754226544702) (lf 10672152799)) (node (node (lf 86320589447309) (lf 3342667) (lf 141838207991812) (lf 141838207991812)) (lf 7046832167) (lf 1794255) (lf 1908841)) (node (node (lf 73128060592277) (lf 3473789) (lf 141838207991812) (lf 141838207991812)) (lf 139313) (lf 123708548686033) (lf 417911)) (node (lf 6789014396645300945049) (lf 84124787728569) (lf 110516019847385) (lf 6936966693391561654525))) (node (node (node (lf 4764803079) (lf 3522857) (lf 141838207991812) (lf 141838207991812)) (lf 53327455035425) (lf 1630279) (lf 106390194852906591895404641)) (node (node (lf 113810124972175) (lf 3490135) (lf 141838207991812) (lf 141838207991812)) (lf 1532079) (lf 15906414797) (lf 42339587203181)) (node (node (lf 47830836338711) (lf 1294366) (lf 141838207991812) (lf 141838207991812)) (lf 12550840499) (lf 6107619411) (lf 1466615)) (node (lf 102815008792731) (lf 9224065689066677960891) (lf 14161780955) (lf 6510485633))) (node (node (node (lf 1140908041) (lf 3359031) (lf 141838207991812) (lf 141838207991812)) (lf 648601919695339681) (lf 74232538669255) (lf 9445669833223805059297)) (node (node (lf 7674638242973777772689) (lf 3391845) (lf 141838207991812) (lf 141838207991812)) (lf 9463701677) (lf 16040730831) (lf 1648342757620367471)) (node (lf 118206560936087) (lf 9002749801675592450229) (lf 1761367) (lf 12282814711)) (node (lf 81924422066333) (lf 68721423261757) (lf 8389238877) (lf 3326211))) (node (node (node (lf 84122371399817) (lf 3506497) (lf 141838207991812) (lf 141838207991812)) (lf 470212647) (lf 114912187179209) (lf 1603301263117484136)) (node (node (lf 15944596480021) (lf 3244399) (lf 141838207991812) (lf 141838207991812)) (lf 9598017711) (lf 62128917160017) (lf 128109011394801)) (node (lf 84628054252186994437439513) (lf 135799820984503) (lf 5535131229681083941079) (lf 33541346828413)) (node (lf 34636160000031) (lf 2080759871) (lf 17048537931871) (lf 3490065)))) (node (node (node (node (lf 4630814725) (lf 3522845) (lf 141838207991812) (lf 141838207991812)) (lf 9347795247137) (lf 11806492685521824186430) (lf 13893296351)) (node (node (lf 112710479126669) (lf 3293521) (lf 141838207991812) (lf 141838207991812)) (lf 604446769) (lf 6241787981) (lf 40139758559337)) (node (node (lf 810720511164301461) (lf 86863433039888) (lf 141838207991812) (lf 141838207991812)) (lf 132500883349681) (lf 79729694187729) (lf 680035)) (node (lf 7969822176951491805337) (lf 4228358203) (lf 109966196916441) (lf 12819620097))) (node (node (node (lf 9597689991) (lf 3260715) (lf 141838207991812) (lf 141838207991812)) (lf 6509764641) (lf 3854129766471) (lf 106386653294212823460331617)) (node (node (lf 927837189743706255) (lf 3391835) (lf 141838207991812) (lf 141838207991812)) (lf 4094042157) (lf 5166151311110167986381) (lf 13429427885833922150509)) (node (node (lf 47832447049751) (lf 1490998) (lf 141838207991812) (lf 141838207991812)) (lf 1482805) (lf 9866797267) (lf 1728739)) (node (lf 837749805644218523) (lf 8389091389) (lf 1810525) (lf 123711233433857))) (node (node (node (lf 1140891657) (lf 3522871) (lf 141838207991812) (lf 141838207991812)) (lf 3557138469) (lf 74232538783943) (lf 5904111139455369986273)) (node (node (lf 1543675923) (lf 3539301) (lf 141838207991812) (lf 141838207991812)) (lf 15905956013) (lf 16040845519) (lf 13893509359)) (node (lf 118209782112407) (lf 9002677730887683473589) (lf 103363969549093694123737175) (lf 3960447099)) (node (lf 103913312444573) (lf 139098758537405) (lf 139103322202333) (lf 3482023))) (node (node (node (lf 684626317056983177) (lf 3342663) (lf 141838207991812) (lf 141838207991812)) (lf 56625319043111) (lf 8560262142083108225225) (lf 108200263339544148808892519)) (node (node (lf 2750725431317) (lf 3408241) (lf 141838207991812) (lf 141838207991812)) (lf 16040386735) (lf 9352358994001) (lf 114916214038769)) (node (lf 75327352266905) (lf 9076473728674756493495) (lf 1777753) (lf 14019795762583027269757)) (node (lf 86441664153394334543380511) (lf 87423456862399) (lf 17048269447263) (lf 3211543))))) (node (node (node (node (node (lf 1204357) (lf 3424537) (lf 141838207991812) (lf 141838207991812)) (lf 105013495210143) (lf 10671808703) (lf 14698684639)) (node (node (lf 1155085) (lf 3490121) (lf 141838207991812) (lf 141838207991812)) (lf 127002654204071) (lf 5018559341923764043977) (lf 91825261846759)) (node (node (lf 335781909) (lf 3359091) (lf 141838207991812) (lf 141838207991812)) (lf 1450033) (lf 101550359647881955165978705) (lf 6494190790227443695857)) (node (lf 75327352250521) (lf 3557220409) (lf 13750405619801) (lf 121511941677309))) (node (node (node (lf 11074183301) (lf 3211559) (lf 141838207991812) (lf 141838207991812)) (lf 53327991922721) (lf 336142405) (lf 1843297)) (node (node (lf 1171471) (lf 3473749) (lf 141838207991812) (lf 141838207991812)) (lf 10920940870399106088998) (lf 872980557) (lf 16108011753)) (node (node (lf 3850371276823) (lf 123151746007064) (lf 141838207991812) (lf 141838207991812)) (lf 1466419) (lf 79730768093393) (lf 2056437)) (node (lf 50029859676187) (lf 12819341499) (lf 6376104027) (lf 855805990965035264))) (node (node (node (lf 11208351879) (lf 3522861) (lf 141838207991812) (lf 141838207991812)) (lf 79724861972641) (lf 12027304213736719974471) (lf 141301808619745)) (node (node (lf 44533509333009) (lf 3375457) (lf 141838207991812) (lf 141838207991812)) (lf 7315365933) (lf 1007296591) (lf 94574913388781)) (node (node (lf 87421040664727) (lf 1884262) (lf 141838207991812) (lf 141838207991812)) (lf 11363284441192867446837) (lf 1409851485) (lf 5839315063)) (node (lf 51128700198941) (lf 8389042237) (lf 1946902621) (lf 3219847))) (node (node (node (lf 40133852274697) (lf 3211583) (lf 141838207991812) (lf 141838207991812)) (lf 73129671368869) (lf 1646665) (lf 4631404643)) (node (node (lf 10134659219) (lf 3506535) (lf 141838207991812) (lf 141838207991812)) (lf 1007034415) (lf 53331213541457) (lf 783739600297132271)) (node (lf 6715218412051562168471) (lf 93696104622906030550351927) (lf 122609708245207) (lf 12551430395)) (node (lf 6936606357037222412445) (lf 1135001676178473149) (lf 86328643166429) (lf 3326217)))) (node (node (node (node (lf 872488965) (lf 3244315) (lf 141838207991812) (lf 141838207991812)) (lf 8190993962347835687071) (lf 8657444927) (lf 87425604657375)) (node (node (lf 9887797112473431179277) (lf 3244363) (lf 141838207991812) (lf 141838207991812)) (lf 3825508391) (lf 181425459019852) (lf 6125210880452889215207)) (node (node (lf 86321931640981) (lf 3375485) (lf 141838207991812) (lf 141838207991812)) (lf 368689) (lf 132506252337361) (lf 1007735)) (node (lf 119309427974297) (lf 434233) (lf 1678319705) (lf 6936966697790413422845))) (node (node (node (lf 1105927) (lf 3424553) (lf 141838207991812) (lf 141838207991812)) (lf 1677959201) (lf 13691846853) (lf 70924473442401)) (node (node (lf 9961593105863262994447) (lf 3408215) (lf 141838207991812) (lf 141838207991812)) (lf 163831125229612) (lf 14832771277) (lf 8389533805)) (node (node (lf 47829225775127) (lf 123151746039836) (lf 141838207991812) (lf 141838207991812)) (lf 3959873587) (lf 712787) (lf 2056439)) (node (lf 10404369013425695850523) (lf 10403438779) (lf 1812717659) (lf 53333898272897))) (node (node (node (lf 13356032135) (lf 3473717) (lf 141838207991812) (lf 141838207991812)) (lf 123705327067297) (lf 74230928056519) (lf 141301808603361)) (node (node (lf 75326010024081) (lf 3490145) (lf 141838207991812) (lf 141838207991812)) (lf 12685025453) (lf 7449862223) (lf 43437622435951)) (node (lf 100615985504407) (lf 134701248880821) (lf 1531234872986370130) (lf 1761527)) (node (lf 85837127663775208867840029) (lf 15945938935869) (lf 1946951773) (lf 3285391))) (node (node (node (lf 84122371416201) (lf 3408193) (lf 141838207991812) (lf 141838207991812)) (lf 3691372583) (lf 99132212824727516000862281) (lf 1603318857987850338)) (node (node (lf 14161240211) (lf 3309933) (lf 141838207991812) (lf 141838207991812)) (lf 7449600047) (lf 9352359043153) (lf 111222946868494894346649713)) (node (lf 84626873444406688246579225) (lf 93696104550835243178147895) (lf 83026484388055) (lf 51134606565501)) (node (lf 8117414146137895682205) (lf 2080858175) (lf 702700094026891485) (lf 3326221)))) (node (node (node (node (lf 4630618117) (lf 3391773) (lf 141838207991812) (lf 141838207991812)) (lf 8191210130731634475167) (lf 11806492694318454112318) (lf 14430200031)) (node (node (lf 95116682469517) (lf 3178833) (lf 141838207991812) (lf 141838207991812)) (lf 604381221) (lf 14631420108) (lf 7584145513)) (node (node (lf 99516339658901) (lf 3506557) (lf 141838207991812) (lf 141838207991812)) (lf 925745) (lf 132504641708241) (lf 811131)) (node (lf 7969606017362712248473) (lf 12081086649) (lf 84127740780761) (lf 16041074945))) (node (node (node (lf 2617434119) (lf 3162411) (lf 141838207991812) (lf 141838207991812)) (lf 6509797409) (lf 47834058006599) (lf 106386653078044439661494369)) (node (node (lf 96217938845839) (lf 3539287) (lf 141838207991812) (lf 141838207991812)) (lf 12483674284) (lf 15906611405) (lf 24747401158765)) (node (node (lf 47832446951447) (lf 123151746236468) (lf 141838207991812) (lf 141838207991812)) (lf 9866485939) (lf 1275781203) (lf 1859835)) (node (lf 120407194837147) (lf 1548349) (lf 10403684571) (lf 16175309057))) (node (node (node (lf 1677778953) (lf 3408183) (lf 141838207991812) (lf 141838207991812)) (lf 1008885491838468257) (lf 127008023109831) (lf 5903894971071571149025)) (node (node (lf 7674638256167917306001) (lf 3424613) (lf 141838207991812) (lf 141838207991812)) (lf 15906152621) (lf 14966907087) (lf 15504122095)) (node (lf 118209782161559) (lf 9002677744081554522293) (lf 39039038857303) (lf 12282683639)) (node (lf 103914654621853) (lf 95509714668210967082909757) (lf 1946787933) (lf 3350935))) (node (node (node (lf 110510650466441) (lf 3522881) (lf 141838207991812) (lf 141838207991812)) (lf 6912663591) (lf 75330573885641) (lf 1892455)) (node (node (lf 1677877269) (lf 3309935) (lf 141838207991812) (lf 141838207991812)) (lf 16040468655) (lf 9352359026769) (lf 114914871861489)) (node (lf 84628054252186994437423129) (lf 83024336642231) (lf 5535131216486944407767) (lf 33541346664573)) (node (lf 52228346044447) (lf 17046121701439) (lf 43436548563039) (lf 3522833)))) (node (node (node (node (lf 10000343173) (lf 3359007) (lf 141838207991812) (lf 141838207991812)) (lf 1946411041) (lf 11806492685521824186428) (lf 87425067704543)) (node (node (lf 112711552868493) (lf 3342673) (lf 141838207991812) (lf 141838207991812)) (lf 10920508551222620618790) (lf 7315529805) (lf 4899872873)) (node (node (lf 1237015) (lf 123151745941520) (lf 141838207991812) (lf 141838207991812)) (lf 79176381350065) (lf 79730767929553) (lf 417891)) (node (lf 7969822176951491788953) (lf 8254890043) (lf 83577917849817) (lf 12819620079))) (node (node (node (lf 10134560903) (lf 3309867) (lf 141838207991812) (lf 141838207991812)) (lf 6509699105) (lf 3855203508295) (lf 106386653294212823460315233)) (node (node (lf 927837191354237071) (lf 3277149) (lf 141838207991812) (lf 141838207991812)) (lf 872816685) (lf 1695823) (lf 112716922364141)) (node (node (lf 47832446853143) (lf 123151746400328) (lf 141838207991812) (lf 141838207991812)) (lf 11547355619381) (lf 80278980313299) (lf 1466595)) (node (lf 981886983147323547) (lf 68723033989181) (lf 6510305373) (lf 123161410502913))) (node (node (node (lf 1677762569) (lf 3522875) (lf 141838207991812) (lf 141838207991812)) (lf 368677) (lf 603600011637883079) (lf 5904111139455369969889)) (node (node (lf 5570207763) (lf 3359079) (lf 141838207991812) (lf 141838207991812)) (lf 8707493810103840538797) (lf 9598394575) (lf 11746025711)) (node (lf 100614374940823) (lf 1499191) (lf 103363969765266476237520983) (lf 3960168571)) (node (lf 121505498488989) (lf 86323274096829) (lf 86326764069085) (lf 3514795))) (node (node (node (lf 900799099170766985) (lf 3375433) (lf 141838207991812) (lf 141838207991812)) (lf 10847144885805367279655) (lf 5018487279930874314953) (lf 108200263123375764741619815)) (node (node (lf 29139004497941) (lf 3441009) (lf 141838207991812) (lf 141838207991812)) (lf 9598132399) (lf 9353432735825) (lf 114914603409649)) (node (lf 119307817377945) (lf 9076473715480616960183) (lf 6510272601) (lf 14019795762581685092477)) (node (lf 86441664369567116657164319) (lf 12282454207) (lf 17047732543583) (lf 3227927))))) (node (node (node (node (node (lf 1204359) (lf 3473689) (lf 141838207991812) (lf 141838207991812)) (lf 78625216094367) (lf 10671743167) (lf 87425873092831)) (node (node (lf 15943254286349) (lf 3539273) (lf 141838207991812) (lf 141838207991812)) (lf 73679494299815) (lf 647245) (lf 91822577541351)) (node (node (lf 3557007381) (lf 3391859) (lf 141838207991812) (lf 141838207991812)) (lf 385073) (lf 123708548702417) (lf 6494190803421583229169)) (node (lf 101715631317145) (lf 13747452567609) (lf 13748795007065) (lf 103918681891069))) (node (node (node (lf 13221666949) (lf 3227943) (lf 141838207991812) (lf 141838207991812)) (lf 1141104673) (lf 630853) (lf 18148183760993)) (node (node (lf 17042900131855) (lf 3490133) (lf 141838207991812) (lf 141838207991812)) (lf 10920940870399106088996) (lf 7315628109) (lf 13423657193)) (node (node (lf 30238650343447) (lf 1245208) (lf 141838207991812) (lf 141838207991812)) (lf 3691421747) (lf 5313743267103774458065) (lf 1859829)) (node (lf 50029054386203) (lf 10403422395) (lf 1812701275) (lf 855805990965002496))) (node (node (node (lf 13355835527) (lf 3375413) (lf 141838207991812) (lf 141838207991812)) (lf 123705327083681) (lf 12027304213737256894535) (lf 88524713615585)) (node (node (lf 82208726765345446924763153) (lf 3408225) (lf 141838207991812) (lf 141838207991812)) (lf 7314972717) (lf 6375923791) (lf 94571692163309)) (node (node (lf 100615180198039) (lf 1966192) (lf 141838207991812) (lf 141838207991812)) (lf 11363284441192867495989) (lf 1531261262876049490) (lf 3691831415)) (node (lf 51131384553501) (lf 1946525757) (lf 15951307956317) (lf 3227907))) (node (node (node (lf 4899086345) (lf 3277119) (lf 141838207991812) (lf 141838207991812)) (lf 12081004709) (lf 4953238724681) (lf 4631404649)) (node (node (lf 10403094675) (lf 3539303) (lf 141838207991812) (lf 141838207991812)) (lf 7449485359) (lf 62127306563665) (lf 1974385)) (node (lf 7896026192357752979607) (lf 93696104550848436512423991) (lf 83026484338903) (lf 1794299)) (node (lf 8117197977754633715869) (lf 1134992879548580029) (lf 86328643002589) (lf 3178765)))) (node (node (node (node (lf 1409359877) (lf 3277083) (lf 141838207991812) (lf 141838207991812)) (lf 8191210135129949470879) (lf 8657313855) (lf 13893378271)) (node (node (lf 9887797121269524201485) (lf 3260747) (lf 141838207991812) (lf 141838207991812)) (lf 604282919) (lf 1695949) (lf 6125210880453694521575)) (node (node (lf 99516071174293) (lf 3391869) (lf 141838207991812) (lf 141838207991812)) (lf 1141219377) (lf 79729694204113) (lf 811127)) (node (lf 119309428072601) (lf 1678155833) (lf 13748795088985) (lf 6936966693392366911741))) (node (node (node (lf 1543577607) (lf 3457321) (lf 141838207991812) (lf 141838207991812)) (lf 53327991906337) (lf 8860008645) (lf 70923936571489)) (node (node (lf 87420235292815) (lf 3424599) (lf 141838207991812) (lf 141838207991812)) (lf 1433773) (lf 15906513101) (lf 5168308333)) (node (node (lf 47832447000599) (lf 1277980) (lf 141838207991812) (lf 141838207991812)) (lf 1275519027) (lf 745555) (lf 1859831)) (node (lf 10404369013425695866907) (lf 10403340475) (lf 104573043176841497333694555) (lf 7584325761))) (node (node (node (lf 7305658333200028598407) (lf 3506485) (lf 141838207991812) (lf 141838207991812)) (lf 123704790196385) (lf 127008023060679) (lf 88524713566433)) (node (node (lf 6493974564662328541329) (lf 3539297) (lf 141838207991812) (lf 141838207991812)) (lf 15906250925) (lf 13356376271) (lf 25845436391535)) (node (lf 118208171548823) (lf 134701248913589) (lf 1531234872986402898) (lf 1499383)) (node (lf 85837127663770810821328925) (lf 68722497069117) (lf 68724644913245) (lf 3293443))) (node (node (node (lf 110510650482825) (lf 3440961) (lf 141838207991812) (lf 141838207991812)) (lf 470147111) (lf 99132212824727516806168649) (lf 1603301265801805922)) (node (node (lf 7748434236364146507923) (lf 3342701) (lf 141838207991812) (lf 141838207991812)) (lf 11208630447) (lf 53331213525073) (lf 111222946652335306103963761)) (node (lf 84628054252200187771666457) (lf 83025947205815) (lf 9076689919051204067543) (lf 51134606614653)) (node (lf 8117414146137895731357) (lf 3154567231) (lf 1826911) (lf 3211535)))) (node (node (node (node (lf 2483200005) (lf 3440925) (lf 141838207991812) (lf 141838207991812)) (lf 1318945) (lf 11806492685522361090110) (lf 87425604608223)) (node (node (lf 112708868513933) (lf 3211601) (lf 141838207991812) (lf 141838207991812)) (lf 7046832165) (lf 1679437) (lf 4899790953)) (node (node (lf 99514729046165) (lf 3539325) (lf 141838207991812) (lf 141838207991812)) (lf 7583440945) (lf 79728083574993) (lf 680059)) (node (lf 7969822190144826032281) (lf 10202038457) (lf 84126130168025) (lf 14967234817))) (node (node (node (lf 4764917767) (lf 3195179) (lf 141838207991812) (lf 141838207991812)) (lf 1141055521) (lf 56630151028807) (lf 106386653294217221775278177)) (node (node (lf 113810124890255) (lf 3227993) (lf 141838207991812) (lf 141838207991812)) (lf 1417261) (lf 9464160461) (lf 5168406637)) (node (node (lf 30237039779863) (lf 1474612) (lf 141838207991812) (lf 141838207991812)) (lf 12550856883) (lf 14698602707) (lf 1728763)) (node (lf 120406389530779) (lf 3557253181) (lf 10403602651) (lf 15101567233))) (node (node (node (lf 40133852192777) (lf 3473719) (lf 141838207991812) (lf 141838207991812)) (lf 1008885491570032801) (lf 74231464976583) (lf 5904111143853684932833)) (node (node (lf 7674638256167648870545) (lf 3457381) (lf 141838207991812) (lf 141838207991812)) (lf 9463898285) (lf 16040648911) (lf 113814957596911)) (node (lf 100615985455255) (lf 9002677730887414988981) (lf 12649149227095) (lf 2056315)) (node (lf 103913849315485) (lf 86323811016893) (lf 1947181149) (lf 3416479))) (node (node (node (lf 110511187337353) (lf 3211591) (lf 141838207991812) (lf 141838207991812)) (lf 6912270375) (lf 128107668889801) (lf 21445242380391)) (node (node (lf 1946312725) (lf 3342703) (lf 141838207991812) (lf 141838207991812)) (lf 12819161263) (lf 9353432768593) (lf 141302882492657)) (node (lf 88520686493849) (lf 5534770924116560511159) (lf 5535131216487749714135) (lf 14019939886567196147837)) (node (lf 52231030399007) (lf 17045584797759) (lf 17048269496415) (lf 3391763)))) (node (node (node (node (lf 11074084997) (lf 3408159) (lf 141838207991812) (lf 141838207991812)) (lf 53328260358177) (lf 1613893) (lf 10672070879)) (node (node (lf 95118292983949) (lf 3375445) (lf 141838207991812) (lf 141838207991812)) (lf 10920940896786848186406) (lf 873078861) (lf 925801)) (node (node (lf 17043705503767) (lf 1179664) (lf 141838207991812) (lf 141838207991812)) (lf 131952939483313) (lf 132506252288209) (lf 417875)) (node (lf 1269787) (lf 1812455483) (lf 83576307237081) (lf 999929975670784256))) (node (node (node (lf 11208302727) (lf 3326251) (lf 141838207991812) (lf 141838207991812)) (lf 84123176919201) (lf 56630687948871) (lf 119311844499681)) (node (node (lf 1187857) (lf 3211615) (lf 141838207991812) (lf 141838207991812)) (lf 7315267629) (lf 4765392975) (lf 95124736319725)) (node (node (lf 84022336738614779920449559) (lf 1638472) (lf 141838207991812) (lf 141838207991812)) (lf 11363356511980776472629) (lf 4631273561) (lf 1466579)) (node (lf 981886983147339931) (lf 68721423376445) (lf 68725987041373) (lf 3162371))) (node (node (node (lf 40133852176393) (lf 3178813) (lf 141838207991812) (lf 141838207991812)) (lf 335978533) (lf 603608807730905287) (lf 1859683)) (node (node (lf 1812127763) (lf 3408231) (lf 141838207991812) (lf 141838207991812)) (lf 1433647) (lf 9598525647) (lf 13893427439)) (node (lf 118206560985239) (lf 21444705017911) (lf 103363969765253282097987671) (lf 1702392551024066683)) (node (lf 121508719714461) (lf 139099832230077) (lf 86328643117277) (lf 3547567))) (node (node (node (lf 900803497217278089) (lf 3408201) (lf 141838207991812) (lf 141838207991812)) (lf 74229317230759) (lf 5018559337524912242889) (lf 108200263123375765546926183)) (node (node (lf 1946361877) (lf 3457393) (lf 141838207991812) (lf 141838207991812)) (lf 16040583343) (lf 9353432932433) (lf 97324027945201)) (node (lf 101714020720793) (lf 9076473715481422266551) (lf 4899659865) (lf 14019795762581685141629)) (node (lf 86441664369562718342217759) (lf 10671841471) (lf 12912856002472501313631) (lf 3277079))))))
set_option maxRecDepth 65536 in
private def p2749050 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x252e10e83f1082d 0x253621c85830ab1 0x253e21f85f50ab1 0x1b44a8c0730011) (q (w 0xddc399837e92a7 0xdfe30a849486ef 0x20144aac7d91191 0xd44395835a92af) (w 0x46413283dd06a3 0x2566198837a86b7 0x7924adc52d0ab9 0x151a4aec2d105a6))) (q (q (w 0x22944afc7770e2e 0x235c3ec87db1222 0x108c34e867311aa 0xd5449b49618d5a) (w 0x1c403b800892c7 0x259e3eb88d292cb 0x1c442ad496991f6 0x1c943c745618ac2)) (q (w 0x40c1a047938f26 0x186c2b7478f864e 0x1f84455455b8e9a 0x214a4b6c87d12d7) (w 0x25c6400896f8fc2 0x40c193816f06ce 0x25d63eb890e92e7 0x18dc3bb8977918e)))) (q (q (q (w 0x15402e800092f3 0x1e8417d838092f7 0xf6c1f182b50806 0x16c424a497d8f26) (w 0x1ccc39e868a92ff 0x4bc2c0816e9303 0x1e943a784089307 0x1cdc3cf49858f3e)) (q (w 0x39c0dd49878e62 0xe9c0df41d383a6 0x2002073c1e703de 0xc4c48f498992d6) (w 0x181c24a498b80da 0x15724c7c611131b 0x12524c8c7130e3e 0x265630789938c0a))) (q (q (w 0x265e09d832706cd 0x2666296857f0a95 0x53c4cdc74d0ae5 0x43c08b8008933b) (w 0x6c408881e4933f 0x5140a580089343 0x15fc09d855e9347 0x15da4d2c52d0e92)) (q (w 0x11242b8c5710e62 0xdcc1aa49a78c12 0x25d447d43738e46 0x26ae37587771353) (w 0x21243eb886d0825 0x26be3308678935b 0x24fa4d8c7431291 0x249c4d9c9430b32))))) (q (q (q (w 0x20563eb8814936b 0x26de45587e1113d 0x205c3ec88a30a9d 0x1f8448287209373) (q (w 0x26ee1348352920b 0x21b24dec905113d 0x20ec15649bf8fae 0xb2c15a483b8f9a) (w 0x270e3e2888a9383 0x23124e2c7610f19 0x26dc2a649c78fc2 0x1d841ef878c9393))) (q (q (w 0x1f6442549cb8f6e 0x273e3e28836939b 0x274647187db1161 0x211a445c88b0919) (w 0x10141bb49d392de 0x275e38d867093ab 0x205c3ec884b0689 0x10141bd49d983a2)) (q (w 0x277649989db8e9e 0x231c4efc7d71141 0x278e330867a93c3 0x15644e3c9c71155) (w 0x23363ee88cc93cb 0x27a631d89e790e6 0x27624f5c9bf1091 0x1f64451854f0e3e)))) (q (q (q (w 0x15d24ecc1d1102e 0x1f6445149ed889e 0x26e64dc81d093df 0x213c3ee88a70a99) (w 0x18342b949f18686 0x188430c849493e7 0x14b42be854893eb 0x27de3b0878a8a93)) (q (w 0x1d3430f84510aed 0x1f5c450854e93f3 0x27f6228857093f7 0x14e400449ff8c16) (w 0x280e25584309403 0x21aa502c4830902 0x1edc4e24a078fc2 0x282e28f84829413))) (q (q (w 0x82a506c96f10d5 0x27341a34a0f847e 0xd52508c41310de 0x8fc1064a138e66) (w 0x285e4298364942b 0x1e4250cc51f0cb9 0x222a50dc5bb0d56 0x1f8447c488b8f8a)) (q (w 0x1c743384a1d91ba 0x20663ee8818943f 0x23ea510c2d50569 0x1f444484a238fae) (w 0x2896156848d107a 0xd52513c743126d 0x11440044a29866a 0xab43ea883e9457)))))) (q (q (q (q (w 0x28b63a7837a907f 0x1e32517ca2b0ae9 0xad2518c3e10e86 0xff42018a338d7e) (q (w 0x267630f899c946b 0x20de3e288370559 0x1ff251bc23f0329 0x12ac24147fd8f92) (w 0x1f5c4244a398902 0x28f608a89369477 0x28fe2f386bd0f25 0x290645387dd109d))) (q (q (w 0xe144f84a438686 0x165c4a04a45864e 0x2292524c93f148f 0x1534525c8d70fb6) (w 0x278431e4a4d8ce2 0x29460d88008949f 0xad2529c3e106a9 0x1ab43bb4a5587fa)) (q (w 0x29664f5841c94af 0xd161a2871f0a9d 0x229a52dca4f0aa1 0x280c2414a5d8fba) (w 0x297e30585709407 0x1e32530c5070929 0x8fc4984a638c92 0x1aac3c94a65849a)))) (q (q (q (w 0x29a6306857094cf 0x2344535c7e111b9 0x1cc439f837c94db 0x29be3a7837c8e63) (w 0x194a538c7630b71 0x16ec3c64a738bc2 0x29de2ef849494eb 0xab253cc71f0a99)) (q (w 0x178c4ca483d907a 0x91c309865a94f7 0x29fe2f28a3094fb 0x1b92540c2cd0569) (w 0x1e7c3d18a8385fe 0x1cac3c44a858ece 0x6dc2dc497d92fa 0x237433c453b8a76))) (q (q (w 0x5240044a878fc2 0x17440e84a8982a6 0x2a363aa837c9517 0x294e198874314a5) (w 0x2a3e0a881470011 0x2442548ca0d082d 0x1f644884a93939a 0x2a4e549877a952b)) (q (w 0x98418a8a59068d 0x2a66356877e952f 0xcfa54dc0790329 0x1f5c4248a9d84c2) (w 0x8cc31c4a9f90da 0x2a862e5877e8467 0xa7a551c261068d 0x4340044aa584c2))))) (q (q (q (w 0x2aa60cb8aa78226 0x105c555c9bf121d 0x2abe3eb882a955b 0x2ace14f8ab19092) (q (w 0x98418a869f067e 0x2ade089819c956b 0x2ae641687d910dd 0x125255dc7c11069) (w 0x2aec3f34abd8a2e 0x245a55dc08f055a 0xcfa3f3c77b0fbe 0x1c7c1a04abf9526))) (q (q (w 0x2b0e35686f09583 0x23c2491c22b1245 0x2202562c48d1386 0x2b264648ac78fb2) (w 0xbdc1434acb88de 0x2b3e3b0879e959b 0xad2568c7c90f8d 0x1f644164ad387be)) (q (w 0x2b4a56bc8fd15ab 0x2b444464ad387b2 0x1dea568c48d0002 0x2b6e31e8ad992ee) (w 0x19ba56ec26506ad 0x108c2a34adf8e2a 0x22843eb887e95c3 0x27842a34ae388d2)))) (q (q (q (w 0x11a2572c4230c7a 0x177c2dc4ae78846 0x1a745734ae9836a 0x23243ec888115cf) (w 0x2bb6193836495d7 0x26c0684aef870a 0xf6c1f182b495e3 0x29de2f38a7695e7)) (q (w 0x13e42e6823515c9 0x2bd6130867095cb 0x3ba3e9c7d50fa5 0x2bac31e4af7866a) (w 0x2be638d866c95d7 0x1f5c45088d30a8e 0x464088800895f7 0x2bfe19b874095fb))) (q (q (w 0x2164580c7dd1165 0x28a60888a289607 0xad2582c69f1549 0x1d8c3a04b07866e) (w 0x1734083854a9613 0x25de4bb863c9617 0x2c3613086a10ce1 0x24443ec88a315c1)) (q (w 0x105a588c77b161f 0x18da589c63713ce 0xf143c749e593ca 0x1d242ac4b15870e) (w 0x2ab43bd4b178a5a 0xd044f58416955b 0x2c6e27c863c9633 0x1c0258ecad90c6d))))))) (q (q (q (q (q (w 0x1de2167c709059e 0x1f5c4878b1f8d5a 0x1d244cb4b2190da 0x1c0416786c8932f) (q (w 0x2c9602682869647 0xad2593c2ef050d 0x2aac3bc4b298ed2 0x2cb658183689657) (w 0x2212597c3150839 0x2cce4188b318fba 0x107259ac2a508de 0x1f7c4054b37953e))) (q (q (w 0x244259cc1751017 0x1c5c2a54b3b93de 0x24444538b3d8ef6 0x212c42787d90fba) (w 0x2cfe41c82ac9097 0x2d0600087c70f92 0x2d0e3e487c70001 0x2a8a50bc7e1142d)) (q (w 0x152a5a2c3c51096 0x244438f87d91146 0x2d1e425877b0682 0x2d1a5a4c2610685) (w 0x2abc4504b47878a 0x2d1e1c78b46955f 0x1c0c38484af0d91 0x2d36350846c9697)))) (q (q (q (w 0x5ca5a7c1b3041d 0x1a45a64b5180c6 0x2d4e41f88f6969b 0x2c1e1408b0706f5) (w 0x20b25aac33106a5 0x1f7c419482d92aa 0x2d1e0818b4692ab 0x11ba42dc7df10b5)) (q (w 0x1a45abc4f90d3a 0xe1c193834296b3 0x6cc15a4b5b8206 0x21463ef885096bb) (w 0xd025afcac90c79 0x40c38c884b9096 0x2d1e5a3838f078a 0x152a5b0c06902e9))) (q (q (w 0x1c445b1c7771676 0x1c5c3bb4b658e1a 0x2d9e44f890d0a96 0x2d8e38c871f16c5) (w 0x12325b4c7150cd9 0xf5c15a4b6b911a 0x2aac3bf4b6d87ba 0x2dc638b877a96df)) (q (w 0x1f5c450890f0a8e 0x23fe3ed88fe96e7 0x18f43788b759196 0x18f4564846896ef) (w 0x2bae27c8aea96f3 0x5ca5bdc4f915cd 0x1440ba4b7d80d2 0x21243eb880296ff))))) (q (q (q (w 0x2e0e4b3887e9703 0x99e1a582d104cd 0xd0a5c2c3151609 0x1f5c42488a114f2) (q (w 0x2e1e4b3882a94f3 0x21d437887df1205 0x1fe00f807e9713 0xd0a5c5c2d106a9) (w 0x1f6c4414b8d8206 0x2dea5c8c807171f 0x2dee40387db1106 0xd62441c09303dd))) (q (q (w 0x21bc20d4b93864a 0x1a45bd8174972b 0x2e5e3618b5c96f7 0x151a5ccc9df1005) (w 0x1efc0004b9b8b92 0x6c410747bf8f82 0x20e412e82ac973b 0x2e7e436841c9073)) (q (w 0x20ba5d0c8a10fae 0x2e8e403882f8fb6 0x4bc4c189890abd 0x157a5d2c52d0e92) (w 0x21445c64ba7965a 0x4b402a81729753 0x1f243e380011757 0x152c5cc816e975b)))) (q (q (q (w 0x1d9c30c87a8975f 0x2ece09581729763 0x1f243e3897b0002 0x2ed60da849492f7) (w 0x21bc402c7d91009 0x106c5dcc16f176f 0x1d241f8836a9777 0x2efe3b087a0977b)) (q (w 0xd8a4dfc9bf1141 0x22aa1b5c36b0e26 0xc9c1b44a07940e 0x2f0638f855e86c7) (w 0x5ca5e1c0290011 0x2f1e20e8bc5976e 0x1de23f3c7e710e9 0x10143d44bc9878a))) (q (q (w 0x98435082a29797 0x2a465488aee979b 0x1dea577c09901a9 0x2f461a08bcf8e32) (w 0x21263eb8849121e 0x271c31d4bd3918e 0xc6c06a4bd58ac2 0x2f663b3849497af)) (q (w 0x1ea25edc1b101dd 0x2ce44674bdd87fe 0x24544278bd09673 0x2f864f3863c97bf) (w 0x23643394be38836 0x1cc0684be58fba 0x2fa608e819297cf 0x214c5f5c7e11051)))))) (q (q (q (q (w 0x2fb60da81e890a7 0x65a5d3c749174d 0x41c4254bef81e2 0xbe4143484b87a2) (q (w 0xec41d7874097e3 0x2fce4e38632875f 0x180424689c3117d 0x2fd617c80ce9387) (w 0xf925fbc09317cd 0xff43d44bf9874e 0x2fee1598769050e 0x2ea5eec76917b9))) (q (q (w 0x6c44b240bb85f2 0x2ffe189841c97fb 0xdb4600cb030abd 0xb441f3436d8e92) (w 0x274e4e983409807 0x301620d8a0d06d5 0x1532603c60d0ca9 0x133c32a4c098846)) (q (w 0x303635586ec9817 0x1dfc607cb3b0a8d 0x255414f4c118846 0x2ee65dc841c9827) (w 0x107260ac42308d9 0x212a60bc3cb045a 0x1f84468484b8bae 0x306e38e866e9833)))) (q (q (q (w 0x2cec3bd4c1d8686 0xf4408385d71332 0x1c242578702983f 0x308e17c80bc9843) (w 0xd5407280250011 0x16045d24c2596aa 0x309e03482a4974b 0x1c6c33c4c298d3a)) (q (w 0x2e41084c2b8abe 0x30be05880d6985b 0x3fc618c5d70a95 0x68c0d28a249867) (w 0x120428f86a4986b 0x6845a14c3788fa 0xab44e788249873 0x2640f749cf84fa))) (q (q (w 0x30f637082b49877 0x15ba54aca9511a9 0x182c2b74c3f8c12 0x310e21186709883) (w 0x311629b86030add 0x1d540ad85390ae9 0x31260ad8008988f 0x1c2a620c5931881)) (q (w 0x9a2625c7070d0a 0x146c24a4c4d85a2 0x31460688c4f8a1e 0x314e4ad89b70a95) (w 0x1e8a62ac7dd11c9 0x27442af4c578c26 0x315662a888498b3 0x26ee15883331375))))) (q (q (q (q (w 0x22442c7d711bd 0x1341be4c5b8232 0x9641a84c5d8096 0x30961988c2498bf) (w 0x318633e828d0cdd 0x19e2631c71b0cf9 0x31963768a1d943a 0x23f2633c96d08d9)) (q (w 0x23843768c698fb2 0x26dc2af4c6b8cf6 0x1d1421c857f1332 0x7c6264c6d8a5a) (w 0xd5a626c35706aa 0x31be08b819d003e 0x19f24b4c9690dd9 0x22cc38e87dd11ca))) (q (q (w 0xf442eb834498e3 0x198433e4345820e 0x157c638836c98e7 0x144c32e4c718e8a) (w 0x1f6446a436d8bc2 0x1df454a866e91ab 0x19b263ac6b904ba 0x540474c779496)) (q (w 0x138c2f7865a98f3 0x238e3ed88e298f7 0x19f4442c8851141 0x31fe2a5866118fb) (w 0x196a640c50d0cb5 0x2372641c50d0c12 0x5441444beb97d6 0x32161bc837b05de)))) (q (q (q (w 0x2d0255bc077156d 0x68c0d080a70152 0x321e10d81fd03fe 0x1a42644c89f0a8d) (w 0x2f944534c8b8866 0x22944268344914f 0xfc00e807c868b 0x2f960cd819706fa)) (q (w 0x65a646c7db11ad 0x300a647c19b003a 0x300e1ab8355074a 0x66c0cb810f12a5) (w 0x31a44404c9184a2 0x13f423886f118d3 0xa642384c9380ce 0x1f6446988810ce6))) (q (q (w 0x1bc447d88fd0fae 0x325e0588302992b 0x157a64cc28106f1 0x6cc1d94c6398c6) (w 0x327620f847c9937 0x3a464fcc5d0011 0xd422bbc5730aee 0x1ea2650c01d003e)) (q (w 0x3c462f4ca38d0e 0x329e3568c92994b 0x11c2654c4fd1585 0x1241434cab8846) (w 0x19c21bac2f706ea 0x198421187e111a2 0x32b621c855f1156 0x270260ccc191155)))))))) (q (q (q (q (q (q (w 0x30c449749c185e2 0x1bc2657c0f1022a 0x30da4d4c7771352 0x1f4c0004a039406) (q (w 0x7440448c348fa7 0xf4c658c21b039a 0x7f405580a9186a 0x86c40b882103fe) (w 0x32ce03384708153 0xdf265ac4231925 0x254c0ce4cb7850a 0x32440a88147133e))) (q (q (w 0x32ee21c8c709973 0x35a65ec0b10425 0x1b541444cbf815e 0x1d3c3d083790dba) (w 0x405380c89983 0x1f2444a87c70a02 0x1234444888d0f82 0x3dc14c86b70bfa)) (q (w 0x153c338866d190e 0x1fc444f88d11042 0x237447087e10fb2 0x151a46ec5d70a5a) (w 0x229464385558aaa 0x235c3eb87db103e 0x19ec146867111a6 0x19842d188dd0cf2)))) (q (q (q (w 0x10ac4a284950e8a 0x1c1c36586d50db6 0x1b9c31284650a3e 0x107c2eb852d0016) (w 0x1c1c3ce865291bb 0x237421685190962 0xadc16c82d70056 0x33041f483a507ce)) (q (w 0xcc41c18725069e 0x24bc3b583891276 0xff41d48cc0869f 0xf9c1a78adc91bb) (w 0x554547894111ba 0xcc408e817702a2 0x94448f89330ed6 0x24ec10b8247049a))) (q (q (w 0x10c21a7c3830712 0x1e74329828d8962 0x234e28f847d0e0e 0x205c2ac81f50399) (w 0x228c3eb87d9115a 0x31b44cc84391142 0x14b4469893f0afe 0x251416c89410e8a)) (q (w 0xa142eb83e714be 0x45c4cf83a518ba 0x6644ac837d01e2 0x24cc3b58331069e) (w 0x93449783cb0e9e 0x24ec1c18217048e 0x1c944c2434f8712 0xb6438383570c8e))))) (q (q (q (w 0xa241f386d505a2 0xdf41d28403007e 0xd3c0bd818512b2 0x24ec19883830e9e) (q (w 0x934123876b0712 0x29562018a54869f 0xd4439282651982 0x5dc0a88c25151e) (w 0x147c62546478662 0xb5401f807d0512 0x1f61a8819904ca 0x234c61b86c10861))) (q (q (w 0x266421c8c7c91a7 0x19844698c7d927e 0x297c4a089450e8a 0x267c62e82850bae) (w 0x1f40788117030a 0x100c1fe826b056a 0x191c3a7895906fa 0x24ec1988383069e)) (q (w 0x944126892f0712 0x146428f842c869f 0xb6416b870b0056 0x191c46e83e705a2) (w 0x5dc0bd8151151e 0x234e126876b0662 0x147c4a28697127d 0xb64381870b0daa)))) (q (q (q (w 0x1d3c4ac83a507ce 0x235e349824d0ed6 0x251434b8a0b127d 0x6144cf8c5d050a) (w 0x100c1fe82b500fa 0x235c3a7895906fa 0xe0c1a7869311a6 0x9441c4893b0662)) (q (w 0xc7415983e6869f 0x69456848d3859a 0x19f40e681330992 0x237c40b80a90cf6) (w 0x21c2f787d70fb2 0x125c3cf88a11146 0x10c437c854f1372 0x1c9461b8a03083e))) (q (q (w 0x251433087450bae 0x1d143308c7d0a5a 0x297c4a289410d32 0xb462e82850bae) (w 0x3c408b8185133e 0x27041358b5506a2 0x25641be83e907fa 0xd3c46986470e9e)) (q (w 0xe2449d83310706 0x91c49982170ed6 0x24bc1e58251123e 0x15fc238434f849a) (w 0x964042802b083e 0x1fd444082a10196 0x23f43ef87d91066 0x19c27e86ef1206)))))) (q (q (q (q (w 0x1a144ca8a39127e 0x1e843d186870d96 0x9ac15983a90512 0x24fc2bf8c929067) (q (w 0x1a1c4ca86ad1472 0x107c3d087a30d0a 0x2b74144802b0e4a 0xf9c15782d105ae) (w 0x1dac19883791066 0x1dfa419c74f0f5e 0x243c168c6ad0bae 0xfa420c886d0fae))) (q (q (w 0x24bc440c3cb15bb 0x1a7c41982a18f5e 0xfa436587a09067 0x21b447d84190dda) (w 0x175c3bf890f0fae 0x20cc61283730e4a 0x2a3c4a0869f0d5a 0x5dc0bd815102aa)) (q (w 0x94448f82170662 0x1ebc126892f0796 0x1d3c56e89589067 0xd3c4a387af1066) (w 0x85c126892f0796 0xd3e1c4893b0706 0x21fc6438c7b08e1 0x151c45087d7103e)))) (q (q (q (w 0x2db415b892f0bae 0x23741f48403056a 0x329a63dc3311982 0x108c63d89470f5e) (w 0x24fc29686a10afe 0x1444a98965123e 0x2c637819d0e4a 0x2a3c499899f1282)) (q (w 0x5340a88155028e 0x2f9263dc331023a 0x324408789650e9e 0x31ec5f2c1970336) (w 0x32840ce4c7b8662 0x2f940a88a8f133e 0xcc41c1834f18f6 0x7f21a7c3891276))) (q (q (w 0x20842a68547038a 0x22bc3f087d9113e 0x15fc211855d1156 0xbec1bc48af8a5a) (w 0x1d8420187a11043 0xbdc1be41c58e9e 0x318263dc33112b2 0x1f843ee88d111ca)) (q (w 0x198434c88ab1166 0xf640e282b49157 0xcc41c188b387be 0xd3c4a483891276) (w 0x1e2c1fe8a2091cb 0x1d3c3b081c512b2 0x23941aa835302ee 0xe2449d83310706))))) (q (q (q (q (w 0x23961a789b11292 0x23946378a8f17c9 0xcc41c1834f1362 0x32e21a7c3891276) (w 0xd3c189891f04a2 0xd3e1c183891276 0x256264cc7531931 0x2e2c1ab4cb98ea6)) (q (w 0x31b40fa85589717 0x182c4cd4c6d8872 0x14001816683eb 0xfc324819a82cf) (w 0x15de08b899f0aee 0x1bb262fc3b518bd 0x1b2c511c90f1446 0xde42eb8bfb0efe))) (q (q (w 0xed415083e7125e 0x2e2c10b824d0c92 0x1d3c3d58c6f06aa 0x25243dc89470d5a) (w 0x1ea2637c3310f6e 0x106437683e90d96 0x243c3eb886d11f6 0x192449783cb05a2)) (q (w 0x25243d58217049a 0x1c943dc89470f6e 0x24fc2bf8cb48c93 0x6744a98965123e) (w 0x1a7c3568c6f0c92 0x1d3c4a48947062a 0x2a3c4cf87b70f72 0x31be3d58151028e)))) (q (q (q (w 0x25244a3888112b1 0x24bc3db87b90e9e 0x1eac0cb8217049a 0x153c64e893e9103) (w 0x19443eb88a11332 0xfc20c819b10da 0x31741e585d707d2 0x1d3c4a4895906fa)) (q (w 0x24bc29682310f6e 0x22040788115133e 0x31bc648891f0626 0xdf2637c3310f56) (w 0x55419887550aee 0x29543948b8a8aef 0x5544ac857703ea 0xe0c63789410eaa))) (q (q (w 0x24ea1a7c331069e 0xd3e1a78c6f8712 0x256243ac7df10e9 0x5e416a857794aa) (w 0x2b4c1aa835313ee 0xcc43db8743038a 0x149406c4c918e9e 0x317601181ee9103)) (q (w 0x1b5462586430f3d 0x31ce21c8c729897 0x2522327c64f0325 0x1a9c5a54c919922) (w 0xad436e828105de 0x29541bc87b911ba 0xbcc5b648dd8e9e 0x138c49780d917ee))))))) (q (q (q (q (q (w 0x324c64a85d7123e 0xc543d786ad12c2 0x96401188dd128e 0x16646128b8b06ae) (q (w 0x5f40c081510ed6 0x5e454786a10846 0x5a431289b50662 0x15ec1c18c6f1922) (w 0x1e7432c4c25869e 0x10b428c84b10e0e 0xb5c16682d90056 0x330452a826506a2))) (q (q (w 0x157a660c3310f72 0x22ae3a284391156 0x183c04b8c2317cd 0x1d3c1bc87a3132a) (w 0x1a2c26b845c812f 0x303c1684be78d1a 0xed45b6892f0bae 0x303e165831e85a3)) (q (w 0x308c16880d706a2 0x25c32287a90dbe 0x25145f383750502 0x325448f84e31156) (w 0xc543d786ad1926 0x1c9c66089470d52 0x1a843a78c250e4a 0x6040be8a8f0846)))) (q (q (q (w 0x4740a6815102f2 0x26d419885990af6 0x250429681690c4a 0xe0c6378c910b2a) (w 0x1d3c2bb417d869e 0x30961988b8b0aef 0x312a639c74518e5 0x1ebc1684c4b8f72)) (q (w 0x31cc4a28c4b128e 0x151c45087d711be 0xb3416c892f0bae 0x1c8c296857b16da) (w 0xb46211826b0e4a 0xa24385803f0c9d 0x16643dc8c4b0d4e 0x24bc12881ee9897))) (q (q (w 0x324c2dd85d7123e 0xc543d786ad12c2 0xb4c16a8c4b128e 0xb441a882590596) (w 0x31ec21186a114aa 0x1c8c392895906fa 0x26d4198857b184a 0x16544a081690c4a)) (q (w 0x1d1463642d19922 0xa1410e8945039a 0x1d3c4ed837d1266 0x1f5c3ec88ad102e) (w 0x228445183cb0bae 0x4544cf8caf125e 0x32440be82d101e2 0xcc44da89410a5a))))) (q (q (q (w 0xd3c2bd859518de 0xd3e1c1862502d2 0x1382624c1631891 0xcc44594c918166) (q (w 0x147c35184829167 0xfc02280ce82fb 0x267e2c3893e85a3 0xd3e1c8834f124d) (w 0x22657c4b50d8d 0x256a450c15702ba 0x1d3c5df48a38afe 0xd3c1c689368fb3))) (q (q (w 0x205e0838c30869f 0x314a636c69f128d 0x10e42ac4c538a5a 0x208e3ef88229897) (w 0x249a453c8a70a8d 0x114c0be4961871e 0x1e8c36e8b2882fb 0x5344ed464f8f4e)) (q (w 0xffc3d14cc18662 0x1e9a64acb29056a 0x9a23d2c7a50e5a 0x308a169c02305a6) (w 0x11405d4c23808a 0x269e2c989a68177 0x1e3a660c3931981 0x1d0c4e5478f870e)))) (q (q (q (w 0x27fe2c989fe9397 0x31ca4fcc15f13f1 0x1d144a64c738d2e 0x253e3a2894e929b) (w 0x2d625c2c38d1709 0x4ec5de4b598b1e 0x2c1e3a98b06977b 0x2a5a4b9c38712e5)) (q (w 0xe3455a4a97871a 0x2bae2c48aea956b 0x25f2649c3171925 0x1d14656497d8ec2) (w 0x1f3e3e78000995b 0x23e1c7c30001 0x1fdc07147cb8f96 0xab641a82ac8fef))) (q (q (w 0xb22421c8430591 0x211416448419082 0x217642e83a28593 0x1232444c8890919) (w 0x2244246488f911e 0x1236449848c9123 0x16ba45cc8b90b5d 0x241c39045af9176)) (q (w 0x24264848720920f 0x20723afc90b0ebd 0x1f8445c481d8fc2 0x1fde3eb87f69173) (w 0x241a2d7c7d70b5d 0x1f6c42147d78fae 0x1fce3ee87f28fb7 0x206a3eec7dd1011)))))) (q (q (q (q (w 0x1f7c3fa481b8fbe 0xb263ef82c88feb 0xab23efc7df10b9 0x1f0444442ad8f82) (q (w 0x1f0e3e287c29113 0x21e2413c7c9104d 0x1f2445b48798f92 0x1f2e3e687ca8f93) (w 0x1faa3e6c7cd111d 0x1f4440847eb8fa2 0x226e3e8889a9023 0x1f3a460c7d11181))) (q (q (w 0x1f4444847cf8fa2 0x21a63ea88689123 0x1f92409c7d51025 0x1f5443147e58faa) (w 0x1fb63ea87ec90c7 0x324a583cb0706ed 0x1d3c4be4c938d3a 0x32b634b8cac92fb)) (q (w 0x104a60ec2611839 0x1f561f88997141a 0xcfa3e8c2610ce5 0x5f250fc261143e) (w 0xca45a0417d80e2 0xd0412f888f8656 0x259c50f48b7868e 0x259c3374a1f9476)))) (q (q (q (w 0x1f06424886c8f8b 0xf0c2eb87af083a 0x306c19f485d820e 0x245c488885111aa) (w 0x98434f86ad0ef2 0xfc409d83669837 0x210e42d83669013 0x241e36382d90f19)) (q (w 0x1da45c583e706a9 0x295451647e18e72 0x32a618b8ca89217 0x19c415f84a31449) (w 0xbfc20447218cde 0x22ee3b08acf0f46 0x158429a843b1685 0x17ec44848938aba))) (q (q (w 0x1c943f043a38bfa 0x241e48387888fc3 0x2116307850d0ca5 0x21e21480871371) (w 0x1f561e183850fa9 0xe1419389d3132d 0x2b5c378483587e2 0xc5c03184ff054e)) (q (w 0x2134646866e95af 0x306c19f871501c7 0x635682610d3e 0x252cca59067d) (w 0xa7a60dcc1b0e32 0x78c1a840019572 0x2cc28580d105a6 0x78e2f385df092a))))) (q (q (q (q (w 0x8ec58dc58f1635 0x2d6449f47a78f66 0x3625acc433089e 0x941a948ab89c6) (w 0x26ee4dd833317cf 0x107443689751541 0x2a8618a86ad0f5a 0x25e1a882d303dd)) (q (w 0x1d5c3658a230eed 0x1dda511c7a30f4a 0x259c4ba866f0e2a 0x69c08f81fa8c8b) (w 0x1fbc5a18933015a 0x17bc30f84f3091a 0x130c41f8837167e 0x1740188a230de2))) (q (q (w 0xa9c37683e905d2 0x20ac47d841b053e 0x1d34322886d103e 0x1ab43d6869f15ae) (w 0x2a841dd83c9062a 0x14bc5684ad78476 0xbb441f4a238a62 0x23fc246841b0dda)) (q (w 0x22a4452875910ea 0x2b607f85508fdf 0x296a0d3c4f908e1 0x15420fdc5cd01fe) (w 0x11c246ec1751732 0x13cc5bb4b5f96be 0xe6c5124bf78d5e 0x106c297825d05d2)))) (q (q (q (w 0x152c15382a5083a 0x20144ef882f10de 0x2d2e0ba8803100e 0x1c6c1a882590ce1) (w 0x190e2a8854701e2 0x288a4ccc9df12ce 0x1fbc482464980aa 0x17402a8a230a96)) (q (w 0x2d9c5b18b651696 0x2d9e35683150d3e 0x2d8e13882771681 0xd525b2c7610f45) (w 0x12324ddc3331376 0x1e423f7c4eb09e6 0x26c1ac86c70e72 0x1d0c0f782d30132))) (q (q (w 0x243e0598494996b 0x278a150c0fb02e9 0x286c3784bfb84ea 0x17cc31b48e58c7a) (w 0xf541fc85c117cb 0x20dc3f7885f10ca 0x21961cd883f055a 0x1ea41c0856b0e81)) (q (w 0x19bc365826b0cbe 0x1ac412e86ed053e 0x9c146456b8eaa 0x17061998c9a851b) (w 0x5de0b983610549 0xeca630ca230a95 0xad40d883350ec6 0x2cc0588009092a))))))))) (q (q (q (q (q (q (q (w 0x24c04d8099015e 0x2ba2650c0d901ae 0x2ba63b186170a6e 0x24fc55ec50b1579) (q (w 0x329e02880691942 0xcd429c815901dd 0x22419c1110362 0x24fc56ec07500de) (w 0x328627184f91942 0x5de4aa880b02ed 0x329a1b9c8331941 0x1f2c3ff4ca795d2))) (q (q (w 0x3d401a80cb8286 0x5d40b982a50202 0x1922469c9551016 0x5d4324c54b00ba) (w 0x162c2e680ff0c8f 0x3d409587d298fb 0x30de0ba81730202 0x280e09080f502dd)) (q (w 0x30dc02e80550fa5 0xcbc1b34c379406 0x3d409287d28153 0x5d40b988d30202) (w 0x19943eb48d79016 0x19962de85468faf 0x2d9203ec27d053d 0x2d92505c74d0c3e)))) (q (q (q (w 0x16ec53348e18e9a 0xa6600d85508fe3 0x5ba446c5bd17c9 0x1f1e07a8895823e) (w 0x136c1bf45018fa6 0x29e3a68bbf11c2 0x17402a87c71685 0x22345b587ef11ae)) (q (w 0x13cc275880b0b16 0x3c412c83589987 0xadc17a82b4998b 0x20f412088331942) (w 0x17402a87cf125e 0x202c0bb8a0318fa 0x247c27984eb0b16 0x303a663c3e909fe))) (q (q (w 0xcd41208ca105ea 0x3fc1aa8351125e 0x2244297854b01e2 0x1ac43c8883d0b76) (w 0x331c48186ed0d56 0x24cc30f87a90d96 0xfa41f583ef07e2 0x8ec2c587430dce)) (q (w 0x5a41ae83970f66 0x13cc275874d0ec2 0xa9a663c4ff123e 0xd440f1825900a2) (w 0x24cc0788241196a 0x16f4297888d0a96 0x30dc63e87ef125e 0x21cc4028ad5119a))))) (q (q (q (w 0x1b9c663841b10de 0x1ecc11d858b0d3e 0x5a41ae83971376 0x24fc27984eb0e86) (q (w 0x331e27f891f09f2 0x20f436586b10dd9 0x15430f87cf0f52 0xfc40bb893300ba) (w 0x280c1f483eb07de 0x21d440588ff0836 0x32d63a688a9114a 0x90415a82f5194d))) (q (q (w 0x173441e892f056e 0x18c31e87cf123e 0x2334501805d00aa 0x240c480880b02ee) (w 0x187c3d486cb0dde 0xfac1f783f11266 0x1ecc11d858b07d2 0x2392653c74d0ec2)) (q (w 0x21c443988ff119a 0x331c65381e38836 0x162c34f8761196a 0xe5c4dd87b30476) (w 0x32d63a1816906ba 0x303c0578c5b06b1 0x90441983730426 0x13fc48f87430dce)))) (q (q (q (w 0x3fc3248b4a86e7 0x192611d858b0b9a 0x1ea41c082fb06e5 0xcc43aa861f02c2) (w 0x198436943738ec2 0x1ac412e86ed0cde 0x236c481883f11e2 0x223466187ef1116)) (q (w 0x23c627984eb0b16 0x316e1ea883b10c1 0x259c47f841d0ad6 0x231c465887512aa) (w 0xfcc4788cc7919e 0x24bc1b9893307da 0xcec27584f30c92 0x8ec4a087430ed6))) (q (q (w 0x1d8449d83310f66 0x2bc10948f187d2 0x46408882410012 0x247c2e68359125e) (w 0xa7c031863d04b2 0x24044aa88d3119a 0x1b2c13586ef1206 0x187c0b087a90702)) (q (w 0x25043aa858b03e2 0x1f4a653c93b0662 0x5bc02e805501ea 0x12340fc880b11ae) (w 0x2394446863b1206 0x1dac3248cc70b16 0xfa43b087b30476 0x1f2663c3f307da)))))) (q (q (q (q (w 0x7ec0b7866b024a 0x209c42f83d501fe 0x1bbc59f82ad0d9a 0x23fc20e856b0de2) (q (w 0x21d4405895512ce 0x18ec46788c71196 0x1ecc11d858b0bf2 0x2fde2e48bf690bf) (w 0xfb41f9885f198d 0xfa44788ca71266 0x25043a1876b0676 0x2fdc3b0893b0662))) (q (q (w 0x23c62c5823b0f66 0x20140ba8cc5054d 0x14043f74cc595aa 0xdca280c58b111a) (w 0x1542808933080a 0x19244978cc500ba 0x23fc46688e509d6 0x21bc4388873100a)) (q (w 0x25043a188f10836 0x2fdc3b0893b0662 0x23c62c5823b0f66 0x1b945ac868508fd) (w 0x1a16373848f0962 0x14dc3728b590af1 0x1e4434285eb0926 0x1ea41c086ed0d56)))) (q (q (q (w 0xdcc02882df05da 0x234c432861f02c2 0x330c2b5893f1266 0x23941f484e309f2) (w 0x23fc463841b083a 0x21d44aa8b8f191a 0x23c445488a513be 0x24ec3aa83310ec2)) (q (w 0x250411d87b3196a 0x1b9c19d86250b16 0x32d63a1876b0d3e 0x23c60af81590011) (w 0x3ce09080f302dd 0x1984661c2750cf9 0x219622484948ad7 0x29c1b9c4b50f19))) (q (q (w 0x11c2053c76113ee 0x185c24a468598d2 0x13ac31e46178c3a 0x1a7c5fb85cd18fa) (w 0x277c40288cd0b16 0x1074436886f10e6 0xf8411d892f0f66 0x32aa65accb5076a)) (q (w 0x9cc1b44cab80d2 0x24c03a80d896b3 0x32fe0378cbe998b 0x32d2280c5bb0a95) (w 0x32fc0044cb5862a 0x329e279863c997f 0x331e02a812502e5 0x18f242fc15f13f9))))) (q (q (q (w 0x20fc3f741fb8b96 0x1ddc31e8759073a 0x172c322407d8efe 0x99416e4ca18d5a) (q (w 0x9b4196883c9993 0x106c176807c9997 0x3284356825d0dda 0x1dea03ec5cb12ea) (w 0xefe1df8ccd8eb6 0x32fa667c74d0f51 0x13344e14cbf998a 0x240c438807c99a3))) (q (q (w 0x235c415882f119e 0x154137835d054a 0x3d41a887d3072e 0x964131883f01e2) (w 0x1ef456b83c916ce 0x1c543ac839d0fde 0x5a43bf8777076a 0x13ac5fb86e70c4a)) (q (w 0x1eb44a0823b16ee 0x2fde4a486ad0b16 0x1ef420d83e90f49 0x1bb431b86cb0bde) (w 0x245443a88ff119a 0x8ec5fb89171226 0x1ab437386250b16 0x32d418a89490f5a)))) (q (q (q (w 0x32d44a485cb0d3e 0x2fde0928ad0996b 0xe5a1cec88b112d 0x2b5e1a883590662) (w 0x1aea5b3c39d0a09 0x1aea444c88911d2 0x100464b426f857e 0x1f63da8ace992f)) (q (w 0x5d2669c40516c9 0x9645c94cd58032 0x335e3e9887a9727 0x238266cc6d50cc5) (w 0x1c7433e4cdb8f6a 0x2fde5fb89c299bb 0x337e0b0874d0af1 0x1dfa670c2630545))) (q (q (w 0x2bea671c6b90576 0x339e35b8ce5884e 0x1c12674c3bb1999 0x1dda675c6d50d46) (w 0x33b635b849916d2 0x278a677c0370cf9 0x5d2173c2e705c2 0x288a678c05d0202)) (q (w 0x33ce2a58551084e 0x19e267ac0f515a1 0x33e62638cf7899a 0x33ba66ac05d19a9) (w 0x187c3d14cef806a 0x33ee3b084050e9a 0xd9267ec71d06cd 0x1b543844cff87d2))))))) (q (q (q (q (q (w 0x340e330866c9a03 0x341608f81251685 0x1e32683c61b0929 0x1f4a684c3590e72) (q (w 0x22562468cf5112a 0xb9617182e503fd 0x1232253c4a70cd9 0x1f4c685c5bd0b92) (w 0x34263a18d089a1b 0x1b54351844f0d11 0x34465b487789a1f 0x344e1dd83ed082d))) (q (q (w 0x2eca68ac6bf04d1 0x5c1514bb380aa 0x3d4070854a9a2f 0x1ea436a87bc81c3) (w 0x1741534d198f46 0x20bc1524d1b84c6 0x2e8c1534d1d900e 0x1a3a690c1751a3f)) (q (w 0xe02691c74d0daa 0x9643394d2582c2 0x3d45a188989a4f 0x1540318cf30a0a) (w 0x126424e8afa9133 0x16ac33587769a53 0x2d0c5118b6b0a8e 0xa9c15280e1006a)))) (q (q (q (w 0x1304678889902e6 0x16ae1f9841a81c3 0xba459f87fd0285 0x21d420d8ce902ee) (w 0x36c4aa82a5006a 0x1ff6405817302ea 0x23c28287ed1139 0x1ccc1ac47ed893e)) (q (w 0x34ae09383688287 0x17aa696c6db159d 0x1afc4fb4d2f8b62 0xf7e3a183df1a63) (w 0xad2699c3190569 0x1ed44e24d359376 0x257a69bc743138b 0x225269cc499093a))) (q (q (w 0x2256678888d198e 0x33c466387c71681 0xc1c43a880b1a26 0x13045124d3b861a) (w 0x18dc4468ce91a72 0x22a446789170c7a 0x172c18683071a76 0x1ea41ba85789a77)) (q (w 0xfcc1e48b409a7b 0x344c6788cc70f8e 0x21d4405841b083a 0x34fe2e58637119e) (w 0x2b4a6a0c49d1449 0xc3441e4d438dba 0xa043454d45860e 0x1ed41ef4d478db2))))) (q (q (q (w 0x18ec56484709a93 0x352e1208cbe9593 0x148c69d89331066 0xc4c48f83050f62) (q (w 0x353e655893e9a9b 0x18f44648ac71a9a 0x17e45124d518f62 0x105c35b875907f2) (w 0x24bc1e5877f0ef6 0x33a441d88671aa2 0x233c463887512ea 0xc3418387b10c7a))) (q (q (w 0x33a45558d129aa7 0x355e51289c31aab 0xb4c06c82d100fd 0x26436082dc80ff) (w 0x2cc03f82b5092a 0xe0410981b30162 0x5842028241041e 0x355c2d185f31266)) (q (w 0x5a46a6893f09de 0x1d543d88cb5128e 0xc142f783311282 0xc4c48f830d060e) (w 0x31f203fc4c109c6 0x245c488880b13de 0x31f66ab87590ef6 0xe7c30088c11a89)))) (q (q (q (w 0x206c20b81cf03ee 0x127c3bf891710ea 0xf2c26084890d6e 0x24bc1e58c7d039f) (w 0x354c260807f18fb 0x251c4a08307061a 0x1fe49d87b1196a 0x83c18d831916b9)) (q (w 0x247c2918241197e 0x1ff4419816100c6 0x231c4ba89411266 0x24bc20d83e90792) (w 0x233c43a841d0796 0x23061f98a2483ef 0x339c0fb85f30bf2 0x25d4674841b0bde))) (q (q (w 0x21d420e83c9118e 0x353c16ec7b1119e 0x1ec431e88c9158e 0xf241f98d569a9f) (w 0x2014437841d0836 0x35663d889c3112a 0x225c4888ce9106d 0x18c44c850513de)) (q (w 0x219c1fc489980ba 0x21c441d841b1ab7 0xa9448b882f19d2 0x2d72469c89911a6) (w 0x90465f820f0636 0x15e439d8688997f 0x3576351844f0daa 0x3d43ee80cb02e5)))))) (q (q (q (q (w 0xa945a588310202 0xa2448f802d00c6 0x25044998161197e 0x31d26afc26b1276) (q (w 0x357c16f88d30792 0x9ac6ae89450cc2 0x20cc0b084050702 0x35643ac85f31266) (w 0x17bc19887550f62 0xb746a784c109c6 0x250449f89471276 0x32fc16f883685bb))) (q (q (w 0x18044198161117e 0x138c2f789411266 0xfcc5a04cbf8982 0xfa465f8cc70f8e) (w 0x106c67883bb0792 0x247c4368803083a 0xb7424484f519ce 0x251c49d8d4f0f62)) (q (w 0x33b407042dd927e 0x259c4ba880515aa 0x1074436886f13be 0x1ec416e892f0796) (w 0xb764a3893b1a9e 0x24c360831b1991 0x6cc0048495056a 0x83c05780b10166)))) (q (q (q (w 0x101412085a30426 0x24cc4e1883302c2 0x233a664c5ef1282 0x17cc2468d5911ae) (w 0x24ec6a784c11992 0x21b44ef86489993 0x332449783cb083a 0x1a427784fb123e)) (q (w 0x1fc6a784c105ba 0x24ec3d88cb5128e 0x25046a98d4e80ff 0x353463e4d4f9276) (w 0xc1c26087b11282 0xdc60a4c7d861a 0x36c15182630196 0xe040b9817504d6))) (q (q (w 0x10144058955158e 0x24cc48b891102c2 0x355c3ac85f30ef6 0x31f449f806909de) (w 0x1d543d88307061a 0xed449d83311282 0x2fda63ecd4f0982 0x5d468d875901b6)) (q (w 0x201456a877b02e6 0x13bc436886f12ea 0x31f416e841d00d2 0x1fc1da8d4f0982) (w 0x1fe3d88cb5128e 0x21d420b8d3b07f1 0xc1c41d8867119e 0x18dc463897519d2))))) (q (q (q (q (w 0x16ba433c30d0f62 0x34ec06d81a90a5e 0x5cc0ba88910eb2 0x24fc676806909ca) (w 0xf2c4978d4d1aa2 0x25046a2881110ce 0x233c4058cb5128e 0x231c4ba8ce912ce)) (q (w 0x34ee3d8807f0c6e 0x34fc499861f03ed 0x7de3d886371282 0x24fc0348d3f0ff9) (w 0x34ec20e83c903ee 0x233c463887512ea 0x32d44a3807f0c6e 0xa9203fc93b0f62))) (q (q (w 0x7de20d8d3b9572 0x1ff6034842316bd 0x73203fc5cb00fd 0x20443e781af01f6) (w 0x33a43bd8d450eb2 0x25d44a58bb301e6 0x231c43a880b1036 0x1f7a079c3cb119e)) (q (w 0x20dc48b83eb065a 0x1d642d688970ef6 0x13040e78d570a0a 0x24bc1e580f30c7a) (w 0x251c4a0893f1a9a 0xc3418383130f62 0x3544079892e839f 0x2d0a6a8c7b10c7a)))) (q (q (q (w 0x4841b08b3f19c2 0x105c5d9817307d6 0x245c43a880b12aa 0x200c4bd4ce18ef6) (w 0x25ee4cc810101ea 0xeec59f842311ba 0x355c3ac8ce1076a 0x1a46a884c109de)) (q (w 0x251c183830d039e 0xd741cb87b1196a 0x250403f85cb02d2 0x20f450187ce839f) (w 0x346c67483ef0792 0x25d420d841d1766 0x231c43a880b12aa 0x9b46954a03919e))) (q (q (w 0x1d6435c8d571386 0x1dec3bf87190e1a 0x25bc4b3897519da 0x130420e886b10da) (w 0xfc446186009aaf 0x21b4401841b186e 0x18f42608d5919ce 0x347c5d94d598f62)) (q (w 0x4041a88b4304b2 0x22645a580f101ea 0x2b540704899967e 0x21bc4ef8975100a) (w 0x22641f7841b10da 0xeec1e48d590912 0x18f42608d57076a 0x35662e587b11406)))))))) (q (q (q (q (q (q (w 0x122613683ef03ed 0x2cfc211897b1695 0xed41dd83c90912 0x1ff426084ef1aae) (q (w 0x172c0e78d5900d2 0xd741cb87b1196a 0x16ba0e7c16900fe 0x6a41318cd513ae) (w 0x49c09087591686 0x1a427281731122 0x20444978d4d127e 0x35140798b3f19da))) (q (q (w 0x259c183830d1aa2 0x33a4467880b1766 0x1ec431b88c712ea 0x172c31b8a030b96) (w 0x32d44a38941039e 0x1ea203fc07f0f62 0x1a241ba81cf8e6a 0x1d4436a8d231aba)) (q (w 0x280e2f78d5d889e 0x219c6a683cb125d 0x187c4998d3f0b96 0x1a4c50187b11aba) (w 0x1a8449f8699128a 0x49c42d836a9407 0x18dc49988cf07e2 0x357413585ef0c3e)))) (q (q (q (w 0x172c501844f1a46 0x1a643508945127e 0x251c4a0807f0d26 0x1fe2c587b1196a) (w 0x18f2501c875082d 0xf1c41e4acb9596 0x2efc6a180a69a47 0x25243da83df14aa)) (q (w 0x151a053c7551362 0x29c49d4d3f8a5e 0x1fc65a89471282 0x34d65698d34814f) (w 0x1af438384ad0f11 0x185430d82f1092a 0x34d436e8acf0f42 0x1d343b087b507be))) (q (q (w 0xd741cb89b11292 0x251c4a08169014e 0xad203fc07f196a 0x2edc0ba43fb87f6) (w 0x29e3e78d44996b 0x32aa69ac74717f5 0xa925c8c1731722 0x2e3c238486797d6)) (q (w 0x2e1c1514d4d900e 0x2e1e33082750ce2 0x2b426a8cbeb0545 0x3572079c4250842) (w 0x132433e4d5d8d46 0x1d1c330869917f6 0x10cc2b84bfb84ea 0x172c4a44811823a))))) (q (q (q (w 0x33562e586368353 0x125266bccd70885 0x1fa221c5090a2a 0x5844ed407f8476) (q (w 0x1ff626086369ab3 0x238456782ff1929 0x179c24a43df87be 0x12265b9886c9aaf) (w 0x1e2a65accb50835 0x25ee15a8ad30d7e 0x331c3e38cf11685 0x2d2e12e8672998f))) (q (q (w 0x193a473c85b11cd 0xf2c5564899880e 0x105a556c7b10ba2 0x25c41b54b2b9656) (w 0x14bc332497182e6 0x38650b88288ccb 0x25c255ccab90825 0x18da4b8c3f1024e)) (q (w 0x4045114d1f93ce 0x219c33e4c378a8e 0x1a64330874704ea 0x2e8e5d181729187) (w 0xb545aa4601854a 0x3386144837c9a57 0x18da3efc4f50c79 0x1ce41ab40fb8ba2)))) (q (q (q (w 0x5d44ab863a9a9f 0x172c3568afa98fb 0x2fde4b3866c85bb 0x792661c7471985) (w 0x1b4a065c35905a6 0x25bc1b34b5396a6 0x2dd431c4c1590d6 0x9745a04d538de2)) (q (w 0x192621584849993 0x2dbc20e48d78a2e 0x357e1e486b5197f 0x15c2469caab0839) (w 0x1546794c75889e 0x2e52679ccf102ea 0x10ac24a4b95900a 0x235e03a88d69ac3))) (q (q (w 0x120e241802108f5 0x152a010c43108f5 0xd524f0c63713c2 0xb543c84be797ce) (w 0x23845418ace9ac7 0x49c1f88c0491c3 0x10ac28b847c9acb 0x58c2b84d6780ea)) (q (w 0x10c423e4d6988a2 0x3441798c0e9ad7 0x2c8e36d8b229adb 0x3526b7c09b03dd) (w 0x1e826b8c3190162 0x3426b9c6dd080e 0x21ec2234d7583ba 0x11a4263863a9aef)))))) (q (q (q (q (w 0x35ee2f98a249af3 0x16aa6bcc4e51af1 0xb9c20d4d7d8612 0x108435b866c9aff) (q (w 0x360e2c7893e9b03 0x151a67cccf90c75 0x257a6c2c8d914ba 0x25d44ef86b7084e) (w 0x1ff63fe863c9b0f 0x15e26c4c1010f9d 0x362e478800908a2 0x1d1c1f7827906c9))) (q (q (w 0x130c25f86789b1b 0x107267cccf91b1f 0x17e431d4d91861e 0x365630a856e9b27) (w 0x1a226cbc1f90c6d 0x343a6ccc6d50d46 0xfc41b54d0f8e9a 0x4042a84d9b824e)) (q (w 0x15b422e4d9d8852 0x6fa2b6c04b09aa 0x1ffc09f4d9f81d6 0x1ffe06d813f8f96) (w 0x18446d0c5070cb5 0x36962ed84949b47 0x43c6d3c0710011 0x6726d4c1970336)))) (q (q (q (w 0x36a46d5c077022e 0x298a6d5cdab1346 0x34ac3c54a638c82 0x3022695c7611166) (w 0x228c456864193be 0x32a63d78ca89b53 0x32a265bc753196d 0x153a342c4fd0d0a)) (q (w 0x10422f4dad94ba 0x16540a789f29b5f 0x36c628c849493e7 0x36ce1be803f0331) (w 0x36d631b89c70ab9 0x6726dbc1550ae5 0x2c41054db980e6 0xbec1444dbb8512))) (q (q (w 0x36fe03680089b7b 0x1bc2650c7ad1941 0x13fc5bb4dc189fe 0x52c4a84dc3862e) (w 0x65c6e2c19d028a 0x9140a5819a9b8f 0x10dc33c4dc980da 0x2dd431e4dcb8d9a)) (q (w 0xf40ce4dcd8dde 0x1c5c6da4dcf832e 0x25dc3bf4dd1963a 0x374e04c80d892ef) (w 0x375635a86b31449 0x277c4b384230c85 0x229e21188a68c87 0x375e11585f70c75))))) (q (q (q (q (w 0x64a6ecc13d1685 0x33526edc11300e6 0xbfc4104cd58b16 0x37763a2895a9043) (w 0xa22056c4230159 0x28cc3c94ddf8092 0x378616188889467 0x378e091812d0fa5)) (q (w 0x29326f2c9d10cf9 0x379e33086970846 0x30aa6f4c2590c89 0x7f2615c96b14d6) (w 0x31dc2a641c7838e 0x2b26f6c4231bd7 0x1a5433740ad8b1a 0x14cc6da4def8cc2))) (q (q (w 0x10726f8c5bf0be2 0x196a671c3c919c6 0x37d62c98df38a3e 0x16a62d285a90a95) (w 0x306a6fbc12f0abd 0x8bc31e4c1b878a 0xe2c11d816e9bf3 0x37f636e87a49bf7)) (q (w 0x37fe3d283010425 0x4ec2fb821f1b69 0x38062928658843f 0x1d2c36f844b0d11) (w 0x1d2c36a879e9c07 0x302e3048c0a9c0b 0x2982703c0a101cd 0x143424a4a618a26)))) (q (q (q (w 0xe540cb4e098a32 0x1b6c30787a49c17 0x383e08383409c1b 0x27b25afc4fb16bd) (w 0x184c3d249ed8ea2 0x1b6c31087a49c23 0x8270ac4951c27 0x210c45a40218906)) (q (w 0x304e60988da9087 0x282270bc7611ae5 0x214446d4e198bca 0x15cc26a85749c37) (w 0x387e07f8ba49c3b 0x388648288470681 0x18da711cc15082d 0x106a712c7b10456))) (q (q (w 0xeb43d14e278626 0x92432d43b18762 0x15bc02585729c53 0x38b622b85709c57) (w 0x38be1f8822b0835 0x195a024c0490ae9 0x16dc29e4e31849a 0x38ce12186568b6f)) (q (w 0x38d619383850681 0x38de1f480a50425 0x15e271cc0a30929 0x1cdc7154e3b88ae) (w 0x1edc32b4e3d8e5a 0x217e306885e9c7f 0x2652720c33b0729 0x1952721c6570a26))))))) (q (q (q (q (q (w 0x88c20b4e458a26 0x182c3294e4787e2 0x392e17887069c93 0x7d2716c1531c59) (q (w 0x29c2074c0e501d2 0x1dc23e4a718c06 0x178c12186549c9b 0x39463d78b2e9c9f) (w 0x38aa714c6131c51 0x1c943cf4e538a6e 0x395e18a86ee9cab 0x1dfa72cc58b168d))) (q (q (w 0x14e44f64e5b878a 0x397e1358b849cbb 0x398628e809b01b1 0xf7a70bc7b51c2d) (w 0x8d420b43df8f6a 0x399603881949cc7 0x17dc31b4e678012 0x39ae22f856e9cd3)) (q (w 0x15ca736ca89145d 0x15ca737c5370c2a 0x7c0044e718a6e 0x39d628f84849ce7) (w 0x36ca73bc0710335 0x9340cb4db382a2 0x17bc27186589cf3 0x39f63aa83809cf7)))) (q (q (q (w 0x1e4a73fc3b5143d 0x14e40fa4e81874a 0x306e3d78c1a9d07 0x3a161f483050829) (w 0x34b2327ca550c9d 0x209c13e4d2d8c1e 0x2f2e3a78bca904f 0x3a1e3a784050701)) (q (w 0x3a264a387af1291 0x2c8a745c1031305 0x2c8e3dc848f0a1a 0x1702746c99106d1) (w 0xad45948b6d07fe 0x3a3e18d83190b83 0x15c42b9845b1401 0x26c0f34e918ea2))) (q (q (w 0x2d0274ac5e31d27 0x36341b483eb01b6 0x1042314e9786ca 0x3a6623d848509ae) (w 0x11b274dc74b0d11 0x3a766398439051e 0x1a3a57fc75315fd 0x3a7e36a868f8e96)) (q (w 0x372a648c50b1921 0x8ac48d4dcb8d36 0x8ec4914ea1847a 0x3e408487d29247) (w 0x3a962e58b729d47 0x29c62ed853714e1 0x1f620dec3ad0379 0x26441b347d994aa))))) (q (q (q (w 0x25ac4b7812f0e92 0x3aa61d282b49d4f 0x3aae3c6878905b2 0x3652447c88f0681) (q (w 0x28da6cac74d0a6e 0x6f41064ead8296 0x3abe08b8b8a837b 0x64c0cb80790b35) (w 0x5542ca85709d63 0x2d6609e8b589d67 0x1b9275ac2c30efd 0xcfa75bc30109be))) (q (q (w 0x25d451d83cf1d6a 0xabc15983e4879f 0x3ad625f844487cb 0x4ec42c8b011145) (w 0x105275cc749132e 0x14b46564ebb90d6 0x17441e58b1c995b 0xe941788a809d7b)) (q (w 0x316662c867c9503 0xe4403183131969 0x35c0f080d2996b 0x3afe3058eb283c3) (w 0x1f62379c6f30fb1 0x120c0044ec18dba 0x149412880d69d87 0x3b1e03181749d8b)))) (q (q (q (w 0x31ca1ecc3d91375 0x2efa764c8b111c6 0x1aa765c6d50e96 0x1cdc2bc47e58fca) (w 0x1f144154ecd8f52 0x3b3e27d863c8f8b 0x39a2768cac50da1 0xcdc1bc4ed3844a)) (q (w 0x28662cc8a18866f 0x1b1a533c3b514cd 0x7bc76ac4b905b6 0x329a76cc7931daf) (w 0x17943c64edb8b92 0x1346268865c9dbb 0x397276fca410a95 0x12b424a4e5d8292))) (q (q (w 0x3b8e2cb89ec9dc3 0x196a683c6151a0d 0x3692772c2510a4a 0x180c6d84ee78bc2) (w 0x217e2c9885e9dd3 0x3972765c7b51d95 0x16640be4e5d8b2e 0x21163dc884482fb)) (q (w 0x3a526cdc38b1b35 0x1d244044e95849e 0x1f5610e87d49013 0x1f82654c69d1951) (w 0xe2c5d947e18ec2 0x361e2e98d869767 0x37da6bec2271af9 0xe2c7234df78e92)))))) (q (q (q (q (w 0x3a2e1c38e8a9c8f 0x32aa656c57f1959 0x8d45564cab8d42 0x23863a688e0955b) (q (w 0x32d2615c7451855 0x4140434cb5846e 0x25ee3a1897a810f 0x34f25c3c699170d) (w 0xc446af4d3d8e9a 0x1a1634e86849abf 0x3462746c7491d19 0xe2c0bb4d198e96))) (q (q (w 0x204001808282ef 0xc8415783228103 0x34d634c8d348643 0x339a655c58d1955) (w 0x126c6944ce78ba6 0x33b624d8cec9a53 0x357a69cc5d31a71 0x1d341ef4d5f8f5e)) (q (w 0x12040138a0487bf 0x2bd63308af48903 0x1c8c36f860f0f3d 0x33bc5a043238e4a) (w 0xcfc171839b01b6 0x2bb41b4829f0686 0xc9c42d895510a2 0xcfa041c2750e8e)))) (q (q (q (w 0x2144041829f0576 0x20e13a832712aa 0xb9c17680e1053d 0x34d413a87470d32) (w 0x33bc06d87ce85cf 0xd0c33883690032 0x20a451d896712de 0x1d1c33083271056)) (q (w 0x38613a869904c2 0x2144041800f0685 0x14c44844083864e 0x1ba413787cf0eb2) (w 0x19bc39080130946 0xcc04188db0ce2 0x23a407082a3053e 0x19f45fd883d055a))) (q (q (w 0x19843a382750d32 0x34d4130832705ce 0x1d6c511890885cf 0x2422070c4a31112) (w 0xb9c070875d0a5e 0x19c433786e9057e 0x34d45fd808311b6 0x19f41518033053e)) (q (w 0x19843a382750d32 0x2cfc35886d08107 0x97c1a146e991e6 0x3863db8ace85cf) (w 0xd1a700c7b91c01 0x16ec1da854b1482 0x314a3aec7890f16 0x177c5184909825e))))) (q (q (q (q (w 0x221463947218ec6 0x323474e8670910b 0x227c4528a6b171e 0x19842bf852d15c2) (w 0x25bc4b58e8c9d3b 0x9be290865c9d1b 0x2b842a68ea31a15 0xd0c70d86708577)) (q (w 0x196428f859e9dd7 0x1d3c6694eed8cae 0x5bc4c4895a99a7 0x1dec59d8c309ddf) (w 0x2512618c7190e3e 0x4bc0b84ef18e8a 0x1d843a787409de7 0x182c2ca8ee49deb))) (q (q (w 0x1c001811a9def 0x3be621f8ad08237 0x3bee6ee85590246 0x17fe44588bf0bfd) (w 0x22fe3a284390abd 0xda277ec6af0cd9 0x1b4a77fc135065e 0x1fe40854f0185d6)) (q (w 0x45c6dc410b8f7e 0x52408781968ff3 0x3c16370868e9e07 0x2502783c6e10f51) (w 0x3c2e49d8f098e92 0x2c7a4e3c9c70ac1 0x30f43484f0d95be 0x134432b4f0f8e96)))) (q (q (q (w 0x4d409e810a89a3 0x17943c84f11825e 0x1d3430585789e27 0x14642f186589e2b) (w 0x141c30786589e2f 0x3c6e4b38c1c9e33 0x30b26c8c2371b21 0x305420a4c2d880e)) (q (w 0xbf416b8ea8982b 0x83c50a81e703d2 0xf4020857085af 0x1d442278c44807b) (w 0x4a42fd855c988b 0x3c7643d84449d53 0x1edc6694f1f8fa6 0x3c8e11181729e43))) (q (q (w 0x126c31b4f258252 0x16c4311449b8c76 0x3ca62728a249e4f 0x289245ec7cd1179) (w 0x1572795cb67061e 0x3a8c2464f2d8272 0x19bc25186ba9e5f 0x3cc6130866115ea)) (q (w 0x9401181bf03d9 0xb2c3824025800a 0x1efc3f1470585aa 0x1f8e27c86ee8f7f) (w 0x3cce2f885bd13c1 0x3cd63a4812f1ddd 0x14543804f3781fe 0xfac6a24f398d7a)))))))))) (q (q (q (q (q (q (q (q (w 0x11a279dc417083a 0x3ea79ec4e5086a 0x1c7433d40fb846a 0x216c79fca6b06d2) (q (w 0x1d540ad85729e83 0x1c644254f438a72 0xb640f74c1f983e 0xe4c63d4f4585b6) (w 0x54c01e819498f7 0x3d262c0895a9e8f 0x3d2e748845f0ae1 0x3d3611181291ddd))) (q (q (w 0x42a54dc5971535 0x17c45b540db81b6 0x41c5e84f4f8bea 0x2f464ba8a3b0bae) (w 0x19527a8ca550f51 0x252a7a9c4b5095e 0xfc41b38f55941a 0x383e1e18e0e9eaf)) (q (w 0x322a7acc5cb1c49 0x4bc1b34f5b84d6 0x3d761938749070e 0xa9a7afc71d1619) (w 0x21e42224f6184c2 0x1ccc5f34f6396d6 0x4ec6384f658e46 0x3da613a8aec9ecf)))) (q (q (q (w 0x3dae13a812706d5 0x5ca78dca3b1e35 0xe742814f6d8442 0x3dbe4058170873b) (w 0xdea7b8c9df0a8d 0x19ba6efc3791bbe 0x172c3194c139826 0xa9c558833e9ee7)) (q (w 0x1e82558c261064e 0x1c7c6fb4f758e96 0x44c0c94f7786d2 0x3dee09a855c9ef3) (w 0x3df61258aa70329 0x2892398c7310ae5 0xf0441f4f7f87de 0x30c44de4f81876e))) (q (q (w 0xcac5b149bd8bae 0x38ac7354f838652 0x335e2648cd69cd7 0x2bd27c2c3c91449) (w 0x1efc0354f878846 0x110409e8c6280d7 0x1efe11d841a98c7 0x3e263ac85c30eed)) (q (w 0x3e2e3a7840518ad 0xd927c6c27506c9 0x216c66eca6b19ba 0x306660c8f869f1f) (w 0x15c27c8c325067d 0x1a41534f93829e 0x15d46d781949f2b 0x12602680489b5f))))) (q (q (q (w 0x18da7cbc6cf1449 0x10727ccc5cb0afa 0x172c72c433d867a 0x3e6e34b8e9c9cb3) (q (w 0x278a613c391184d 0x3aea5f5caa517d6 0x289275dc96f062a 0x1abc5bb4f9d8622) (w 0x3e8618a84149f3f 0x11a27d1c96b117d 0x10725c1c66d1706 0x1abc5124d1f9a3e))) (q (q (w 0x37245544fa58d62 0x2c3e58787769553 0x91c0a78c8f1d21 0x21d41da84149b93) (w 0x2ce659c8b1a9f4f 0x1e3a58dc04708bd 0x10946304fa990a2 0x170c69f4c618842)) (q (w 0x2d8c33e4fab8846 0x97418682a69f5b 0x98c21486709f5f 0x3ece43a84129f63) (w 0x3ed63578d290de1 0x2892603c593180d 0x18c2814fb78b86 0x3ee629086548a07)))) (q (q (q (w 0x3eee59f82731685 0x10527dec8750f7d 0x11a27dfc3c90622 0x172431e4fc18842) (w 0x3f160198b429f87 0x4bc01980311eed 0x195c290859e9eef 0xfa420b4fc78cb2)) (q (w 0x3f2e05d82129f93 0x2a8a72fce5f0701 0x1d4c3484fcd8786 0xd1c12d88b69f9f) (w 0x3f461e5894a916f 0x19ea528c0af14a1 0x446644fd38e2a 0x4ec4c888089fab))) (q (q (w 0x173c3ef4fd78bee 0x3f662758d0a8fbf 0x3392631c27b18c5 0xbb433d4ce58d5e) (w 0x13b45124fdb85d2 0x108c4eb4fdd9afa 0x2f6a7efcae113af 0x8f47134bdb8672)) (q (w 0x3f8e0848b429fc3 0x111401980390549 0x133426086ee9fcb 0x3c13182a69fcf) (w 0x3c863098f209fd3 0x3c720e4c1c90829 0xd4278ec7d30bfa 0x1edc5b24feb96da)))))) (q (q (q (q (w 0x1f4c220855e9fdb 0xbe41444fef9bc6 0x10141098ff1808a 0x3b727f9c2431d0e) (q (w 0x151a76ec7bb07c2 0x24a2253c427094e 0x1762495c92b1d0e 0x10fc67b48bd917a) (w 0x14b47f7848d1df6 0x17fa67bca6b12d6 0x184c7f945d9898e 0xf5415483f89fe7))) (q (q (w 0x3fde75a85589feb 0x1e927fcc6131c01 0x38627fdc4050f72 0x1ae43bc4ffd87c2) (w 0x40062f184949fff 0x3c5c24a50038bba 0x401e03182a6a00b 0xa8a804cde31a15)) (q (w 0x326c15a500b8072 0x1de63ad87789937 0x2e12578caf10929 0x137c801500d96c6) (w 0x40463a78380a01f 0x1232809c4271735 0x96c1a35015886a 0xf247ff50178782)))) (q (q (q (w 0x40663dd8a189fff 0x24c280dca550f41 0x15da49cc9391982 0x3514209501d8726) (w 0x40861ee8096a03f 0x294e08a839314a5 0x3092537c39314dd 0xeec3bc50238726)) (q (w 0x109421a8ad08ef3 0x10fc1388a24a04b 0x6160c2847ca04f 0x349a814c2850d19) (w 0x34263c98d090d56 0x4142e285d515a1 0x345e0078d169a4f 0x3a7a537c33114dd))) (q (q (w 0x13243754e9f8d46 0xc2459f502b897e 0x40be04f8008a05b 0xafc1535031850a) (w 0xfee20083fa857f 0x1aea6d2cda31b49 0x98460e8347058a 0x40d61268a18a067)) (q (w 0x40de2e985c316d5 0xa8a187c30f2059 0x2cfc18782e100d6 0xfcc59f430f9686) (w 0xc3c14f42e187da 0xe84482502d96c6 0xd8420a43a186ca 0x40ee38c8776a073))))) (q (q (q (w 0x1e4a022c0450511 0x10ec812503d95e6 0x137c3d450258842 0x16646f9503f8426) (q (w 0x40d62f290349be7 0x402a820c2471251 0xbc151500b8066 0x402e805855f006a) (w 0x1bc2776c2431dd9 0x128e3f7848d0946 0x410e12d83cd068d 0x3dd2822c3292059))) (q (q (w 0x1642364f758daa 0x9d433f50478876 0x23961da88e4a093 0x349a49cc9391249) (w 0x1b840704d2781ee 0x4136569904b8e96 0xa8a054c1350151 0x3bfc3e9801b0026)) (q (w 0x35ce6b98c948037 0xe82482c32d1209 0xc2c37843a1865a 0x24163ad8904a09f) (w 0x36a49cc9391269 0xc5437849358272 0x414e1f7883ca0a3 0x4156185830916cd)))) (q (q (q (w 0x1b1a62fcc5f0efd 0x415e3c884b91e8a 0x1b1a82cc1ef1a6e 0x194c3c4851f0a26) (w 0x1d0c3db87611396 0xc6436c8c96a0b7 0x415c0f74c978502 0x1d843a19058a0af)) (q (w 0x45411f905987c2 0x131c2608468a0bb 0x26de4db88bea0bf 0x37f2327c74f0c9d) (w 0x41865698dfd880e 0x22ea831c6610cdd 0x3b62832c7330666 0x1e4c39180e10dea))) (q (q (w 0x1bd632c87610f1a 0xaa509c7231425 0x3dc3e950678126 0x41ae38c833ea0d3) (w 0x41b61db83c11079 0x101c837c3ff0569 0x1dea839c7a520e3 0xb7c569506ba0d6)) (q (w 0x1aac35889f7107a 0x8dc48c50758e86 0x41e621d855ea0ef 0x17fa83dc6610ce1) (w 0x30e62d68b6b1872 0x1e9483eceb70425 0x325415a874b07fe 0x37fe2038dfea0ff))))))) (q (q (q (q (q (w 0x3c1a840c4070f49 0x1e92783c74b080e 0x37fc83f50838d96 0x41e609e9078a0ff) (q (w 0x299653290411259 0x246611f82451231 0x2464494824b1235 0x41061e08a249233) (w 0x34da37acaf30de9 0x19ca830c7b520c2 0x1edc37a50858d5a 0x7a404c8b5c8deb))) (q (q (w 0x2c7a5aecaf303de 0x1532843c3410e32 0xc142094ae395c6 0x1ffe08487fea113) (w 0x118c26a84d70f3d 0x2efc26d8622a117 0x1afc4be462396ca 0xece1ff83b2a11b)) (q (w 0x283a846c7b52119 0xb5c579879b0162 0x2952507c23f03d2 0x6c416b508f859e) (w 0x3bb63098eec85af 0xcfa2d7c7590b5d 0x1bd2848c3c104b6 0x2a3a849c5e51bfe)))) (q (q (q (w 0x1bd284ac1471c0e 0x264c32b46f5a096 0x1edc3099092a12f 0x3c041f78aeca127) (w 0x179437a50998da6 0x426e05880d08deb 0x83a84ec6cf0ddd 0x51416b509f8086)) (q (w 0x5163a98c7a85af 0x1f4a732c5991cc9 0x129a850c0f50202 0x129e4b389df0cc2) (w 0x1eec851c50d0cb1 0xfec5a782b4a14b 0x24bc07f8926a14f 0x2dd65ba86eea153))) (q (q (w 0x42ae289842b08f9 0x22f2856c21715d5 0x22c4dc48bd8942 0x1a122eac5d5084e) (w 0x1532342c42300ca 0x2b4c601406581e6 0x3adc108435586aa 0x26e604f81e49807)) (q (w 0x14b42a68b991305 0x3b3e11e8ece9733 0x36d2857cde51bed 0x4ec858c5f70456) (w 0x42d6292865ca167 0x184485250b78f76 0x1e242578658a173 0x1d843db8613120e))))) (q (q (q (w 0x42f61168baea177 0x42fe493892f2152 0x293e57084f9149d 0x16ec2e68a31125d) (q (w 0x14b44db8ae09463 0x24bc2e690be936f 0x430e09a80f2a183 0x1f4a5b4cb6914ad) (w 0x1d244a7848d18c6 0x3fae08a8feaa18b 0x1212863cb431e9d 0x281424784cf0862))) (q (q (w 0x11a42f890c2940b 0x10e44a6894f117e 0x430e296874920f2 0x19c2864c8751205) (w 0x1d2410f4d859b0a 0x432e365868a843f 0x22d278fc0391e3d 0x23b435d4f6f9ede)) (q (w 0x10ec67a48ed8f9e 0x2e544c14cf58202 0x25ac53590c4a19b 0x110413d8de4a19f) (w 0x10fc5ea4de59fde 0x43462e58bae97ab 0x19ea869c2251b69 0x151a86ac6cf04f2)))) (q (q (q (w 0x432420d4c7798ee 0x1d243308de4a1af 0x434e2fb90d29bcb 0x1bb286cc4c30739) (w 0x31da86dc6f10986 0xaa67ec85519fa 0x2e540b950dd813e 0x437e37187a8972b)) (q (w 0x1d2483c843b18cd 0x319e6338df6a1c3 0x241a6a6cd4d02e5 0x38ca483c51f0a26) (w 0x226464a4e338bca 0x47409489dc992b 0x226652e8ae093bb 0x17bc871ce051289))) (q (q (w 0x1b7c3a580e0a1cb 0x43a624a894521cf 0x16ec2ed85e1136e 0x43ae12386132176) (w 0x256a876c53f1961 0x227c4b589b721ca 0x19b24dbc52d15c2 0x108c63b476f8ede)) (q (w 0x43be12f8a44a1cb 0x1ea24eec32513b9 0x22878c2131d6e 0x26441a04b9d973a) (w 0x157c2ec895aa1e7 0xda42638f1e8bb3 0x3c7e296855f12b6 0x107287ac70d1639)))))) (q (q (q (q (w 0x1ffa4f3c63d13ce 0x15342af8cef1bae 0x277c4b58a6b1196 0x2b9c43f887d171e) (q (w 0x14b421184f90872 0x29047074ae78cc2 0x108c4e4894c9483 0x10e457149c98a5a) (w 0x2b8e296842309f2 0x3ae24b6c96d08d1 0x2e3c8614eb987e2 0x430e44f88a512d6))) (q (q (w 0x25327dbc5d31f6d 0x18f25f9c4f917e6 0x205a43ec23909fe 0xffc5a748179482) (w 0x29065a182e0969f 0xe027fbcff70c65 0x1ec472c4cef8802 0x175c10c8bae9cb3)) (q (w 0x43de111816e8fff 0x26964d28b031011 0x43e611183f112e5 0x9ac6ee89d113c5) (w 0xde408e85ef0d96 0x10144ed87a30f42 0x276e3a2872b0e4a 0x1bba4e8c5f71e99)))) (q (q (q (w 0x110477c46ef91f6 0x25124f1c67d1df3 0x256a573cef115ce 0x2c0e2fb88091606) (w 0x1bc42a3875f0fad 0x18a431383b71122 0x277c20d84151f6a 0x215c4b788ff10d6)) (q (w 0x3ed61c2832706ce 0xfac1f790131449 0x28ec4ef90911f6a 0x106a7dac385064e) (w 0x2c0a809c23d062e 0x2e2420a4b038276 0x2fb65f684948c53 0x215447d90990dd5))) (q (q (w 0x109c63b8afb0cc2 0x342c3f7848d0d5e 0x10a487746af91ee 0x42663da8946a1df) (w 0x404a421c84312b5 0x1d7e27f823d13d2 0x3ccc3ebc7ef0c75 0x14b41e0840b107e)) (q (w 0xd041db81aaa1f7 0x10a43e9832b0fee 0x28ec4ef88130a9a 0x2ebc0e088031a16) (w 0x40c0b490c102de 0x431a860c23b071e 0x10a480448139db6 0x43f6296854d0a96))))) (q (q (q (q (w 0x231c17390090c6d 0x43f445489df10a2 0x43f611d838f0206 0xedc335904f1079) (w 0xd045c6854d0f9e 0x277c47f901705ce 0x233c46388cb10a2 0x14b487e84eb0c76)) (q (w 0x48c11d838f0206 0x369432b50fd825a 0x369649f89b506da 0x413e13d8441174d) (w 0x1a42804c7b3128d 0x26d41b6445d88ba 0x26321b6c943127e 0x1ecc6e1498d9b46))) (q (q (w 0x1ecc18b8dc09b87 0x1b5479c89f49b47 0x414a87fc7611c0a 0x101c5df505387d6) (w 0x2b3a880c74b0dc2 0x91c6d251038dbe 0x7ba6d2c943124e 0xdb44c65105876a)) (q (w 0x91c49f89b51b4a 0x383a6d2c943124e 0x179449781071dbe 0x72c0e3498d8b76) (w 0x17ec2fe88bc838f 0x441e2f78cd28397 0x2ebc2d184c71179 0x8dc24a8b99174a)))) (q (q (q (w 0x167c48f85130a0e 0x17bc7198fc70cb2 0x5a43b5852d0aa6 0x250c12181c1025e) (w 0x102c7d488b49c67 0x40c79a8f491086 0x4bc1938749071e 0x383c5c08e8a8817)) (q (w 0x3a2e193838f045a 0x14b44a1898d1c65 0x24cc193838f0206 0x102c097874921f2) (w 0x1e3a745ce8b125e 0xfbc51d883f0782 0x2ebc4018d0b07d6 0x8ec6fd85f512e6))) (q (q (w 0x17dc883893292e7 0x17341178baea20f 0x18ec2758f628f1f 0x202c4b588cf0ac2) (w 0x3bbc0b787451002 0x43de09490f68ac3 0x3be2320c6411005 0x231c2ac8edb111a)) (q (w 0x17dc3a2852d115a 0x1d242968972a1f3 0x4bc2058103070a 0x2cb6596855c8817) (w 0x27c2827c13d209d 0x152a4b9c2610846 0x29745854a439486 0x20b4153498d909e)))))))) (q (q (q (q (q (q (w 0x1e4c35587d09c67 0x32ca7d4c5bb0a8a 0x25bc1d04cb389f6 0x1e8426d8b648743) (q (w 0xc4c1534fc78ec2 0x2d4611c8b50917b 0x442609482251ddd 0x293211cc2391d8d) (w 0x25ce4b9910b8e3a 0x215451d826116b5 0x984211897296b7 0x22fe7b788be92e7))) (q (q (w 0x22944288c8d1839 0x2d6c1b44f6f9152 0x30725adc12f064e 0x1a3a533c34714ce) (w 0x26341a3510d8dae 0x28d651a8eca931b 0x2ed2887c6d70e11 0xb9a85cc9332172)) (q (w 0xad2173c1091dbe 0x9cc5964edf816a 0x17344974b2d827a 0x2403b8f78a223) (w 0xddc1bd82850672 0x442c17343778ea6 0x64a173c1090852 0xd6c00489a300e2)))) (q (q (q (w 0x24ea514c1151452 0x1a744a34b07960e 0xc9c09d88429ef3 0x44564638632a227) (w 0x20bc4718fb10105 0x198442a885712ce 0x24ca88bc32704c2 0x22c65851199b4a)) (q (w 0x1fc460e408b83a2 0x28ec4ef89670a96 0x243e48780d6983b 0x1d4c1c082811935) (w 0x2d6e13a8b5a9937 0x152c4548f41113d 0x2d6e3a28b5a9e83 0xd1a2d9c5b30a79))) (q (q (w 0x1a844b94cb19702 0x2b842dd8d0892e7 0x342621189df12ce 0x443288dc69b1289) (w 0x1424887510d8896 0x142635f87d8a21f 0x3c2c4a183271605 0x12543ec8d2d1276)) (q (w 0x16c479c86bf1266 0x1b544fb90ff0f1a 0xe343b08e050e96 0x326a88ec553126e) (w 0x351c519511f87f6 0x1d963c687350eca 0x24fa88ed11d127d 0x447688e8a338d46))))) (q (q (q (w 0x448635f82cd0e05 0x1f6449d8f0b2225 0x17bc1f489332242 0x381436a8ecb21fe) (q (w 0x30ba890c5530ec2 0xe348904c2f8632 0x24fc88e8a33126e 0x7bc0da8e38a23b) (w 0x444e53b8e3983d2 0x1e4a88ec7b52239 0xbdc2d882870a12 0x3ce43458453092a))) (q (q (w 0x3b2c8908e031d36 0x44863da8e050daa 0x1ca439281b90b71 0x24fc1c691209e73) (w 0x1c8c3928727144e 0x2782519ca33223a 0x40ca88ec1030476 0x21446468fef11de)) (q (w 0x290c45488a50656 0x293421384290a96 0x40c29682610cc2 0x445c7b44fef8d32) (w 0x2bcc1f18ec0a067 0x418e34c90629d83 0x1d7442686ab191a 0x28423aec261068e)))) (q (q (q (w 0x238c67c512187d2 0x3bec5b588c51162 0x1d142968b4319ee 0x98c2148a4c99ef) (w 0x4b409185c919ee 0x14b47778f3313c2 0x33de33086990e8a 0x3fba77dc4410cf9)) (q (w 0x24cc45689db14ea 0xe640819109183a 0xe343b5852d124e 0x1d3c3b08699126e) (w 0x25fc3d15109a20e 0x1af43ec8a550db6 0x1d844fb878d0d7e 0x334a4bfc74f0f6a))) (q (q (w 0x4cc49989db93ea 0xedc497902d147e 0x1ed41c683c30782 0x418c3f8854a9fdf) (w 0x21344278c8d14ba 0x402c6ee8fef068e 0x293441588ad0852 0x9841c6852d183a)) (q (w 0x1fc63da86610d32 0x23bc41589671e61 0x1dac09c8ea31fde 0x42434c82610dce) (w 0x24bc51f89db1266 0x3fbe1e087b5020e 0x25544718efb2059 0x3fbc6ee88b51162)))))) (q (q (q (q (w 0xe341e083b716c6 0x424330869904c2 0x110a7f7c7f101f2 0x109c23f848d0b46) (q (w 0x342c2198d85083e 0x1984296894f0ab2 0x2fc36e831c9b0b 0x363c28287010e16) (w 0x18d435582b709c6 0x23147d490631e62 0x25ac4b384a711c6 0x1b9c3b588ad1162))) (q (q (w 0x1ed4330869904c2 0x3382380c8ef113a 0x110a670c74f038a 0x644077847b036e) (w 0x1c467084310012 0x15646c2843300ee 0x47409c8ea30e02 0x1a64130893f0a5a)) (q (w 0x3c44bf872b0e52 0x28fc4ed89330456 0x5a43f88107125e 0x1ed44a28ef1220e) (w 0x3a8c13b8efa9b0b 0x3774458870111c6 0x198434c852d1b0a 0x28fc4ed89330456)))) (q (q (q (w 0x5a43f88107125e 0x1ed44a28ef1220e 0x236c1828fb29b0b 0xadc35f8f310e0e) (w 0x188c36d83e914aa 0xe34373876b092a 0x1ed44ed874f0d32 0x1e4c84686f29e63)) (q (w 0x110c798508d8f6a 0x3a8c477908d0bbe 0x24cc2a9811d0272 0x41c4978a3f13b6) (w 0x4224383508d8f6a 0x125431186db07d2 0x1aac27187930bbe 0x23147d490630c6a))) (q (q (w 0x22b44b5887512ce 0x36148468ddd116a 0x276c499822b1fde 0x1fc4083892f147e) (w 0x1b9c2a9910902d2 0x9841c68ef1127e 0x28cc4a28699126e 0x1ed488386250e9e)) (q (w 0x24bc083898ca20f 0x14b488383b51d82 0x1ed449b8261071a 0x43dc60e8802a20f) (w 0x26361c6852d0206 0x206461c85bb0399 0x17f4427900b0ca6 0x22b421484270bde))))) (q (q (q (q (w 0x29343f883471056 0x41c1e1821d183a 0x249c4da9035125e 0x9841c6852d131a) (w 0x147c3da86610d32 0x250c7908933127e 0x15640998ef8a06b 0x171432985ef1bba)) (q (w 0x297487b854b136a 0x211c427896b0fba 0xd1c21484270f0e 0x24bc0838a4d0eba) (w 0x24cc81a83b51d82 0x441c4a1851f1e42 0x24fc29687610f6a 0x24dc130838d1de2))) (q (q (w 0x28cc4a286610d32 0x211c2de90cea20f 0x29141a18a43084e 0x2916193852d21de) (w 0x3a5c1868ab32121 0x1ed46d28a450212 0x413c77f88091266 0x2d6c1938275222e)) (q (w 0x98434c91071276 0x24dc4a28ef1071a 0x24b2519c52d1466 0x177c3c85107845a) (w 0x1afc3794b5b8ec6 0x229e13088a68de7 0x297479e90470575 0x3f2610b8fc88577)))) (q (q (q (w 0x197432b86071c11 0x3a5e1fd8212a09f 0x1a842968b310575 0x10cc7e742bb8846) (w 0x9ac13684691276 0x351435d8aa509de 0x2d0c3e788ef167e 0x2e3c36b900b1d46)) (q (w 0x227c452849512d6 0x3ea43c98ae10bbe 0x424373876b147e 0x25cc083892f01f2) (w 0x197c38788310a5a 0x19cc3558f87128a 0xedc1da90910d42 0x2364586871d067e))) (q (q (w 0xaec427838d0846 0x3b0215dc7b504c2 0x135434446738f76 0x6e424a86d7214a) (w 0x1afc3938d47056a 0x28fc3c9876503d2 0x1d4c2f287bb0ce6 0xaec33989428ecb)) (q (w 0xe344b98107125e 0x1bcc3c946738a5a 0x1eec07887650ce6 0xaec4a1824d0bca) (w 0x40c4938107125e 0x1d96296838d12e6 0x215440491011265 0x1a841da8af3143e))))))) (q (q (q (q (q (w 0x25cc083892f0846 0x19ce193852d071a 0x236c42d88092171 0x1e4c0f486ab0fa2) (q (w 0x24ec1938673147e 0x3c421186a10eca 0x250c12685e50f76 0x249c083892f0576) (w 0x14b41c689730206 0x156473d84688ecb 0x234446c896b1662 0x251477884391f0e))) (q (q (w 0x1eec2f2824d0eca 0x249c49782bb1286 0x108c4b98103020e 0x24dc1c6852d0d42) (w 0xed45514a339466 0xaee28580d09547 0x1f623b2c8fb0dd9 0x1b945df4e7b8dc2)) (q (w 0x37be4b48dee8ce7 0x445c13a8eff1489 0x18ea522c74504c2 0x8dc690496989da) (w 0x2abc2a650b980c6 0x4112557c4291a36 0x20a442383430656 0x2e144298aeca08b)))) (q (q (q (w 0x256a429c3ef04da 0x28ec4b5886d2072 0x41b419f8ab5108e 0xc542968b2d0f9e) (w 0x1d24429832704c2 0x3ed44158b8490a7 0x1abc751813d04e6 0x1d2442985f50be2)) (q (w 0x3e4084876b0a5a 0x402a357c69f062a 0x1052805c82b115a 0x33c44094fb590da) (w 0x4b4091880b118e 0x152c5d788a913be 0x3b6c7bf48138a5a 0x3dfe43688c70836))) (q (q (w 0x3b6c1f783eb2081 0x425a820c41b083a 0x8ec79a509789a2 0x18ec6f18fd89e6b) (w 0x23340b78cf10c6e 0x3f664378873100a 0x1972596ca7d1175 0x1a463e4ab59dce)) (q (w 0xe344b94c7d8476 0x3b648808af292e7 0x25342a2896ca073 0x13e42968bf30872) (w 0x2dee11d8b7a97e7 0x312a339cfc70ce5 0x3f1c4c94c4b8e8a 0xad4361879292db))))) (q (q (q (w 0xa046774aed95e6 0x1bce1938e0e99df 0x16f48238f3d1e5d 0x2d5a852c5450b92) (q (w 0x3cc8128b5780b2 0x151c31985f50be2 0x277c56388cd214a 0x14b447d88fd1202) (w 0x429607c84f90d3a 0x69a812c30b20d9 0x26247a44b339666 0x13564aa8fe89313))) (q (q (w 0x1ecc29688132239 0x28cc636511d8476 0xf0c11a8ba098db 0x277487e4ba19616) (w 0x14b411d8f330ac2 0x102e205893b0f66 0x17d46858de32181 0x34842e480550816)) (q (w 0x447455783991e66 0xe3429681690476 0x24dc13087b3062a 0x27d436f8bcaa23b) (w 0x1d842ef85e7092a 0x402c09f8c528817 0x290c4ef87130656 0x984296854b05ce)))) (q (q (q (w 0x2bc05b852885cf 0xa1423e804f095e 0x2a9c0c4818d08a6 0x3dbc2a6841f1dae) (w 0x6260a6823f0d56 0x7a40f781b1205d 0xe0464d8285154e 0xddc0c487910e56)) (q (w 0x426a1bbc23f029a 0x247c03c85170136 0x3c1c11e89f52137 0x1d841da8af3152e) (w 0xdda0c4c23f0f66 0x1d2c3b084050816 0x14b47bd885286ef 0x189c2fa90409ef7))) (q (q (w 0x25ac466886d1ef6 0x16f4423884f1476 0xc9c8778a430686 0x6241bb893b1e16) (w 0x154c130911d124e 0x2e844978625127e 0x28cc4a383150f66 0x31b42968937071a)) (q (w 0x1542b0418983e2 0x15862fb81291a42 0x21c420d83f321f5 0x1ecc418882f119a) (w 0x43ee1db822b0bee 0x209e1f9882705c1 0x1534195842900d5 0x21b451d89df0686)))))) (q (q (q (q (w 0xdde3d9875f0836 0xddc877c3f1104d 0x43ec5c282a70062 0x98454b83c10ac2) (q (w 0x27842e48f33062a 0x14b42fb87b30456 0x251c33a81891266 0x31b449b838d1466) (w 0x3e5e3668f968313 0x9dc8138a872089 0xf041db8f9717d6 0x1ecc18a8f33152e))) (q (q (w 0x198452684270852 0x287213bc2610a5a 0x3e5c5f58e57204e 0x198418a83c1076e) (w 0x2e1433b8e5697d7 0x25ac41788ff0ab2 0x2fac1a38847109a 0x1ecc17385bd0c62)) (q (w 0x19845268427148a 0x2f2a173c2610a5a 0xb9c2f7907da0fa 0x249c11f814d04ee) (w 0x24bc0f88405223a 0x251c18a87b31742 0x291449d8ef10a5a 0x291649b838d128a)))) (q (q (q (w 0x24cc11589d104ed 0x24dc1c68947148a 0x31b40c48ef1128a 0x41f2636ca330ec2) (w 0x24ea83ec405029a 0x1edc6d28f211d16 0x28ec5514e8b9286 0x263687b898d1006)) (q (w 0x195c1b68f191325 0x3c6649389b5049a 0x1edc49f85e5131a 0x263674589331286) (w 0x144c242868308f9 0x3f1c5df8605092a 0x1a0e3a587b716ca 0x107c341821d2241))) (q (q (w 0x43dc2a68051136a 0x20bc3ee8a5d054e 0xf0c1a3884d109e 0x98434f898d125e) (w 0x250c49f83150a5a 0x28cc4a38e8b1266 0x263649b8c6d071a 0x4a47a681cb175d)) (q (w 0x179478c876b0a5a 0x250c3db893f0382 0x377408e90109e33 0x2efc4b585ef05f6) (w 0xfa44238b650ce6 0xd1c49d87230e56 0xf0c3ea875d1422 0x1d8418a8f19125e))))) (q (q (q (q (w 0x3a2c49989430f6e 0x14b43308a4d1de2 0x9844a389450d2a 0x247c2f2826e9e33) (w 0x87411389b5125e 0x250c49f82170446 0x24cc4c68f1904df 0x31b44a187b71d16)) (q (w 0x31b65198937071a 0x1cac64d90311d0d 0x7a40f787910362 0x101420587611dae) (w 0x3a1c51d8f909937 0x2bcc20e828110da 0x8fc0a68c9b076a 0xf0401888269f23))) (q (q (w 0x107420d8b85054e 0x98418a887512aa 0x1c3c79648278d3e 0x1fbc2a28ea30ce2) (w 0x236c6eb888d0c6e 0x17dc41388b5119e 0xc542968f911266 0x24bc081892701e2)) (q (w 0x98433a87b3020e 0x3e4649d89470d3e 0x76c4fa851701a1 0x2bcc5078f070162) (w 0x5342058c9b2072 0x8ac48f893300f2 0x24ec7c88217047a 0x249c07887610d5e)))) (q (q (q (w 0x1ecc083892f0206 0x24dc1c68a33128e 0x2413f8e86a073 0x6c405082b50e56) (w 0x7bc88987910366 0x29dc3b08ed703d2 0x23342a28636a227 0x10744368873143e)) (q (w 0x9fc11e909a84ff 0x27d488983b515e6 0x53483e85ef0c42 0x3c43b08315047e) (w 0x41c4978103124e 0x251c4a286950f66 0x2e144168636a0fb 0xedc57a8b630a8a))) (q (q (w 0x43e413f89670782 0x41f449985f70456 0x42418a86af1276 0x251434a87b301f2) (w 0x27a420e507d928e 0xe3481c907ca1f3 0x24dc636893f1466 0x13441b68992a0fb)) (q (w 0x1edc12685e50cae 0x24bc83e8943136a 0x31b40818107124e 0x8b454b4c6d926e) (w 0x220e0898882a0fb 0x31b24c9c22b1265 0x25ce49b852d12e6 0x33ba4b6c96d0f45))))))))) (q (q (q (q (q (q (q (w 0x3b42db4cef8ea6 0x53411f8c9a8b6f 0x3e461158f909937 0x179476cc24d1db1) (q (w 0x3e444a187b701db 0x249c0788c9b1266 0xd74083892f0206 0x17bc12686f49937) (w 0x3c435788531286 0x40c49380f90212 0x251c1c68107125e 0x24ec49b89731466))) (q (q (w 0x1ecc07689428d5f 0x4042076c9470f56 0x3c143d489810ada 0x2bcc52a86e10502) (w 0xe343548c9b07c6 0x1d2c3b08107125e 0x25cc3578c9b88ca 0x1abe519893718da)) (q (w 0x184c2f78eb91265 0x1ecc4a1824d0dea 0x251c64d893b0d5e 0x3c4636838d1466) (w 0x41c4978103124e 0x3b6264dc93712e6 0x3a744a185bb0f6e 0x251c34e842315ce)))) (q (q (q (w 0x24ca573c945124e 0x17bc2fb86cb1796 0x1a745f990a50fc6 0x23fc606897c97e7) (w 0x312c24a88b1212a 0x3f1c36585ef0c0a 0xf8c52a87d916ca 0x17941268f2115ce)) (q (w 0x14b45f989430f6e 0x3c44a3869d062a 0x41c4978103124e 0x1d3c1ae89450ec2) (w 0x17bc60c8c4a97e7 0x3b41f18a5516ca 0x14b43a78bf30f56 0x249c07889470d3a))) (q (q (w 0x2514083892f0206 0x424c2cd819697e7 0x2e9c499811d047e 0xe541938275134a) (w 0x251421c8bf31276 0x28cc29685531936 0x3c46368465071a 0x41c4978103124e)) (q (w 0x1172636c93712e6 0x2d605c80b50602 0x4432622c5931889 0x1edc696510d8d46) (w 0x2bd634c8af49a5b 0x3bda616c6211859 0x1d2477f4ef78f72 0x3b763a18edc9dff))))) (q (q (q (w 0x2a27fcc2491ff1 0xe3480b40a98e92 0x351e3a98d46a02f 0x3b4a1efc61f07bd) (q (w 0x14cc7544ed38b0a 0x3d463a78f509d53 0x1cc27c3c6a11f0d 0x1ec407d47318eaa) (w 0x3cf62c18f3c81f7 0x3da27b5c38b1ed5 0x1d1c8244f698e8e 0x3efe3d78fbea093))) (q (q (w 0x24d283cc74920f1 0x1d1c86a49358252 0x404e3d99012a1ab 0x30c2760c7b51d81) (w 0x160479b4c318bae 0x307e2bf8c1e9e6f 0x3722631c74918c5 0xcc48324dc98c1a)) (q (w 0x1a162c68684a0cb 0x1d7a6e1c23d1b85 0xe1488b475f8f66 0x2d617c80b4a22f) (w 0x3d32777c5811ddd 0x14cc7994f4d8b02 0x3cee1c48f3a9e67 0x2e627bbc7491eed)))) (q (q (q (w 0x15f45814b998b02 0x22fe2c388be9607 0x210a868c58b21a1 0x1d2485948438e92) (w 0x434e2c290d2a167 0x20a6f7c6951bdd 0xe3460d408384c2 0x3da61c28f689837)) (q (w 0x2f427cdc4231f35 0x16546e44bd187a2 0x43608682d69b93 0x3cca88bc699222d) (w 0x1d245814f338afa 0x434e09490d29607 0x3c7a041c3850105 0x204c4f04f1f8e92))) (q (q (w 0xb5e2dd8bae9027 0x42f2409c52d1025 0x412c75550bd825e 0x2ebc2f785bb16ca) (w 0x14b4097822d1e6e 0x1a47794f378ec2 0x2d963d98ae49de7 0x33227bfc3c71efd)) (q (w 0x4bc45f4cc99f62 0x435466448bf80d2 0x323477f829f18c6 0x25544b58a6b0742) (w 0x22a444f88a510b6 0x318e33082750a5a 0x25ea16bc22d05ad 0x16ec7cd43ff87fe)))))) (q (q (q (q (w 0x14b44428c089993 0xfc47b3488584ea 0x17c427788889ecf 0x430c6f682c30bea) (q (w 0x19846f38ae31392 0x3d8a6f3c52d1812 0x1845684ae38942 0x41e40324ad189e2) (w 0x25bc4b589df0152 0x3cd2032c86b10da 0x20bc0414f358716 0x21ac20949c994d6))) (q (q (w 0x37b62588788a187 0xb0e39687390701 0x34c287fc7b521fd 0x2d3c6ff82b515e6) (w 0x3b7c0044d318f6a 0x4ec1c288429dbf 0x429a421c32707e2 0x43321fdc3fb197a)) (q (w 0x3e3c44f50cd8716 0x239c33e4f8f9152 0x11a4568846c997b 0x350c3ec4ad18d3a) (w 0x35243da874312fe 0x350e34c894492ff 0x314a3ecc69321fe 0x3c2c3da87611462)))) (q (q (q (w 0x25fc49d813b0aa6 0xa4c20950d592e6 0x314c1b5892f038e 0x21d442d88231dba) (w 0x435413788b51286 0x1ed43b0852d0aba 0x4ec1f885531e16 0x24ec49f87d91266)) (q (w 0x350a3ecc97312fe 0x1d843ec85ef1c0a 0x27d469847d98f6a 0x8d449783e1147e) (w 0x34c63da8743042e 0x25ea87fc6a321fd 0xb7c0cf8ad30766 0x23dc24686d11172))) (q (q (w 0x1ed43b084990036 0x97424e88ec8037 0x6c5268deb1f62 0xc9438c871d0cf6) (w 0x1f642a98f0b0ed6 0x24ec09e813504ea 0x22a44aa885b12fe 0x253c4528c8d14d6)) (q (w 0x2514296889f12d6 0x231c31a893f21fe 0x1ed43b08a3113be 0x4354499811d1a62) (w 0xa9200dc973128e 0xfac206829f1faa 0x255400d83651b1a 0x152c4f088a910b6))))) (q (q (q (w 0x1f642a98f0b0a5a 0x9d43da87611462 0x4d449f90ff128a 0x34c44bf893b027a) (q (w 0x251c86a8933023a 0x1d845188c5312e6 0x251c4bf8f0b0f6a 0x446286ac55312e6) (w 0x418288cc13b025e 0xa2c1874d318c26 0x2a4139832d061a 0x9bc5de88090826))) (q (q (w 0x34c44998f4d07e2 0x16ec69b83b50852 0x250c3ec8c530a9a 0x22d44aa885b10ea) (w 0x44642ae88ad13be 0x25fc78587b51276 0x4354296855312e6 0x28c463f50d5928e)) (q (w 0x24ec29691190aae 0x154c4b9897f1e16 0x1ed42f78e05128a 0x1b2c8394c7f8ec2) (w 0x28c42fb8f411266 0x3c2c49d8d490a5a 0x25142a9897312fe 0x1d843da85ef1c0a)))) (q (q (q (w 0x369416b90609e83 0x250c76e892f0f6a 0x14043294edd8ec2 0x277c3ee8983136a) (w 0x9bc5de885510b2 0x250c28f8edd1266 0x251413a8c7f1e82 0x1f6486a85ef1c0a)) (q (w 0x1ed43b0852d127e 0x25cc4a3897f1276 0x44041ff8eca8fb3 0x312a880c7b50ec2) (w 0x44044a282751d92 0x25cc4bf893b0a5a 0x24cc09d8da89d93 0x3c2c49d852d1d92))) (q (q (w 0x3b262a9897312fe 0x17bc70288851289 0x1ed43b087d91d92 0x25cc4a3897f1276) (w 0xdce1b989f68fb3 0x21842e082b707a9 0x17343e58cef125e 0x33dc4f08aaf128a)) (q (w 0xcc419d852d0d3e 0xe6c49d8cc1124e 0x1dac7ec87bf083a 0x3304493823b062a) (w 0x3c844a187b312e6 0x343267bc7d91276 0x14b434f8813155e 0x4b43d98cf70bea))))))) (q (q (q (q (q (w 0x249c4a1823b0246 0x1f6418a8cc11e42 0x33de49d8973023a 0x1e4433185b31de9) (q (w 0xd4c00482d5050a 0xd545698eaf021e 0x29bc63d8577145a 0x4a4493839314a6) (w 0xcc43a78cf71266 0x25cc3a185531276 0x324267bc11d0ec2 0x10cc1aac6210dbe))) (q (q (w 0x247c58b905d14ee 0x8f44b58945125e 0x278444f8c63046a 0xc544b9852d0a96) (w 0x1f643d9869f0e92 0x173482e892e913f 0x25cc44f8eaf8b76 0x250c3db9118913f)) (q (w 0x227e44f8926a233 0x16ce09d8933025e 0x2cc2858d751429 0x35d603c823f14ee) (w 0x24fc67b85b32231 0x1ea41f48fe08b67 0x29dc6ba86df123e 0x204e3a5876120ba)))) (q (q (q (w 0x106c20e83eb1efd 0x204c49782351eff 0x277c6318875128a 0x1ecc3a483151152) (w 0x3abc2a548138d3e 0x1f644b9852d1026 0x16cc2f785f50be2 0x4bc49989272232)) (q (w 0x24fc08e8cf70276 0x21a44318ff499ef 0x18ec2e685bd0fde 0xf527fac39b0c6e) (w 0x218c1fc82a90f1e 0x17d42f8848d10d2 0x1efc76d839b1fea 0x202c5dc8873119e))) (q (q (w 0x8ec0b787b30fba 0x330479089271286 0xcec296876b03e2 0x24ec3ec831512e6) (w 0xfb41f98c5a8737 0x3f642b087bf04ba 0x24bc52989271772 0x3ccc4f085cd0b92)) (q (w 0xcec296876b0d3e 0x1ecc49d831512e6 0x24cc11585f70fb2 0x2b4a799ccf70736) (w 0x3bc450489cb1cf6 0x249c85f8f4d0b76 0x1d8453f87430a5a 0x28827a6c9730f6e))))) (q (q (q (w 0x22cc1a989f71376 0x3d340e2c393038a 0x1edc4b983310e86 0x2d541c990be9e9b) (q (w 0x2b4c2dd89f705aa 0x1e8c2018a551d56 0x1edc53f8f4d0bde 0xe6c4998f331286) (w 0x1d0c296893b0e9e 0xe6e67b876112e6 0x24ca44fcf35113d 0x22d443a889f1c5e))) (q (q (w 0x1d2418a852d0aba 0xa7a44fc7d90f66 0x251413a8f358d2a 0xb0449785c11e0e) (w 0x3b6c51282b7078e 0xfac1f7882f119e 0x43345dc88071016 0x1ecc18a823b1bf6)) (q (w 0xfa4809891ea19b 0x1b7c22587a91922 0x318c43a89450e96 0x16ec53b854b1152) (w 0x1d844b9852d20ba 0x1f6434f8749062a 0x277c43a8f7e8583 0x8d42e6854b1152)))) (q (q (q (w 0xc5429682c1125e 0x433449387d90f66 0x17dc2fa85f11266 0x1d844b9889f0bde) (w 0xe6c67b87d9127e 0xb06116816e913f 0x9bc20981c718a5 0xb046d2893307e2)) (q (w 0x22d443a880b1046 0x1f6418a852d0aba 0x24bc1cd874919ee 0x250c3db876114fe) (w 0x17fa629c973113e 0x2e6485f85a90942 0x387c26381690a5a 0xb0440189df045a))) (q (q (w 0x33dc0f88da5125e 0x1edc3b08a7f0736 0x314c4b9889f1286 0x2e6457190be8b53) (w 0x25bc5de8f6b04e6 0x249c87b8e1f1002 0x387e1f8892f0a5a 0x318c4a2874b2205)) (q (w 0x176c2f0854b092a 0x14b434f905b0b76 0x1d243ec831512e6 0x26cc2f7893f0f6e) (w 0x17f413785fb1c3e 0x29fc2d4893318a6 0x227c4a187b70ec2 0x33de67b839b12e6)))))) (q (q (q (q (w 0x1ecc5298ae5125d 0x31f42ab8b7a8737 0x1ecc27c839b124e 0x33dc3ec89730a5a) (q (w 0xe4c695857696f7 0x1edc4998129124e 0x1d0c5bd89431e42 0x2d4a5bdc11d12e6) (w 0xb141f583ef086a 0x253458b87e320a2 0x25ac47f841d0836 0x233c46288cb10ea))) (q (q (w 0xc5434e852d0c76 0x28524a6c4f90f66 0x6c404d80cd13ea 0x1b403980091342) (w 0x247c1f08115032a 0x85c11a823d125e 0x232c472841c819b 0x2cc45c788751202)) (q (w 0x17c40798ad1110e 0x3344a685570bea 0x18943d984f90b36 0x11943b087430aa6) (w 0x4d408e83150d3a 0x249c09d8933027a 0x3e6c8744557825e 0x42ec2dd85db0bc2)))) (q (q (q (w 0x250c85dc613048e 0x4bc49989270aae 0x1d0c5bd893b0276 0x33dc3ec86e712e6) (w 0x8ec0348b9096f7 0x249a5c8c4f90d3a 0x25cc2968b910736 0x24ec5bd8cf70fb2)) (q (w 0x1b7c7cd89449723 0x16ec2ed85e1092a 0x3843d184031d56 0x1edc4998f4d0bde) (w 0x1d3c5c889431e42 0x1d844b987431276 0x24ca5c8cb7b19ee 0x17bc2fa85f1219a))) (q (q (w 0x1ecc3a48c7d13a2 0xf8450d4c7d89f2 0x231449790510c66 0x22c44b5823511fe) (w 0x1d0c296855d129a 0x13e43d987490d3a 0x24bc2dd905c929b 0x2b963d98ae5149e)) (q (w 0xb141f583ef107d 0x107420d85490946 0x232c43a89df11fe 0x18f45bb88cf118e) (w 0x3e8c4a245498f66 0x17043788f0711f2 0x8fc3c88f450d56 0x1d843a183e1022a))))) (q (q (q (q (w 0x14b42dd91111e8b 0x25127d1c4f90f66 0x134c3d4874b1bce 0x794059820901a2) (w 0x3d14039809314ee 0x247c4d183e1022a 0x8d411e80cd125e 0x24cc7d18549042e)) (q (w 0x17bc2fb85f50be2 0x166c63e8927129a 0x154c31287b309f2 0x1d844b9852d0ed6) (w 0xc5467b869d08ca 0x31f65c88b7b0fb2 0x2dec67b852d1b51 0x3cda6d4cb910e92))) (q (q (w 0x14b445f89450e96 0x24bc5c88cf70e86 0x250c3db876114fe 0x43aa45fc97318fa) (w 0x14b403250eb8e86 0x10e413a8f6680cb 0x178424a90e7128a 0x104c1da8a090bb6)) (q (w 0x8742fd85fd00ca 0x249c875893307e2 0x24bc6d485ef117e 0x31f44a187b714fe) (w 0x1a7418a8b7b1722 0x1d844b987430a5a 0x33de67b87d90dce 0x8d42e685f713c1)))) (q (q (q (w 0x33043d9892f1266 0x25fc493894714a6 0xd3c63783911286 0x33de67b89730a5a) (w 0x443a4b9c1b5041d 0x4436351910d164e 0x42dc06b84dd1dcd 0x247c03c82511dca)) (q (w 0x147c3dd83050626 0x2244e68840a16f 0xc5c82183cd0d62 0x34b4773504384c2) (w 0x197280cd019079b 0xf0c49785e51c86 0xfa44b64e438f6e 0x251c18a8e431422))) (q (q (w 0x249c1b6826f2032 0x36944998761127e 0x1d3c13089430f6e 0x10fc8768af484df) (w 0x25147788699135e 0xa9c02990eea1db 0x251c34f9043160a 0x1b2c87686750daa)) (q (w 0x20bc64688190f42 0x213c1f483f314d6 0xd1c5088847109a 0x247c1e183130baa) (w 0x85c1268251125e 0x15ec296874f04de 0x24cc3b0834f124e 0x15f44a187b71b4a)))))))) (q (q (q (q (q (q (w 0x98467b857f0b02 0x211c4b7880884df 0x9bc49d83270686 0x3694499834f04c2) (q (w 0x16042be89430f6e 0x3682137ccf70afe 0xdb484b8ee70c1e 0xdb64a187b7127e) (w 0x712137c26f126d 0xd620e2c7430662 0x304c12c8353030e 0x251413a86610d32))) (q (q (w 0x41943558ee721ce 0x1d8453189f71412 0x94448f83130f6e 0x2ac7b14a638e86) (w 0x7f42b181ff034a 0x9d44a2904b0bde 0x25bc4b58bbd04e6 0x1754209886b103a)) (q (w 0xfc453183b515a6 0x71449d8f0b0276 0x24cc1a7852d0aa6 0x24bc10b87b71b4a) (w 0x94448f8313049a 0x249c2bd857f06da 0x33dc2be89430b02 0x8ec490426f84de)))) (q (q (q (w 0x443424a4921846a 0xd7c20d510d8006 0x20bc4398f1f054a 0x201c3ee896f12d6) (w 0x3c7e09781731002 0x342c3f78f9f0919 0x379402a8f1e9f3f 0x1c745d34de5a142)) (q (w 0x42be0978749215e 0x25ac2de88c50fad 0x1f5e296855d1b6a 0x1f5c2fa85f11f3d) (w 0x14b434f8de50faf 0x1d2407a823b0202 0x2e526f2c315025e 0x31625cac063046e))) (q (q (w 0x318c2a384271df2 0x1a5413a852d0cc2 0x20aa7cfcdb50be2 0x15fc49e4f1f943e) (w 0x72420d493d8afa 0xd7e120891e8393 0x34d267bcd450831 0x1ecc6f245d58d96)) (q (w 0xf663a183d89bcb 0xad44fb82d506a1 0x24ca825c74315a6 0xc9482584071606) (w 0x3d945f383d91f8e 0x9a449d8397092a 0x35244bf8a3f0e42 0x2b5c49383910f6a))))) (q (q (q (w 0x31b43a190a907c2 0x3d9613780f10afa 0x24cc2058d63223d 0x358e3b0811d0252) (q (w 0x1e4410182d5223d 0x1d84205905903da 0x102e19883e10e86 0x331c33782c505c1) (w 0x202c4b387bf083a 0x1c3c46788c710ea 0x15f429690b11da6 0x359a769c3910476))) (q (q (w 0x9a436388d70d02 0x95c2db82d51dea 0x16ec82c81ed0f22 0x358c20589331da6) (w 0x154c2ce89270ec2 0xf8456b82d304b2 0x9bc07887432152 0x251c34f83150f66)) (q (w 0x15f463683311eca 0x90403d8a049ac7 0x14f44998005000e 0x16ec2ef8a7721a6) (w 0x1d042db80cb03da 0x358c77886630d4a 0x167449387610a5a 0xf8456b82d30aa6)))) (q (q (q (w 0x9bc07887432152 0x1d3c7b289470f66 0x358e2be8c6d0662 0x108c599cb33054d) (w 0x358c49d474180d2 0x1a7c3a0893f1bca 0xe447b28947062a 0xf8456b8259124e)) (q (w 0x15f463687432152 0x42c27b2c26f01e2 0xde408e82811de2 0xad42e68a550aee) (w 0xf644978b8b0f56 0x294c19881c51266 0x14b43a78cc10726 0x31b43a1826f01e2))) (q (q (w 0x27d484043d98afa 0x418c4a250818b82 0x9641348967221a 0x26dc1ac88ad127e) (w 0x17dc09d83251322 0x1b6c84089331606 0x1c844fb8a770d56 0x352451f8d371462)) (q (w 0x1d8413780f10f6a 0x154c785893b0e86 0x15f463683e118de 0x13fc5f090129463) (w 0x3345725013847a 0x8246ba893f0b36 0x404c48f809903ca 0x1b7c2e087a907d2)))))) (q (q (q (q (w 0xf843b0874b1e0e 0x29dc31085bb047e 0x188420390de9aeb 0x1aac3658c6aa1bf) (q (w 0x3363b089f70f3e 0x134c10981831d31 0x3a6631087a909be 0x31c448f84331921) (w 0x3a641f487992026 0x437c2e08a29019a 0xf843a187610aa6 0x28a64a28621047e))) (q (q (w 0x3a3477f85f12189 0x20a44b7896b14d6 0x1ccc1ac8259053e 0x642138f111452) (w 0x318c49f8547083e 0x1a9413a86611f36 0x16ec53b8d75128a 0x1d0c19d852d20ba)) (q (w 0x31bc2a98f0b1276 0x31b41f080ed0382 0x15f418a826f01e2 0xf6451889470d3e) (w 0x281c20d4d759eca 0x8ac1f8813b1322 0x35d44998b030bee 0x28c44a380ed062a)))) (q (q (q (w 0x31b413780f107c2 0x3d941ec8c6f1276 0x9640a14a318afa 0x2344499866f1ae6) (w 0x109c77c90cf1ece 0x9d434c866118ee 0x168c2d88e05128a 0x27dc35584b50bd6)) (q (w 0x1d84078852d1a6e 0x3dc08287430afa 0x1ed449785cd04de 0x1ba469a4d499a92) (w 0x25ac53583a1129e 0x9d414f8c131052 0x430a4a7c6610d32 0x253a1d0c3a107d6))) (q (q (w 0x14c46148399072 0xe8441c8b430882 0x1c1c1828319123e 0x27d449f85150d7a) (w 0x1e9413a86611f36 0x14b48808407128a 0x1b7416f87b50afa 0x109c2628c348743)) (q (w 0x7fc2a38635061a 0x277c462841303fa 0x22b44b588751046 0xfc409d8991116a) (w 0xe844998b030bee 0x35241da8ad305be 0x9bc07b81050a5a 0x24bc2e6857d046a))))) (q (q (q (q (w 0x3fdc76d8f4e9a93 0x20a4418896b119a 0x1aa1d0c57d0a5a 0xa7c15383612026) (w 0x2792581c3150f66 0x1f4c43d8eb51e9e 0xfbc7d24eb59686 0x240c1b586ed07d6)) (q (w 0x3e96414895512de 0x3f9414f8b93174d 0x17c47a788791f4a 0x3ad409e82731b6a) (w 0x1ecc6e684f309d6 0x13347fb4eb5862a 0xa944b588cd1e02 0x106c035886b10e6))) (q (q (w 0x2c0c12e90532026 0x1f4c479887b0742 0xc5409e8b430f9e 0x15f43d9852d149e) (w 0x1ea41f48c0491e7 0x36d43e985ef04e6 0x3ad436588f30fae 0x293c18a86750e96)) (q (w 0x293e2be87b30a5a 0xf1c43a90530391 0x3d3c31b8d1f119e 0x72611a8b430f9e) (w 0x109c0e4813d1f3d 0x15f42968c630a8e 0x173411a80f7020a 0x3c1a631c3150f66)))) (q (q (q (w 0xed45698d1f0bde 0x24cc6318945149e 0x1ecc18a869f043e 0x8d42e68d49128e) (w 0x28c4497810501ee 0xf6449d8f0b18de 0x9bc078852d0aa6 0x15f463687430ec2)) (q (w 0x6527b2cf6502d2 0x2cc15d43d980e6 0x250a518c0990577 0x1aac67e4f659eca) (w 0x1e343c58d090b76 0x1648704d098846 0x9d434b8cbaa1c3 0xbc617887089977))) (q (q (w 0x31b42bd857f06d9 0x40c4978927049a 0x18941378937020e 0x3ff47b24c6d9eca) (w 0x25127fecc6d0e86 0x3d948808d311992 0x17f4693510198da 0x4ec1f889b7115e)) (q (w 0x43848808933043a 0x24bc29686a10846 0x714785893b0ec2 0x9bc7fe90a918da) (w 0x9d478e50e18aa6 0x2ef42ae855f04e6 0x104c435896f12d6 0x85c53183f1076a))))))) (q (q (q (q (q (w 0x42dc78ec36d1266 0x24fc4d98da52232 0xd3c312852d21c2 0x3dc08280ff1eca) (q (w 0x714785893b125e 0x9bc7fe90a918da 0x42ec7b250e18aa6 0x3ff48548c6d0e86) (w 0x17bc82650bb84de 0x32ec4578d09128a 0x24cc10e813b07e2 0xd3c078852d2176))) (q (q (w 0x1d8449787431eca 0x31b40e28f0b1276 0x154c1378ffd2152 0x1d0e87089470d3e) (w 0x26cc6d291191e39 0x43844a383150e86 0x154c0e2893b1e16 0x3d941a786250a5a)) (q (w 0x41407f90a918da 0x9bc7fe892f01ee 0x1a8c1788ecaa1c3 0x25bc5de8275128a) (w 0xfc420986dd10d6 0x247c1da8ad30626 0x24ec10b825114c6 0x24cc1a781c506da)))) (q (q (q (w 0x24fc28f86251b4a 0x1f3c83a866c9d97 0x2024139871d065a 0x21b44b78967177a) (w 0xfc41da841310d6 0x7141b6893b14c6 0x18946d28933069e 0x3b2c4a383150d3e)) (q (w 0x150c6d28933043a 0x1894870857b0afe 0x3fc8548c6d1eca 0x3ff449780f7020a) (w 0x3d967b287b704de 0x25ac4028f7702e5 0x3dde435886f12de 0x1e42137cf79127d))) (q (q (w 0x1e325adcb5b1aae 0x299a6abc7350e4e 0x299e1308a3b12ce 0x1d9634f8f1b0ec9) (w 0x9f27fec2231265 0xba441b88250062 0x289241bc3b70782 0x143c32a40f7860e)) (q (w 0x2dd65ba863a8a1f 0x106a636cd450835 0x3142812c417204a 0x84a103c1b5040e) (w 0x43863088c518166 0x5bc3ee88730f7d 0x356e41d8d5a9b4b 0x81a765c22d125d))))) (q (q (q (w 0x22da103c0930486 0xee469148b7a0da 0xc2618487be8773 0xf041a382b90839) (q (w 0xcf619e82a68573 0x28fa691c53b0929 0x255419e41c59d82 0x9045ae433d90ea) (w 0x298e38f833e96bb 0x43e627c831521f1 0x105283ac0af01a1 0xc9c54e4a9f953e))) (q (q (w 0x28ec4b590f285e3 0x43ce0b788031002 0x2d427e0c4ef1f81 0x25ac7eb4743825e) (w 0xac42044fd792de 0x40c0b74f1d855e 0x32c66588174a233 0x32f285dc3c301fa)) (q (w 0x1c7c5d383690e36 0x386c1a34ba7a15e 0xda63028e049c37 0x24fc4cf80691e49) (w 0x22be031816c997b 0x19c2684c6211bf9 0x10963508263084a 0x4012338c12921e5)))) (q (q (q (w 0x4bc5d350058486 0x2e9a826c275174f 0x420a5d3c2750872 0x141c32950b787d2) (w 0x3d764e98f5ca203 0x274e75388011e49 0x42ee1c882612175 0x41363a2838b2099)) (q (w 0x2e9a873c60f21cd 0x2e9e34b85870e92 0x41be7098d0920dd 0x342627784e50919) (w 0x106a1dcc3b91e75 0xee44dbc3ef060e 0x22f603388bc8773 0x2314734c22b1cd1))) (q (q (w 0x1e423e4d279fae 0x33261768d5a9a63 0x107420b831120a5 0x98c02d8b868623) (w 0x33f60368192970f 0xa827cec30b1f39 0x1ac45a542a180ba 0xf1c186841c9697)) (q (w 0x369e6d3847c878f 0x37626a4c5110929 0x41b41884dd9826a 0x5741c041359122) (w 0x3ee61278fb8843f 0x87a803c317200d 0x38cc31d421f850a 0x325c5ae4e3380ce)))))) (q (q (q (q (w 0xc4c27d8e32992f 0xf0c59b4e33847a 0x287c5cf4b37846a 0x1a7421182dc973f) (q (w 0x3b8e0aa8ee285bb 0x1fa5aec24f0cb1 0x1c7c52642858722 0x98435084231dd6) (w 0x293e2278ebe98c7 0x3b0a410c8211bbd 0x7266b484491e86 0x15e27cfc7290add))) (q (q (w 0x2b042a54eb58a56 0xc5434a8c6491e7 0x44662c5911898cb 0x3eea3ebc5f90c71) (w 0x18442874fbb84da 0xe8634e87e28a1f 0xe02047c4a9011d 0x1a7c37644a982aa)) (q (w 0x2c943444b038d5a 0x1a843b746898d16 0x23823b7c42315c2 0x7540dd4b258f6e) (w 0x1ae10180eb074e 0xb6c16a81d30055 0x11cc23a80090562 0x1c8c2b78e2b0d8e)))) (q (q (q (w 0x80c035878d0f26 0x1c8c483447381d6 0x14dc53884731ce2 0x147c32b87630922) (w 0x2e0a239c5db0ca6 0x108c34b86610d56 0x1d442198789128a 0x39c42b8858d0e46)) (q (w 0x29c42398203127e 0x1d8c4938f651282 0x195c123865309c6 0x1c22f42038bb6) (w 0xe9c03581bb0ae2 0x2e0e715845e874f 0xe9c3c687231cd5 0x14dc5388e05074f))) (q (q (w 0x117c6a382b49cd7 0x39c42b78e2b02ca 0x1e4c39186bf0dfa 0x6e40ea8d570f1a) (w 0x195c249853714e2 0x1d8c29d82030ca6 0x1494129453b8bb6 0x6ec3c982b10d8e)) (q (w 0x1d4473880eb00d6 0x1d8c2488493074e 0x80c2ed86530cae 0x149a538ca710a6e) (w 0x124c538824f0a76 0x176c32986570922 0x2c92538cf651282 0x29c428f8941188a))))) (q (q (q (q (w 0x3d942ed86530926 0x3d94239894094e3 0x149c735894088e7 0x29c4126825108e6) (w 0x1d8c24884931eca 0x80c2ed86530cae 0x1d8e4b38d028407 0x246e11b82231235)) (q (w 0x2502538c04d0701 0x182488044739eca 0x39ae2c6893ea203 0x2d2229dc4231a05) (w 0x141c0e440e381c6 0x3db20e4c6090b26 0x5544a04f6d80c6 0x1ae39d8690874f))) (q (q (w 0x15ba0ddc7510ade 0x1d3407046c78e76 0x355e301820283ab 0x31027cfc7231f3d) (w 0xf46b54c418e9a 0x5d400985508dfb 0x277c467880b0202 0x159c2304d47918e)) (q (w 0x1b7c22a8e9a8acf 0x5cc007816e9d37 0x148c18d80d888c3 0xe148298c14920f) (w 0x296e2c48a5a982b 0x3fb63a6860b1fd9 0x3fb223ac7610f21 0x23146eb42d587d2)))) (q (q (q (w 0x19c55c82a69baf 0x8dc5ff4ab98626 0x3d761938f5c83a7 0x3c06631871b1811) (w 0x39742cb80491d85 0x3102024c44f0ea2 0x1052761c60b130e 0x75220ac3c50f5e)) (q (w 0x3b8432b41d58c16 0x10dc2344ee18cb6 0x178c7224d8f9b1e 0x179c4e290569c8b) (w 0x136426f8ecca0af 0x3f8a26fc2130e9a 0x10f433f4fe381f2 0x152a766c74704f6))) (q (q (w 0x187426f4ff78a62 0x21e6267845e89bf 0x2fee5fd8a6d1f0d 0x435e3d990d70fc5) (w 0x13e42e582dd2229 0x3c060818f009f4b 0x257e21086b312bd 0xc9c42389c91099)) (q (w 0x3c062c68f009393 0x3a1a7f2ce450929 0x8dc20e4b9382c2 0x8dc7634991862e) (w 0x301e2908c069d8f 0x29a2411c16107f5 0x1dea534c595029e 0xf2482941fd8b86))))))))))) (q (q (q (q (q (q (q (q (q (w 0x388a029c3111073 0x3e924a7c327078a 0x174c4af4fa58b12 0x372e6e58a2492bf) (q (w 0x44626c4c0f51b11 0x2640f250c3844a 0x3f361c68fcc9a6f 0x15fc29686411de5) (w 0x19063018e2a9de7 0x80a2f5cf651291 0x3d9474445a38f6e 0x1c5c38a90e48b63))) (q (q (w 0x3514829841aa1cb 0x1dde872877698ef 0x35fe3308fdb1afd 0x3942037c06f20e9) (w 0x8b47edc77f1556 0x2f3c54e50cf8796 0x2ffa5e7ca3b12ea 0x25d48354bff847a)) (q (w 0x15f47344a9d9476 0xc4c113841c9ecf 0x259c4eb854691a3 0xe2c5e349d793be) (w 0x2e8e5d182a6978f 0x19be27785cf0c79 0x304a6b9c3150741 0xd8a609c2750cc2)))) (q (q (q (w 0x2a74463436384ea 0x3cd618a8f348287 0x2f8627d8be117fd 0x2a62076c3150829) (w 0x136c2b84a99922e 0x115461f44db89ae 0x19847754c3f8ea2 0x39407581e49dd7)) (q (w 0x281e2da81be9aeb 0x1dfa7b1c4c71ec5 0x14121e9c3d30d6a 0x141631e86370982) (w 0x7ba086c23f0219 0x1f9a0f3c1e717f2 0x8c420e47e78e32 0x9847754bf98796))) (q (q (w 0x39c63018e709dd7 0x2df2301c58b198d 0x2f3c4364b7d8b1e 0x3d2a514cbff0033) (w 0xe144cb4f4b8c1a 0x89c713499787e2 0x34063dc8d009c4f 0x16aa399c3070f7d)) (q (w 0x13944488a251a8a 0x338c31e888d09de 0x25d443988cf19d2 0x172c40187dd1016) (w 0x3eac5b54e8d8f62 0x43164ef84ef09ca 0x338c066c2e10835 0x431431e88cf10ea))))) (q (q (q (w 0x172c4ba8ce91a8a 0x223468450c58f62 0x1f4c86288c70c7a 0x33c45be81250f9e) (q (w 0x8ec74686030f8e 0x7ea746c7b10b96 0x178c70341fb8b16 0x2b1c2354e078922) (w 0x180e089819488d7 0x1ebc65490c91c4d 0x2dbe5b78bf896fb 0x2cae59587191c45))) (q (q (w 0x42d27edc7af1fb5 0xc545fc50b584a2 0x23ec38a8bf6a18b 0x26ae35686eb1356) (w 0x23625fbc2050cb5 0x13fc72b48d9919a 0x3a6628e8d709a13 0x1e6613181011a41)) (q (w 0x11b2634cc6920a1 0x1eb47d24c71887a 0x172c29689e09f4b 0x172c56c863293c3) (w 0x18ce1968fba95b3 0x1f1613187c51a35 0x2c3a572c4eb1385 0x277c7d550e5a1ca)))) (q (q (q (w 0x1c860da8210961f 0x394e6ca8e5308bd 0x17e02f80571685 0x36da02bc4930bd1) (w 0x44362cb8db78eaa 0x1ea261fcc3f0929 0x261c2ad4c039806 0x133e26984cf0ab7)) (q (w 0x19e21cac3951b91 0x13fc11945779f2e 0xa0643285708467 0x2c92858c5211c51) (w 0x12cc6f64b258c16 0x15a6394856908fa 0x12ea6f6c0930575 0x1f23a0c42b0142))) (q (q (w 0x1b6c30d807d8e9a 0x2e6e2108b9a9bcb 0x111a6b1c06d20e9 0x16de23484710066) (w 0xdf2411c2411045 0xdf63aa833902b6 0x28923b1c76311f5 0xfcc7c244c5898a)) (q (w 0x344c3df841d1f0b 0x2b3a3dfc7b10476 0x1d843d18eab05fe 0x56e12786549d57) (w 0x2cba869c4e51b25 0x2b04585453d90ea 0x277c4678851020e 0x25d46884ac1918e)))))) (q (q (q (q (w 0x1d8c3764d1192ce 0x44c70347638d2a 0x3022585c24d000a 0x277c21186ad15f2) (q (w 0x14e40b24af992ce 0x1d34305856f14be 0x1ee28b806e82cb 0xa94376826b2195) (w 0x3af611a8ebca197 0x47e08f81251481 0x114e3a984532051 0x40a63a9845b2051))) (q (q (w 0x3942584c5371611 0x3a1c4994bc5978a 0x267e4cf89409483 0x2502502c7691e1d) (w 0x1d4c10f45b18b62 0x102e0a88cb6843f 0x32da769cee71d55 0x246c4934cb782c6)) (q (w 0x2f161c88bc49237 0x30c642581071861 0x24ba40bc52d102d 0x435a425c9491096) (w 0xc4c5fc41638456 0x416660d894697f3 0x105c3bf82e31a81 0x35066718ce9083a)))) (q (q (q (w 0x2eb23a1c38b0e85 0x52c67e42a18542 0x1b6c224855a8297 0x182c2c986532006) (w 0x2d722adc7b90a3e 0x93c7004b5d8a4a 0x18ec2df8f2899fb 0x154224dc49b0c6e)) (q (w 0xc2c84e4c37986e 0x1604600836aa13b 0x23a600c52d025e 0x12c2b3408f858e) (w 0x168e30285a28acf 0x4382441c24b1105 0xe2c5d350e18492 0x44062c99100974f))) (q (q (w 0x1902254c7550951 0x92460346418a6e 0x133e30d84ce8493 0x2bb2692c7551a49) (w 0x1d245ac4aed8bce 0x74e1c881d296b3 0x3c0216ec58905b9 0x147034f01871e)) (q (w 0x3b1e1c88ec69c0f 0x28125cdc5891735 0xf446184a058e6a 0x1d0e2c287429863) (w 0x3e3a041c3270105 0x9041fd4f8f8e8e 0x404e3d9901287f7 0x2ac21b6c9b506d9))))) (q (q (q (w 0xe1c7ae4ab1870a 0x415e3b090569ebb 0x275a4f0c57d13c1 0x1a6477549d78846) (q (w 0x3bce1c58ef29dd7 0x42e275ec7b11d79 0x1d1c81950b98626 0x2e561898b94a067) (w 0x32f254fc38d153d 0xe241dc4cbd8722 0x2cde1c68b368773 0x304a633c58718cd))) (q (q (w 0x1ebc8674c138d32 0x2dbe1e58b6ea19f 0x43e26d7ce1d1b5d 0xe3419e50f98f66) (w 0x38762cb8e0a867b 0x1e625f0c23d17c1 0x1cdc2b4405d80ba 0x22e10d808a8ad3)) (q (w 0x3a3282ad0551e55 0xe1409a4e8d8722 0x34417980bc826b 0x147c6804f2b81b2) (w 0x166453286548f33 0x1d9c1b44a658c4a 0x295419b43698f72 0x36461e48d90866f)))) (q (q (q (w 0x1cd459482ef0d15 0x143427042ef8e96 0x29f63dc8a7c800b 0x16963ac85a50ef5) (w 0x182c3db8f9f1d55 0x3f0e2778fc2980f 0x3ca605186c10975 0x2eb611d812f1b69)) (q (w 0x95e19383870681 0xac415986e51ea1 0x1ee04d807a8567 0x38fa718c5dd1c61) (w 0x182c7154e3f8c16 0x3d8c2ae46e58e9a 0x3cec41c841a9ec7 0x2eac4c18d891a8a))) (q (q (w 0x260e40588750b02 0x2c046638ea916d5 0x215442c8ce70fba 0x3c5c3b38e149e77) (w 0x38561218f8b080a 0x323c0cd80411e95 0x53c5348595048e 0x186411f8972991f)) (q (w 0x44162dd91048337 0x196a7a5c4cf0cb5 0x31c241cc657095a 0x363c5b58a2300be) (w 0x14c6388852f0a62 0x30225c1cb831f3d 0x2c6202fc52d0afe 0x274a638c327070a))))))) (q (q (q (q (q (w 0x274e1f880690b0e 0x32aa7b0c6a11ec1 0x1c6c6d64c6998d2 0x1f6e04487da9b5b) (q (w 0x3eea301c0770c05 0xc5434f8d1b1f5e 0x11ec25880209deb 0x18c11b860088f7) (w 0x22a438e8ba88c03 0x40c1308f0118c6 0x442c4f84f018b1a 0x27c67228864a217))) (q (q (w 0x16e60da85dd0b71 0x241a63ac59718e9 0x10a44e449078132 0x13fc4f48bfe9393) (w 0x6d46014ba9847a 0x4f462c4c038ece 0x2eba220c7490882 0x18643d1413d871e)) (q (w 0x1a8c2314c598ece 0x86530848288c7 0x160c7eb48d7988a 0x45c0878c9e9faf) (w 0x27e450046818662 0x9140a542c5933a 0x353e3928d4e8297 0x39da630cc610aa1)))) (q (q (q (w 0x2a3273bc1530b2e 0x5247414a8d8662 0x8b446e41498b2a 0x222c48a8f889d07) (w 0x111c604887714ba 0x139c01a86771446 0x5c468d8b4d09e2 0x23ec3788c270dda)) (q (w 0xc54401882b10fe 0x1a8457c86ad0f5e 0x288a0b8c0690846 0xe3c78044f19f62) (w 0x1c6c6c084f09e03 0x42846bb44f18d42 0xf2435c8cbe9aef 0x147c53e4cbf861a))) (q (q (w 0xb6c25c86c8806b 0x43163d790c485b7 0x3a42590cb211ca1 0x4a45e246c99512) (w 0x433e2eb90ce978b 0x33233bc23b03f5 0x331c17040cd998e 0x1b3c138867a9813)) (q (w 0xeec1968e22a23f 0x3dde0978f7697cf 0x25bc4b58bc106cd 0x362441e4bc18e92) (w 0x34ce18d8d32a097 0x2d8a5c1c7291705 0x1e47be456381ea 0x123c02b4f7d88a2))))) (q (q (q (w 0xc344698ffe80af 0x17444f34fff8792 0x279e3d882350796 0x271e2fb89c71cd1) (q (w 0x234e6c388c71f85 0x2de6272843716f1 0x2f5a54aca951a05 0x18247594bd78132) (w 0x1cac23a4d0388aa 0x37e62e88df89413 0x2bfe15a8b2915fd 0x1ef2651cca30af1))) (q (q (w 0xc1c59f43538ec2 0x425e08983d8830f 0x17441e58d410c79 0xd0e69c8b669b43) (w 0x1252281c5030549 0x17c46d050ed98b2 0x41c26d0c23501f6 0x124c54250438132)) (q (w 0x27c62c989f0950b 0x2c16123814f0329 0x320226cc4d91635 0x183c8514c818c1e) (w 0xf0c4d68340a147 0x1b547fd49ad864e 0x29ce3dd8a729ff7 0xad2811c7292045)))) (q (q (q (w 0x1ec45d643a98752 0x13e47b94bad8e92 0x1f863f089369ee7 0x2a12197c32f0c65) (w 0x272477546338c2a 0x152a4e4c3271692 0x8840b64eeb8b96 0x2c6e42f80088443)) (q (w 0x301a2dcc6070b71 0x113c6d350ef9dce 0x399a6d3c5971cba 0x1d347374e678c06) (w 0xf442eb8a929cdf 0x2f0c00f847c9527 0x406673784949787 0x11f2679c7fd19e5))) (q (q (w 0x193a026c04d007e 0x113c24147fd8c16 0x17b48804e438d46 0x42aa880c48f0926) (w 0x166403b8e7508c6 0x39d6215848f0006 0x84a231c6a70e11 0x50c31b496d8096)) (q (w 0x25ce30c89728287 0x3692420c7191791 0x2cec3bb4da5871e 0x1ab434e90e49677) (w 0x273647d8b02a1cb 0x221a32ec51b0cb9 0x19c11e8cb3067a 0x1d642f88978910f)))))) (q (q (q (q (w 0x31a634f8c6889bb 0x2c9e3d685cb21c9 0xd0241fc3c9107d 0x88c5e248419082) (q (w 0x32662018c98978b 0x175c056858d1675 0x16340b84b3b8d5a 0x175c07f8e8282e3) (w 0x2d3485090149d07 0x22644275015a08e 0x172c2c48fde9133 0x213c52e884d191a))) (q (q (w 0x2439d84529fbf 0x1d96355876488a7 0x106c5c28837054d 0x984436882b165e) (w 0x15e241bc3150d3e 0x24da153c4550c3a 0x1c6c8854285850a 0x275c88a4c6398c6)) (q (w 0x25d478651158b12 0x792786c6ad12ce 0x3f483e510b940e 0xba46ad507d8786) (w 0x213c6d68b0c8683 0x41c1a28347191a 0xd162eb826107a2 0x3234238805909e1)))) (q (q (q (w 0x13c621186a1171e 0x108c350826118c5 0x27b662489ec98c7 0x36b67b28e591291) (w 0x31a463384e719e9 0x33d618a8b0298cf 0x31da887cd391449 0x3f0c6718c779122)) (q (w 0x1f663d88ce90712 0x2524296857d1dd5 0xc4c5e34b7b9eca 0x425c6df4bc780c6) (w 0x125c4484dbf832a 0x259c4ba8b689723 0xfac5f34b698d5a 0x3f5e7eb8dd697cf))) (q (q (w 0x17ec2fe843b1e5d 0xc9c42189a5106a 0x1a743214843870a 0x26961f78b528c87) (w 0xcbe1b3832f06d5 0x431686290c91951 0x21542e984211ee1 0x265e29689971086)) (q (w 0x210e35684231a21 0x21fa7b8c52d164d 0x244a864ccb313ae 0x26ac3bb84cd09e2) (w 0x1ab42118fa5164e 0x13e434e87ad0b96 0xd5622583549f4b 0x358a550c3cb1541))))) (q (q (q (q (w 0x317c6504d63848a 0x317e2e586ad12ea 0x2f227b8c5831ee1 0x13e47eb4bc995be) (w 0x351460245838b06 0x2b7e2c48c629faf 0xc543d98327166d 0x2c42038210966f)) (q (w 0x17045b68d36964f 0x34de08881b1164e 0x2c9c0f280990b81 0x1dde3a080089357) (w 0x56a32ec24f0cb9 0x40ac234415b8a36 0x40ae47d887f09ce 0x3292791c1271e45))) (q (q (w 0x210c57c9085076a 0x421634e842312ce 0x2b3e36f861b159d 0x2cea03fc07f126d) (w 0xfbc3994b3b8d3a 0x4846fd4733907a 0x8bc2e68cf29bf7 0x32964ef8c6099e7)) (q (w 0x2f22278c3b71631 0x21344288c8d122e 0x21f25e4c3c5067e 0x253a11cc23912ae) (w 0x2e0412b494f87e2 0x3621c3c38702de 0x2fdc26d4b8185b6 0x182c59281d5099e)))) (q (q (q (w 0x196c12685ec899f 0x2fde249848f0ca6 0x56629c81590ae5 0x151a83bc22d20ed) (w 0x21f6296857d0b96 0x197279ac2751e69 0x10cc64e465d8bc6 0x2a163a68a84993b)) (q (w 0x40fa41ac4ad0bd1 0x1884628503f8c42 0x9e413d904a98a3 0x16962d28d40a097) (w 0x1e626a0c7b90cad 0x146453947998d46 0x392c3d04a73892a 0x187c64a46dd8dba))) (q (q (w 0x13cc3598976992b 0xf6612283d889e7 0x394a876ce1321d9 0x24da729c4930c2a) (w 0x16fc58e4335866a 0x1c6458c4e138eb2 0x392e1e18aad046a 0x1f3a62cc40518b1)) (q (w 0x7440958121001a 0x206c188816f02ea 0xc4611688751016 0x2cf645489171679) (w 0x8b41e5853d128d 0x175c4a383cb1532 0x24dc42f8afc8a7b 0x214472382571266)))))))) (q (q (q (q (q (q (w 0x1d02723c0f110ea 0x400c004849514c2 0x95e4d389ff1cde 0x2a664a38e471531) (q (w 0xc1418b81e1123d 0x153c45488750836 0x10c530847d083e 0x27fc6ca803d0a56) (w 0x1144078860b0dca 0x217c499822307e2 0x2a641e2893715fa 0x250c735857b128e))) (q (q (w 0x24bc2c089410b16 0x2a6674489490a7a 0x11f432a84492005 0x264448f8521049e) (w 0x24dc1e2884910da 0x2457e8027003a 0x24ec30580e91ad2 0x15ec4a380f11532)) (q (w 0x25042c589431cd6 0x252429e892f0b02 0x4744574a999d12 0x28ec4ba908681d3) (w 0x24dc1e2899110da 0x421e4a380f115fa 0x106c4378805115d 0x24cc49d811d07e2)))) (q (q (q (w 0x421c42f8d6913fe 0x3ee448f8237062e 0x16ec4a380f10c16 0x250429e892f1532) (w 0x162c73585811286 0x14f64a48e890af6 0xc2c1cf81f31ab5 0xc4460b84170582)) (q (w 0x73440588751abe 0xc461e5822d1036 0x175c59e881b03a1 0xf761ee89368583) (w 0x24da132c265126d 0xd6c49b435786ae 0x25664ac893686b7 0x24da1acc359126d))) (q (q (w 0x268449b435186a2 0x46608c89369343 0x24da088c111126d 0x45c49b410f821e) (w 0xd361a68936822f 0x24da1c9c393126d 0xd2449b43318662 0xcce19989368693)) (q (w 0xe621ebc3d7126d 0xd2c49b43998676 0xf861f089368697 0x24da4d8c9b1126d) (w 0x2db449b4b5596aa 0x3306660893696db 0x24da5c5cb8b126d 0x20cc49b4ad395a6))))) (q (q (q (w 0x26664cc89369067 0x24da626cc4d126d 0x2b5c49b43df87be 0x25e04b893695af) (q (w 0x24da065c0cb126d 0xcec1f24afd95fa 0x2bde57b893687cb 0x24da747ce8f126d) (w 0x1fe449b4f039e06 0x46e19d811a8ff3 0x24da63dcc7b126d 0x407449b4a5394a6))) (q (q (w 0x29be5378936a03b 0x24da65cccb9126d 0x51449b5065a0ca 0x17062e08936828b) (w 0x24da810d021126d 0x284c49b505da0ba 0x3fae7f589369427 0x24da6d5cdab126d)) (q (w 0x420449b497f92fe 0x387619d8e1ca103 0x24da0f3c33b03cd 0x2a3449b4c25984a) (w 0x353e6a78936951b 0xe52340c681126d 0x408c49b43958676 0xcee19d8e0aa047)))) (q (q (q (w 0x24da321c643126d 0x34dc49b4c5f98be 0x26ae4d589369a6f 0x2e32842d085126d) (w 0x4c008854d0e3e 0x2e362ca8e528a9b 0x28624a7c13b129d 0x44c8334a7b94f6)) (q (w 0x14ec52580aca0cf 0x1e2c3c686ab0b76 0x1ea41a987a4815b 0x34f434743538e96) (w 0x3a6c36f87350e76 0x3f6a69ec4550c36 0x113c877468f8796 0x7543a685930dbe))) (q (q (w 0x59400186fca1df 0x141c24784cf0c16 0x1edc2c98b2509ae 0x722283cfed03aa) (w 0x43bc59285070d4a 0x141e4a490ef88e6 0x3942267c34f165d 0x5b23e0c7af0f82)) (q (w 0x20143bc8ef501ea 0x21b4437897515aa 0xfc4093841b180a 0x90c48f893300c6) (w 0x433c4978315049e 0x2d4a77ac6ad069e 0x3ebc67a90510986 0x25d456a88ff0ef2)))))) (q (q (q (q (w 0x1ab4436886f10e2 0x964322880282cb 0x25c1a8816d0b76 0x14c1da83611b12) (q (w 0x9cc0b284cf0836 0xc5434f827504da 0xd3c867892f1836 0x22420b2cef50d5a) (w 0x33d482884f70986 0x21c44818f8900a6 0x20ac417895512ea 0x18c0b282a503ee))) (q (q (w 0xc5434f834f0d5a 0xd442dd8de880a7 0x20145bf4de9812e 0x151429f81db01a2) (w 0x344459380b110de 0xed45b684cf1fb6 0x24bc60d869f1bd2 0x184c356834f219e)) (q (w 0xed412c835096ff 0x21b441584cf053e 0x24ca27bc315069e 0xd3c27b8b7f1aca) (w 0x13de60d83150d3e 0x1ab46f483b51e19 0xf2426189a496ff 0x106c67a90510776)))) (q (q (q (w 0x2dfc43688fb099e 0x13dc13a8165051e 0x3bd4029891f0a42 0xc5434f893b072e) (w 0xd3c867892f1836 0x9456b4ef58d5a 0x400c39287670ed2 0x7246b480090f52)) (q (w 0x1a944a0860b1e86 0x7c433a857b0b02 0x2cfc6ad8b53198e 0xfa436582ed0986) (w 0x41441da83bb0792 0x23ec267841b19ea 0xc5434f886d1006 0xd3c867892f1836))) (q (q (w 0x3bd43a7835d0d5a 0x141c4a3876b1d12 0x33b45124025924e 0x33d482882ed0986) (w 0x109c5b440538d5a 0x25d47c48fb7144a 0x403c5e544f78d5a 0x26439281ef01a2)) (q (w 0x96448f8ad70a42 0x184c2e0805100c6 0x24cc152829f0486 0x249c16f83f305d2) (w 0x403e4a38315069e 0x247c03180ab018d 0x2444a0860b1f72 0x121c2bd85812006))))) (q (q (q (q (w 0x13dc60487eb097a 0x346c8078d5b107a 0x240c40589550fea 0x306c18a869f00a6) (w 0xd741a790cf125e 0x1de44b389271dea 0x1ab401289751f12 0xed43b58e89128e)) (q (w 0x140a77ac5070792 0x13dc44582eb112e 0x33d482884c319da 0x21bc4388ad511fe) (w 0x18941e48ef50836 0x1a7c1a7892708ca 0x3e243bc8967062a 0x251c356802512ea))) (q (q (w 0x3bd6283876b1d12 0x3b1c67a90d920a1 0x151429f880511fe 0x344443788710ba6) (w 0x3e2477a84cf1fb6 0x1194312802512ea 0x1ab43b58e89124e 0x251c34f834f0a0e)) (q (w 0x2db461d85c0804b 0x10fc13a90ae9877 0x3d4427b89451276 0xabc16f8f0705ea) (w 0x16ec12489411876 0x14fc12e87570e2e 0x34447868b1f0efe 0x34dc2908d4b0d5a)))) (q (q (q (w 0xfea7a8c9750c26 0x7bc15780931142 0x1d445050af9876 0x77462880b301a2) (w 0xe5c20290af2006 0x3d441da89ab1bd2 0x1dac74489750ef2 0x433c4978c1b0d3e)) (q (w 0x141c4a386ad069e 0x88c4998613042e 0x9411b891f0a42 0x1d40684f51924e) (w 0x324422680090126 0x1ec3bb4de98166 0x2c9c36281b5092a 0x37a48018c3b055e))) (q (q (w 0x3d4447d8cf50d96 0x247c3098d370a42 0x85c11182371266 0x306c867892f004a) (w 0x1dac7448927069e 0x141e28389470d5a 0x961c583f10835 0x3d462c0852d1865)) (q (w 0xd62691cd230011 0x2c6a1ebc33307ae 0x28346cd4b1b9066 0x29846228a849bd3) (w 0x37d6305865b1bea 0x31bc13a8d511985 0x1c347e94d519276 0x2a1623989489fa7))))))) (q (q (q (q (q (w 0x2d8649f8e6b16c1 0x43bc4a483cb1ca1 0x5a411680ff16c2 0x251c1a7880b10ea) (q (w 0x2c457e8c3aa1df 0x43841099003015e 0x474499824f0c26 0x3b1c0b78c09123e) (w 0x14f6078853d07d2 0x30a40bb8c090681 0x24fc1378e6b00d2 0xeec1e4853d0a0e))) (q (q (w 0x5a4728841b078a 0xd3c4aa880b10ea 0x43bc4978947062a 0x2732877ce891292) (w 0x1ab436585bb15f6 0xe5c5e590af0846 0x2b5c1a886130e4a 0x8dc12c8933123e)) (q (w 0x43bc7ca82170446 0x1dac18a834f12aa 0xf2c49789470f5e 0xf14283826f127e) (w 0x1aa2877c169076a 0x1e7c34487bd0a0e 0x2dfc803835e8d13 0x2c0c48188fb12aa)))) (q (q (q (w 0x251478386890d96 0x1cf4198893b1826 0xc544b18a130e72 0xf2c49787af0ed6) (w 0x2b5c12c89270722 0x1ab434f83b5078a 0x2284743435f928e 0x2bfc14f826504d6)) (q (w 0x240c4a289550dc2 0x1a7c3658b031bde 0x37be12c83310d5a 0x3e542dd86451055) (w 0x141c121893f03de 0xb4c6f787a50f7a 0x1cd439b8ad704b2 0x1ebc3b583150e4a))) (q (q (w 0xf2c49783c5076a 0x1ab434f89270722 0x43ba56bc405128e 0x30a41358d25133e) (w 0x141c481893f12aa 0x1e8c36587bd1606 0x10141988ad71796 0x1ebc3b583150e9e)) (q (w 0x251c4938391078a 0x3284121894295af 0x1b2c58188fb16fe 0x304c4a28f070d12) (w 0xd7c12c87250e4e 0x24ec1cb83511426 0x1ebc3b5831515ae 0xf2c49783c5076a))))) (q (q (q (w 0x1ab434f89270722 0xeec41f4ad7928e 0x113c7268da6907f 0x3e4e30f8f929c9b) (q (w 0x1b7c0dd83750f51 0x1d442b787370ae2 0x2c9c5b64375889e 0x8d455049ab9356) (w 0x32471b841a9543 0x13ce2e784f29c6f 0x177630285dd19f9 0x3b9c593cde508e5))) (q (q (w 0xf2c3d7877a9b4f 0xd7e1c989589427 0x210275ec7171d79 0x2192420ca3b12ea) (w 0x3c5a2edc5db0bc2 0x18543cf45e18486 0x27b2344c74d0ece 0x408a623cc4708a6)) (q (w 0x3d2a4f6cdb702aa 0x1a844eb4f4b8c16 0x442e88581ee88a7 0x23ce51d89df11e5) (w 0x134215fc25b057d 0x17b624784930bda 0x3da55acc831569 0x231c20d8d79111a)))) (q (q (q (w 0x8ac2c4886d10fe 0x15e40a78d9e81ef 0x54c0ca43af875e 0x22426cfc0710b2e) (w 0x18f431b84ef0be6 0xc5c11e90d689a3 0x414419686e884b7 0x2d0c4b788ff06ca)) (q (w 0x1b3c366886b10e2 0x106c03080590262 0xe240fb8c0521ae 0x1a543a3827507e2) (w 0x435e27c83150f66 0x3512548c3c51521 0x2a0438146e989a2 0xe246024bbf977e))) (q (q (w 0xe144e44a8184ea 0x672381c1071393 0x1ec47254b03947a 0xe1e09783869c97) (w 0x73a538c04b14e1 0x1886310872f8e5e 0x43b20e7c4051265 0x90c30987b91e2e)) (q (w 0x2e0e3918b82a1db 0x1f4a706c7b91c19 0x9941ac4b7f8066 0x194a877c3dd1a4b) (w 0x320c7744def94c2 0x254406c46578cae 0x284e2eb8a1292a3 0x16da774c5951b6d)))))) (q (q (q (q (w 0x307c2f5487790ee 0x2cf61888b3c983f 0x191a188cfe318c1 0x22323c5510932) (q (w 0x180c51e88331b3e 0x367e0a7823f0b2e 0x169255bce41156d 0x1222d2c4c1078a) (w 0x186c39d84950a2a 0x35746ca8e9f1a1e 0x1a8c22785971abb 0x3a943358a9c9d3f))) (q (q (w 0x25d42e583c51cb6 0x28fc36e8af29cb7 0x145624a85150d7a 0x107243bc88b10ed) (w 0x3502061c0c3018a 0x350612685950c16 0x14b42c080ff2179 0x296a85ec5eb0bae)) (q (w 0x296e2e6823509f2 0x1c7c38b8a931c1d 0x1c5e5ef8a5d0a9e 0x37ba047c7e9011d) (w 0x164c30587b70b46 0x19fe408867e9bdf 0x249a567c751159d 0x34543c54e6b9cd6)))) (q (q (q (w 0x198c1d58b089a2b 0x1d3464a8e051176 0x12542398d2f19b6 0x1e0c6d38b2714ee) (w 0x1afc25a87850f02 0x29244fe44b586ba 0x27f60a98553127e 0x1e2e3c58caf0f19)) (q (w 0x149e24984910a4d 0xd16211834f0689 0x7f2248c5931f71 0x434c6bd41fd8eb2) (w 0x1a5c29d449b8936 0x11a40078b7e8a77 0xcc0854b7f88e2 0x3e2388469001e))) (q (q (w 0x3102019c7b11291 0x2e42704c41889e 0x32be01c846c9af7 0x41c38b478d80b2) (w 0x28661288a188e2f 0x11f2781cf030011 0x258a259c4b3095e 0x258a39ec7270e7a)) (q (w 0x330a3c2c7290e7e 0x39dc78148e791ce 0x1fe448f4f038b2e 0x1e060aa8c7a9cef) (w 0x54c49f8a49145d 0x108c8644a2f8012 0x12ea864c6a10b12 0x96486444bb8d56))))) (q (q (q (q (w 0x1043c285748f07 0xd623c2c1530332 0x24fc394873f0f06 0x104038891f0aea) (w 0x1e0e3a6815300da 0x2c4e3d883cb1625 0x24ba68ac7b51a29 0x4324589891f0496)) (q (w 0xfc410b83830b12 0x43261c9893b1266 0x7b443a8fd1125d 0xac483d81bf11b6) (w 0x9a4349841f0962 0x28e423e894505a6 0x432449f84431a1e 0x3e4c2f78d071266))) (q (q (w 0x39bc00180070ae2 0x1e141c9893b0706 0x54c3c181950e9a 0x247a51cc7b104b2) (w 0xe0c8648e33048a 0x2f82864c5890f62 0x8fc48f892f0796 0x3f5a719c7b1048a)) (q (w 0x151c079813117ce 0x17e42f98f8f1122 0x4324719893307e2 0x16243a3869704ea) (w 0x125449f8945092e 0x10cc22b8a2b08b6 0x34544a487b11472 0x14ac39d835904b2)))) (q (q (q (w 0xc00387370e52 0x24ec1c18e6f005a 0x85c3a687850726 0x34560a98783032a) (w 0x21d41258fe1123d 0x3d6458988cf125e 0x27da51cc2170f62 0x26c43da89c5096a)) (q (w 0xfc451c49c59292 0x345639f8d149473 0x17bc49985891471 0x34544cd899d145e) (w 0x1c3c18195138a 0x24ec1c181530006 0x25043a687850726 0x1e4455089488f07))) (q (q (w 0x1ca412584b1125e 0x28ac259847d0e6e 0x28bc48f8a9b00f2 0x138c27c84ff127e) (w 0x38bc43988cd0c72 0x187c68389330456 0x54c00180070bde 0x40241c9893b0706)) (q (w 0x1d343c28947062a 0x10cc8564a2f9282 0x28bc2b889fd1e8e 0x54c3c19009128e) (w 0x1c7450b47839282 0xfc414f8d511052 0x24cc12c831300ce 0x1d1c34b8275123e))))))))) (q (q (q (q (q (q (q (w 0x2514128824706b2 0x3d1c394873f0866 0x1b9452f8e9113fa 0xe0c0a980030c16) (q (w 0x1d343c283931276 0x85c86b89328dcb 0xf47a389451d5a 0x54c0018e9113fa) (w 0x7b41eb81be807b 0x341c36184b904d2 0x1e444a3803d0c3e 0x26c44e2892f0ec2))) (q (q (w 0x16ec2e585cd1292 0x24ec37289430f06 0x1c73787850726 0x25043a681530006) (w 0x13e44f48e2e8f0b 0x8ac8048947062a 0x398448f49e98712 0x38bc7f083051316)) (q (w 0x2c4c467892f10ea 0x172c3d88a391eb2 0xe241f889e9138a 0x30844a349e98456) (w 0x1e6c3ce89c11f4a 0x32dc35383511362 0xe4c612837b07fa 0x54c4f4893b0662)))) (q (q (q (w 0x24cc68385ef0e9a 0x114c46349e98c3e 0xa627d2c5cb1eb2 0xdac09887cf1a2e) (w 0x38bc6a282970516 0xe0c1c9893b07e2 0x33a47d2825906a2 0x216c4aa89df12ea)) (q (w 0x3d6446788c710ea 0x3d6601685cb0f62 0x25244e2897f1275 0x327c8118578938b) (w 0xc00383310726 0x1a5c6614c9f82a6 0x114c4a288df0cc2 0x1ca42bc843308b6))) (q (q (w 0x41483450238b96 0x34c1e580850582 0x247c1258d33125e 0x18f4767848d09c6) (w 0x41a63d885cb1f86 0x233c42d83891f19 0x25140c9874720d2 0x15e422d8041008e)) (q (w 0x258c192873f0666 0xb41a882592046 0x21ac3ec502382a6 0x21644b78975119a) (w 0xa72199c5cb10aa 0x4c45a18061002e 0x32fc41e406186d6 0x21bc56a806104da))))) (q (q (q (w 0x13443ec8b6b1a8a 0x8ac19983f11f86 0x33a401689df18c2 0x13463d885cb12ea) (q (w 0x3741b28293001d 0x2e6c210871f0e22 0x35141e588911a72 0x21d45638e2f082e) (w 0x33a426888cf1192 0xb44ef897518c2 0xccc1f887b10b96 0x1ba471743338456))) (q (q (w 0xccc43688c71a26 0x17cc1f890230706 0x5a41158f590bf2 0x172c3a68c9f1276) (w 0x280a7acc9c50f62 0x18f449788cf0796 0x33c83884e30132 0x247c057821301ae)) (q (w 0xe0c3d883050626 0x3f0c4e18636819f 0x31dc3d88d869407 0x21d44ba8ce319d2) (w 0x172c50188cf118e 0xc6c8384a038f62 0x247c057821301ae 0x31de31e8ecf09c6)))) (q (q (q (w 0x106a501cb0f1405 0x33e1c187b1019e 0x247c18980670191 0xfa410980a5015e) (w 0x1fd450184e5019e 0x31dc46788c710ea 0x1ec42e5894102a6 0x352263bc3831266)) (q (w 0x26ac05780d7036a 0x24bc48f8e8f1cc2 0x64463b8235047a 0x250c524857b031e) (w 0x1d3464f893b0b2a 0x38da63bc9331282 0xe24719831300ce 0x3b3c46788750fea))) (q (q (w 0x52c48f823d09f6 0x1ec47ac893318ee 0x24ec0a989c50b96 0x16544a189e9193e) (w 0x1e142bd85971492 0x106a4e2c9410e9a 0x9bc18a87e3216e 0x232c43a88ff0712)) (q (w 0x13e4804863d119e 0x20d483a47e3928e 0x26ac04c8c3b036a 0x1b44c9907f1bfe) (w 0x8d411e892f123e 0x172c3de87e3042e 0x327c49d81530ed6 0x1f8e3a6894313d2)))))) (q (q (q (q (w 0x1cfc1688c0f06b1 0x41c42bc804f0132 0x1254109845721be 0x415c574806d015e) (q (w 0x8f44978933123e 0x54c10b82350456 0x78a22bc7610e9a 0x9bc109831507d2) (w 0x13e80480af0712 0x1d7c2de85c919a1 0x240212dc25b2026 0x1b2c0648e570fe6))) (q (q (w 0xfa410987a9014a 0xe24137806704b6 0x247c18b84f92012 0x327c49d8153009e) (w 0x1d844a384f90e9a 0x1f8c4a489b108ae 0x165c52489e9138a 0x1e142ca89430af6)) (q (w 0x231a0a9c9331282 0x24bc2e6863d0c86 0x24cc0a9823f031e 0x115c4a384f92012) (w 0x27143f189491362 0x15ec2cb8a4913d2 0x25043c285951286 0x9bc18a81e282a7)))) (q (q (q (w 0x115c0a983f10712 0x1f8c4a489b10ec2 0x2714804894709f2 0x250c4f48c9f1276) (w 0x15ec2ca85971492 0x1e164a0874d0f0a 0x170243ec87d0bd5 0x374e6178e8f1ba6)) (q (w 0x258a03ecd0700f9 0x6724b1c7250e72 0x2cd20cecdcf1ce6 0x1c542bb4b3584ea) (w 0x343c22786c68aef 0x55480e4d0f8e96 0xf141c284168d8f 0x2fa67208be89ce7))) (q (q (w 0x249c4f4ccc11265 0x35d48854c9f8456 0x442e15883dd0132 0x2716493821d13d1) (w 0x2273bce770011 0xe4c73b47f98ff2 0x249a73bc14702a2 0x96483343a7874e)) (q (w 0x26cc7038cad085a 0xe9c004891f128a 0x5e40c08599125e 0x27a41138cc11cee) (w 0x47410b8c9f138a 0x39de493814702a2 0x32141bc8bf51bbd 0x24c885807314aa))))) (q (q (q (w 0x24b448e8009147a 0xcc40a881471cee 0x89c1c98cc10e9e 0x327c49389c513d2) (q (w 0x28f44974c9f842e 0x29bc144803f0326 0xe4c4e28c9f18f6 0x27163a78217124e) (w 0x84c022c0b10089 0x24a44958613080a 0x85c198835d20ee 0x41de4e2822d0446))) (q (q (w 0xcc483b8ff31265 0x8ec4a189c50446 0x2db46925077938a 0x144c2cf4d258b82) (w 0x125480188390cb2 0x20e43718d249073 0x184c62b8e110e4a 0x81c1904c578232)) (q (w 0x170406580b90606 0x4641ac8265003e 0x138403a85669c23 0x77c62782070a1e) (w 0x2e41818c2d0642 0x1c943ca8e1116da 0x43944a347958c26 0x16ec4a0852d127e)))) (q (q (q (w 0x2524352847b133e 0x135c04f81ef0c9a 0x1ea42e08b6d09a6 0x3a2408c879521be) (w 0x184c8768c0318ae 0x393a62bc21702d2 0x2040154e4f8b3e 0x464727851b0956)) (q (w 0x1d448f4e4f8142 0xd2c727842b0056 0x125480180a103de 0x3c84198837118ae) (w 0x248768c030232 0x1d3c0b0815d02ae 0x8ec83b89430c26 0x85c4e28169046e))) (q (q (w 0x81c48f50ed880a 0xbe43928211189a 0xde44108ddf1796 0x55c004811921da) (w 0xcc4309840502ba 0x8ec83b89430e9e 0x24cc10b89c5046e 0x8b449789c50446)) (q (w 0x3b2c49349c5938a 0x16ec7838c3a9d97 0x1ab458f877f0eae 0x432c365872e845b) (w 0x244c4aa88ff19ea 0x1aa4034822d122e 0x2b5c28386ad127e 0x3a243a78315123e))))))) (q (q (q (q (q (w 0x3fec57e834f1e42 0xcc4202821f0c26 0x1a7c3098ffb128e 0x184c7fd8949128e) (q (w 0x3b2c49382371e42 0x3c864e28217029a 0xec27fec9271ffa 0x79415a863f0c9a) (w 0xd6c0ce8023012e 0x32640048feb16da 0x3ff41c9840b147a 0x27143a782170662))) (q (q (w 0x2db44ae83509ffb 0xdbe1b7840314aa 0x2db46ba82d306a1 0x35d607283311932) (w 0x400c36f860f0f51 0x32e06581e90e4a 0x1aa423b844b1fc9 0x1d9c502868b0f72)) (q (w 0x28163d4872f0f4a 0x183c24a8e951235 0x2db43708a050c0a 0x35d41b880cb07ba) (w 0x3940a380eb06de 0x1d3c10b83311ffa 0x24ba7fecf21138a 0x3c844998ffd043a)))) (q (q (q (w 0x3ff611189269e43 0x248c49882231249 0x24c60aa81611247 0x3c84072c23b1285) (w 0xff4503436f924e 0xb4c79381e51a32 0x3fac4b1809700ae 0x294c51e8c9916da)) (q (w 0xdbc6608393028e 0x24c44e282170662 0x8ac49449319e42 0x8744964929846a) (w 0x3304494c9291272 0x24c4790835d02d2 0x24848838924925b 0x3c867908931125a))) (q (q (w 0xd648018725207d 0x2404f826503de 0x429c5b68afd0362 0x87c6778613041e) (w 0x24cc3a78331080a 0x271411182171e42 0x249a853cecb124e 0x24e2853d0a701ca)) (q (w 0x2bbc750891d044e 0x16d461185e9095a 0x40844e0895d00ae 0x24a45298a3d1fd6) (w 0x33040b4821706ba 0xe4c65c8a6f028a 0x3c84853901d0562 0xc8c8014cb9938a))))) (q (q (q (w 0x30940cb864d0647 0x40741c98a3d2042 0x408610e8932a03b 0x32e480e8cc1125e) (q (w 0x85c4e28f21214e 0x3c86118891e938b 0x7a27fecffd1265 0x3862088c1b10222) (w 0xdca70cc3e1144e 0xe3463143738ec2 0x34c62918d30a14f 0x17aa724c7b91c91))) (q (q (w 0x1d3c62c4f519ea2 0xd62cc803498b3 0x376a84bc24b212d 0x90403d4ddb8496) (w 0x18ce3a6863280f7 0x2f6a851c7b92145 0x1d347294bdb82ae 0x56e2f1815a9ca7)) (q (w 0x1bca178c38505e1 0x186c1ba46f3870a 0x419e039906686eb 0x17aa6fac5931be9) (w 0x27842f54f999f32 0x3f0e2c48fc293c3 0x447a33bc7b10ced 0xe4c340511f8d2a)))) (q (q (q (w 0x33d63d78cf48d03 0x3b23fec7b90ff9 0x1d345c640ed871a 0x3c8e1c58f22971b) (w 0x3cd264ac74d1929 0x16247e04f358712 0x39362cb8e4c9f83 0x427280dc74f2035)) (q (w 0x88c012509d8d2a 0x42f61c590bc804b 0x42e25b2c58916c9 0xe1481950b98722) (w 0x2e561c88b94a067 0x3002603c74d180d 0xe448674c018e92 0x274e1c489d2a19f))) (q (q (w 0x1102469c58911a5 0x165c7be444184f6 0x160e3d985829efb 0x3dca421c69d1085) (w 0xf144204f738b12 0x15a62b285689083 0x4f2651c74b1945 0x16fc26e413d8206)) (q (w 0x26b61c289ac89bb 0x36fa5d6c5851759 0x8dc5e345658496 0x253e3a4894e978f) (w 0x95a4d5c2411355 0x1ec472d42578b26 0x2a461c28a909cb7 0x2efa61dc2411875)))))) (q (q (q (q (w 0xe343e04bbf8f6a 0x296e3d98a5a8f83 0x36922c7c58f1d19 0xe345cf4da58476) (q (w 0x2cce34e8b32973f 0x17aa62fc7ad18bd 0x4042a64997932e 0x1c5e1e887168a9b) (w 0x20da60ac3271829 0xc4c4434837871a 0x2e2c1d48962910f 0x2b21d4c7390e4a))) (q (q (w 0xe440b840ad8d2e 0x33ce07f8cf282e3 0x29a4c1c38b1305 0xdac1b28131065a) (w 0x16fc5f24e8d87e2 0x31cc5368c428b7f 0x2ca480d4c738cc2 0x36663a58d98a037)) (q (w 0x2202053c059014d 0x137c7e54881849e 0x3a1e0b08e87080a 0x34643d486871d65) (w 0xf2c59e47538ea6 0x1c9408c90ee967b 0x1b841a950ef8e72 0xf744dc4353880e)))) (q (q (q (w 0x46410290710412 0x353c86f85c08413 0x1f3a6a7c11906b6 0x40227fbcd891fee) (w 0x201467950df87be 0x105c436886f13be 0x1f3440781af073e 0x18f42d684c1093e)) (q (w 0x16b62e6858b0c6e 0xb8c15e802f1681 0x105c20e8175073e 0x233c6a388751016) (w 0x173407f858b0b5a 0x21547b440df81be 0x23cc49d83e9128a 0x1d846698a0b1c0a))) (q (q (w 0x1eac80490df0c3e 0x3fc2c5847301be 0x276207fc9330b9a 0x4e0088013001a) (w 0x152c38f871b01c5 0x2cca7b7c2611ede 0x441450f4b33862a 0x1a84130842308a6)) (q (w 0x21ec0418446a20b 0x12fc1be8ea31276 0x11c4236826b0072 0x20ac43f88df0546) (w 0x42435082610846 0x125404d91048073 0x22240f484bd036e 0x16ec2e483b50782))))) (q (q (q (q (w 0x287c72d86650fa2 0xe44ef896708a6 0x1cc0368b330012 0x16544a180510322) (w 0x984211838d1282 0x24bc12580f10d42 0x15ec52490a7020e 0x426684c89488073)) (q (w 0x1c9469e8d071a45 0x1b9c35484752052 0x26c0c98e412132 0x92c44191051512) (w 0x1e4c3d58887123e 0x25244a2865f0d56 0x2c343e885bb076a 0x114c50f8e5b1f0e))) (q (q (w 0x108c1c6894312ce 0x24bc07886a104c2 0x273a441d0a7020e 0xe847cb805905d6) (w 0x1ecc18a8b33170a 0x23ec4158261071a 0x2302175c3c1076e 0x1a8421180f721a6)) (q (w 0x1e4a07bc22b118e 0x24cc07b87ab146a 0x29c5524c97992e 0x2f36350838d179a) (w 0x16f41758c97128d 0x24bc07884230b76 0x98445e891f020e 0x25241da838d0d42)))) (q (q (q (w 0x25147dd893b078a 0xf044158bcd16c6 0x429c08480f9076e 0x12f453b8c96814f) (w 0x108c1758b6b128e 0x247c083892f01e2 0xe343508261117a 0x24ec1e28949076a)) (q (w 0x2f345b189451f76 0x3e41db83c11056 0x1f42175d0a70212 0x229427c8c8d0d76) (w 0xbac2458d3f0b6e 0x21fc3508423014e 0x20ac5e68b63078a 0x42407c83b70782))) (q (q (w 0x3a8c43d8fe311d6 0x13bc2db40a7a14e 0x3a8c43d80a7090e 0x2d8c43f86a10846) (w 0xedc1e0882b179a 0x1e34853810901f2 0x1a8421183b7179a 0x20ac853810901f2)) (q (w 0x32bc151478d90fe 0x16643f882b00b2 0x288c6858899067d 0x351427784bf0652) (w 0xe347b0847108da 0x3a8c35082610846 0x429c07c81090f9e 0x1aec3d98d7288e3)))))))) (q (q (q (q (q (q (w 0x1f4422384870992 0x21347ef8c8d1f0e 0xe341558329067e 0xaae35082610846) (q (w 0x1aa437b86d92079 0x197c35586910d1a 0x252458687d114ee 0x108c4268fdf191a) (w 0x29027efc6a104c2 0xc940aa82e90402 0xcfc49d814104fa 0x25143a88fdf05e2))) (q (q (w 0x10dc82f84cb035a 0x24bc4a084bd0916 0x203443f881f020e 0x10cc3e188250ff6) (w 0x21ec1558bcd04d6 0x1647f188eb1d46 0xe3421182610d42 0x42441588fb0f1a)) (q (w 0x23ae0b490a701f2 0x22944268a6315c1 0x342c2db8af5191a 0x3a8c43d846711d6) (w 0x1a8402c8471214e 0x1e341c6842304c2 0xcfa238c82b10fe 0x22944288c8d1ebe)))) (q (q (q (w 0x288c68585471152 0x11c42348fc109ca 0x21fc3c680591d46 0x1a841308423071a) (w 0x221a3c6d0a70212 0x1aac3c9891f0f56 0x16ec1da89490072 0x287c72d88830fa2)) (q (w 0x1a843c6896708a6 0x15ec2118261214e 0x16544a18a49148e 0x2b0a2bdc38d1282) (w 0x292414047ad8f5a 0x124c2478553127e 0x1cdc26c83ae8927 0x84c10787250e6a))) (q (q (w 0x1d3430f897321e2 0x38ba1d7c23f029e 0xe1418a8f69141a 0x13ac3eb4f6987e2) (w 0x38d61e28e348faf 0x17ac2398a470589 0x53c51b42c59292 0x291c497811300ee)) (q (w 0x17ac2e682c508e6 0x245483542c59292 0x41ae4548a5d10a2 0x2eec31d82e50989) (w 0x7120ffc1ff111a 0x13ac46041c58f6a 0x200440e863b03fe 0x5bc40588cf111a))))) (q (q (q (w 0x20f20b7c2250b16 0x35231dcd5b0746 0xa2201dc0d90076 0xce41be8a2d0806) (q (w 0x1dc03880091cba 0x3a1a0ccc1550332 0xfc46384e878c3e 0x53c3018a0098e3) (w 0x3052301c99d13f2 0x1acc5b588911bb2 0x1ebc3bd877f0eb2 0x3aec5de4c15878a))) (q (q (w 0x333a75dc27507e2 0x330c365871d19fe 0x1d1c4b78a6b2092 0x30d40e6504984ea) (w 0x13641094c35843a 0x386c7c34cc38ae2 0xc545404f8784c2 0x6c40d98ede99ff)) (q (w 0x3b7e838820f0426 0x15762af84c70ab9 0x1e8219bc74f066d 0x278a37cc6f90dfe) (w 0x1db4710832b1f06 0x418c2a586b90b86 0x213c5358c8d14ba 0x109c2148847109a)))) (q (q (q (w 0x1a641308a4d068e 0x17ac29687450cc2 0x2b4c25686dc949b 0x1d8435e83730f12) (w 0x3ce47554789944e 0x18542ef8ae91176 0x363c6f045df8e9a 0x14ee330853b20f6)) (q (w 0x1e2a344c6890929 0xe962048f1d074a 0x1d54759868113d9 0x22ec2578e8093db) (w 0x3ba46ab8653092a 0x1ca47f6859513e6 0x1d345678ee71d56 0x3afc1d24acf8c16))) (q (q (w 0x3e7c0ea82ff0ec2 0x164c52f82050c16 0x37d47f68def0bb6 0x39244228db09d7f) (w 0x2fda4f9c595171a 0x1c8c72a4bf78a1a 0x395616782ee8e47 0x1e8a680c6d51a02)) (q (w 0x118a5ecce0d17b2 0x3c52231c50d0db6 0x1b043834f15930e 0x9741974d578a32) (w 0x187c20290f0895f 0x15145bf50f18e9e 0x440d34b7f81f2 0x16f468587d301e6)))))) (q (q (q (q (w 0x14ee332853a8fa7 0x25ce26f89730929 0x19625edc53917b5 0x2c940ea85e509a6) (q (w 0x3d2a079c60b0f6e 0x1edc5928fed1f92 0xf361e68eaa9f93 0x2e344f98bf72001) (w 0x2e3630587b90b2a 0x27ce3b385370b71 0x1d3430587b90799 0x40063658cce879b))) (q (q (w 0x1ed46f285df0a29 0x2a9c19d45158ec2 0x3aae2cb89f9029e 0x364a28ac74d0a29) (w 0x35f441e4d9389d6 0x185435f864e9afb 0x379453b84950f26 0x3b060e28ec10f6a)) (q (w 0x25ca75fc7b71d7d 0x1e4e20281611c8a 0x9140cd8c510929 0x109e2138efc98a3) (w 0x1bc24f6c60b13d9 0x443e7c490db221e 0x3baa581c24d1605 0x172c4ef897516e2)))) (q (q (q (w 0x430e09390c296e3 0x2b3a775c3eb1349 0x2bb424a4efd8f6e 0xe060ab838095db) (w 0x1cd46808e9b1b61 0xda43dc860b1c0a 0x1ed43c486889d37 0x2b1436946899bca)) (q (w 0x182c3db8ed2958b 0x1bac18288aa9da7 0x8fc75546eb8dda 0x3df435284809d57) (w 0x7c449180cc9157 0x2d5e21e8b569247 0x84c16180450175 0x43c60b090f109be))) (q (q (w 0x15c439b84332091 0x43c2161c74d0ae6 0x36f480850f1880a 0x43c2538ca710f52) (w 0x4741614dbd8486 0x1edc7a58b24a023 0x2c9639f8a709e97 0x328a6b7c24b1add)) (q (w 0x248a4eac9d50e7e 0x12a2651c315202e 0x1ce44ea44a98ea6 0x25226accd5902c2) (w 0x364c44a4c1b9836 0x31741ac48959db6 0x168471541198232 0x2cfa6c5c0091b16))))) (q (q (q (q (w 0xfd619783f507ee 0x26c28b84bb0dd5 0x107c36586df092a 0x1cdc3b38c3e8977) (w 0x1bae22a9002987f 0x3c52855d0ab0929 0x1cdc5384f1588aa 0x182c3a681f514be)) (q (w 0xfde12090f094e3 0x39343648d951ac1 0x35862cb844f06ea 0x36f24f6c59513d9) (w 0x53c1ec4dbd8c16 0x1bb469c8ac487b3 0x1bb618a905121b6 0x139c23784c91cad))) (q (q (w 0x2c942b8446f80d2 0x2c960aa874d221a 0x329a24dc66f0935 0x136c76945cf8b9e) (w 0x1a9226dc74d03aa 0x3b9c2ed848321ce 0x242d18def14c2 0x168e3058f431ad2)) (q (w 0x92773c41f1c99 0x419c00445db862a 0x2db461d89a10962 0x1ec06c80d105e6) (w 0x1e411f8a3d0136 0x18640da89aa8907 0x33d486d89a48c33 0x3b44e2841a934b)))) (q (q (q (w 0x3f0c8698890994f 0x1cfc7434fc3911a 0xd7e0aa835e9d0f 0x336c6f2878906fd) (w 0x395266dc74d0f6a 0x1b547ba87990d46 0x29ca72ac51f0f72 0x1d343dc8d2d0406)) (q (w 0x1ee45ec4d2d8c16 0x37ca5ecc60b0e9a 0xef46664a7b94f6 0x1f3c6c48dfa877b) (w 0x2afe1e28abe9bf7 0x93c32d865d1329 0x2bc0d889508cb7 0x83c051851d1a66))) (q (q (w 0x31445a7821307f6 0x31421fdc241029a 0x10141fd4c51829a 0x25a62fa89688147) (w 0x177478b84630929 0xc6c3dc855b049e 0x57e0af8e3a9e2f 0x117a6e9c2411ba5)) (q (w 0x356222fc4d912da 0x35e443b4d59880a 0x173c6c987be90ef 0x39826c9c5bf062a) (w 0x398448747bf8496 0x39846a4890f8482 0x395c66480ec9a93 0x76c74c84949caf))))))) (q (q (q (q (q (w 0x2c4411820b0c3a 0x58457983e30802 0x3a5a200cae90482 0x14440598bd70c3a) (q (w 0x2a9a288c24102c2 0x26c28e8d6f1ac6 0x2ba420084950bce 0x9844eb45118a22) (w 0x13c619484f08803 0x277c402854d02e9 0x21b44378d051476 0x2dac7ce90251b4a))) (q (q (w 0x8ec278858b1122 0x28ec45b44f18206 0x10745dc886d024a 0x1fbc4488f9d1f02) (w 0x8ec081858b09d6 0x24c04c8ede9f3b 0x21d442882b88127 0x2dfc62a8ecc8573)) (q (w 0x224447a86d11d46 0x342e2e485bd1a16 0x2bcc5df86d91289 0x2efe35e8a3f0d2e) (w 0x14542ef8495127e 0x1eac3a68ec11bca 0x2efc24a46d98d26 0x1d343da8de50bbe)))) (q (q (q (w 0x386c57a4bbf8d26 0x9846584e1b84c2 0x23d619e88ce9963 0x2c1a780cf01127d) (w 0x1e6c361811d024e 0xedc1b9847502de 0x24cc54b83b50782 0x8ec1c68d070c3e)) (q (w 0x251c08181690732 0x1e6c53343738bde 0x49c49d883706f6 0xf041db816f023a) (w 0xdcc499872b152e 0x8ec1c685ef0c3e 0x40c2e481690732 0x172c4a489450ea2))) (q (q (w 0x20da1b9c9470b76 0x5bc35581271e36 0xed41e083b708ea 0x40c11d838d152e) (w 0x12545cb81ea824f 0xd4c12083551daa 0x24cc48f847515d2 0x2a5c09390b9076a)) (q (w 0x40c11d862504c2 0x49e4a389451e02 0x333c57482410975 0xfa44998a7911fe) (w 0x247c0b78803100e 0xedc88c8da500a2 0x47469090b90782 0x1ca42bc8261152e))))) (q (q (q (w 0x8ec1c68761024e 0x173449781030b92 0x162c780844f0ea2 0x25142dd85cb1292) (q (w 0x49e1b98947062a 0xfcc0fc906d1771 0x8ec2fc889109e2 0x1d9423a41f98206) (w 0xd4c4e18af3099a 0xd4e49989470aa6 0x240c08e880b2231 0x270c3948fe70af2))) (q (q (w 0xdcc09381f906a6 0x8ec1c686250aa6 0x24bc08185c90b7a 0x3c0422787510b9a) (w 0x16ec2e589490b16 0x1a7c4a38315128a 0x3b0428a4373928e 0xdca093cf010a2b)) (q (w 0x3c042e6892f0a2a 0x40221b9c5cb1292 0x252478083730a2a 0xdce2e6892f0b96) (w 0x47c5ba84eb09e1 0xf041db816f1f2e 0x8ec1c68a9700ba 0x251c34a83150206)))) (q (q (q (w 0x24ec1fb891e80bb 0x40c13089c92172 0x187c4a386950cea 0x16f402e90b99266) (w 0xdcc2e6892f0b92 0x7e485c405d8b16 0xe344a3831500ba 0x24bc2e485bd0b16)) (q (w 0x24ba02ec3730b9a 0x252478085cd0a2a 0x24ea02ec05d0b96 0x1748048ec11392) (w 0x1734081892f06e6 0x220a1b9c5cb1292 0x9843c68b3300a2 0x16241c686250aa6))) (q (q (w 0xdcc4938545127e 0x24fc2c48c63128e 0x23ec6d14c63871a 0x1f441258967123e) (w 0x251c34f86ab1dae 0x247c2f7875e8fa3 0x341c49d8d6f07e2 0x11d43948f9f1dc6)) (q (w 0x1a7c5cf83b50fa2 0x113c4a38315071a 0x399a3e8c22b0b2e 0x1f44499823f029e) (w 0x24bc07885410a8a 0x249c72e85970b9a 0x172c4a48c6306e6 0x38bc41b47d18b76)))))) (q (q (q (q (w 0x8ac18a838d10da 0x24ec3948ee2906f 0x2d24355832708ea 0xed441b8a3b1e36) (q (w 0x1a7c1c6822b152e 0x24ca78dc947128a 0x1f4478d82c5858a 0x172c4a485bb18c6) (w 0x1f464a28373124e 0x35bc5448d071d21 0x287c48f8073076a 0x1e342bd88871106))) (q (q (w 0xe3431285530d42 0x151428a893f01e2 0x172c4a485bb0a82 0x17344978373124e) (w 0xe3456f893e9107 0x25243e885151106 0x25142e6892f0b96 0x1e3473f8a3e8fa3)) (q (w 0x145403e893f0846 0x402431686d90daa 0x154c4a287d10f56 0x249c2e58949071a) (w 0x1f462e6892f06e6 0xf041db89552019 0xc5457a8b9f11b6 0x92c54d4b9f8d2a)))) (q (q (q (w 0xedc7cb8b749537 0x2ea627f8ba90782 0xcea5cfc22b173d 0x8fc0a78e6717b6) (w 0x4242a28b9f1266 0x173449780f101f2 0x165c80489470fa2 0x2e7e1b9892718c6)) (q (w 0x17bc7be8ba9123d 0x266e2cb899b0aea 0xedc3c88f970ec9 0xe3454b83b50782) (w 0x1a544cd8729062a 0x24ec0aa87550456 0xe3418a87611ed2 0x3e5c377499b9292))) (q (q (w 0x2bd41e083b712ce 0x18ac34a8315152e 0x16ec115899b0a7e 0x24bc2e485bd0b96) (w 0x251c80487d10b9a 0x2e7c1b9892718c6 0x249c2e58c63058a 0xfc48194c6386e6)) (q (w 0x172c4a48ec11276 0x1a5c63185cd125e 0x3a4c30b50338fa2 0x376c004810d0362) (w 0x53c2888e410296 0x247c12590331266 0x25242dd8697110e 0x24bc1b989270b96))))) (q (q (q (q (w 0x3c463187d10b9a 0x24fa2a0c5450a82 0x25242a083738a2a 0x318c2e6892f0b96) (w 0x25241b9838d15be 0x318c2e6892f0b96 0x27246c68d0a86e7 0x24fc1938bfb222e)) (q (w 0x1b6476085151276 0x1b9c1b9862d0c5e 0x173449787d118c6 0x1f462e5838d1292) (w 0x13c41f983ed1f39 0x74a278c7b309d6 0x2d820e9cec7176e 0x249a7cec41b176e))) (q (q (w 0x1ee48024c639e02 0x3942802c2432146 0x21b41b182a502d6 0x213451d896f105e) (w 0x9d458a83c5108e 0x1a5449d89490e8e 0xe3c4a290f101e6 0x251c18a82430c16)) (q (w 0x5ae6f78f00a1e3 0x11bc7db82bf0dd9 0x24fc73580690d3a 0xe3c4c8891f0492) (w 0x20bc2e183c50cea 0x297442688ff171e 0xfac4288917109e 0x28ec43680ed07de)))) (q (q (q (w 0x251c0b58949162a 0x40148788d591276 0xe6449385bb13e6 0x3a243e889430c16) (w 0x27cc802892702d6 0x16ec3e889430c16 0x249c2ad8f009ab3 0x247c07482569e03)) (q (w 0x2d842c984911e86 0x24ec42088050d56 0x2cbc638886d10de 0x5ac4a48e89078a) (w 0x251c3058103071e 0x35644998ffd1e02 0x1f444a185bb124e 0x39c439685b89ab3))) (q (q (w 0x3a1c6db45b98a6e 0x38d44f584149b6f 0x3c40eb8f131292 0x3d1c71e820d07d2) (w 0x21e426c845f1706 0xc5c6db83951276 0x14647a98383128e 0x313c24a8c8f123e)) (q (w 0x195460585b914c2 0x16543068a69029e 0x195c55a4c0b849a 0x35046ac47bb8f76) (w 0x2ad62dd87d11286 0x1b245538e411b71 0x14dc72986411dd2 0x93432a8fb9189e)))))))))) (q (q (q (q (q (q (q (q (w 0x306a320c74d0b2a 0x93455a89471c7e 0x1f444a18d590b2a 0x175c4a44d598b76) (q (w 0x24bc493816b156b 0x16ec3e889431ab2 0x12541b48e5282d7 0x3924422851f0a32) (w 0x3bf426b8a829c93 0x1d340708fed180e 0x2ad42ca8e490c16 0x250c6ac892f02d6))) (q (q (w 0x22523e8c5bb0fa2 0x108c46e4895919a 0x18f42978ae49ab3 0x233c2a58edb0c6e) (w 0x152e401880b13be 0x3b6c31e888d09e1 0x3fc0e8488d8476 0x3fe4278819039a)) (q (w 0x233c31b85a50c79 0x1f74405897510e6 0xae444744f19006 0xb8c017801310a2) (w 0x107488c81751152 0x200c26086471cc6 0x23cc31b863d10da 0x8ec1c787d11582)))) (q (q (q (w 0x3fa560c0fd0786 0x3f41e186f32186 0x3fe1c7823b2232 0x430e3d885151291) (w 0x24fc6c180691671 0x1e9c34e88f49b07 0x8ec49f8d8300d2 0xbfc18f4d83862a)) (q (w 0xaec10980d70132 0x2194059850b09c2 0x2ba412084950c2e 0x6c43948d8a8c2f) (w 0x1aac0f587910e82 0x1a7c1798f6f15e6 0x179c28b80d901a2 0x47402880930c2e))) (q (q (w 0x9042a5911902ea 0x360c2a981f10c3e 0x24bc0818239123e 0x1f444a3823b20fa) (w 0x25842c587610e9a 0x250c4938e591292 0x202c4288ca2a0fb 0x24cc44688cf10ea)) (q (w 0x251c2c5810320fa 0x25844a189270fa2 0x22362768638a0fb 0x249c4a1858b1581) (w 0x396409389489583 0x249c83e8ac1125e 0x40244a1507d9286 0x7cc80f4ac1a0fa))))) (q (q (q (w 0x213c40c81cd0346 0x24cc3e387cf1f9a 0x3fc02a893b19f6 0x200c678911902ea) (q (w 0x1ec44a488f310da 0x1eac4b087d10786 0x3f44a1822f20fa 0x250c2c58927125e) (w 0x430c631422f924e 0x250c83e8ac1045e 0x1cfc7f88e7ca0fb 0x88266fc4d919be))) (q (q (w 0x129455d422180c6 0x7340e8839f002a 0xc2c4368819082e 0x1c5c5e88bdf062e) (w 0x251c7448d5f10ba 0x37ba1cfc9490786 0x113c46b4def8bca 0x98416a8a1091af)) (q (w 0x1f444a3839f062a 0x249c83e8103071e 0x2aee49783c31d96 0x41f463185931a5a) (w 0x34e18d80d2894b 0x5b412980bd00a2 0x214398811d02c2 0x35a40e882af0512)))) (q (q (q (w 0x24ec3ee88190ffa 0x25147e689c9109e 0x1ee46fa91011a1e 0x2aec28f84a50c16) (w 0x1f444978ecb0786 0x318c0818593071e 0xe661cc892720fa 0x124487883752005)) (q (w 0x3ff411b860d123e 0x1f444a483c50f82 0x41f463181030b26 0x37bc4a38399124e) (w 0x156c1cc907d18c6 0x41f683e8c630732 0x18f266fccdf0425 0x107443988cd0b12))) (q (q (w 0x8d43e88315071a 0x13e4804892f0786 0xe664a18947127e 0x73475b819f0429) (w 0x20640a7861f0f52 0x24cc3b083e90e9a 0x31c41cf8b19109e 0xc9c1c281070de6)) (q (w 0xf0c11a907d0fa2 0x186c2494c71a012 0x267439b8b248c37 0x124e2cb861f080a) (w 0x1c4c38e911f1869 0x1f5c0838e0f202e 0x125424b84931266 0x28ec4668e6f0c36)))))) (q (q (q (q (w 0x21b44398a6b102a 0xc541c6841d10d6 0x2514638893b02aa 0xf0c11a89470fa2) (q (w 0x11944a19009125e 0x31c683e83990b2e 0x18e42a784e31dcd 0x31d429585ef020e) (w 0x55477189df119a 0x2cbc49d886d10e6 0xe646388b37071a 0x250c11a83c32012))) (q (q (w 0x251c497907d0fa2 0x10cc21085768733 0xf4c50983bd03fa 0x24cc4a48a690e2e) (w 0x21b448b894b1f92 0x211c51d885114d6 0x41f42ca87d10de6 0x251c49f911b0786)) (q (w 0x3f264a28747070a 0x94448f83171359 0x41c7a583e9042e 0x1eac74488e11f8e) (w 0x16543a6860b1f92 0x251c497839920fa 0x1eac5678e889f93 0x24cc1f88a9e959f)))) (q (q (q (w 0xc9c7e48dc9159e 0xf0c83e893b1c82 0x251c4978399062a 0x91c0de8cde9f93) (w 0x3d0c3aa81551ce2 0x3ace75984d90b2a 0x41c26d821d073d 0x7d475987291266)) (q (w 0x24bc2ca87d10c16 0x3f240aa8399069e 0x8740e74eb3a0fa 0x1cdc39f885d0952) (w 0x182c77e81f51292 0xc547e481551d66 0x16544a3892f069e 0x2cfa7e4d07d0732))) (q (q (w 0xef41e985910f92 0x3afc4a48e891096 0x5a43e885531b1a 0x1194312894720fa) (w 0x211c4b78385064e 0x3f243798851122e 0x24ca428c92f0732 0x113c5678a691296)) (q (w 0x28ec4368851128a 0xf0c83e83850de6 0x1bce49783991f92 0x252424990210f81) (w 0x41c4a387d11d7e 0x24ec527907d0786 0x41f41cc8fc90de6 0x41c56f4399925e))))) (q (q (q (w 0x25243d8884a95bf 0x2512425c385064e 0xf0c49f838d1f0e 0x24ba7c3c92f020e) (q (w 0xe344a1893f15be 0x2ac6558893a95bf 0x1a4c77480670626 0x3bdc74d8987123e) (w 0x3e1c36a87b90c16 0x41f449f83c315be 0x24ba56fc399125e 0xc1c55247038e06))) (q (q (w 0x6844748b63055a 0x74416386bb0346 0x323440c9063039a 0x21344278429105e) (w 0x98434c8fcd1c36 0xe341e186e70ed6 0x31e270dc107092e 0xf1c41e81d10fd6)) (q (w 0xfb41f9881911a2 0x2f447258bdf10da 0x386c4a487b10e2e 0x24cc24a8497020e) (w 0x554249861b1cde 0x8d41c687031276 0x24bc3e889450786 0x2b7c2cb84650732)))) (q (q (q (w 0x3572381c94320fa 0xe6438186a3089e 0x1c0e83e8adf0b2e 0x44341f4873f14e1) (w 0x98449d8a1102aa 0xf1410b83131392 0x25246fa891f069e 0x34b43dc860b1dee)) (q (w 0xe6483e8597128a 0x24bc56f8703020e 0x5f472180089393 0x1c0c28f89c91cba) (w 0x41f41cc8adf0b2e 0x154c2bd907c8733 0xf0418882e08af7 0x2b1c597841b16ae))) (q (q (w 0x231c464887513be 0x373431e86cd119e 0x247a5abc9330456 0x10148098e411552) (w 0x8fc1d7814f07d2 0xe341cc907d0fa2 0x24fc4a3857b0b12 0xc541c6858916ae)) (q (w 0x251c34d84f92012 0x24fc4a189450fa2 0x36bc29c85648d37 0x10dc19e8ca49b5f) (w 0x2b2c46788c7087a 0x13ec189823d1d9e 0x2bb227dc69700ce 0x37943da8ae91c2e))))))) (q (q (q (q (q (w 0x2b1c29d4aed8e9a 0x23244ef896714d6 0x17bc31a88c7118a 0xf6c36e88bb09c6) (q (w 0x28fc35e842315e6 0x2efc24a8747092e 0x1ed476085df1276 0x1b9c4a487611bca) (w 0x396c4364ec18e9a 0x8ac1c283f1082e 0x2d122efc3c50f62 0x252472087b117de))) (q (q (w 0x2d3c6618aed080a 0x1f4411f814f0c3e 0xe342bd839920fa 0x36ba576c93f0b12) (w 0x3c448f81550496 0x177c5a284fb1276 0x24cc1158ec10f62 0x15ec1c6858915da)) (q (w 0x1f4449f869b0e9a 0x250c4a2839920fa 0x18e42f98dd48d37 0x13fc6e087d7213a) (w 0x8a634a8229062e 0xd747b48eab1265 0x40244a3839920fa 0x2841f181ec9ed3)))) (q (q (q (w 0xacc5158a55037e 0x124c2b88f43164a 0x1d842cb81551cde 0xed45048e5e8ae3) (w 0x25544be8b2f0f36 0x354c46786ab10ea 0xe3418a85ef0c72 0x15c227fc4ff0456)) (q (w 0x39bc24a89fd154e 0x55430d8a770b2e 0x22ac54d4e6f88ca 0x39bc27f891f00f2) (w 0xe643e8894914ee 0x251c80486950e9a 0x186c2cb84931266 0x250c7b4893b02aa))) (q (q (w 0x41f434d8465128a 0x247c67482289cdf 0x2a6c4ba88ff119a 0x3c4436887110e6) (w 0x39bc1e287c1083a 0x55424989330456 0xc541c68f691276 0xe643e889472012)) (q (w 0x41f434d8943128a 0x4dc0988b429ed3 0x124c5538e1c9cdf 0xe6411f814f13f2) (w 0x27e634d907d0b2e 0x1d1c13a83f11521 0x247c18287be9523 0x2f3c4368bff083a))))) (q (q (q (w 0x2f3e1e287b1071a 0x1e448f801911a1 0x41f41cc87d1179e 0x8ac1e287b1071a) (q (w 0x406630d9018979f 0x2a4449d8bcf02aa 0x1ec44fc89330456 0x165c7b485151292) (w 0x41f44a1869b08ca 0x1eea34dc9450732 0x306a5c6cb8d0bca 0x41f434d824d01e6))) (q (q (w 0x2e34079c9470732 0x1a6c83e8595049a 0x2adc5444b8d8732 0x350480189a702aa) (w 0x16541268b8d01e6 0x1a6e1cc907d0d36 0x154c35084010f19 0x24fc2c4907d0fa2)) (q (w 0x1bac534478d9286 0x1a6c1cc907d1816 0x149e29386549817 0x1ea4566cacd0375) (w 0x1d4468186df08aa 0x149a534c60b0b2a 0x29a480184950c82 0x1b240018b0b187e)))) (q (q (q (w 0x165434d8c0b0c16 0x41f41cc878d049a 0x145f881ba9817 0x1b5c22a86091c5a) (w 0x302c6a090031a06 0xe6483e878d0b2a 0x2b545c2478d8d36 0x424443783b71f76)) (q (w 0xe341938e2f05e2 0x13fc48f42f1862a 0x24ec0aa8c750aca 0x3e441b8a3b05e2) (w 0x3c6c34f80f10212 0x1d4433a87d114ee 0x250c80489471cba 0xdd42278f931266))) (q (q (w 0x41f42cb83990d36 0x306e4a38c1b0f1a 0x3114530860b1ac1 0x1e3434d907d1836) (w 0x41f434d878d1d3e 0x13c62788174a0fb 0x136c17f82050749 0x1d847a58fed03aa)) (q (w 0x18341238cc29e97 0x41f45424cc3829e 0xbfe83e847289b7 0x249a5a3c581168d) (w 0x36b683e89411b5a 0x17aa5c4cb890839 0x416683e894120b2 0x3f410c83d121e5)))))) (q (q (q (q (w 0x174427842198252 0x1ec411d838f01fa 0x38563dc8e1489e3 0x14943dc859f1c51) (q (w 0x127c5b350f3923e 0x21b45458df90186 0x2f7c4248819119a 0x17d42e884f10f62) (w 0xf0c1c785850be2 0x42ec49344f181fa 0x1e645268944a177 0x42ec031891f0636))) (q (q (w 0x25041c3893b0c9e 0xf0c631838f20fa 0x41643dc892701fa 0x13c44a185812177) (w 0x24bc76582ff1292 0x4164373907d1282 0x17bc6318465124e 0x249c1c78cb089e3)) (q (w 0x32c683e8a85078a 0x4f412785bb1c01 0x24cc0318129123e 0xe1c658893b1c2a) (w 0x249c0818a85078a 0x13c46d689430a5a 0x41f44a090590bde 0x2d1c2078f5c870f)))) (q (q (q (w 0x196470a85bb1276 0xf144a082171ffa 0x1ee428f907d150a 0x13c46d689430206) (w 0x249c82c8c630bde 0x13c42c0838689e3 0x13c6493907d1282 0x174407d87b117a5)) (q (w 0x25042c282ff1292 0xf0c278838f20fa 0x3f6493892f01fa 0x86449986132175) (w 0x249c1c7907d1282 0x250c765892f09e2 0x160417f894901fa 0x3f6493907d1282))) (q (q (w 0x24ec78585bb1211 0x90c3098e150cb2 0x24263dc851f1282 0x24244998ffd0ce1) (w 0xe3c82c907d1282 0x3f42788c63124e 0x36b44a184db078a 0x249c83e89410b02)) (q (w 0x6aa081c9270206 0x14d43fb81c30b4e 0x20ec41e880f0f9e 0x3c1c39a80b49077) (w 0x43d46e840b58e96 0x83c84b8a509ba3 0x2ca284bc59b0426 0x1b7c51287a905be))))) (q (q (q (q (w 0x1ea2528c74b097a 0x12543b381b9187a 0xca528c74b14a2 0x1bec5d840339eca) (w 0xe3460f4c5998b2 0x41f44a0893f0066 0x174475e89e4983f 0x173c09a4ebd846a)) (q (w 0x30ac1f7886b118a 0x10e4109811d1c46 0xcc4a2911b1d6e 0xc9c7858625127a) (w 0xe142c18933047e 0x24bc4a3893f1276 0x17c42f78103183e 0xf1483e89410bea))) (q (q (w 0x6a456d511b8d96 0x1e9488d8d190eae 0x24fc27c893d0066 0x17bc83e8941128e) (w 0x25241e286250f7a 0x25bc6ec832ea237 0x1ad412f8b6b07d2 0x17d488d886b0d66)) (q (w 0x39445c48a590be2 0x250449e803321f2 0xc541c684f90c4a 0xf144a3893f0d3a) (w 0x41f478582ff1292 0x3ac252cc93b064e 0x172c5a280f11b8a 0x8f448f859b1b8b)))) (q (q (q (w 0x160c499823f14b2 0xcc081893b1c82 0x41f44a0893d127e 0x251c60f892f0c4a) (w 0x160e17f8949071a 0x23fc20290830741 0x17bc2fb88711266 0x24fc01990f91ca2)) (q (w 0x43e618a8625127a 0x21d41e788ff1cad 0x231c46587190eb6 0x172c7b98ad9119e) (w 0x10140a690970bde 0x8f4115891f1266 0x160c1ae90f9042e 0xbfc4a487bd078a))) (q (q (w 0x251c27c838d0d3a 0x24f449f80330206 0x24bc312907d1282 0x3d3c7cc469d983e) (w 0x3c46e3891e85ff 0x166c2e58b4517c2 0x253c499823f1c82 0x40c2398949078a)) (q (w 0x250449e893f0066 0x41f460f892f0c4a 0x17aa4a7c93b070a 0x24cc720859b1b8a) (w 0x85c11e822b123e 0x40c49d8385129e 0x41f44a0893d0066 0x9840a1494f8c4a)))))))) (q (q (q (q (q (q (w 0xe342f583c50b96 0x17dc05189328287 0x2f8448f81430bde 0x17ac2e583c5071a) (q (w 0x24f449f80330206 0x24bc312907d1282 0x2f864a7869d183e 0x172c570826120d5) (w 0xe344a483c50a5a 0x24cc2028c51038a 0x2f8411e822b123e 0x307c497869d129e))) (q (q (w 0x1894081893f127a 0x24f683e89410066 0x2894829875b1559 0x2aac60a4c1f9122) (w 0x2aae1e28385083a 0x1d6c1858dd9167d 0x357c58e8d1f1ba2 0x17d418a8aaa963b)) (q (w 0xf147858d5f163a 0xe142be8b450212 0x17ac2e580331276 0x21f2084d07d1282) (w 0x4154488849913de 0x107431e83eb0b4a 0xe1443688c71ce6 0x17ac1e285cb0afa)))) (q (q (q (w 0x231c7cc85f50be2 0x119401981091cb6 0x17ac49d8385127a 0x42683e89410afa) (w 0x21ec2af83630889 0x2d647588ea3023a 0x3c2c31285f51c82 0x8fc5a280f10a5a)) (q (w 0x212c2e58d271266 0x8f448f810308e6 0x396c45688550212 0xc9c1c285eb0afa) (w 0xcc49e84651276 0x256a758d07d1282 0x396c4568eb117d2 0x42411e891f00f2))) (q (q (w 0x349c0788933047e 0x15f42e58b451096 0x3c2c1c284730bd6 0x250401981031276) (w 0x247a425c93d20fa 0x40c2f783fb1452 0x24bc1e285cb20b2 0x15f42f5838d1862)) (q (w 0x101483e89410066 0x98455f43fb9096 0x10cc2ac87130e1a 0x12c472d847f115a) (w 0xc6c59481e70df2 0x31444878c2f0136 0x50c11e891f00f2 0x8fc0cd844307f6))))) (q (q (q (w 0x24f40818405029a 0x11cc82c884b0e9e 0x172c5a280f10a5a 0x17ac1c68c31125e) (q (w 0x41f44a080330afa 0x8ac2fb8142871b 0xcc2be838d1266 0x16ba1c6d07d1282) (w 0x15720d2c5fb034a 0xfac7db8b3f1bb2 0x16be2f5852d07de 0x40dc4b585ff1125))) (q (q (w 0x2d1442385d30b86 0x15fc4cb83851c6a 0x15725a2c5eb078a 0x38d45a2884712d6) (w 0x37642bf85eb0a5a 0x40dc83c825f1fc6 0x4394456902b1792 0x3de421188430d5a)) (q (w 0x251c1c28327071a 0xf142bf852d0b62 0x24fc83e89410bd6 0xe1649d907d1e16) (w 0x361c58081fd0bb1 0x14b442a885912ea 0x2dc10645d98bd6 0x400c71c41d983b2)))) (q (q (q (w 0x10e621c8b349c73 0x1c243558693114d 0x15fc29686d70e0e 0x2fda384d07d1282) (w 0x413c2f19003131e 0x1a5c21c504f849a 0x138c0338313128a 0x401432c891f06d2)) (q (w 0x184c3dc834f1ff2 0x7660ec8aa69ff3 0xd3c1b3840110a9 0xc9c785838d1286) (w 0x41f44a0857f1276 0x1c24231440187d2 0x144558830508c7 0xb3c34981d90326))) (q (q (w 0x37f47208b4f056a 0x413c32585bb0c26 0x400c36d84730f72 0xf144cb89331ff2) (w 0x205c4978103049a 0xc9c1a7893f0afe 0x41f44a085eb1276 0x39061c2838d1286)) (q (w 0xb3c08e86930801 0x383436d8e4120de 0x3fe42dd90030c96 0xf144cb8933209e) (w 0x205c497824d0f72 0xe1423985eb0afe 0x41f44a0893b064e 0xe344a1834f0206)))))) (q (q (q (q (w 0xec05e4327927e 0xb34577c09915de 0x79e0f781e707ca 0x24fc1c683451285) (q (w 0x41f42398949125e 0x3d842118f1e868b 0x184c70a4f618d42 0x19c1898f609c2b) (w 0x25241e2893f069e 0xe344a1907d08e6 0x34cc6118336878b 0x62c01d80d10636))) (q (q (w 0x26c0f38aa7031a 0x14942ee90b5092a 0x11cc85183c5123e 0x1ee483e8103049a) (w 0xc9c82c83451c2a 0x118a851c38d1286 0x193c1e2891f0636 0x178c80189950a1a)) (q (w 0xd143dc90a30b76 0x250c49f832720b2 0x1a647d64327871a 0x22421f81a10cc2) (w 0x22c0e689451de2 0x29ac40c8e5503a2 0x213c1f483ed07e6 0x21c7e68a11108e)))) (q (q (q (w 0x98429681070bae 0xf0c10d834f1282 0xc4c83e84731292 0xc9c82c80351266) (w 0x40c497838d1286 0x46c0258e64a0fb 0x12dc2588f2b1a62 0x3b941b685ed132a)) (q (w 0x247c03c82511432 0x1664232816920fa 0x40c19380350a3e 0xe344a190590f72) (w 0x29ee1268a7a8b33 0xc9c82c87b90b32 0x40e081838d1286 0x384a69dcd3b17f1))) (q (q (w 0x88c2d54e138be2 0x380c36f86208b57 0x22864508b9c9c07 0x38121c0c3390701) (w 0x32047704d019a02 0x60008e2e9903 0xdaa3a8c751054d 0x33727adcbc11eb6)) (q (w 0x332c1b34cdd92de 0x171c0d24ccb86d6 0x3d546cd45338a66 0x3cfe4b78f3e9eab) (w 0x40662cb84652031 0x285e4358719142d 0x1ec41f8894b155a 0x285c20b41a58796))))) (q (q (q (q (w 0x8d41e587b1155a 0x367e0818d9e955b 0x4433e8cd70cf5 0x2b541b28f350e3a) (w 0x4dc098896f14d6 0x2a040fb886b10de 0xc5411583f11c5e 0x3cd634a82750e8e)) (q (w 0x357c1f784eb183d 0x4611a8aad13ce 0x13ac008826d183d 0x279c6af84f31c26) (w 0x279e18a82350796 0x1cca6e9c1031ba5 0x2ecc6fd8ce919c6 0x351c43a880b12ea))) (q (q (w 0x1ec411d88cf118e 0x12543718cce9a8f 0x1d8457490710b82 0x1f7444a4ae98206) (w 0x373c3fc4225844a 0x373e0818a3d0496 0x2b1c46687d30c79 0x21bc43981370262)) (q (w 0x38bc0008cff0d9a 0xe243d983f102c6 0x9d427c8589062a 0x324417a85c082c7) (w 0x41d424a8099089a 0x90469b8add00f6 0x255c491407b8206 0x189411288731b26)))) (q (q (q (w 0xc542c587b302d2 0x8ec2e583911abe 0xf7608183dc844b 0xd5a132c10304c9) (w 0x40c1ad43578206 0x2566081895886b7 0x26821acc10306b1 0x40c08749a18206)) (q (w 0x45e0818116821f 0x289a19ac1030669 0x40c1a64a278206 0xcc60818330869b) (w 0xf821a4c1030691 0x40c4d843e18206 0x2d560818b549363 0x33025b6c10316d9))) (q (q (w 0x40c5c54cc18206 0x2b4e0818ad29717 0x2662419c1031065 0x40c3f049998206) (w 0xf7e08183de8fc3 0x2bda03fc10300fd 0x40c7474af78206 0x42e081810a9d1f)) (q (w 0x31ea788c1031e21 0x40c06d4c7b8206 0x294e0818a5281b7 0x2bf2537c10314dd) (w 0x40c8324afd8206 0x170608185c0a0cb 0x24d282ec10320b9 0x40c7f549358206))))))) (q (q (q (q (q (w 0x36ae0818daa9fd7 0x42024bfc10312fd 0x40c14250818206 0x30960818c24850b) (q (w 0x1a02546c1031519 0x40c62f46818206 0xe4e081839298bf 0x28f24d5c1031355) (w 0x40c69b4a3d8206 0x421608190849a6f 0xf5a61dc1031875 0x40c58d43d78206))) (q (q (w 0x3c0e0818f029637 0x442a1d4c1030751 0x40c39e510b8206 0x258e08189628e7b) (w 0x1e12088c1030221 0x40c4e247858206 0x1b1e08186c6938b 0x1e223c0c1030f01)) (q (w 0x40c58147898206 0x353e0818d4e9607 0x43ba104c1030411 0x40c66d50ef8206) (w 0x1a26081868899b7 0x462241c1030905 0x40c30c41198206 0x27b608189ec8c33)))) (q (q (q (w 0xd7a70cc1031c31 0x28f46df41038206 0x29ee3dc8a7a9b7f 0x337613a874719b9) (w 0x121afc25906b1 0x184436b80b708b2 0x39be737832e8c23 0x3f4c33e84c91da1)) (q (w 0x27cc802467d8e2a 0x3edc5d750058c16 0x170213cc2792096 0x400c7764ed19bfa) (w 0xfa41f88e0d1266 0x3b2c7ce4e0d8f72 0x19fc79f4eeda152 0xcd40044f3f94d6))) (q (q (w 0x1c644ba8a12866b 0x10fc5d2467f90da 0x14b42f5904b04f2 0x372a825c581025e) (w 0x1c6438a86b31b1a 0x284c3bf8ce903fa 0x357c4b78a6b12ea 0x252c10e886b10da)) (q (w 0x284e3a383cb0bae 0x53c12384d90379 0x284c4998f931986 0x182c23289451ca6) (w 0x394e49781490b2a 0xf6259ec5d71679 0x19fc7ab4a13822e 0xf2c3a4813b1296))))) (q (q (q (w 0x17ec512494b8bd6 0x15747df826d065a 0x257c5de83671146 0x25d44b7896b10e2) (q (w 0x20ac414882f13be 0x15fc2f5852d0e92 0x176a4afc3f10276 0x353c7f24de99bd2) (w 0x564004824313e6 0x217c3a6860b0b26 0x176c5db8f229a9f 0x42a43ff4bb780d2))) (q (q (w 0x16045428169125e 0x21aa3ffc9410a5a 0x106c67f9011a022 0x1b2c6324cff862a) (w 0x3f962c5894298cb 0x34760318d1d1d8d 0x106a5b0d0a116c1 0x30246638d13030e)) (q (w 0x19dc69c8504830f 0x202c4ef8975119e 0x226c6638d399006 0x172c3d88d45167e) (w 0xc4c18683070722 0x172c3d88d550b1e 0x1f7c7ee4d558722 0x202c46786770b7e)))) (q (q (q (w 0xe443d88d91030e 0x23346cb8b509fbb 0x3f744378873100a 0xfb41c885cb0f62) (w 0x248c44e8d389fbb 0x1ec420e83c9107e 0x163c7f283910b96 0x16fc2608342883b)) (q (w 0x25d446686770c6e 0x1074436887313be 0x1ec42c783f31fba 0x443a7f2cfe50b96) (w 0x443e4ef897511fe 0xfcc1f687750792 0x2ebc5dc8803100e 0x4a42c090f71776))) (q (q (w 0x110a87bc7af0a5a 0x3166202874f18b2 0x1ebc8548b3d125d 0x165c3014b3d924e) (w 0x8d4115892f1266 0xed44cc4603842e 0x20144668cf29333 0x21b4437887313be)) (q (w 0x360446c866e99e7 0x26664cc8b729b03 0x47421988e706d5 0x15ce13a85730ade) (w 0x21b40c3c803030d 0x36ae11f8daa8adf 0x39e25c5cb8b04d1 0x113c6234e79947a)))))) (q (q (q (q (w 0x235e2c986a311ae 0x311e79189991005 0x30de4ef8ce7186d 0x1234274c4e91955) (q (w 0x21bc09290a1158e 0x247c7138b95196a 0x16ec2e185d316ba 0x2b1c2748c3696bb) (w 0x2e54436886f024a 0x3562092c4231c4e 0x5a42c690a90bae 0x164c3c9458d925e))) (q (q (w 0xd5a306c2430c1a 0x409c4d74b8b9716 0x16044c48172a04f 0x3bbc02a8d889313) (w 0x427c39040559312 0x35aa0dac1b50c0e 0x41945844d6b9c8a 0x37943c4879d092a)) (q (w 0x289c3448cdb0f6a 0x33945114cdb8e9a 0x18f4082843d118e 0x2d9452d8aeb16f2) (w 0x1ecc21186950b9a 0x336a3d9c4f90b12 0xf245954cdb87be 0xfac20b4b2b8d72)))) (q (q (q (w 0xfbc18446958776 0x2d9627b88548613 0x30400684c10fd9 0x5d46fc8637057a) (w 0x2cf440188c7182e 0x162c5b882c119e6 0x5a48548ecb0f62 0x162e49785d70796)) (q (w 0x1ec42fa843f1d79 0x17d42768bd49d7b 0x1dfc24c8a9489db 0x3be24bbc6b712ee) (w 0x2c0423087c71d52 0x215442c8d870fba 0x2cac8258bbd1802 0xfc4111812f17ce))) (q (q (w 0x3b6c67288c6a097 0x3aa47b145c98b92 0x3ddc4b58bc11b0e 0x14b43a4886b10da) (w 0x38e27bbc581025e 0x38e612185c116da 0x1c6413a8d8d0cf9 0xfbc1368aac9b1b)) (q (w 0x28942fa888c8cfb 0x1adc1df877b0eb2 0x21cc5b78975119a 0xf2c5fc831310da) (w 0x1ec42e88235197e 0x148c56e8dd28ba3 0x2f061898600911b 0xc246c889691449))))) (q (q (q (q (w 0x37c41c58be70fbe 0x4bc11d85531e12 0x202c46787dd10e6 0xe2e4bf89489e13) (w 0x35261208e8f1a91 0x2e2a4dbc389136d 0x644039806d066a 0x60e0c189628323)) (q (w 0x3d6a556caad1291 0x38143d2873507d2 0x17bc4b786d50e96 0x24cc0b989d31002) (w 0x1a40b489451ffa 0x161e5d3812f0b0e 0x1d0a7adc96f1eb5 0x1fe1c8807f1e12))) (q (q (w 0x356c17682e918d5 0xa16142894285db 0x436c3788ced0739 0x3a32378c6ad0d3e) (w 0x33145444e8d8522 0x247c54d824b0a46 0xfc47178fe1060a 0x19ac2a74a9b947a)) (q (w 0x1c7c81d80db205a 0x3ec467480370262 0x25d456a836b06ca 0x25bc66e89df12ce) (w 0x2a6c435886d10de 0x19841f881a5125e 0x172c65f874704ea 0x1ec449f89270c06)))) (q (q (q (w 0xf645fc891e834b 0x28ac497886b022e 0x3e4c6cf81590586 0x694499861f029e) (w 0x251466d89490f62 0x31bc49d8e9f0cc6 0x696493874d127e 0x26c43b083e116b5)) (q (w 0x39bc5b54b5b9292 0x3e24131870d1cdf 0x32846af87d714ae 0x25bc1f885cb0d5a) (w 0x2334436897510d6 0x328618a8e2f10e6 0x1e44348828315a5 0x1cec2b484b10f2e))) (q (q (w 0x1b240048e6d1c9a 0x12cc3a68d67157a 0x365424a8e5d12ca 0x359e3b08375089e) (w 0x17bc66789fd1599 0x247c68482330d96 0x1d8449791111ace 0x32844a489b116b6)) (q (w 0x259424a84b3092e 0xdd447f88cd1b2a 0x21c4439844f1cba 0x24ec79a8e2f128a) (w 0x24fc49386031492 0x251c18a90091282 0x23e48008d089e6b 0x33fc824891f07d2))))))))) (q (q (q (q (q (q (q (w 0x28ac4a2811707b2 0x56439b8c750866 0x187c4ce814f1f26 0x251c8048f351266) (q (w 0x1d34637893b034a 0x24fc49386031492 0x3a7c4a246039282 0x180c34f8699128e) (w 0x250c4a08285124e 0x2ff41074603927e 0x83e11f8a3d032a 0x289469a8d8711bd))) (q (q (w 0x17ac6f884ed0da2 0x2e1a6f8c7490afa 0x23dc6f88dd90852 0x26dc34a883f167e) (w 0x172c11e8bff197e 0x148c6e94df18bd6 0x3ec40854dd380f2 0x277c4b38eff16f6)) (q (w 0x37c4435886d12de 0x15f433082750882 0x5fc32444418a5a 0x12dc088417f9346) (w 0x5fc0ca41119342 0x36ae11f8a3d1b56 0x84c39780bb0d15 0x135478842138e96)))) (q (q (q (w 0x3e644f08db5119e 0x172c3a4852d0afa 0x2e4424a44d58bd6 0xfa48298bb11c06) (w 0x3fa46ec4b918e96 0x277c56a8ccb16f6 0x21bc4488f4f12de 0x106c27a886b10da)) (q (w 0x17c42fa8b9117c6 0x251436a86a309aa 0xc4c11e8cbf0882 0x1d240e08dd3123e) (w 0xcc29690b31266 0x249c2f585cb0afa 0x25dc60f44418dce 0x32fc3a4867d1d7a))) (q (q (w 0x17ac1e58e130b96 0x33aa709c57d046a 0x2f72291c5231702 0xc146998d1f0bde) (w 0x1d2c36a85238a46 0x1e41228e13128a 0xf2c33e85d1123e 0x3d94220892f046a)) (q (w 0x14b485989330e92 0x17ac2e5857d0066 0x28c424a4441924e 0x96436584832102) (w 0x198413a8c1318d6 0x28f430c8abd00f2 0x26c6b680d8a103 0x25141aa84950906))))) (q (q (q (w 0x1e430c8abd2102 0x24bc48f8919147a 0xc5435689e71b86 0x31bc22089470f7a) (q (w 0x24cc3a48f65127e 0x15f4019852d2166 0x250c30185eb0b96 0x1ea2220c9271276) (w 0x84e3a582130306 0x2554131805b0539 0x36d44678dd906c2 0x36ac10985ef1f32))) (q (q (w 0x110c24a811112ca 0xfa459f8bb11c06 0x3f844db8695076a 0x1b543a5874917fe) (w 0x32fc189823f147a 0x24cc6e9891f047a 0x172c2be852d2166 0xd9a34ac0330bd6)) (q (w 0x3d3c81d8dd91722 0x199c21485f10bea 0x361c466887d1f32 0x21cc4b789df12ea) (w 0x32fc34a886b10da 0x1d246e9891f047a 0xcc29690b31266 0x1a4c2f585cb0afa)))) (q (q (q (w 0x251c34c89450daa 0x9142914dd38d3e 0x19f42e8891f00f2 0x374c49782350796) (w 0x251c4a2874b0daa 0x249c220869f0d32 0x1d247b2893f18de 0xcc29690b31266)) (q (w 0x180c2f585cb0afa 0x3272220c93b1286 0x6c443e8df715ba 0x26ac27188a9116a) (w 0x3c448f81fb1306 0x351c2ce8be70bde 0x162c5d690d100fe 0x11040b4823b025e))) (q (q (w 0x1d242e590b31266 0x17ac2be852d0066 0x250c49f86030aa6 0x231a301cc6f1276) (w 0x26dc24d8a25161e 0x8ac65f85891a26 0x109406d49b78b96 0x259c1b5843d0aa2)) (q (w 0x21b44b78cdd13be 0x172c5bc89b710d6 0x198413a89491b02 0x108c331894519b6) (w 0xfc411585890d42 0x16240338b5e9b03 0x445414a8ac896bf 0x38bc4db85f909ca)))))) (q (q (q (q (w 0x234c2c486a10846 0x1c4473749b78456 0x151c33282631af2 0x277c4eb8ac7119a) (q (w 0x21b4437887312de 0x32fc46989b710d6 0x1b5434489490352 0x108c11583f11b02) (w 0x36063a685890d42 0x28f430c89531a91 0x247c11e8b5e9a93 0x20cc4a485cb1a92))) (q (q (w 0x7046c0893307be 0x360649386a10846 0x336c13a87471559 0x31bc49d8663128a) (w 0xf2c24489b68cc7 0x198c36a86891292 0x108c637893b07e2 0x198e2e6874d0b12)) (q (w 0x22443ac852f1621 0x21fc46383b91af2 0xf2c4698b7310da 0x198c49983df1292) (w 0x360449785cd046a 0x1a842118c6f1276 0x233443b4d818b12 0x21bc43985bd158e)))) (q (q (q (w 0x38bc0b185c917c6 0x1a84211822b07e2 0x8ae27c83150b12 0x17344a4905d125d) (w 0x173649385bb0b96 0x9948099067123d 0x10b44b98ae907d2 0xf843c290570012)) (q (w 0x53c30f89491362 0x249c11f8a3d0b9a 0x1eb211fc9411066 0x13e435082dd11f6) (w 0x13243588eea85bb 0x2bac5bb8dcd17c6 0x8fc49782350f66 0x8ac49985cd05ba))) (q (q (w 0x36044a3831509f2 0x1a842328c6f1276 0x1a226c0c9410b12 0x40244a48cdb19b2) (w 0xa143a68d810f62 0x360630189431282 0x26c0888d7116d9 0x34dc4fa851d0223)) (q (w 0x17aa122c2451a92 0x8ec4c14da19b42 0x36844978245124e 0x3cf46598ce9123e) (w 0x21d45c788c7122a 0x277c52e89471266 0x3dc485988a9114a 0x14b4019887d0b96))))) (q (q (q (q (w 0x1a842c48d810bd6 0x24ec63786030846 0x34c3524c6f9286 0x954240809d0a2e) (w 0x247818965196e 0x45c340810f1846 0x2a3480c861b147a 0x33040aa86c70332)) (q (w 0xa144938a490726 0x31bc3a783311282 0x1cf46cc4a49927e 0x36d421983b51de2) (w 0x14b42be89c71ba2 0x278407885eb0b96 0xfa467b49c78bee 0x4cc4ac83cb0f9e))) (q (q (w 0x271c08e8139126a 0x25d443e8ce90852 0x233c463887513be 0x24cc2fb8e6913c2) (w 0x1d3c4e283931982 0x10a62f585cb0afa 0x35544678fe51f79 0x17ac2e5857d1cd2)) (q (w 0x219c6bf4d558722 0x3f841dd8d5b05d2 0x32fc031831317fe 0x36ea433c5cb0722) (w 0x1c1c081b102ae 0x10143a7888d0482 0x33a42b182a4800f 0x25d456a8b7b1b3a)))) (q (q (q (w 0x219c436886f13be 0x1c48f80630626 0x15f41ae89451de2 0x10a44938391197e) (w 0x24cc2f585cb138a 0x2d0c46682fe800f 0x48c09681011062 0xba45e08d1d054a)) (q (w 0x2ffc7f083bb1ab6 0x15f42f580630626 0x9040884d1d8722 0x3d48634111911a) (w 0x2dec6ce8bab1f32 0x21cc4ef8805119a 0x3474466c86d10de 0x125424b8111123e))) (q (q (w 0x1b543518bb11c06 0x15f43a7835d000e 0x10a44938391197e 0x31642f585cb138a) (w 0xa72003c933080a 0x1c344aa89790cd2 0x10cc66a89e5119e 0x1c9c68c8d990bde)) (q (w 0x170438283590e4a 0xeec6ad82df05d2 0xd745ff8fe1076a 0x32fc296857d1eca) (w 0xcc410f8afd0b96 0x44448f831300c6 0x2ec43498e03092a 0x1c34c89450daa))))))) (q (q (q (q (q (w 0x24cc62c874f080a 0x162c4e286e71aaa 0x31bc21489270722 0x24fc52485eb1286) (q (w 0x2ec424a8497119a 0x1a644a286d51c06 0x24cc20280070d26 0x249c1c8858b1aaa) (w 0x1d3c4e286e70852 0x172c2be893f18de 0x10a64a18a490bd6 0x278446380f118bd))) (q (q (w 0x330449985f71cd2 0x172c2be89c50726 0x2ed22fbc69f0bd6 0xb2c15d90dd0962) (w 0x2b7400481e51876 0x1bc4d08afd1a96 0x20fc16f85c10132 0x3f6c4998241076a)) (q (w 0x249c1c882250b16 0x247c27187ef0bee 0x1ab46e184dd16ee 0x10a44a3869f062a) (w 0x15f449f8c6f138a 0x250c52485eb0b96 0x29264a18a490066 0x2bba636cd1318d9)))) (q (q (q (w 0x2db404c81ef00ae 0x2c42125ca3d0496 0x11b43ad84331d6a 0xf2c20c829b1a8a) (w 0x138c636824b125e 0x3f0c31e831b0bde 0x21fc463891f1c4a 0x172c4cc8b5f10da)) (q (w 0x108c4e2897f1292 0xe4c4a185890d42 0x24cc363878102aa 0x249c08183e91982) (w 0x40e3a78941050a 0x309449780f114b5 0xb744a489b114a6 0x5540818947062a))) (q (q (w 0x250414289270726 0x29242118c6f1286 0x249c1c88b60850b 0x24cc2f88cc1091a) (w 0x3cf48238f671f32 0x277c4058b8f118e 0x172c46988a9114a 0x271414285eb10fa)) (q (w 0x1a84211846518de 0x29264a18a490b12 0x29243d8838b2011 0x2a024a1c94318de) (w 0xc4c5fc83f12022 0x3bdc01a891f1266 0x25242ad892f069e 0x1ee46fa82171a5a))))) (q (q (q (w 0x164c68789450d32 0xc4c69d50118c16 0x24cc858891f00c6 0x9d480889271eaa) (q (w 0x25244a283cb0d32 0x34b43dc8d0f125e 0x164c305834f0ab6 0x3b4c36f8f4a9a5b) (w 0x25244d887b703aa 0x42aa3dbc74d1286 0x164c2278c4506ea 0x24bc4f88020a157))) (q (q (w 0x15cc10b821d0a6e 0x1d341a783f119fe 0x251c34f85930c16 0x24ca67fc6611a5a) (w 0x25143528cff160a 0x259400481172156 0x164c305814913fa 0x1aa4fec93f1a5a)) (q (w 0x33d4620844f0d96 0x9ac13a88ff128a 0x1d342ed8de910e2 0x2f0a6f4cd2d128e) (w 0x90c58d8a6113e2 0x27cc42f81591a9e 0x433c4978de91266 0x1ab44fe8927072e)))) (q (q (q (w 0x24ec69689470f6e 0x250c2c9860b0e9a 0x2b740694d2d927e 0x2e4c12980bd012a) (w 0x44041578df50512 0x235c2ad87fd0f72 0x27b4198851f12fe 0x182c6b48f430012)) (q (w 0x1d8a4bfc9430b26 0x1ab429f8fb70d9a 0x10cc3868c649f6f 0x1c947cf89a9199e) (w 0x182c32a811909c6 0x18ca7cfc3150d3e 0x333a319ca610ca2 0x1d8c1ac86cb0e4a))) (q (q (w 0x882014c41f0052 0x1d8c48185431016 0x1c9466786cb19ea 0xa4242801f06b2) (w 0x47c7db8f9f0c66 0x16ac6c883b507d2 0xd3c5978ca71a26 0xc5400589c50662)) (q (w 0x400c3308afd0d5a 0x35a47a180090392 0x33d208fc5930c16 0x1de47c48faf1f2e) (w 0x25d456a88ff084e 0x21b4437887112ce 0x109e33086ad0d3e 0x3024401910f100d)))))) (q (q (q (q (w 0x344c2d58d91023e 0x247c0318427194e 0x1a940e490031f72 0x182c4e2834f128a) (q (w 0x24cc18a869f0b26 0x1ab4867892f0c1a 0x18364f68927128e 0x1d041ac82d91e1d) (w 0x7c1ab83d706e2 0x297c53084952006 0xdd485587290e76 0x1834620844f188a))) (q (q (w 0x1ab4867892f15fa 0x25fc4a385a31292 0x35a47a189270012 0x164c696833113da) (w 0x34b649f89430c16 0x87420b87e71ead 0xfc409d83cb0bae 0xd453d8933125e)) (q (w 0x24ec5428941069e 0xc140124f579e16 0x412c4a28f770f32 0x160449f834f0446) (w 0x184c69b888ca097 0x247c127904b1266 0x16044978e0d172a 0x3d5c493812f217a)))) (q (q (q (w 0x24ec5428941127e 0x1b3c5b24f579e16 0xdac1e483bb0d9a 0x198413a8ebb18d6) (w 0xfc435683150d3e 0x23fc86d4ebb8276 0x21b4438826d09ee 0x2f9c595841b180a)) (q (w 0x2f9e35683150d3e 0x19546b5844b2005 0x3a5407580e69ad7 0x2654302809b0bc6) (w 0x1e40ca81671ad6 0x2f9c113891f0a42 0xfc409d8ebb128a 0x2a144a0834f03e2))) (q (q (w 0x9344a38f0b1276 0x3f142b54ebb947a 0x20ac46f8eff054a 0x98c27b8b3f10aa) (w 0x1b3c3668c1304ba 0x1ab4330827518d6 0x24144864c6b8d3e 0x14b43308c6b0ef2)) (q (w 0x24ba635c6ad062a 0x25041a7894b1d76 0x13da4a5c9471276 0x14415b81f704da) (w 0x6543bc90db20e2 0x4744ba88ff041e 0x106c5f3886d10e2 0x28f435683150d3e))))) (q (q (q (q (w 0x2fb68018bec97cf 0x2d4c27b88fb19e9 0xed41e48bed097a 0x138c53244bd8d3e) (w 0x12f47ed8b890b76 0xd3c5f383eb07de 0x251c35683150d3e 0x91c7228a3d0382)) (q (w 0x1aa0e0c9330c26 0xa1c57b844b0dbe 0x399420381b11c72 0x184c3a5820f1cce) (w 0x1ea2107ca3d048e 0xb7c36f85c121de 0x1d2c1da84bd17da 0x12bc78644bd8c26))) (q (q (w 0x3e84435886d12de 0xeec25e4f0d8d3e 0x17645ac883a897b 0x1dfc29f85450e32) (w 0x1a7c4ba8d11163e 0x23ec4d24b1f8d5a 0x1ab418a869f163e 0x3c341f783eb18d6)) (q (w 0x12542258d7a9e1b 0x17043708bb114c2 0x82425e8f0d056e 0x83c08e89a30016) (w 0x189451e8e450382 0x251c63589450e96 0x91c309834f1276 0xc43f242479266)))) (q (q (q (w 0x2d2c47b829f002a 0x1b4c12e82c91f5e 0x436c1f583ef16a6 0x235447f8fa119ea) (w 0x2444489887512aa 0x175c5b7877f122e 0x252c123892f0796 0x24fc31281691366)) (q (w 0x31ac35683150d3e 0x24ec7858f57128e 0x5a61a78941150a 0x176c11183f11eed) (w 0x414c2d78ff68bb7 0x9cc45488b504c6 0x18040bb8ba30792 0x8dc0318bc7172a))) (q (q (w 0x2bc211bc581025e 0x90c71c86190162 0x41d482181b495e3 0x352c5788afd00f6) (w 0x148469b835515ba 0x184c1218237123e 0x42f449785db1266 0x31ac4a28169124e)) (q (w 0x3d5c4a3869f062a 0x24fc1a7893b1e16 0x28927abca851282 0x17f42fd825d094e) (w 0x2e8c40183ed07e6 0xc4c7b68b951312 0x4a42c0852d00c6 0x2c8a5d1c7450d32)))))))) (q (q (q (q (q (q (w 0x193c801890708f2 0x1ee432d824f19fa 0xc645b649078a3e 0x3c44408b6d83de) (q (w 0x2624777809b00a2 0x241c2f789950c7e 0x2e8c48f824f0cb6 0x2714239834f0e8a) (w 0x24cc09487b90a3e 0x29ec49389411c2a 0x1b54351908e9747 0x39563dc851f1caa))) (q (q (w 0x261436590271fa5 0x14cc1df877b0eae 0x21b435b8a6b12ea 0xc4c5fc8b6f10d6) (w 0x193c48f82af0562 0x250477887b91dca 0x175c65f83cb0d32 0x39544a28ba3125e)) (q (w 0x3d5c4e28a85127e 0x7c44a1834f1a5a 0x3c44fd886c997f 0xfa46d9841f082e) (w 0x29bc4ac8289009a 0x265473a8a8f18f6 0x14b41a78393197e 0x1d3c4e283311282)))) (q (q (q (w 0x24bc2eb83cb0a3e 0x3d5c72a89451746 0x34b45428943127e 0xd3c09487fe997f) (w 0x26d465f47ff9282 0x2e8c31287ff124e 0x34b47ab8e55128a 0x26f265fc943127e)) (q (w 0x42a43ab8f510b02 0x24cc6608f8b124e 0x2e8c49783cb197e 0x39544a28ef10cc2) (w 0x14b4542893f0f72 0x250c6968f571282 0x39e403b8a8e9747 0x18944d983931606))) (q (q (w 0xf246c3863a9607 0x262440183ed07e6 0x18c7b68b95178a 0x1bc25e2c1290b02) (w 0x259c4ba88ff1d52 0x21ac436887112d6 0x17f427b496b8b02 0x302441e880300aa)) (q (w 0x329c68985ab0792 0xd745e2896b165e 0x160418a869f138a 0x151452b4bc58252) (w 0x1a7c4b389750cda 0x1c3c7ff856f0d5a 0x271487b8bc50e1a 0x43de2c083150d3e))))) (q (q (q (w 0x109c6538d9105d9 0xc5434f835d0cc2 0x74a176c0630d5a 0x12f47ed8d110a8a) (q (w 0x251410f8afd1142 0xd3c4ba877905da 0x1ab434f89c50662 0x90c2028613128e) (w 0xeec664469f9266 0x2cbc6538d9119ea 0xd3c34f886d11f6 0x251c18a89c506ba))) (q (q (w 0xbb41dd8b2e86bb 0x109e03189c5084e 0x38e43a082af0d89 0x251410f8afd1142) (w 0x123c28985e3084e 0x251c198834f06ba 0x24cc12184050c26 0x22846f68af086bb)) (q (w 0x2b74290840515fa 0x2b7612186131a6e 0x352c56e81b500f5 0x101430985211a6e) (w 0x3b5c3a045218486 0xed425e85130bc6 0x87c57e88a11642 0xd7438687451de2)))) (q (q (q (w 0x10141218521123e 0x160487b89330c26 0xd3c3128b03124e 0x11cc5428941127e) (w 0x251c7ab89c50662 0x24bc2eb868e9607 0x2e8c4a386ad1606 0x34b45428f57138a)) (q (w 0x3202696c943069e 0x32062ca824d1c62 0xd3c1f88b5d188d 0x311e03486a10846) (w 0x23c44c387510d4d 0x12541ad86db1646 0x24cc4f98c950bc2 0x249c1cb8e6b188e))) (q (q (w 0x119470c89491902 0x250c3dc860b1a5a 0x26c41e64c479276 0x363487149b19292) (w 0x1dec35b87570e1a 0x29ac4ba8d1103fa 0x1b9c435886d12de 0x3b2c034858c8dcf)) (q (w 0x2fe448f8ef7124e 0x24bc1e585d70dce 0x108c1a7893b188e 0x1ee43058d2d0d42) (w 0x492623c9431362 0x496350834f16ba 0x43bc21785e31e51 0x1d345ec87a30a32)))))) (q (q (q (q (w 0x3c525ecc7b90c16 0x3c5c88590030daa 0x247c078824f1c02 0xfa45ae812511ba) (q (w 0x163470a893317b2 0x1ff44938e6b00d2 0x26c462389c513da 0x108c232834f0f72) (w 0x311e4a1860b1a5a 0x25148018c3f14d1 0xd241338c130232 0x2a248338259069a))) (q (q (w 0x56c6df8f47085a 0x5242ca8a3d1b9e 0x2524356860b069e 0x52612789471c32) (w 0x5244938e6b176d 0xd3c1f88b7d123e 0x25244a3831508ca 0x11ac47e4b7d9c32)) (q (w 0x10cc0338ca909fa 0x16540a48f93123e 0xc54350842308ca 0x52670c8949128e) (w 0x2d3413982751aed 0x40ac415887f1852 0xe5c7358171210a 0x2df44998149124e)))) (q (q (q (w 0x108c232834f1276 0xc542a98d2d0d42 0x250c70c89490d5a 0x40da5becc47128e) (w 0x21bc5b48805198e 0x13dc0c34b6990da 0x16ac6898b2f0792 0x38e25b4c31516d2)) (q (w 0x5846de84df19de 0x93c5b48933080a 0x31a448f80f109ce 0x249c735868502e2) (w 0x2df419889c513da 0xd3c70c89490d5a 0x1a8421184651286 0x311c4a385531a5a))) (q (q (w 0xfa477689268aa7 0x25243db8fed0b2a 0x34b42328943069e 0x154c6238947062a) (w 0x1b2450989329fdb 0x1a3c2ca8e53043a 0x1ab42eb8927123e 0x24ec7f68b3b218a)) (q (w 0x250c3058d2d069e 0x154c4978c47128e 0x3e7416a89489fdb 0x27b449390a91676) (w 0x154c4978fed138a 0xd3c6238947062a 0x311e69684651286 0x259c197865f0849))))) (q (q (q (q (w 0x21ac436896f1eb6 0xc8c0c8465f8afe 0x1c1c16d888103de 0x247c18283b50cb6) (w 0x197c713841b082e 0x11cc542834f1656 0x28f412687b91e16 0xda470486d50e96)) (q (w 0x15fc09d8cbb128a 0x24ec4a0852d07e2 0x332c1d188a29657 0x304442a88ad0ba6) (w 0x104438386ab1a22 0x1a842118305061a 0x4ec1f8857f0a5a 0x34cc17e8ec4861b))) (q (q (w 0x1c8c3b484090322 0x250c3dc8e050f4a 0x3e9c45a44098daa 0x265431f88a31ade) (w 0x196c18684090bde 0x38245958227123e 0x32ec4a283690daa 0xd3c0f883f10276)) (q (w 0x25042bf852d150a 0x311c785893b1a5a 0x2cae51e89430f72 0x255439c835f1179) (w 0x251445487231c0a 0x400c7cd8ae10db6 0x3fe41ee891f0b76 0x24cc3098ed1048a)))) (q (q (q (w 0xd3c1268a3d1656 0x25042bf852d0d42 0x1ee449d8d2d188e 0x2e548794b2b9286) (w 0x249c706812f0b0e 0x250c1a787b91656 0x311c4a0857f08ca 0xcba595c93b1a5a)) (q (w 0xf2442d8af91fd2 0x4144314890311f6 0x414635683150d42 0x26415a83ad14a1) (w 0x7bc6b781e905be 0xed41e483bb107e 0x210c7da483f947a 0x35bc4ca4843862a))) (q (q (w 0x123442183b5107e 0x4ec4af905109ce 0x170c2e985bb07e2 0x2514296857f21ca) (w 0x28f4127834f18d6 0x2d417780d692bf 0x313c15786e11e0e 0x43430c8c3b12a6)) (q (w 0x28f44af89330c26 0x14b487285bb08ca 0x93c1a78c6b128a 0x2a143568c93123e) (w 0x31ae4a0857f0846 0x249c0348c671de5 0x43942e985c318d6 0x2cac35489470d5a))))))) (q (q (q (q (q (w 0x11944a1893b1e16 0x14b454286a10846 0x34b462389410afe 0x25141358c729657) (q (w 0x2a3c702825914de 0xabc1ad83a91fd6 0x28f41c986a10c9e 0x2a3c794890a9fd7) (w 0x146458585e3085e 0x11941c98feb132a 0x3fae70a87b90662 0x344c48f8d891af9))) (q (q (w 0x196c02f8faf208e 0x277c4178b8f10e6 0x200c40387dd09c6 0x1a40948cbd1a9a) (w 0x24cc7f589270b3e 0x11941a787b91c2a 0x15fc54286a10846 0x106a417c9c51282)) (q (w 0x40ac5978d131f0a 0x3304842893310da 0x271435084230726 0x24ca18ac6ad062a) (w 0x139c32a8b690c26 0x249c2cf8c6909c6 0x170c48f824f062a 0x439464985bb0ba6)))) (q (q (q (w 0x271441789470d5a 0x11944a1834f1656 0x14b454286a10846 0x34b462389410afe) (w 0x1c1c74287a09657 0xda436a87b91c12 0x25144a3886d0e96 0x43945b987570d56)) (q (w 0x175c5888c111f36 0x15fc595892f0796 0x311c4a08a850a5a 0x250c1a78d2d0846) (w 0x38642ad8e889a5b 0x3cfa2adcd2d1286 0x21ac4c38f3f8d96 0xc4c1f884130ae6))) (q (q (w 0x3bdc01a891f1266 0x37d410b874d069e 0x1d1c13a86610d32 0x182c2c98d0f128a) (w 0x261c47185d49beb 0xfc46cd857310ae 0x9d433086990e9a 0x20a479f8ec29b37)) (q (w 0xc4c46182a50866 0x24cc714891f00c6 0x1d1c6fa89271b36 0xf2c4a2869904ea) (w 0x25fc4d88d0f1276 0x34b43d5834f0a3e 0x24bc4a185930c16 0x168c3db455b8ab6))))) (q (q (q (w 0x156c4a38e890f5e 0x164e69689430b26 0x45c78e83e706b1 0x1e9439187390ed2) (q (w 0x251436a8e050d92 0x96456a82a504ea 0xfc42098ab910de 0x1dac350834f03e2) (w 0x24fc03385951276 0x247c11883130b26 0x320449783cb1dee 0x26c469687ab0c16))) (q (q (w 0x39c46d84c819286 0x3204499814f14fa 0x34b43d5859517ee 0x26c43b5860b0e9a) (w 0x1cd4645476b9286 0x2e3c36a8e05169a 0x9ac13a8807128a 0x108c11189711e46)) (q (w 0x261c0af422380d2 0xd6c80180090db6 0x24cc64a8833200a 0x1a4741892f0446) (w 0x1dac49383971cd6 0x34b43d5834f1276 0x24fc211860b0e9a 0x1dae4a189b10b26)))) (q (q (q (w 0x3d44158b63184d 0x1dc446e8afb0f8a 0x1a8421187730776 0x1dba3b9c66100d2) (w 0x259c6738ac70a62 0x21bc1318a6b13be 0x104c55c886b10da 0x198448f83130ee6)) (q (w 0x108c30589451e2e 0x1a42c682b70d42 0x125278bc9b1069e 0x15e422a90031e52) (w 0x261c877842f1892 0xda436a8e051c12 0x16345ec83e91e2e 0x193c4938e6b00d2))) (q (q (w 0x26c43b589c513da 0x1d3469687ab069e 0x164c49f89430c16 0x27b42ca8b2c9363) (w 0x2b43c589270562 0x134c8738ad3128a 0x754769892f0dc6 0x3a245138e190ec2)) (q (w 0x182c2c9893f1362 0x34b43d589430e9a 0x1ae412e87da8e9b 0x21ac438896f065e) (w 0xf2c18980870826 0x11c69848718bae 0x12dc2588f2b01a2 0x1e450c85ed132a)))))) (q (q (q (q (w 0x21c448f82511dca 0x24bc1f8813b043a 0x26cc01a8a7b1266 0x11cc542834f0c4a) (q (w 0x3c2c49d89410a5a 0x3cea01ac93f0a3e 0x1a648268f6b087e 0x1a8c6804f6b8b02) (w 0x3ff47b54d018a3e 0x400c3658c911266 0x247c4718cfd0cf6 0x10cc1b58bc110ae))) (q (q (w 0x1a64330904d04ea 0x2a141a78d01128a 0x1604097893f1e16 0x249c85e892f1c1a) (w 0x340601a893b1282 0x1ae41e4825d0591 0x1fa41fa8e8d011a 0x2ecc6788f6d10b6)) (q (w 0x200445a8f25198e 0x3d2424b89331ffa 0x17bc4ca86131d4e 0x16044978e0d1a02) (w 0xd4493812f217a 0x24ec5428941069e 0x16ec64440359e16 0x382439a86591eb6)))) (q (q (q (w 0x1d2c1b486d51c0a 0xfc409d8cbb128a 0x15fc211852d069e 0x268c0d88af687e3) (w 0x381430890ef0012 0x3e6c36d8945130e 0x3b447fc85bb2006 0x9342bf83f11266)) (q (w 0x1c743b74a3d947a 0x216c4ef89671012 0x4ec45188b5115a 0xd3c2f786131266) (w 0x104a309c57f0a5a 0x1c1c1828d331e42 0x1da41f4877d0d56 0x245470487a50eae))) (q (q (w 0xda436a8e0510ea 0x151c4a288a914ba 0xd3c1e585d71f36 0x15fc211852d150a) (w 0xea470245479282 0x161c4a280f11bfa 0x249c1cb8ba71de6 0x184c2a3892f147a)) (q (w 0xd3c49d8f0b006a 0x2a144a087ab1286 0x24ee696874d0b62 0x1a06340828d0309) (w 0x107c64385550cf1 0x11f440e8a6b13be 0x4740bd886b10da 0x1b2c1f48a6f0826))))) (q (q (q (q (w 0x1e7c3d1908b0512 0x21c34087e11b66 0xabc15b891f0626 0x37cc3278ee50ca6) (w 0xcc429687ab069e 0x3bc428f874f138a 0x251433086991282 0x330449983931caa)) (q (w 0x24bc2eb83cb1276 0x250c69685b114f6 0x104a660c74d150a 0x3c4182854f137e) (w 0x1e746d9841f0e0e 0xa2402686c107d2 0x31ec537890b12b2 0x33044ca8e75151e))) (q (q (w 0x29ec49783cb0bae 0xd3c31289b30726 0x25042968a850f56 0x147c3a789c50662) (w 0x1d342d8893f1caa 0x147e4a1893b1a5a 0x28941dd83ed0825 0x17f42fd8ce710e6)) (q (w 0x262413888030fba 0x18c1898bc11eda 0x193c48382b7123e 0x27142398a85069e) (w 0x39544a286991de2 0x385449981290b02 0x2db473046999282 0x3c448f824f0136)))) (q (q (q (w 0x3bbc2f1805100c6 0x1a642f789951312 0xd3c70a89330252 0x250472a8ef1138a) (w 0x744047877c9cab 0x1d5c1508cf11d8e 0x48c405881b122a 0x2ebc4548a5d1f16)) (q (w 0xf2c2eb8c331266 0x395449790a90ffe 0x24fc28f89270b02 0x2a143d58943069e) (w 0x25042968d2d0b62 0x24fe49d89c50e9a 0x2d541f487251ee9 0xc1416582cd0826))) (q (q (w 0x326443a901b1aae 0x26544a288a90daa 0x175c2a38f9b15c2 0xe4c7f5892f0796) (w 0xcc42968a85069e 0xcc64a0857f138a 0x2e3c02f8fab2029 0x200c4038d2913be)) (q (w 0x24cc0948cbd1a9a 0x249c034858d1c2a 0x108c350857f0662 0x24ec4e2893f08ca) (w 0x1d344a08a850b62 0x250c1a78d2d0f56 0x0 0x0))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2749050 : (runProg 6 (evenMask 217) (s2749050,get4 s2749050 0) p2749050).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Zla:= m.pairC 16 0 59 0 (by decide)
  have Zma:= m.pairC 16 1 59 0 (by decide)
  have Zna:= m.pairC 31 0 59 0 (by decide)
  have Zoa:= m.pairC 32 0 59 0 (by decide)
  have Zpa:= m.pairC 32 1 59 0 (by decide)
  have Zqa:= m.pairC 49 0 59 0 (by decide)
  have Zra:= m.pairC 52 0 59 0 (by decide)
  have Zsa:= m.pairC 52 1 59 0 (by decide)
  have Zta:= m.upC 57 0 [56,49,41] (by decide)
  have Zua:= m.lowC 0 0 [1,2,4,8,16,32] (by decide)
  have Zva:= m.bitC 11 0 (by decide)
  have Zwa:= m.lowC 14 0 [12,10,6,30,46] (by decide)
  have Zxa:= m.upC 30 1 [26,22,14] (by decide)
  have Zya:= m.lowC 46 0 [44,42,38,62,14] (by decide)
  have Zza:= m.lowC 3 1 [2,7,11,19,35] (by decide)
  have ZAa:= m.bitC 35 2 (by decide)
  have ZBa:= m.upC 18 1 [22,26,50] (by decide)
  have ZCa:= m.lowC 35 1 [34,33,43,51,3] (by decide)
  have ZDa:= m.upC 50 1 [51,48,34] (by decide)
  have ZEa:= m.upC 9 0 [11,1,41] (by decide)
  have ZFa:= m.bitC 55 4 (by decide)
  have ZGa:= m.upC 22 1 [20,6,54] (by decide)
  have ZHa:= m.lowC 39 0 [38,37,35,47,55] (by decide)
  have ZIa:= m.lowC 55 1 [54,53,51,63,39] (by decide)
  have ZJa:= m.upC 11 1 [10,3,43] (by decide)
  have ZKa:= m.lowC 26 1 [24,30,18,10,58] (by decide)
  have ZLa:= m.upC 43 0 [42,41,11] (by decide)
  have ZMa:= m.upC 61 1 [60,53,45] (by decide)
  have ZNa:= m.upC 1 1 [0,3,33] (by decide)
  have ZOa:= m.bitC 14 2 (by decide)
  have ZPa:= m.upC 15 0 [14,11,7] (by decide)
  have ZQa:= m.upC 33 0 [35,37,41] (by decide)
  have ZRa:= m.upC 46 1 [38,62,14] (by decide)
  have ZSa:= m.upC 5 1 [1,13,37] (by decide)
  have ZTa:= m.bitC 41 1 (by decide)
  have ZUa:= m.lowC 19 0 [18,17,23,3,51] (by decide)
  have ZVa:= m.upC 37 0 [36,33,45] (by decide)
  have ZWa:= m.upC 51 0 [49,35,19] (by decide)
  have ZXa:= m.upC 10 0 [11,8,26] (by decide)
  have ZYa:= m.pairC 11 0 13 0 (by decide)
  have ZZa:= m.lowC 23 1 [22,19,31,7,55] (by decide)
  have Zab:= m.upC 39 1 [35,47,7] (by decide)
  have Zbb:= m.lowC 56 0 [57,58,60,48,40,24] (by decide)
  have Zcb:= m.upC 12 0 [13,14,8] (by decide)
  have Zdb:= m.upC 28 0 [30,20,60] (by decide)
  have Zeb:= m.lowC 43 1 [41,47,35,59,11] (by decide)
  have Zfb:= m.lowC 62 1 [63,60,58,54,30] (by decide)
  have Zgb:= m.upC 2 1 [3,0,34] (by decide)
  have Zhb:= m.bitC 21 2 (by decide)
  have Zib:= m.upC 15 1 [14,13,7] (by decide)
  have Zjb:= m.upC 34 0 [42,50,2] (by decide)
  have Zkb:= m.upC 47 1 [46,45,15] (by decide)
  have Zlb:= m.upC 7 0 [5,3,23] (by decide)
  have Zmb:= m.bitC 46 4 (by decide)
  have Znb:= m.upC 21 0 [20,17,29] (by decide)
  have Zob:= m.upC 38 0 [39,36,46] (by decide)
  have Zpb:= m.upC 53 1 [55,37,21] (by decide)
  have Zqb:= m.lowC 10 0 [11,8,2,26,42] (by decide)
  have Zrb:= m.pairC 42 0 59 0 (by decide)
  have Zsb:= m.lowC 25 0 [24,27,29,9,57] (by decide)
  have Ztb:= m.upC 41 0 [43,45,9] (by decide)
  have Zub:= m.lowC 56 1 [57,58,60,48,40,24] (by decide)
  have Zvb:= m.sepC 13 (by decide)
  have Zwb:= m.upC 29 0 [31,25,21] (by decide)
  have Zxb:= m.upC 45 0 [44,47,13] (by decide)
  have Zyb:= m.conC 0 (by decide)
  have Zzb:= m.upC 3 0 [1,19,35] (by decide)
  have ZAb:= m.bitC 29 3 (by decide)
  have ZBb:= m.upC 17 0 [19,25,49] (by decide)
  have ZCb:= m.lowC 34 1 [35,32,42,50,2] (by decide)
  have ZDb:= m.upC 48 0 [49,50,56] (by decide)
  have ZEb:= m.upC 8 0 [10,0,40] (by decide)
  have ZFb:= m.bitC 50 2 (by decide)
  have ZGb:= m.upC 22 0 [23,20,18] (by decide)
  have ZHb:= m.lowC 38 1 [39,34,46,54,6] (by decide)
  have ZIb:= m.upC 54 1 [50,62,22] (by decide)
  have ZJb:= m.upC 10 1 [14,26,42] (by decide)
  have ZKb:= m.upC 26 0 [30,18,10] (by decide)
  have ZLb:= m.lowC 42 0 [43,46,34,58,10] (by decide)
  have ZMb:= m.upC 60 1 [61,62,56] (by decide)
  have ZNb:= m.upC 13 1 [15,9,5] (by decide)
  have ZOb:= m.upC 29 1 [25,13,61] (by decide)
  have ZPb:= m.upC 45 1 [47,37,61] (by decide)
  have ZQb:= m.conC 6 (by decide)
  have ZRb:= m.lowC 0 1 [1,2,4,8,16,32] (by decide)
  have ZSb:= m.bitC 11 4 (by decide)
  have ZTb:= m.upC 14 1 [12,10,30] (by decide)
  have ZUb:= m.lowC 30 1 [31,28,26,22,14] (by decide)
  have ZVb:= m.upC 46 1 [47,42,38] (by decide)
  have ZWb:= m.upC 5 0 [7,13,21] (by decide)
  have ZXb:= m.bitC 36 0 (by decide)
  have ZYb:= m.lowC 18 1 [19,16,22,2,50] (by decide)
  have ZZb:= m.upC 36 0 [37,44] (by decide)
  have Zac:= m.lowC 50 1 [51,48,54,58,34] (by decide)
  have Zbc:= m.upC 9 0 [1,25,41] (by decide)
  have Zcc:= m.bitC 56 5 (by decide)
  have Zdc:= m.upC 23 0 [22,19,7] (by decide)
  have Zec:= m.upC 39 1 [38,35,55] (by decide)
  have Zfc:= m.lowC 55 1 [54,51,63,39,23] (by decide)
  have Zgc:= m.upC 11 1 [9,3,27] (by decide)
  have Zhc:= m.upC 27 0 [26,31,19] (by decide)
  have Zic:= m.upC 43 0 [41,47,35] (by decide)
  have Zjc:= m.lowC 61 1 [60,63,57,53,45] (by decide)
  have Zkc:= m.upC 1 1 [0,17,33] (by decide)
  have Zlc:= m.bitC 19 0 (by decide)
  have Zmc:= m.upC 15 0 [14,7,47] (by decide)
  have Znc:= m.upC 33 0 [41,49,1] (by decide)
  have Zoc:= m.upC 47 0 [46,39,15] (by decide)
  have Zpc:= m.upC 6 0 [7,14,22] (by decide)
  have Zqc:= m.bitC 41 5 (by decide)
  have Zrc:= m.upC 20 0 [21,22] (by decide)
  have Zsc:= m.upC 37 0 [36,53,5] (by decide)
  have Ztc:= m.lowC 51 1 [49,55,59,35,19] (by decide)
  have Zuc:= m.upC 10 0 [11,14,42] (by decide)
  have Zvc:= m.pairC 13 0 14 0 (by decide)
  have Zwc:= m.upC 24 0 [25,28,56] (by decide)
  have Zxc:= m.lowC 39 1 [38,37,47,55,7] (by decide)
  have Zyc:= m.upC 56 1 [57,40] (by decide)
  have Zzc:= m.lowC 12 0 [13,14,8,4,28] (by decide)
  have ZAc:= m.upC 28 1 [29,20,60] (by decide)
  have ZBc:= m.upC 44 0 [46,40,36] (by decide)
  have ZCc:= m.lowC 62 1 [60,58,54,46,30] (by decide)
  have ZDc:= m.upC 2 1 [0,10,18] (by decide)
  have ZEc:= m.bitC 25 1 (by decide)
  have ZFc:= m.upC 15 1 [14,7,47] (by decide)
  have ZGc:= m.upC 34 1 [35,38,42] (by decide)
  have ZHc:= m.upC 47 1 [46,63,15] (by decide)
  have ZIc:= m.lowC 7 0 [6,3,15,23,39] (by decide)
  have ZJc:= m.bitC 47 2 (by decide)
  have ZKc:= m.lowC 21 0 [23,17,29,5,53] (by decide)
  have ZLc:= m.upC 38 0 [36,34,54] (by decide)
  have ZMc:= m.lowC 53 1 [52,49,61,37,21] (by decide)
  have ZNc:= m.upC 10 1 [11,8,42] (by decide)
  have ZOc:= m.pairC 59 0 61 0 (by decide)
  have ZPc:= m.upC 25 1 [24,27,17] (by decide)
  have ZQc:= m.lowC 41 0 [40,43,45,33,9] (by decide)
  have ZRc:= m.upC 58 0 [56,42,26] (by decide)
  have ZSc:= m.upC 13 0 [15,9,29] (by decide)
  have ZTc:= m.upC 29 0 [31,21,61] (by decide)
  have ZUc:= m.upC 45 0 [47,41,37] (by decide)
  have ZVc:= m.conC 2 (by decide)
  have ZWc:= m.upC 3 0 [11,19,35] (by decide)
  have ZXc:= m.bitC 30 5 (by decide)
  have ZYc:= m.lowC 17 1 [16,19,21,1,49] (by decide)
  have ZZc:= m.lowC 35 0 [34,33,39,43,51] (by decide)
  have Zad:= m.upC 49 0 [51,53,17] (by decide)
  have Zbd:= m.upC 8 1 [9,0,40] (by decide)
  have Zcd:= m.bitC 53 0 (by decide)
  have Zdd:= m.upC 22 0 [20,18,30] (by decide)
  have Zed:= m.upC 39 0 [38,35,7] (by decide)
  have Zfd:= m.upC 55 0 [54,53,23] (by decide)
  have Zgd:= m.sepC 11 (by decide)
  have Zhd:= m.lowC 26 0 [27,24,18,10,58] (by decide)
  have Zid:= m.upC 42 1 [40,46,34] (by decide)
  have Zjd:= m.upC 60 1 [62,56,28] (by decide)
  have Zkd:= m.lowC 13 1 [12,15,9,29,45] (by decide)
  have Zld:= m.sepC 30 (by decide)
  have Zmd:= m.lowC 45 1 [44,47,41,37,61] (by decide)
  have Znd:= m.bitC 5 2 (by decide)
  have Zod:= m.upC 1 0 [0,3,17] (by decide)
  have Zpd:= m.bitC 12 4 (by decide)
  have Zqd:= m.lowC 14 1 [15,12,6,30,46] (by decide)
  have Zrd:= m.upC 31 0 [29,23,15] (by decide)
  have Zsd:= m.upC 46 1 [47,38,14] (by decide)
  have Ztd:= m.lowC 5 0 [4,1,13,21,37] (by decide)
  have Zud:= m.bitC 36 4 (by decide)
  have Zvd:= m.upC 19 0 [18,23,3] (by decide)
  have Zwd:= m.upC 36 1 [37,44] (by decide)
  have Zxd:= m.lowC 50 1 [48,54,58,34,18] (by decide)
  have Zyd:= m.upC 9 1 [8,13,25] (by decide)
  have Zzd:= m.bitC 61 2 (by decide)
  have ZAd:= m.upC 23 0 [21,19,55] (by decide)
  have ZBd:= m.upC 39 1 [38,55,7] (by decide)
  have ZCd:= m.upC 56 0 [58,40] (by decide)
  have ZDd:= m.upC 11 1 [3,27,43] (by decide)
  have ZEd:= m.upC 27 0 [31,19,11] (by decide)
  have ZFd:= m.lowC 43 0 [42,47,35,59,11] (by decide)
  have ZGd:= m.lowC 61 1 [60,57,53,45,29] (by decide)
  have ZHd:= m.upC 2 0 [3,0,18] (by decide)
  have ZId:= m.bitC 19 4 (by decide)
  have ZJd:= m.upC 15 0 [13,7,31] (by decide)
  have ZKd:= m.lowC 33 1 [32,37,41,49,1] (by decide)
  have ZLd:= m.upC 47 0 [45,39,15] (by decide)
  have ZMd:= m.upC 6 1 [7,14,22] (by decide)
  have ZNd:= m.bitC 42 3 (by decide)
  have ZOd:= m.upC 20 1 [21,28] (by decide)
  have ZPd:= m.upC 37 1 [36,33,45] (by decide)
  have ZQd:= m.upC 53 0 [55,49,21] (by decide)
  have ZRd:= m.upC 10 0 [8,14,26] (by decide)
  have ZSd:= m.pairC 14 0 47 0 (by decide)
  have ZTd:= m.upC 24 1 [25,26,56] (by decide)
  have ZUd:= m.upC 40 0 [41,56,8] (by decide)
  have ZVd:= m.upC 56 1 [58,40] (by decide)
  have ZWd:= m.upC 12 1 [13,14,8] (by decide)
  have ZXd:= m.upC 28 1 [20,12,60] (by decide)
  have ZYd:= m.upC 44 1 [45,46,36] (by decide)
  have ZZd:= m.upC 63 0 [61,47,31] (by decide)
  have Zae:= m.sepC 3 (by decide)
  have Zbe:= m.bitC 25 5 (by decide)
  have Zce:= m.upC 15 1 [11,7,47] (by decide)
  have Zde:= m.upC 34 1 [35,42,2] (by decide)
  have Zee:= m.upC 47 1 [39,63,15] (by decide)
  have Zfe:= m.lowC 7 1 [6,5,3,15,39] (by decide)
  have Zge:= m.bitC 49 0 (by decide)
  have Zhe:= m.upC 21 1 [20,17,29] (by decide)
  have Zie:= m.upC 38 1 [39,36,46] (by decide)
  have Zje:= m.lowC 54 0 [55,52,62,38,22] (by decide)
  have Zke:= m.upC 10 1 [11,2,26] (by decide)
  have Zle:= m.lowC 25 1 [24,27,29,17,9] (by decide)
  have Zme:= m.lowC 41 0 [43,45,33,57,9] (by decide)
  have Zne:= m.upC 58 1 [56,50,42] (by decide)
  have Zoe:= m.lowC 13 0 [15,9,5,29,45] (by decide)
  have Zpe:= m.upC 29 0 [25,13,61] (by decide)
  have Zqe:= m.upC 45 0 [47,61,13] (by decide)
  have Zre:= m.conC 4 (by decide)
  have Zse:= m.upC 3 1 [2,11,35] (by decide)
  have Zte:= m.bitC 31 3 (by decide)
  have Zue:= m.upC 18 0 [19,22,50] (by decide)
  have Zve:= m.lowC 35 0 [33,39,43,51,3] (by decide)
  have Zwe:= m.lowC 49 0 [48,51,57,33,17] (by decide)
  have Zxe:= m.sepC 9 (by decide)
  have Zye:= m.bitC 54 1 (by decide)
  have Zze:= m.upC 22 1 [23,20,30] (by decide)
  have ZAe:= m.upC 39 0 [37,35,55] (by decide)
  have ZBe:= m.lowC 55 0 [53,51,63,39,23] (by decide)
  have ZCe:= m.lowC 11 0 [10,9,3,27,43] (by decide)
  have ZDe:= m.upC 26 1 [27,18,10] (by decide)
  have ZEe:= m.lowC 42 1 [43,40,46,34,10] (by decide)
  have ZFe:= m.upC 61 0 [63,53,29] (by decide)
  have ZGe:= m.sepC 14 (by decide)
  have ZHe:= m.upC 30 0 [31,26,14] (by decide)
  have ZIe:= m.upC 46 0 [47,44,42] (by decide)
  have ZJe:= m.bitC 7 0 (by decide)
  have ZKe:= m.upC 1 0 [0,9,33] (by decide)
  have ZLe:= m.bitC 13 4 (by decide)
  have ZMe:= m.upC 15 0 [14,13,11] (by decide)
  have ZNe:= m.lowC 31 0 [30,29,23,15,63] (by decide)
  have ZOe:= m.upC 46 1 [44,62,14] (by decide)
  have ZPe:= m.upC 5 1 [7,13,21] (by decide)
  have ZQe:= m.bitC 39 2 (by decide)
  have ZRe:= m.upC 19 0 [17,27,3] (by decide)
  have ZSe:= m.upC 37 0 [36,39,33] (by decide)
  have ZTe:= m.upC 51 0 [50,49,19] (by decide)
  have ZUe:= m.upC 9 1 [13,1,25] (by decide)
  have ZVe:= m.pairC 7 0 13 0 (by decide)
  have ZWe:= m.upC 23 1 [22,7,55] (by decide)
  have ZXe:= m.upC 39 1 [37,47,55] (by decide)
  have ZYe:= m.upC 56 0 [60,24] (by decide)
  have ZZe:= m.lowC 11 1 [10,9,3,27,43] (by decide)
  have Zaf:= m.lowC 27 1 [25,31,19,11,59] (by decide)
  have Zbf:= m.upC 43 1 [47,35,11] (by decide)
  have Zcf:= m.upC 62 1 [63,54,30] (by decide)
  have Zdf:= m.upC 2 0 [0,18,34] (by decide)
  have Zef:= m.bitC 20 2 (by decide)
  have Zff:= m.upC 15 0 [11,7,47] (by decide)
  have Zgf:= m.upC 34 0 [35,42,50] (by decide)
  have Zhf:= m.lowC 47 0 [46,45,39,63,15] (by decide)
  have Zif:= m.upC 6 1 [14,22,38] (by decide)
  have Zjf:= m.bitC 44 0 (by decide)
  have Zkf:= m.upC 21 0 [20,23,17] (by decide)
  have Zlf:= m.upC 37 1 [36,53,5] (by decide)
  have Zmf:= m.upC 53 0 [49,61,21] (by decide)
  have Znf:= m.upC 10 0 [14,2,42] (by decide)
  have Zof:= m.pairC 26 0 47 0 (by decide)
  have Zpf:= m.upC 24 1 [26,8,56] (by decide)
  have Zqf:= m.upC 40 1 [42,56,8] (by decide)
  have Zrf:= m.upC 56 1 [60,24] (by decide)
  have Zsf:= m.upC 12 1 [13,28,44] (by decide)
  have Ztf:= m.upC 29 0 [28,31,13] (by decide)
  have Zuf:= m.lowC 44 1 [45,46,40,60,12] (by decide)
  have Zvf:= m.upC 63 1 [62,55,47] (by decide)
  have Zwf:= m.upC 3 0 [2,19,35] (by decide)
  have Zxf:= m.bitC 26 4 (by decide)
  have Zyf:= m.sepC 17 (by decide)
  have Zzf:= m.upC 34 1 [38,50,2] (by decide)
  have ZAf:= m.lowC 47 1 [46,45,39,63,15] (by decide)
  have ZBf:= m.lowC 7 1 [5,3,15,23,39] (by decide)
  have ZCf:= m.bitC 49 4 (by decide)
  have ZDf:= m.upC 21 1 [20,29,53] (by decide)
  have ZEf:= m.upC 38 1 [36,34,6] (by decide)
  have ZFf:= m.upC 54 1 [55,50,22] (by decide)
  have ZGf:= m.upC 10 1 [8,14,42] (by decide)
  have ZHf:= m.lowC 25 1 [24,29,17,9,57] (by decide)
  have ZIf:= m.lowC 42 0 [43,40,46,34,58] (by decide)
  have ZJf:= m.upC 60 0 [61,56,44] (by decide)
  have ZKf:= m.upC 13 1 [12,9,45] (by decide)
  have ZLf:= m.upC 29 1 [28,25,61] (by decide)
  have ZMf:= m.lowC 45 0 [44,47,37,61,13] (by decide)
  have ZNf:= m.conC 8 (by decide)
  have ZOf:= m.upC 3 1 [7,11,35] (by decide)
  have ZPf:= m.bitC 34 2 (by decide)
  have ZQf:= m.upC 18 0 [22,26,50] (by decide)
  have ZRf:= m.upC 35 1 [43,51,3] (by decide)
  have ZSf:= m.lowC 50 0 [51,48,54,58,34] (by decide)
  have ZTf:= m.upC 9 0 [8,25,41] (by decide)
  have ZUf:= m.bitC 55 0 (by decide)
  have ZVf:= m.upC 22 1 [20,18,6] (by decide)
  have ZWf:= m.upC 39 0 [35,47,55] (by decide)
  have ZXf:= m.upC 55 1 [54,51,23] (by decide)
  have ZYf:= m.upC 11 1 [10,9,43] (by decide)
  have ZZf:= m.lowC 26 1 [27,24,30,18,58] (by decide)
  have Zag:= m.lowC 42 1 [40,46,34,58,10] (by decide)
  have Zbg:= m.lowC 61 0 [60,63,57,53,29] (by decide)
  have Zcg:= m.upC 14 0 [10,30,46] (by decide)
  have Zdg:= m.lowC 30 0 [28,26,22,14,62] (by decide)
  have Zeg:= m.upC 46 0 [47,38,14] (by decide)
  have Zfg:= m.bitC 9 0 (by decide)
  have Zgg:= m.upC 0 1 [1,2] (by decide)
  have Zhg:= m.bitC 11 1 (by decide)
  have Zig:= m.upC 14 1 [15,12,10] (by decide)
  have Zjg:= m.upC 30 1 [26,22,62] (by decide)
  have Zkg:= m.upC 46 1 [47,44,42] (by decide)
  have Zlg:= m.lowC 3 1 [1,7,11,19,35] (by decide)
  have Zmg:= m.bitC 35 3 (by decide)
  have Zng:= m.upC 18 1 [22,2,50] (by decide)
  have Zog:= m.lowC 35 1 [34,39,43,51,3] (by decide)
  have Zpg:= m.upC 50 1 [51,54,34] (by decide)
  have Zqg:= m.upC 9 0 [11,25,41] (by decide)
  have Zrg:= m.bitC 55 5 (by decide)
  have Zsg:= m.lowC 22 1 [23,18,30,6,54] (by decide)
  have Ztg:= m.lowC 39 0 [38,37,35,47,7] (by decide)
  have Zug:= m.lowC 55 1 [54,53,51,63,23] (by decide)
  have Zvg:= m.upC 11 1 [10,27,43] (by decide)
  have Zwg:= m.sepC 27 (by decide)
  have Zxg:= m.upC 43 0 [42,47,35] (by decide)
  have Zyg:= m.upC 61 1 [63,53,45] (by decide)
  have Zzg:= m.upC 1 1 [0,5,17] (by decide)
  have ZAg:= m.bitC 14 5 (by decide)
  have ZBg:= m.upC 15 0 [14,11,31] (by decide)
  have ZCg:= m.upC 33 0 [35,41,49] (by decide)
  have ZDg:= m.lowC 46 1 [47,44,42,38,14] (by decide)
  have ZEg:= m.upC 5 1 [13,21,37] (by decide)
  have ZFg:= m.bitC 41 2 (by decide)
  have ZGg:= m.lowC 19 0 [18,17,27,3,51] (by decide)
  have ZHg:= m.upC 37 0 [36,33,53] (by decide)
  have ZIg:= m.upC 51 1 [50,55,35] (by decide)
  have ZJg:= m.upC 10 0 [11,8,42] (by decide)
  have ZKg:= m.pairC 11 0 14 0 (by decide)
  have ZLg:= m.lowC 23 1 [21,19,31,7,55] (by decide)
  have ZMg:= m.upC 39 1 [35,55,7] (by decide)
  have ZNg:= m.upC 56 1 [57,58] (by decide)
  have ZOg:= m.upC 12 0 [13,14,28] (by decide)
  have ZPg:= m.lowC 28 0 [29,30,24,12,60] (by decide)
  have ZQg:= m.sepC 44 (by decide)
  have ZRg:= m.lowC 62 1 [63,60,58,46,30] (by decide)
  have ZSg:= m.upC 2 1 [0,6,10] (by decide)
  have ZTg:= m.bitC 21 3 (by decide)
  have ZUg:= m.upC 15 1 [14,13,47] (by decide)
  have ZVg:= m.lowC 34 0 [35,32,38,42,2] (by decide)
  have ZWg:= m.upC 47 1 [46,43,39] (by decide)
  have ZXg:= m.upC 7 0 [3,15,39] (by decide)
  have ZYg:= m.bitC 46 5 (by decide)
  have ZZg:= m.upC 21 0 [20,17,53] (by decide)
  have Zah:= m.upC 38 0 [39,36,54] (by decide)
  have Zbh:= m.upC 53 1 [61,37,21] (by decide)
  have Zch:= m.lowC 10 0 [8,14,2,26,42] (by decide)
  have Zdh:= m.pairC 47 0 59 0 (by decide)
  have Zeh:= m.lowC 25 0 [24,27,17,9,57] (by decide)
  have Zfh:= m.upC 41 0 [43,33,9] (by decide)
  have Zgh:= m.upC 57 1 [56,61,25] (by decide)
  have Zhh:= m.upC 13 0 [12,15,45] (by decide)
  have Zih:= m.upC 29 0 [31,25,13] (by decide)
  have Zjh:= m.upC 45 0 [44,41,61] (by decide)
  have Zkh:= m.bitC 0 1 (by decide)
  have Zlh:= m.upC 3 0 [7,11,19] (by decide)
  have Zmh:= m.bitC 29 5 (by decide)
  have Znh:= m.upC 17 0 [19,1,49] (by decide)
  have Zoh:= m.lowC 34 1 [32,38,42,50,2] (by decide)
  have Zph:= m.lowC 48 1 [49,50,52,32,16] (by decide)
  have Zqh:= m.lowC 8 0 [9,10,12,24,40] (by decide)
  have Zrh:= m.bitC 50 3 (by decide)
  have Zsh:= m.upC 22 0 [23,20,30] (by decide)
  have Zth:= m.sepC 39 (by decide)
  have Zuh:= m.upC 54 1 [62,38,22] (by decide)
  have Zvh:= m.upC 10 1 [2,26,42] (by decide)
  have Zwh:= m.lowC 26 0 [27,24,30,18,10] (by decide)
  have Zxh:= m.lowC 42 0 [40,46,34,58,10] (by decide)
  have Zyh:= m.upC 60 1 [61,56,44] (by decide)
  have Zzh:= m.upC 13 1 [9,5,45] (by decide)
  have ZAh:= m.upC 29 1 [21,13,61] (by decide)
  have ZBh:= m.upC 45 1 [47,37,13] (by decide)
  have ZCh:= m.bitC 3 0 (by decide)
  have ZDh:= m.sepC 1 (by decide)
  have ZEh:= m.bitC 11 5 (by decide)
  have ZFh:= m.lowC 14 1 [15,12,10,6,30] (by decide)
  have ZGh:= m.upC 31 0 [30,29,15] (by decide)
  have ZHh:= m.upC 46 1 [47,42,62] (by decide)
  have ZIh:= m.upC 5 0 [7,13,37] (by decide)
  have ZJh:= m.bitC 36 1 (by decide)
  have ZKh:= m.upC 19 0 [18,17,23] (by decide)
  have ZLh:= m.upC 36 0 [38,44] (by decide)
  have ZMh:= m.lowC 50 1 [51,48,54,58,18] (by decide)
  have ZNh:= m.lowC 9 0 [8,11,13,1,25] (by decide)
  have ZOh:= m.bitC 60 4 (by decide)
  have ZPh:= m.upC 23 0 [22,19,55] (by decide)
  have ZQh:= m.upC 39 1 [38,35,7] (by decide)
  have ZRh:= m.lowC 55 1 [53,51,63,39,23] (by decide)
  have ZSh:= m.upC 11 1 [9,3,43] (by decide)
  have ZTh:= m.upC 27 0 [26,31,11] (by decide)
  have ZUh:= m.upC 43 0 [41,47,11] (by decide)
  have ZVh:= m.lowC 61 1 [60,63,57,53,29] (by decide)
  have ZWh:= m.lowC 1 1 [3,5,9,17,33] (by decide)
  have ZXh:= m.bitC 19 1 (by decide)
  have ZYh:= m.upC 15 0 [14,31,47] (by decide)
  have ZZh:= m.upC 33 1 [35,37,1] (by decide)
  have Zai:= m.upC 47 0 [45,43,39] (by decide)
  have Zbi:= m.upC 6 0 [7,14,38] (by decide)
  have Zci:= m.bitC 42 0 (by decide)
  have Zdi:= m.upC 20 0 [21,28] (by decide)
  have Zei:= m.upC 37 1 [36,39,33] (by decide)
  have Zfi:= m.sepC 53 (by decide)
  have Zgi:= m.upC 10 0 [11,2,26] (by decide)
  have Zhi:= m.pairC 13 0 26 0 (by decide)
  have Zii:= m.upC 24 0 [25,8,56] (by decide)
  have Zji:= m.sepC 40 (by decide)
  have Zki:= m.upC 56 1 [57,24] (by decide)
  have Zli:= m.lowC 12 0 [13,14,4,28,44] (by decide)
  have Zmi:= m.upC 28 1 [30,24,20] (by decide)
  have Zni:= m.upC 44 0 [46,36,60] (by decide)
  have Zoi:= m.sepC 63 (by decide)
  have Zpi:= m.upC 2 1 [0,10,34] (by decide)
  have Zqi:= m.bitC 25 2 (by decide)
  have Zri:= m.upC 15 1 [13,11,7] (by decide)
  have Zsi:= m.upC 34 1 [35,38,50] (by decide)
  have Zti:= m.upC 47 1 [45,43,39] (by decide)
  have Zui:= m.lowC 7 0 [5,3,15,23,39] (by decide)
  have Zvi:= m.bitC 47 3 (by decide)
  have Zwi:= m.upC 21 1 [20,23,17] (by decide)
  have Zxi:= m.upC 38 0 [36,34,6] (by decide)
  have Zyi:= m.sepC 54 (by decide)
  have Zzi:= m.upC 10 1 [11,14,2] (by decide)
  have ZAi:= m.upC 25 1 [27,29,17] (by decide)
  have ZBi:= m.lowC 41 0 [40,43,45,57,9] (by decide)
  have ZCi:= m.upC 58 1 [56,62,50] (by decide)
  have ZDi:= m.upC 13 0 [15,29,45] (by decide)
  have ZEi:= m.upC 29 0 [31,13,61] (by decide)
  have ZFi:= m.upC 45 0 [47,41,61] (by decide)
  have ZGi:= m.bitC 0 3 (by decide)
  have ZHi:= m.lowC 3 0 [2,1,7,11,35] (by decide)
  have ZIi:= m.bitC 31 0 (by decide)
  have ZJi:= m.sepC 18 (by decide)
  have ZKi:= m.lowC 35 0 [34,33,39,51,3] (by decide)
  have ZLi:= m.upC 49 0 [53,33,17] (by decide)
  have ZMi:= m.upC 8 1 [10,12,0] (by decide)
  have ZNi:= m.bitC 53 2 (by decide)
  have ZOi:= m.upC 22 0 [20,18,54] (by decide)
  have ZPi:= m.upC 39 0 [38,47,55] (by decide)
  have ZQi:= m.lowC 55 0 [54,53,51,63,39] (by decide)
  have ZRi:= m.upC 11 0 [10,15,3] (by decide)
  have ZSi:= m.lowC 26 0 [27,30,18,10,58] (by decide)
  have ZTi:= m.upC 42 1 [40,46,10] (by decide)
  have ZUi:= m.sepC 61 (by decide)
  have ZVi:= m.lowC 13 1 [12,15,5,29,45] (by decide)
  have ZWi:= m.upC 30 0 [31,28,26] (by decide)
  have ZXi:= m.lowC 45 1 [44,47,41,37,13] (by decide)
  have ZYi:= m.bitC 5 4 (by decide)
  have ZZi:= m.upC 1 0 [0,3,33] (by decide)
  have Zaj:= m.bitC 12 5 (by decide)
  have Zbj:= m.lowC 14 1 [15,10,6,30,46] (by decide)
  have Zcj:= m.lowC 31 0 [30,29,27,23,15] (by decide)
  have Zdj:= m.upC 46 1 [47,62,14] (by decide)
  have Zej:= m.upC 5 1 [7,1,13] (by decide)
  have Zfj:= m.bitC 36 5 (by decide)
  have Zgj:= m.upC 19 0 [18,23,51] (by decide)
  have Zhj:= m.upC 36 1 [38,44] (by decide)
  have Zij:= m.sepC 51 (by decide)
  have Zjj:= m.upC 9 1 [11,13,1] (by decide)
  have Zkj:= m.bitC 61 3 (by decide)
  have Zlj:= m.upC 23 0 [19,31,7] (by decide)
  have Zmj:= m.upC 39 1 [37,35,47] (by decide)
  have Znj:= m.upC 56 0 [58,24] (by decide)
  have Zoj:= m.lowC 11 1 [10,9,15,3,27] (by decide)
  have Zpj:= m.upC 27 1 [26,25,11] (by decide)
  have Zqj:= m.upC 43 1 [42,47,35] (by decide)
  have Zrj:= m.lowC 61 1 [63,57,53,45,29] (by decide)
  have Zsj:= m.upC 2 0 [3,0,34] (by decide)
  have Ztj:= m.bitC 19 5 (by decide)
  have Zuj:= m.upC 15 0 [13,7,47] (by decide)
  have Zvj:= m.sepC 34 (by decide)
  have Zwj:= m.lowC 47 0 [46,45,43,39,63] (by decide)
  have Zxj:= m.upC 6 1 [7,14,38] (by decide)
  have Zyj:= m.bitC 42 4 (by decide)
  have Zzj:= m.upC 20 1 [22,28] (by decide)
  have ZAj:= m.upC 37 1 [36,33,53] (by decide)
  have ZBj:= m.upC 53 0 [55,61,37] (by decide)
  have ZCj:= m.upC 10 0 [8,14,42] (by decide)
  have ZDj:= m.pairC 14 0 59 0 (by decide)
  have ZEj:= m.upC 24 1 [25,28,56] (by decide)
  have ZFj:= m.upC 40 0 [42,44,56] (by decide)
  have ZGj:= m.upC 56 1 [58,24] (by decide)
  have ZHj:= m.upC 12 1 [13,14,28] (by decide)
  have ZIj:= m.lowC 28 1 [29,30,24,12,60] (by decide)
  have ZJj:= m.upC 44 1 [45,40,36] (by decide)
  have ZKj:= m.upC 63 0 [55,47,31] (by decide)
  have ZLj:= m.upC 3 0 [2,7,19] (by decide)
  have ZMj:= m.bitC 26 0 (by decide)
  have ZNj:= m.lowC 15 1 [14,13,11,7,31] (by decide)
  have ZOj:= m.upC 34 1 [35,50,2] (by decide)
  have ZPj:= m.lowC 47 1 [46,45,43,39,63] (by decide)
  have ZQj:= m.lowC 7 1 [6,5,3,23,39] (by decide)
  have ZRj:= m.bitC 49 1 (by decide)
  have ZSj:= m.upC 21 1 [20,17,5] (by decide)
  have ZTj:= m.upC 38 1 [39,36,54] (by decide)
  have ZUj:= m.lowC 54 0 [52,50,62,38,22] (by decide)
  have ZVj:= m.upC 10 1 [11,2,42] (by decide)
  have ZWj:= m.lowC 25 1 [24,27,29,17,57] (by decide)
  have ZXj:= m.sepC 42 (by decide)
  have ZYj:= m.upC 58 1 [56,50,26] (by decide)
  have ZZj:= m.upC 13 1 [12,15,9] (by decide)
  have Zak:= m.upC 29 0 [21,13,61] (by decide)
  have Zbk:= m.upC 45 0 [41,37,61] (by decide)
  have Zck:= m.bitC 0 5 (by decide)
  have Zdk:= m.upC 3 1 [1,7,11] (by decide)
  have Zek:= m.bitC 31 4 (by decide)
  have Zfk:= m.upC 18 0 [19,26,2] (by decide)
  have Zgk:= m.upC 35 1 [34,33,39] (by decide)
  have Zhk:= m.lowC 49 0 [51,53,57,33,17] (by decide)
  have Zik:= m.upC 9 0 [8,11,13] (by decide)
  have Zjk:= m.bitC 54 2 (by decide)
  have Zkk:= m.upC 22 1 [23,20,6] (by decide)
  have Zlk:= m.upC 39 0 [37,47,55] (by decide)
  have Zmk:= m.upC 55 1 [54,53,51] (by decide)
  have Znk:= m.lowC 11 0 [10,15,3,27,43] (by decide)
  have Zok:= m.upC 26 1 [27,10,58] (by decide)
  have Zpk:= m.lowC 42 1 [43,40,46,58,10] (by decide)
  have Zqk:= m.upC 61 0 [63,45,29] (by decide)
  have Zrk:= m.upC 14 0 [12,10,30] (by decide)
  have Zsk:= m.upC 30 0 [31,22,14] (by decide)
  have Ztk:= m.upC 46 0 [47,44,14] (by decide)
  have Zuk:= m.bitC 7 4 (by decide)
  have Zvk:= m.upC 1 0 [0,17,33] (by decide)
  have Zwk:= m.bitC 13 5 (by decide)
  have Zxk:= m.upC 15 0 [14,13,7] (by decide)
  have Zyk:= m.lowC 31 0 [30,27,23,15,63] (by decide)
  have Zzk:= m.upC 46 1 [42,38,62] (by decide)
  have ZAk:= m.upC 5 1 [7,13,37] (by decide)
  have ZBk:= m.bitC 39 4 (by decide)
  have ZCk:= m.upC 19 0 [23,27,3] (by decide)
  have ZDk:= m.upC 37 0 [36,39,45] (by decide)
  have ZEk:= m.upC 51 0 [50,55,35] (by decide)
  have ZFk:= m.lowC 9 1 [8,13,1,25,41] (by decide)
  have ZGk:= m.pairC 7 0 14 0 (by decide)
  have ZHk:= m.upC 23 1 [21,7,55] (by decide)
  have ZIk:= m.upC 39 1 [37,47,7] (by decide)
  have ZJk:= m.upC 56 0 [48,40] (by decide)
  have ZKk:= m.lowC 11 1 [10,15,3,27,43] (by decide)
  have ZLk:= m.upC 28 0 [29,30,20] (by decide)
  have ZMk:= m.lowC 43 1 [42,41,47,35,59] (by decide)
  have ZNk:= m.upC 62 1 [63,46,30] (by decide)
  have ZOk:= m.upC 2 1 [3,0,6] (by decide)
  have ZPk:= m.bitC 20 3 (by decide)
  have ZQk:= m.upC 15 0 [11,31,47] (by decide)
  have ZRk:= m.upC 34 0 [35,42,2] (by decide)
  have ZSk:= m.lowC 47 0 [46,43,39,63,15] (by decide)
  have ZTk:= m.lowC 6 1 [7,4,2,22,38] (by decide)
  have ZUk:= m.bitC 44 1 (by decide)
  have ZVk:= m.upC 21 0 [20,23,29] (by decide)
  have ZWk:= m.lowC 37 1 [39,33,45,53,5] (by decide)
  have ZXk:= m.lowC 53 0 [52,55,61,37,21] (by decide)
  have ZYk:= m.upC 10 0 [14,26,42] (by decide)
  have ZZk:= m.pairC 26 0 59 0 (by decide)
  have Zal:= m.sepC 25 (by decide)
  have Zbl:= m.upC 40 1 [44,56,8] (by decide)
  have Zcl:= m.upC 56 1 [48,40] (by decide)
  have Zdl:= m.lowC 12 1 [13,14,8,4,28] (by decide)
  have Zel:= m.upC 29 0 [28,31,61] (by decide)
  have Zfl:= m.sepC 45 (by decide)
  have Zgl:= m.upC 63 1 [61,55,47] (by decide)
  have Zhl:= m.upC 3 0 [1,7,19] (by decide)
  have Zil:= m.bitC 26 5 (by decide)
  have Zjl:= m.upC 17 0 [19,21,25] (by decide)
  have Zkl:= m.upC 34 1 [42,50,2] (by decide)
  have Zll:= m.lowC 47 1 [46,43,39,63,15] (by decide)
  have Zml:= m.upC 8 0 [9,10,0] (by decide)
  have Znl:= m.bitC 49 5 (by decide)
  have Zol:= m.upC 21 1 [20,5,53] (by decide)
  have Zpl:= m.upC 38 1 [36,46,54] (by decide)
  have Zql:= m.upC 54 1 [55,62,38] (by decide)
  have Zrl:= m.upC 10 1 [8,26,42] (by decide)
  have Zsl:= m.lowC 25 1 [27,29,17,9,57] (by decide)
  have Ztl:= m.lowC 42 0 [43,40,46,34,10] (by decide)
  have Zul:= m.upC 60 0 [61,56,28] (by decide)
  have Zvl:= m.upC 13 1 [12,5,29] (by decide)
  have Zwl:= m.upC 29 1 [28,13,61] (by decide)
  have Zxl:= m.upC 45 1 [44,47,61] (by decide)
  have Zyl:= m.conC 9 (by decide)
  have Zzl:= m.lowC 3 1 [2,1,7,11,19] (by decide)
  have ZAl:= m.bitC 34 5 (by decide)
  have ZBl:= m.upC 18 0 [26,2,50] (by decide)
  have ZCl:= m.lowC 35 1 [34,33,39,43,51] (by decide)
  have ZDl:= m.lowC 50 0 [51,48,54,58,18] (by decide)
  have ZEl:= m.upC 9 0 [11,13,1] (by decide)
  have ZFl:= m.bitC 55 1 (by decide)
  have ZGl:= m.upC 22 1 [20,18,54] (by decide)
  have ZHl:= m.upC 39 0 [35,47,7] (by decide)
  have ZIl:= m.upC 55 1 [54,63,39] (by decide)
  have ZJl:= m.upC 11 1 [10,15,3] (by decide)
  have ZKl:= m.lowC 26 1 [27,24,30,10,58] (by decide)
  have ZLl:= m.sepC 43 (by decide)
  have ZMl:= m.lowC 61 0 [60,63,57,45,29] (by decide)
  have ZNl:= m.lowC 14 0 [15,12,10,6,46] (by decide)
  have ZOl:= m.upC 30 1 [28,26,14] (by decide)
  have ZPl:= m.upC 46 0 [44,42,14] (by decide)
  have ZQl:= m.bitC 10 1 (by decide)
  have ZRl:= m.upC 0 1 [1,8] (by decide)
  have ZSl:= m.bitC 11 2 (by decide)
  have ZTl:= m.upC 14 1 [15,10,30] (by decide)
  have ZUl:= m.upC 30 1 [26,14,62] (by decide)
  have ZVl:= m.upC 46 1 [47,44,62] (by decide)
  have ZWl:= m.sepC 5 (by decide)
  have ZXl:= m.bitC 35 4 (by decide)
  have ZYl:= m.upC 18 1 [26,2,50] (by decide)
  have ZZl:= m.lowC 35 1 [33,39,43,51,3] (by decide)
  have Zam:= m.upC 50 1 [51,54,18] (by decide)
  have Zbm:= m.upC 9 0 [13,1,41] (by decide)
  have Zcm:= m.bitC 56 0 (by decide)
  have Zdm:= m.sepC 23 (by decide)
  have Zem:= m.lowC 39 0 [38,37,35,55,7] (by decide)
  have Zfm:= m.lowC 55 1 [54,53,51,39,23] (by decide)
  have Zgm:= m.upC 11 1 [9,15,3] (by decide)
  have Zhm:= m.upC 27 0 [26,25,31] (by decide)
  have Zim:= m.upC 43 0 [42,47,11] (by decide)
  have Zjm:= m.upC 61 1 [57,53,45] (by decide)
  have Zkm:= m.upC 1 1 [0,9,17] (by decide)
  have Zlm:= m.bitC 18 1 (by decide)
  have Zmm:= m.upC 15 0 [14,11,47] (by decide)
  have Znm:= m.upC 33 0 [35,41,1] (by decide)
  have Zom:= m.sepC 47 (by decide)
  have Zpm:= m.sepC 6 (by decide)
  have Zqm:= m.bitC 41 3 (by decide)
  have Zrm:= m.lowC 19 0 [18,23,27,3,51] (by decide)
  have Zsm:= m.upC 37 0 [36,33,5] (by decide)
  have Ztm:= m.lowC 51 1 [50,49,55,59,19] (by decide)
  have Zum:= m.upC 10 0 [11,14,2] (by decide)
  have Zvm:= m.pairC 11 0 47 0 (by decide)
  have Zwm:= m.sepC 24 (by decide)
  have Zxm:= m.upC 39 1 [47,55,7] (by decide)
  have Zym:= m.upC 56 1 [57,60] (by decide)
  have Zzm:= m.upC 12 0 [13,14,44] (by decide)
  have ZAm:= m.upC 28 1 [29,30,20] (by decide)
  have ZBm:= m.upC 44 0 [45,46,36] (by decide)
  have ZCm:= m.lowC 62 1 [63,60,54,46,30] (by decide)
  have ZDm:= m.upC 2 1 [0,6,18] (by decide)
  have ZEm:= m.bitC 21 5 (by decide)
  have ZFm:= m.upC 15 1 [14,11,7] (by decide)
  have ZGm:= m.lowC 34 0 [35,32,38,50,2] (by decide)
  have ZHm:= m.upC 47 1 [46,43,63] (by decide)
  have ZIm:= m.upC 7 0 [3,23,39] (by decide)
  have ZJm:= m.bitC 47 0 (by decide)
  have ZKm:= m.upC 21 0 [20,29,53] (by decide)
  have ZLm:= m.upC 38 0 [39,36,6] (by decide)
  have ZMm:= m.lowC 53 1 [52,55,49,61,21] (by decide)
  have ZNm:= m.upC 10 1 [11,8,14] (by decide)
  have ZOm:= m.pairC 50 0 59 0 (by decide)
  have ZPm:= m.lowC 25 0 [24,29,17,9,57] (by decide)
  have ZQm:= m.upC 41 0 [45,33,9] (by decide)
  have ZRm:= m.upC 58 0 [56,50,42] (by decide)
  have ZSm:= m.upC 13 0 [12,9,45] (by decide)
  have ZTm:= m.upC 29 0 [31,25,61] (by decide)
  have ZUm:= m.upC 45 0 [44,41,13] (by decide)
  have ZVm:= m.conC 1 (by decide)
  have ZWm:= m.upC 3 0 [7,11,35] (by decide)
  have ZXm:= m.bitC 30 1 (by decide)
  have ZYm:= m.upC 17 1 [21,25,1] (by decide)
  have ZZm:= m.sepC 35 (by decide)
  have Zan:= m.upC 49 0 [48,53,33] (by decide)
  have Zbn:= m.upC 8 1 [9,10,0] (by decide)
  have Zcn:= m.bitC 50 4 (by decide)
  have Zdn:= m.upC 22 0 [23,20,6] (by decide)
  have Zen:= m.upC 39 0 [38,35,47] (by decide)
  have Zfn:= m.lowC 54 1 [55,52,50,38,22] (by decide)
  have Zgn:= m.lowC 10 1 [11,8,14,2,26] (by decide)
  have Zhn:= m.lowC 26 0 [27,24,30,18,58] (by decide)
  have Zin:= m.upC 42 1 [43,40,46] (by decide)
  have Zjn:= m.upC 60 1 [61,56,28] (by decide)
  have Zkn:= m.lowC 13 1 [12,15,9,5,29] (by decide)
  have Zln:= m.lowC 29 1 [28,31,25,21,61] (by decide)
  have Zmn:= m.upC 45 1 [47,61,13] (by decide)
  have Znn:= m.bitC 3 5 (by decide)
  have Zon:= m.upC 1 0 [0,3,5] (by decide)
  have Zpn:= m.bitC 12 2 (by decide)
  have Zqn:= m.lowC 14 1 [15,12,10,6,46] (by decide)
  have Zrn:= m.upC 31 0 [30,23,63] (by decide)
  have Zsn:= m.upC 46 1 [47,42,14] (by decide)
  have Ztn:= m.lowC 5 0 [4,7,1,13,37] (by decide)
  have Zun:= m.bitC 36 2 (by decide)
  have Zvn:= m.upC 19 0 [18,17,27] (by decide)
  have Zwn:= m.lowC 36 0 [37,38,32,44,52,4] (by decide)
  have Zxn:= m.lowC 50 1 [51,48,58,34,18] (by decide)
  have Zyn:= m.upC 9 1 [8,11,13] (by decide)
  have Zzn:= m.bitC 61 0 (by decide)
  have ZAn:= m.upC 23 0 [21,19,31] (by decide)
  have ZBn:= m.upC 39 1 [38,47,55] (by decide)
  have ZCn:= m.upC 56 0 [58,60] (by decide)
  have ZDn:= m.upC 11 1 [9,27,43] (by decide)
  have ZEn:= m.upC 27 0 [25,31,19] (by decide)
  have ZFn:= m.upC 43 0 [41,35,11] (by decide)
  have ZGn:= m.lowC 61 1 [60,63,57,45,29] (by decide)
  have ZHn:= m.sepC 2 (by decide)
  have ZIn:= m.bitC 19 2 (by decide)
  have ZJn:= m.upC 15 0 [13,11,31] (by decide)
  have ZKn:= m.lowC 33 1 [32,35,37,41,49] (by decide)
  have ZLn:= m.upC 47 0 [45,43,63] (by decide)
  have ZMn:= m.lowC 6 0 [7,4,2,22,38] (by decide)
  have ZNn:= m.bitC 42 1 (by decide)
  have ZOn:= m.lowC 20 0 [21,22,16,28,4,52] (by decide)
  have ZPn:= m.upC 37 1 [36,39,45] (by decide)
  have ZQn:= m.upC 53 0 [55,49,61] (by decide)
  have ZRn:= m.upC 10 0 [11,2,42] (by decide)
  have ZSn:= m.pairC 13 0 47 0 (by decide)
  have ZTn:= m.upC 24 0 [26,28,56] (by decide)
  have ZUn:= m.upC 40 0 [41,42,56] (by decide)
  have ZVn:= m.upC 56 1 [58,60] (by decide)
  have ZWn:= m.lowC 12 0 [13,8,4,28,44] (by decide)
  have ZXn:= m.upC 28 1 [30,20,12] (by decide)
  have ZYn:= m.upC 44 0 [46,36,12] (by decide)
  have ZZn:= m.upC 63 0 [61,55,47] (by decide)
  have Zao:= m.upC 2 1 [0,18,34] (by decide)
  have Zbo:= m.bitC 25 3 (by decide)
  have Zco:= m.upC 15 1 [13,11,47] (by decide)
  have Zdo:= m.upC 34 1 [35,38,2] (by decide)
  have Zeo:= m.upC 47 1 [45,43,63] (by decide)
  have Zfo:= m.upC 7 1 [6,5,3] (by decide)
  have Zgo:= m.bitC 47 4 (by decide)
  have Zho:= m.upC 21 1 [20,23,29] (by decide)
  have Zio:= m.upC 38 0 [36,46,54] (by decide)
  have Zjo:= m.upC 54 0 [55,50,38] (by decide)
  have Zko:= m.upC 10 1 [11,14,26] (by decide)
  have Zlo:= m.upC 25 1 [27,17,57] (by decide)
  have Zmo:= m.lowC 41 0 [40,43,33,57,9] (by decide)
  have Zno:= m.upC 58 1 [56,62,42] (by decide)
  have Zoo:= m.lowC 13 0 [12,15,9,29,45] (by decide)
  have Zpo:= m.upC 29 0 [25,21,13] (by decide)
  have Zqo:= m.upC 45 0 [47,41,13] (by decide)
  have Zro:= m.conC 3 (by decide)
  have Zso:= m.upC 3 1 [2,7,11] (by decide)
  have Zto:= m.bitC 31 1 (by decide)
  have Zuo:= m.upC 18 0 [19,22,26] (by decide)
  have Zvo:= m.lowC 35 0 [34,33,43,51,3] (by decide)
  have Zwo:= m.lowC 49 0 [48,51,53,57,33] (by decide)
  have Zxo:= m.upC 8 1 [12,0,40] (by decide)
  have Zyo:= m.bitC 53 4 (by decide)
  have Zzo:= m.upC 22 0 [20,30,54] (by decide)
  have ZAo:= m.upC 39 0 [38,47,7] (by decide)
  have ZBo:= m.lowC 55 0 [54,53,51,63,23] (by decide)
  have ZCo:= m.lowC 11 0 [10,9,15,3,27] (by decide)
  have ZDo:= m.lowC 26 0 [24,30,18,10,58] (by decide)
  have ZEo:= m.upC 42 1 [46,34,10] (by decide)
  have ZFo:= m.upC 61 0 [60,53,45] (by decide)
  have ZGo:= m.lowC 13 1 [12,9,5,29,45] (by decide)
  have ZHo:= m.upC 30 0 [31,28,14] (by decide)
  have ZIo:= m.lowC 45 1 [44,41,37,61,13] (by decide)
  have ZJo:= m.bitC 5 5 (by decide)
  have ZKo:= m.upC 1 0 [0,5,33] (by decide)
  have ZLo:= m.bitC 13 1 (by decide)
  have ZMo:= m.lowC 14 1 [12,10,6,30,46] (by decide)
  have ZNo:= m.lowC 31 0 [30,29,27,23,63] (by decide)
  have ZOo:= m.upC 46 1 [44,42,62] (by decide)
  have ZPo:= m.upC 5 1 [7,1,21] (by decide)
  have ZQo:= m.bitC 39 0 (by decide)
  have ZRo:= m.upC 19 0 [17,23,3] (by decide)
  have ZSo:= m.lowC 36 1 [37,38,32,44,52,4] (by decide)
  have ZTo:= m.upC 51 0 [50,49,55] (by decide)
  have ZUo:= m.upC 9 1 [11,13,25] (by decide)
  have ZVo:= m.bitC 61 4 (by decide)
  have ZWo:= m.upC 23 0 [19,31,55] (by decide)
  have ZXo:= m.upC 39 1 [37,35,55] (by decide)
  have ZYo:= m.upC 56 0 [60,48] (by decide)
  have ZZo:= m.lowC 11 1 [10,9,15,3,43] (by decide)
  have Zap:= m.lowC 27 1 [26,25,31,19,59] (by decide)
  have Zbp:= m.upC 43 1 [42,47,11] (by decide)
  have Zcp:= m.upC 62 1 [63,60,54] (by decide)
  have Zdp:= m.upC 2 0 [0,10,18] (by decide)
  have Zep:= m.bitC 20 0 (by decide)
  have Zfp:= m.upC 15 0 [13,31,47] (by decide)
  have Zgp:= m.upC 34 0 [35,38,42] (by decide)
  have Zhp:= m.lowC 47 0 [46,45,43,39,15] (by decide)
  have Zip:= m.upC 6 1 [2,14,22] (by decide)
  have Zjp:= m.bitC 42 5 (by decide)
  have Zkp:= m.lowC 20 1 [21,22,16,28,4,52] (by decide)
  have Zlp:= m.upC 37 1 [36,45,53] (by decide)
  have Zmp:= m.upC 53 0 [55,61,21] (by decide)
  have Znp:= m.upC 10 0 [8,26,42] (by decide)
  have Zop:= m.pairC 25 0 47 0 (by decide)
  have Zpp:= m.upC 24 1 [25,8,56] (by decide)
  have Zqp:= m.upC 40 0 [42,56,8] (by decide)
  have Zrp:= m.upC 56 1 [60,48] (by decide)
  have Zsp:= m.upC 12 1 [13,14,44] (by decide)
  have Ztp:= m.sepC 29 (by decide)
  have Zup:= m.upC 44 1 [45,36,12] (by decide)
  have Zvp:= m.upC 63 1 [62,61,55] (by decide)
  have Zwp:= m.upC 3 0 [2,11,19] (by decide)
  have Zxp:= m.bitC 26 1 (by decide)
  have Zyp:= m.lowC 15 1 [14,13,7,31,47] (by decide)
  have Zzp:= m.upC 34 1 [38,42,50] (by decide)
  have ZAp:= m.lowC 47 1 [46,45,43,39,15] (by decide)
  have ZBp:= m.lowC 7 1 [6,5,15,23,39] (by decide)
  have ZCp:= m.bitC 49 2 (by decide)
  have ZDp:= m.upC 21 1 [20,17,53] (by decide)
  have ZEp:= m.upC 38 1 [36,34,46] (by decide)
  have ZFp:= m.upC 54 1 [55,50,62] (by decide)
  have ZGp:= m.upC 10 1 [11,26,42] (by decide)
  have ZHp:= m.lowC 25 1 [24,27,29,9,57] (by decide)
  have ZIp:= m.upC 42 0 [43,46,34] (by decide)
  have ZJp:= m.upC 58 1 [56,42,26] (by decide)
  have ZKp:= m.upC 13 1 [12,15,29] (by decide)
  have ZLp:= m.lowC 29 0 [28,25,21,13,61] (by decide)
  have ZMp:= m.upC 45 0 [41,37,13] (by decide)
  have ZNp:= m.conC 5 (by decide)
  have ZOp:= m.upC 3 1 [1,7,35] (by decide)
  have ZPp:= m.bitC 31 5 (by decide)
  have ZQp:= m.upC 18 0 [19,26,50] (by decide)
  have ZRp:= m.upC 35 1 [34,39,3] (by decide)
  have ZSp:= m.sepC 50 (by decide)
  have ZTp:= m.upC 9 0 [8,11,41] (by decide)
  have ZUp:= m.bitC 54 4 (by decide)
  have ZVp:= m.upC 22 1 [23,20,54] (by decide)
  have ZWp:= m.upC 39 0 [37,47,7] (by decide)
  have ZXp:= m.upC 55 1 [54,53,39] (by decide)
  have ZYp:= m.lowC 11 0 [9,15,3,27,43] (by decide)
  have ZZp:= m.upC 26 1 [30,18,10] (by decide)
  have Zaq:= m.lowC 42 1 [43,40,34,58,10] (by decide)
  have Zbq:= m.upC 61 0 [53,45,29] (by decide)
  have Zcq:= m.upC 14 0 [12,10,46] (by decide)
  have Zdq:= m.upC 30 0 [28,26,14] (by decide)
  have Zeq:= m.upC 46 0 [47,42,38] (by decide)
  have Zfq:= m.bitC 7 5 (by decide)
  have Zgq:= m.upC 1 1 [0,3,9] (by decide)
  have Zhq:= m.bitC 14 0 (by decide)
  have Ziq:= m.upC 15 0 [14,13,31] (by decide)
  have Zjq:= m.lowC 31 0 [29,27,23,15,63] (by decide)
  have Zkq:= m.upC 46 1 [42,38,14] (by decide)
  have Zlq:= m.upC 5 1 [7,21,37] (by decide)
  have Zmq:= m.bitC 39 5 (by decide)
  have Znq:= m.lowC 19 0 [18,17,23,27,3] (by decide)
  have Zoq:= m.upC 37 0 [36,39,53] (by decide)
  have Zpq:= m.upC 51 0 [49,55,35] (by decide)
  have Zqq:= m.sepC 10 (by decide)
  have Zrq:= m.pairC 7 0 47 0 (by decide)
  have Zsq:= m.lowC 23 1 [22,21,19,31,7] (by decide)
  have Ztq:= m.upC 39 1 [37,55,7] (by decide)
  have Zuq:= m.upC 56 0 [48,24] (by decide)
  have Zvq:= m.lowC 11 1 [9,15,3,27,43] (by decide)
  have Zwq:= m.upC 28 0 [29,20,60] (by decide)
  have Zxq:= m.lowC 43 1 [42,41,47,59,11] (by decide)
  have Zyq:= m.upC 62 1 [54,46,30] (by decide)
  have Zzq:= m.upC 2 1 [3,0,10] (by decide)
  have ZAq:= m.bitC 20 4 (by decide)
  have ZBq:= m.upC 15 0 [7,31,47] (by decide)
  have ZCq:= m.upC 34 0 [35,50,2] (by decide)
  have ZDq:= m.lowC 47 0 [45,43,39,63,15] (by decide)
  have ZEq:= m.lowC 6 1 [4,2,14,22,38] (by decide)
  have ZFq:= m.bitC 45 3 (by decide)
  have ZGq:= m.upC 21 0 [20,23,5] (by decide)
  have ZHq:= m.sepC 38 (by decide)
  have ZIq:= m.upC 53 1 [55,61,37] (by decide)
  have ZJq:= m.upC 10 0 [2,26,42] (by decide)
  have ZKq:= m.pairC 35 0 47 0 (by decide)
  have ZLq:= m.upC 25 0 [29,17,9] (by decide)
  have ZMq:= m.lowC 40 1 [41,42,44,32,8] (by decide)
  have ZNq:= m.upC 56 1 [48,24] (by decide)
  have ZOq:= m.lowC 12 1 [13,8,4,28,44] (by decide)
  have ZPq:= m.upC 29 0 [28,25,61] (by decide)
  have ZQq:= m.upC 45 0 [44,47,41] (by decide)
  have ZRq:= m.lowC 63 1 [61,59,55,47,31] (by decide)
  have ZSq:= m.upC 3 0 [1,11,19] (by decide)
  have ZTq:= m.bitC 28 5 (by decide)
  have ZUq:= m.upC 17 0 [19,21,49] (by decide)
  have ZVq:= m.lowC 34 1 [35,32,38,42,2] (by decide)
  have ZWq:= m.lowC 47 1 [45,43,39,63,15] (by decide)
  have ZXq:= m.upC 8 0 [9,0,40] (by decide)
  have ZYq:= m.bitC 50 0 (by decide)
  have ZZq:= m.lowC 21 1 [23,17,29,5,53] (by decide)
  have Zar:= m.upC 38 1 [36,46,6] (by decide)
  have Zbr:= m.upC 54 1 [55,62,22] (by decide)
  have Zcr:= m.upC 10 1 [14,2,26] (by decide)
  have Zdr:= m.sepC 26 (by decide)
  have Zer:= m.lowC 42 0 [43,40,46,58,10] (by decide)
  have Zfr:= m.upC 60 0 [56,44,28] (by decide)
  have Zgr:= m.upC 13 1 [12,5,45] (by decide)
  have Zhr:= m.upC 29 1 [25,21,13] (by decide)
  have Zir:= m.upC 45 1 [44,47,13] (by decide)
  have Zjr:= m.conC 10 (by decide)
  have Zkr:= m.lowC 3 1 [2,1,7,19,35] (by decide)
  have Zlr:= m.bitC 35 0 (by decide)
  have Zmr:= m.lowC 18 0 [16,22,26,2,50] (by decide)
  have Znr:= m.lowC 35 1 [34,33,39,43,3] (by decide)
  have Zor:= m.lowC 50 0 [51,48,58,34,18] (by decide)
  have Zpr:= m.upC 9 0 [11,13,25] (by decide)
  have Zqr:= m.bitC 55 2 (by decide)
  have Zrr:= m.upC 22 1 [20,30,6] (by decide)
  have Zsr:= m.upC 39 0 [35,55,7] (by decide)
  have Ztr:= m.upC 55 1 [53,51,39] (by decide)
  have Zur:= m.upC 11 1 [10,15,43] (by decide)
  have Zvr:= m.lowC 26 1 [27,24,18,10,58] (by decide)
  have Zwr:= m.upC 43 0 [42,41,47] (by decide)
  have Zxr:= m.lowC 61 0 [60,57,53,45,29] (by decide)
  have Zyr:= m.lowC 14 0 [15,12,10,30,46] (by decide)
  have Zzr:= m.upC 30 1 [28,26,62] (by decide)
  have ZAr:= m.upC 46 0 [42,38,14] (by decide)
  have ZBr:= m.bitC 10 2 (by decide)
  have ZCr:= m.upC 0 1 [2,8] (by decide)
  have ZDr:= m.bitC 11 3 (by decide)
  have ZEr:= m.upC 14 1 [12,10,6] (by decide)
  have ZFr:= m.upC 30 1 [22,14,62] (by decide)
  have ZGr:= m.upC 46 1 [47,44,14] (by decide)
  have ZHr:= m.upC 5 0 [7,1,13] (by decide)
  have ZIr:= m.bitC 35 5 (by decide)
  have ZJr:= m.lowC 18 1 [19,16,22,26,2] (by decide)
  have ZKr:= m.upC 36 0 [37,38] (by decide)
  have ZLr:= m.upC 50 1 [54,34,18] (by decide)
  have ZMr:= m.upC 9 0 [13,25,41] (by decide)
  have ZNr:= m.bitC 56 1 (by decide)
  have ZOr:= m.upC 23 0 [22,19,31] (by decide)
  have ZPr:= m.upC 39 1 [38,35,47] (by decide)
  have ZQr:= m.lowC 55 1 [54,53,63,39,23] (by decide)
  have ZRr:= m.upC 11 1 [9,15,27] (by decide)
  have ZSr:= m.upC 27 0 [26,25,11] (by decide)
  have ZTr:= m.upC 43 0 [42,35,11] (by decide)
  have ZUr:= m.upC 61 1 [57,45,29] (by decide)
  have ZVr:= m.upC 1 1 [0,9,33] (by decide)
  have ZWr:= m.bitC 18 2 (by decide)
  have ZXr:= m.upC 15 0 [14,7,31] (by decide)
  have ZYr:= m.upC 33 0 [37,41,49] (by decide)
  have ZZr:= m.upC 47 0 [46,45,15] (by decide)
  have Zas:= m.upC 6 0 [7,2,14] (by decide)
  have Zbs:= m.bitC 41 4 (by decide)
  have Zcs:= m.lowC 19 0 [17,23,27,3,51] (by decide)
  have Zds:= m.upC 37 0 [36,45,53] (by decide)
  have Zes:= m.lowC 51 1 [50,49,59,35,19] (by decide)
  have Zfs:= m.upC 10 0 [11,14,26] (by decide)
  have Zgs:= m.pairC 11 0 59 0 (by decide)
  have Zhs:= m.upC 24 0 [25,26,56] (by decide)
  have Zis:= m.lowC 39 1 [38,37,35,55,7] (by decide)
  have Zjs:= m.upC 56 1 [57,48] (by decide)
  have Zks:= m.upC 12 0 [14,8,44] (by decide)
  have Zls:= m.upC 28 1 [29,20,12] (by decide)
  have Zms:= m.upC 44 0 [45,36,12] (by decide)
  have Zns:= m.lowC 62 1 [63,58,54,46,30] (by decide)
  have Zos:= m.upC 2 1 [0,6,34] (by decide)
  have Zps:= m.bitC 25 0 (by decide)
  have Zqs:= m.upC 15 1 [14,11,47] (by decide)
  have Zrs:= m.lowC 34 0 [32,38,42,50,2] (by decide)
  have Zss:= m.upC 47 1 [46,39,15] (by decide)
  have Zts:= m.lowC 7 0 [6,5,3,15,23] (by decide)
  have Zus:= m.bitC 47 1 (by decide)
  have Zvs:= m.upC 21 0 [20,5,53] (by decide)
  have Zws:= m.upC 38 0 [36,34,46] (by decide)
  have Zxs:= m.lowC 53 1 [52,55,49,37,21] (by decide)
  have Zys:= m.upC 10 1 [11,8,26] (by decide)
  have Zzs:= m.pairC 55 0 59 0 (by decide)
  have ZAs:= m.lowC 25 0 [27,29,17,9,57] (by decide)
  have ZBs:= m.lowC 41 0 [40,43,45,33,57] (by decide)
  have ZCs:= m.upC 58 0 [56,50,26] (by decide)
  have ZDs:= m.upC 13 0 [12,29,45] (by decide)
  have ZEs:= m.upC 29 0 [31,21,13] (by decide)
  have ZFs:= m.upC 45 0 [44,61,13] (by decide)
  have ZGs:= m.bitC 0 2 (by decide)
  have ZHs:= m.upC 3 0 [7,19,35] (by decide)
  have ZIs:= m.bitC 30 3 (by decide)
  have ZJs:= m.lowC 17 1 [16,19,21,25,49] (by decide)
  have ZKs:= m.upC 35 0 [34,39,3] (by decide)
  have ZLs:= m.upC 49 0 [51,53,33] (by decide)
  have ZMs:= m.upC 8 1 [9,12,0] (by decide)
  have ZNs:= m.bitC 50 5 (by decide)
  have ZOs:= m.upC 22 0 [23,20,54] (by decide)
  have ZPs:= m.upC 39 0 [38,35,55] (by decide)
  have ZQs:= m.sepC 55 (by decide)
  have ZRs:= m.lowC 10 1 [8,14,2,26,42] (by decide)
  have ZSs:= m.lowC 26 0 [27,24,30,10,58] (by decide)
  have ZTs:= m.upC 42 1 [43,34,10] (by decide)
  have ZUs:= m.upC 60 1 [62,56,44] (by decide)
  have ZVs:= m.lowC 13 1 [12,15,9,5,45] (by decide)
  have ZWs:= m.lowC 29 1 [28,31,21,13,61] (by decide)
  have ZXs:= m.upC 45 1 [37,61,13] (by decide)
  have ZYs:= m.bitC 5 0 (by decide)
  have ZZs:= m.upC 1 0 [0,3,9] (by decide)
  have Zat:= m.bitC 12 3 (by decide)
  have Zbt:= m.lowC 14 1 [15,12,10,30,46] (by decide)
  have Zct:= m.upC 31 0 [30,15,63] (by decide)
  have Zdt:= m.upC 46 1 [47,38,62] (by decide)
  have Zet:= m.lowC 5 0 [4,7,1,21,37] (by decide)
  have Zft:= m.bitC 36 3 (by decide)
  have Zgt:= m.upC 19 0 [18,17,3] (by decide)
  have Zht:= m.upC 36 1 [37,38] (by decide)
  have Zit:= m.lowC 50 1 [51,54,58,34,18] (by decide)
  have Zjt:= m.upC 9 1 [8,11,25] (by decide)
  have Zkt:= m.bitC 61 1 (by decide)
  have Zlt:= m.upC 23 0 [21,19,7] (by decide)
  have Zmt:= m.upC 39 1 [38,47,7] (by decide)
  have Znt:= m.upC 56 0 [58,48] (by decide)
  have Zot:= m.upC 11 1 [15,27,43] (by decide)
  have Zpt:= m.upC 27 0 [25,31,11] (by decide)
  have Zqt:= m.upC 43 0 [47,35,11] (by decide)
  have Zrt:= m.lowC 61 1 [60,63,53,45,29] (by decide)
  have Zst:= m.upC 2 0 [3,0,10] (by decide)
  have Ztt:= m.bitC 19 3 (by decide)
  have Zut:= m.upC 15 0 [13,11,47] (by decide)
  have Zvt:= m.lowC 33 1 [32,35,41,49,1] (by decide)
  have Zwt:= m.upC 47 0 [45,39,63] (by decide)
  have Zxt:= m.upC 6 1 [7,2,14] (by decide)
  have Zyt:= m.bitC 42 2 (by decide)
  have Zzt:= m.upC 20 1 [21,22] (by decide)
  have ZAt:= m.upC 37 1 [36,39,53] (by decide)
  have ZBt:= m.upC 53 0 [55,49,37] (by decide)
  have ZCt:= m.upC 10 0 [11,26,42] (by decide)
  have ZDt:= m.pairC 13 0 59 0 (by decide)
  have ZEt:= m.upC 24 0 [26,8,56] (by decide)
  have ZFt:= m.upC 40 0 [41,44,56] (by decide)
  have ZGt:= m.upC 56 1 [58,48] (by decide)
  have ZHt:= m.lowC 12 0 [14,8,4,28,44] (by decide)
  have ZIt:= m.upC 28 1 [24,20,12] (by decide)
  have ZJt:= m.lowC 44 0 [45,46,40,60,12] (by decide)
  have ZKt:= m.upC 63 0 [61,55,31] (by decide)
  have ZLt:= m.lowC 2 1 [3,6,10,18,34] (by decide)
  have ZMt:= m.bitC 25 4 (by decide)
  have ZNt:= m.upC 15 1 [13,7,47] (by decide)
  have ZOt:= m.upC 34 1 [35,42,50] (by decide)
  have ZPt:= m.upC 47 1 [43,39,15] (by decide)
  have ZQt:= m.lowC 7 1 [6,5,3,15,23] (by decide)
  have ZRt:= m.bitC 47 5 (by decide)
  have ZSt:= m.upC 21 1 [20,23,53] (by decide)
  have ZTt:= m.upC 38 1 [39,36,34] (by decide)
  have ZUt:= m.upC 54 0 [55,50,22] (by decide)
  have ZVt:= m.upC 10 1 [11,14,42] (by decide)
  have ZWt:= m.upC 25 1 [29,17,57] (by decide)
  have ZXt:= m.lowC 41 0 [40,45,33,57,9] (by decide)
  have ZYt:= m.upC 58 1 [56,62,26] (by decide)
  have ZZt:= m.lowC 13 0 [12,15,5,29,45] (by decide)
  have Zau:= m.upC 29 0 [25,21,61] (by decide)
  have Zbu:= m.upC 45 0 [47,37,61] (by decide)
  have Zcu:= m.bitC 0 4 (by decide)
  have Zdu:= m.upC 3 1 [2,7,35] (by decide)
  have Zeu:= m.bitC 31 2 (by decide)
  have Zfu:= m.upC 18 0 [19,22,2] (by decide)
  have Zgu:= m.lowC 35 0 [34,39,43,51,3] (by decide)
  have Zhu:= m.lowC 49 0 [48,51,53,57,17] (by decide)
  have Ziu:= m.lowC 8 1 [9,10,12,24,40] (by decide)
  have Zju:= m.bitC 53 5 (by decide)
  have Zku:= m.upC 22 1 [23,20,18] (by decide)
  have Zlu:= m.upC 39 0 [37,35,47] (by decide)
  have Zmu:= m.lowC 55 0 [54,51,63,39,23] (by decide)
  have Znu:= m.lowC 11 0 [10,9,15,27,43] (by decide)
  have Zou:= m.upC 26 1 [27,30,10] (by decide)
  have Zpu:= m.lowC 42 1 [43,40,46,34,58] (by decide)
  have Zqu:= m.upC 61 0 [63,53,45] (by decide)
  have Zru:= m.lowC 13 1 [15,9,5,29,45] (by decide)
  have Zsu:= m.upC 30 0 [31,26,22] (by decide)
  have Ztu:= m.sepC 46 (by decide)
  have Zuu:= m.bitC 6 1 (by decide)
  have Zvu:= m.upC 1 0 [0,9,17] (by decide)
  have Zwu:= m.bitC 13 2 (by decide)
  have Zxu:= m.sepC 15 (by decide)
  have Zyu:= m.lowC 31 0 [30,29,27,15,63] (by decide)
  have Zzu:= m.upC 46 1 [44,42,14] (by decide)
  have ZAu:= m.upC 5 1 [7,1,37] (by decide)
  have ZBu:= m.bitC 39 1 (by decide)
  have ZCu:= m.upC 19 0 [17,23,51] (by decide)
  have ZDu:= m.sepC 37 (by decide)
  have ZEu:= m.upC 51 0 [50,49,35] (by decide)
  have ZFu:= m.upC 9 1 [11,1,25] (by decide)
  have ZGu:= m.bitC 61 5 (by decide)
  have ZHu:= m.upC 23 0 [19,7,55] (by decide)
  have ZIu:= m.upC 39 1 [37,35,7] (by decide)
  have ZJu:= m.upC 56 0 [60,40] (by decide)
  have ZKu:= m.lowC 11 1 [10,9,15,27,43] (by decide)
  have ZLu:= m.lowC 27 1 [26,31,19,11,59] (by decide)
  have ZMu:= m.upC 43 1 [42,35,11] (by decide)
  have ZNu:= m.upC 62 1 [63,54,46] (by decide)
  have ZOu:= m.upC 2 0 [0,10,34] (by decide)
  have ZPu:= m.bitC 20 1 (by decide)
  have ZQu:= m.upC 15 0 [11,7,31] (by decide)
  have ZRu:= m.upC 34 0 [35,38,50] (by decide)
  have ZSu:= m.lowC 47 0 [46,45,43,63,15] (by decide)
  have ZTu:= m.upC 6 1 [2,14,38] (by decide)
  have ZUu:= m.bitC 43 2 (by decide)
  have ZVu:= m.sepC 21 (by decide)
  have ZWu:= m.upC 37 1 [36,45,5] (by decide)
  have ZXu:= m.upC 53 0 [49,61,37] (by decide)
  have ZYu:= m.upC 10 0 [14,2,26] (by decide)
  have ZZu:= m.pairC 25 0 59 0 (by decide)
  have Zav:= m.upC 24 1 [26,28,56] (by decide)
  have Zbv:= m.upC 40 1 [42,44,56] (by decide)
  have Zcv:= m.upC 56 1 [60,40] (by decide)
  have Zdv:= m.upC 12 1 [13,8,44] (by decide)
  have Zev:= m.upC 29 0 [28,31,25] (by decide)
  have Zfv:= m.upC 44 1 [40,36,12] (by decide)
  have Zgv:= m.upC 63 1 [62,61,47] (by decide)
  have Zhv:= m.upC 3 0 [2,11,35] (by decide)
  have Ziv:= m.bitC 26 3 (by decide)
  have Zjv:= m.lowC 15 1 [14,11,7,31,47] (by decide)
  have Zkv:= m.upC 34 1 [38,42,2] (by decide)
  have Zlv:= m.lowC 47 1 [46,45,43,63,15] (by decide)
  have Zmv:= m.lowC 7 1 [6,3,15,23,39] (by decide)
  have Znv:= m.bitC 49 3 (by decide)
  have Zov:= m.upC 21 1 [20,29,5] (by decide)
  have Zpv:= m.upC 38 1 [36,34,54] (by decide)
  have Zqv:= m.upC 54 1 [55,50,38] (by decide)
  have Zrv:= m.upC 10 1 [8,14,26] (by decide)
  have Zsv:= m.lowC 25 1 [24,27,17,9,57] (by decide)
  have Ztv:= m.upC 42 0 [46,34,10] (by decide)
  have Zuv:= m.sepC 60 (by decide)
  have Zvv:= m.upC 13 1 [12,9,29] (by decide)
  have Zwv:= m.upC 29 1 [28,25,13] (by decide)
  have Zxv:= m.upC 45 0 [41,61,13] (by decide)
  have Zyv:= m.conC 7 (by decide)
  have Zzv:= m.upC 3 1 [1,11,35] (by decide)
  have ZAv:= m.bitC 34 1 (by decide)
  have ZBv:= m.upC 18 0 [19,2,50] (by decide)
  have ZCv:= m.upC 35 1 [34,43,51] (by decide)
  have ZDv:= m.upC 50 0 [54,34,18] (by decide)
  have ZEv:= m.upC 9 0 [8,13,41] (by decide)
  have ZFv:= m.bitC 54 5 (by decide)
  have ZGv:= m.upC 22 1 [20,18,30] (by decide)
  have ZHv:= m.upC 39 0 [37,55,7] (by decide)
  have ZIv:= m.upC 55 1 [54,51,63] (by decide)
  have ZJv:= m.upC 11 1 [10,9,15] (by decide)
  have ZKv:= m.lowC 26 1 [27,24,30,18,10] (by decide)
  have ZLv:= m.lowC 42 1 [43,46,34,58,10] (by decide)
  have ZMv:= m.lowC 61 0 [60,63,57,53,45] (by decide)
  have ZNv:= m.upC 14 0 [12,30,46] (by decide)
  have ZOv:= m.upC 30 0 [26,22,14] (by decide)
  have ZPv:= m.upC 46 0 [47,42,14] (by decide)
  have ZQv:= m.bitC 8 1 (by decide)
  have ZRv:= m.upC 1 1 [0,3,17] (by decide)
  have ZSv:= m.bitC 14 1 (by decide)
  have ZTv:= m.upC 15 0 [14,13,47] (by decide)
  have ZUv:= m.sepC 33 (by decide)
  have ZVv:= m.upC 46 1 [42,62,14] (by decide)
  have ZWv:= m.upC 5 1 [1,13,21] (by decide)
  have ZXv:= m.bitC 41 0 (by decide)
  have ZYv:= m.lowC 19 0 [18,17,23,27,51] (by decide)
  have ZZv:= m.upC 37 0 [36,39,5] (by decide)
  have Zaw:= m.upC 51 0 [49,55,19] (by decide)
  have Zbw:= m.upC 10 0 [11,8,14] (by decide)
  have Zcw:= m.pairC 7 0 59 0 (by decide)
  have Zdw:= m.lowC 23 1 [22,21,19,31,55] (by decide)
  have Zew:= m.upC 39 1 [35,47,55] (by decide)
  have Zfw:= m.upC 56 0 [40,24] (by decide)
  have Zgw:= m.sepC 12 (by decide)
  have Zhw:= m.upC 28 0 [30,20,12] (by decide)
  have Ziw:= m.lowC 43 1 [42,41,35,59,11] (by decide)
  have Zjw:= m.lowC 62 1 [63,60,58,54,46] (by decide)
  have Zkw:= m.upC 2 1 [3,0,18] (by decide)
  have Zlw:= m.bitC 20 5 (by decide)
  have Zmw:= m.upC 15 1 [14,13,11] (by decide)
  have Znw:= m.upC 34 0 [38,42,50] (by decide)
  have Zow:= m.upC 47 1 [46,45,43] (by decide)
  have Zpw:= m.sepC 7 (by decide)
  have Zqw:= m.bitC 46 1 (by decide)
  have Zrw:= m.upC 21 0 [20,23,53] (by decide)
  have Zsw:= m.upC 38 0 [39,36,34] (by decide)
  have Ztw:= m.upC 53 1 [55,61,21] (by decide)
  have Zuw:= m.lowC 10 0 [11,8,14,2,26] (by decide)
  have Zvw:= m.pairC 35 0 59 0 (by decide)
  have Zww:= m.lowC 25 0 [24,27,29,17,57] (by decide)
  have Zxw:= m.upC 41 0 [43,45,33] (by decide)
  have Zyw:= m.upC 56 1 [40,24] (by decide)
  have Zzw:= m.lowC 12 1 [14,8,4,28,44] (by decide)
  have ZAw:= m.upC 29 0 [28,13,61] (by decide)
  have ZBw:= m.upC 45 0 [44,47,61] (by decide)
  have ZCw:= m.bitC 0 0 (by decide)
  have ZDw:= m.upC 3 0 [1,11,35] (by decide)
  have ZEw:= m.bitC 29 0 (by decide)
  have ZFw:= m.upC 17 0 [19,25,1] (by decide)
  have ZGw:= m.lowC 34 1 [35,32,38,50,2] (by decide)
  have ZHw:= m.sepC 48 (by decide)
  have ZIw:= m.upC 8 0 [10,12,0] (by decide)
  have ZJw:= m.bitC 50 1 (by decide)
  have ZKw:= m.sepC 22 (by decide)
  have ZLw:= m.upC 38 1 [36,54,6] (by decide)
  have ZMw:= m.upC 54 1 [50,62,38] (by decide)
  have ZNw:= m.upC 10 1 [14,2,42] (by decide)
  have ZOw:= m.upC 26 0 [24,30,18] (by decide)
  have ZPw:= m.lowC 42 0 [43,40,34,58,10] (by decide)
  have ZQw:= m.lowC 60 0 [61,62,52,44,28] (by decide)
  have ZRw:= m.upC 13 1 [12,29,45] (by decide)
  have ZSw:= m.upC 29 1 [25,21,61] (by decide)
  have ZTw:= m.upC 45 1 [44,61,13] (by decide)
  have ZUw:= m.conC 11 (by decide)
  have ZVw:= m.lowC 3 1 [2,1,11,19,35] (by decide)
  have ZWw:= m.bitC 35 1 (by decide)
  have ZXw:= m.upC 18 1 [22,26,2] (by decide)
  have ZYw:= m.lowC 35 1 [34,33,39,51,3] (by decide)
  have ZZw:= m.lowC 50 0 [51,54,58,34,18] (by decide)
  have Zax:= m.upC 9 0 [11,13,41] (by decide)
  have Zbx:= m.bitC 55 3 (by decide)
  have Zcx:= m.upC 22 1 [20,30,54] (by decide)
  have Zdx:= m.upC 39 0 [47,55,7] (by decide)
  have Zex:= m.upC 55 1 [51,63,23] (by decide)
  have Zfx:= m.upC 11 1 [10,3,27] (by decide)
  have Zgx:= m.lowC 26 1 [27,30,18,10,58] (by decide)
  have Zhx:= m.upC 43 0 [42,41,35] (by decide)
  have Zix:= m.lowC 61 0 [63,57,53,45,29] (by decide)
  have Zjx:= m.lowC 14 0 [15,10,6,30,46] (by decide)
  have Zkx:= m.upC 30 1 [28,14,62] (by decide)
  have Zlx:= m.lowC 46 0 [47,44,38,62,14] (by decide)
  have Zmx:= m.bitC 10 3 (by decide)
  intro h20 h42 h60 h63 h96 h106 h114 h124 h127
  have u20:= posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u42:= posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60:= negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63:= negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u96:= negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106:= negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114:= negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124:= negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127:= posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u17:= (R (R Zla u60 60) u124 124)
  have u81:= (R (R Zma u60 60) u124 124)
  have u32:= (R (R (R Zna u96 96) u60 60) u124 124)
  have u33:= (R (R Zoa u60 60) u124 124)
  have u97:= (R (R Zpa u60 60) u124 124)
  have u50:= (R (R (R Zqa u114 114) u60 60) u124 124)
  have u53:= (R (R Zra u60 60) u124 124)
  have u117:= (R (R Zsa u60 60) u124 124)
  have u58:= (R u42 (R u50 (R u57 Zta 57) 50) 42)
  have good : Claims4 f s2749050 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),Zva,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,Zwa,Zxa,(R Zya u63 63)⟩,⟨⟨(R Zza u84 84),ZAa,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,ZBa,ZCa,ZDa⟩,⟨⟨(R u42 ZEa 42),ZFa,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u85 ZGa 85),ZHa,ZIa⟩,⟨ZJa,ZKa,(R u42 ZLa 42),ZMa⟩⟩,⟨⟨⟨(R u65 ZNa 65),ZOa,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,ZPa,(R u42 ZQa 42),(R u127 ZRa 127)⟩,⟨⟨ZSa,ZTa,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u20 ZUa 20),(R u37 ZVa 37),(R u20 (R u50 ZWa 50) 20)⟩,⟨⟨ZXa,ZYa,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R (R ZZa u84 84) u96 96),Zab,(R (R u57 Zbb 57) u58 58)⟩,⟨Zcb,(R u21 Zdb 21),(R (R Zeb u106 106) u124 124),(R u127 Zfb 127)⟩⟩,⟨⟨⟨(R u65 Zgb 65),Zhb,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,Zib,Zjb,Zkb⟩,⟨⟨Zlb,Zmb,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u21 Znb 21),(R u37 Zob 37),Zpb⟩,⟨⟨Zqb,(R (R Zrb u60 60) u124 124),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R Zsb u58 58),(R u42 Ztb 42),(R u121 Zub 121)⟩,⟨Zvb,(R u32 Zwb 32),Zxb,Zyb⟩⟩,⟨⟨⟨(R u20 Zzb 20),ZAb,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u50 (R u20 ZBb 20) 50),(R ZCb u97 97),(R u57 (R u50 ZDb 50) 57)⟩,⟨⟨(R u1 ZEb 1),ZFb,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u21 ZGb 21),ZHb,(R u127 ZIb 127)⟩,⟨ZJb,ZKb,ZLb,(R u121 (R u127 ZMb 127) 121)⟩,⟨ZNb,ZOb,ZPb,ZQb⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 ZRb 65) u69 69) u81 81) u97 97),ZSb,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,ZTb,(R ZUb u96 96),ZVb⟩,⟨⟨ZWb,ZXb,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R (R ZYb u84 84) u81 81),(R u37 ZZb 37),Zac⟩,⟨⟨(R u42 Zbc 42),Zcc,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u20 Zdc 20),Zec,Zfc⟩,⟨Zgc,(R u20 (R u32 Zhc 32) 20),(R u42 Zic 42),Zjc⟩⟩,⟨⟨⟨(R u65 Zkc 65),Zlc,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,Zmc,(R u50 (R u42 Znc 42) 50),Zoc⟩,⟨⟨Zpc,Zqc,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u21 Zrc 21),(R u37 Zsc 37),(R (R (R Ztc u114 114) u124 124) u84 84)⟩,⟨⟨Zuc,Zvc,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u57 Zwc 57),Zxc,(R u121 Zyc 121)⟩,⟨(R Zzc u5 5),(R u85 ZAc 85),(R u37 ZBc 37),(R u127 ZCc 127)⟩⟩,⟨⟨⟨(R u65 ZDc 65),ZEc,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,ZFc,ZGc,ZHc⟩,⟨⟨ZIc,ZJc,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,ZKc,(R u37 ZLc 37),(R (R ZMc u117 117) u114 114)⟩,⟨⟨ZNc,(R (R ZOc u60 60) u124 124),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,ZPc,(R u42 ZQc 42),(R u57 ZRc 57)⟩,⟨ZSc,(R u32 ZTc 32),(R u42 ZUc 42),ZVc⟩⟩,⟨⟨⟨(R u20 ZWc 20),ZXc,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R (R (R ZYc u81 81) u84 84) u114 114),ZZc,(R u50 Zad 50)⟩,⟨⟨(R u65 Zbd 65),Zcd,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u21 Zdd 21),Zed,Zfd⟩,⟨Zgd,Zhd,Zid,(R u121 (R u127 Zjd 127) 121)⟩,⟨Zkd,Zld,(R Zmd u106 106),Znd⟩⟩⟩,⟨⟨⟨⟨(R u1 Zod 1),Zpd,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,Zqd,(R u32 Zrd 32),Zsd⟩,⟨⟨(R Ztd u5 5),Zud,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u20 Zvd 20),(R u101 Zwd 101),Zxd⟩,⟨⟨Zyd,Zzd,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u20 ZAd 20),ZBd,(R u57 ZCd 57)⟩,⟨ZDd,(R u20 (R u32 ZEd 32) 20),(R ZFd u60 60),ZGd⟩⟩,⟨⟨⟨(R u1 ZHd 1),ZId,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u32 ZJd 32),(R (R (R ZKd u97 97) u106 106) u114 114),ZLd⟩,⟨⟨ZMd,ZNd,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u85 ZOd 85),(R u101 ZPd 101),(R u50 ZQd 50)⟩,⟨⟨ZRd,ZSd,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u121 ZTd 121),(R u57 (R u42 ZUd 42) 57),(R u121 ZVd 121)⟩,⟨ZWd,(R u85 ZXd 85),(R u101 ZYd 101),(R u32 ZZd 32)⟩⟩,⟨⟨⟨Zae,Zbe,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,Zce,Zde,Zee⟩,⟨⟨Zfe,Zge,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u85 Zhe 85),(R u101 Zie 101),(R (R Zje u53 53) u63 63)⟩,⟨Zke,Zle,(R (R u42 Zme 42) u58 58),(R u121 Zne 121)⟩,⟨Zoe,Zpe,Zqe,Zre⟩⟩,⟨⟨⟨Zse,Zte,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u20 Zue 20),Zve,(R (R u50 Zwe 50) u58 58)⟩,⟨⟨Zxe,Zye,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u85 Zze 85),ZAe,ZBe⟩,⟨ZCe,ZDe,ZEe,ZFe⟩,⟨ZGe,(R u32 ZHe 32),ZIe,ZJe⟩⟩⟩,⟨⟨⟨⟨(R u1 ZKe 1),ZLe,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,ZMe,(R u32 ZNe 32),(R u127 ZOe 127)⟩,⟨⟨ZPe,ZQe,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u20 ZRe 20),(R u37 ZSe 37),(R u20 (R u50 ZTe 50) 20)⟩,⟨⟨ZUe,ZVe,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,ZWe,ZXe,(R u57 ZYe 57)⟩,⟨ZZe,(R (R (R Zaf u96 96) u84 84) u124 124),Zbf,(R u127 Zcf 127)⟩⟩,⟨⟨⟨(R u1 Zdf 1),Zef,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,Zff,Zgf,Zhf⟩,⟨⟨Zif,Zjf,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u21 Zkf 21),(R u101 Zlf 101),(R u50 Zmf 50)⟩,⟨⟨Znf,Zof,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u121 Zpf 121),(R u121 Zqf 121),(R u121 Zrf 121)⟩,⟨Zsf,(R u32 Ztf 32),Zuf,(R u127 Zvf 127)⟩⟩,⟨⟨⟨(R u20 Zwf 20),Zxf,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,Zyf,Zzf,ZAf⟩,⟨⟨ZBf,ZCf,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u85 ZDf 85),(R u101 ZEf 101),ZFf⟩,⟨ZGf,ZHf,ZIf,(R u57 ZJf 57)⟩,⟨ZKf,ZLf,ZMf,ZNf⟩⟩,⟨⟨⟨ZOf,ZPf,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,ZQf,ZRf,ZSf⟩,⟨⟨(R u42 ZTf 42),ZUf,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u85 ZVf 85),ZWf,ZXf⟩,⟨ZYf,ZZf,Zag,(R Zbg u58 58)⟩,⟨Zcg,(R Zdg u63 63),Zeg,Zfg⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Zgg 65),Zhg,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,Zig,(R u127 Zjg 127),Zkg⟩,⟨⟨(R Zlg u84 84),Zmg,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,Zng,Zog,Zpg⟩,⟨⟨(R u42 Zqg 42),Zrg,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,Zsg,Ztg,Zug⟩,⟨Zvg,Zwg,Zxg,Zyg⟩⟩,⟨⟨⟨(R u65 Zzg 65),ZAg,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u32 ZBg 32),(R u50 (R u42 ZCg 42) 50),ZDg⟩,⟨⟨ZEg,ZFg,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u20 ZGg 20),(R u37 ZHg 37),ZIg⟩,⟨⟨ZJg,ZKg,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R (R ZLg u84 84) u96 96),ZMg,(R u121 ZNg 121)⟩,⟨ZOg,ZPg,ZQg,(R u127 ZRg 127)⟩⟩,⟨⟨⟨(R u65 ZSg 65),ZTg,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,ZUg,(R ZVg u33 33),ZWg⟩,⟨⟨ZXg,ZYg,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u21 ZZg 21),(R u37 Zah 37),Zbh⟩,⟨⟨Zch,(R (R Zdh u60 60) u124 124),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R Zeh u58 58),(R u42 Zfh 42),(R u121 Zgh 121)⟩,⟨Zhh,(R u32 Zih 32),(R u42 Zjh 42),Zkh⟩⟩,⟨⟨⟨(R u20 Zlh 20),Zmh,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u50 (R u20 Znh 20) 50),(R Zoh u97 97),(R (R (R (R Zph u114 114) u117 117) u97 97) u81 81)⟩,⟨⟨Zqh,Zrh,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u21 Zsh 21),Zth,(R u127 Zuh 127)⟩,⟨Zvh,Zwh,Zxh,(R u121 Zyh 121)⟩,⟨Zzh,ZAh,ZBh,ZCh⟩⟩⟩,⟨⟨⟨⟨ZDh,ZEh,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,ZFh,(R u32 ZGh 32),(R u127 ZHh 127)⟩,⟨⟨ZIh,ZJh,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u20 ZKh 20),(R u37 ZLh 37),ZMh⟩,⟨⟨ZNh,ZOh,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u20 ZPh 20),ZQh,ZRh⟩,⟨ZSh,(R u32 ZTh 32),(R u42 ZUh 42),ZVh⟩⟩,⟨⟨⟨ZWh,ZXh,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u32 ZYh 32),ZZh,Zai⟩,⟨⟨Zbi,Zci,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u21 Zdi 21),(R u101 Zei 101),Zfi⟩,⟨⟨Zgi,Zhi,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u57 Zii 57),Zji,(R u121 Zki 121)⟩,⟨(R Zli u5 5),(R u85 Zmi 85),(R u37 Zni 37),Zoi⟩⟩,⟨⟨⟨(R u65 Zpi 65),Zqi,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,Zri,Zsi,Zti⟩,⟨⟨Zui,Zvi,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u85 Zwi 85),(R u37 Zxi 37),Zyi⟩,⟨Zzi,ZAi,(R (R u42 ZBi 42) u58 58),(R u127 (R u121 ZCi 121) 127)⟩,⟨ZDi,(R u32 ZEi 32),(R u42 ZFi 42),ZGi⟩⟩,⟨⟨⟨ZHi,ZIi,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,ZJi,ZKi,(R u50 ZLi 50)⟩,⟨⟨(R u65 ZMi 65),ZNi,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u21 ZOi 21),ZPi,ZQi⟩,⟨ZRi,ZSi,ZTi,ZUi⟩,⟨ZVi,(R u32 ZWi 32),(R ZXi u106 106),ZYi⟩⟩⟩,⟨⟨⟨⟨(R u1 ZZi 1),Zaj,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,Zbj,(R u32 Zcj 32),(R u127 Zdj 127)⟩,⟨⟨Zej,Zfj,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u20 Zgj 20),(R u101 Zhj 101),Zij⟩,⟨⟨Zjj,Zkj,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u32 (R u20 Zlj 20) 32),Zmj,(R u57 Znj 57)⟩,⟨Zoj,Zpj,Zqj,Zrj⟩⟩,⟨⟨⟨(R u1 Zsj 1),Ztj,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,Zuj,Zvj,Zwj⟩,⟨⟨Zxj,Zyj,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u85 Zzj 85),(R u101 ZAj 101),ZBj⟩,⟨⟨ZCj,(R (R ZDj u60 60) u124 124),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u121 ZEj 121),(R u57 ZFj 57),(R u121 ZGj 121)⟩,⟨ZHj,ZIj,(R u101 ZJj 101),(R u32 ZKj 32)⟩⟩,⟨⟨⟨(R u20 ZLj 20),ZMj,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R ZNj u96 96),ZOj,ZPj⟩,⟨⟨ZQj,ZRj,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u85 ZSj 85),(R u101 ZTj 101),(R (R ZUj u53 53) u63 63)⟩,⟨ZVj,ZWj,ZXj,(R u121 ZYj 121)⟩,⟨ZZj,Zak,(R u42 Zbk 42),Zck⟩⟩,⟨⟨⟨Zdk,Zek,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u20 Zfk 20),Zgk,(R (R u50 Zhk 50) u58 58)⟩,⟨⟨Zik,Zjk,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u85 Zkk 85),Zlk,Zmk⟩,⟨Znk,Zok,Zpk,Zqk⟩,⟨Zrk,(R u32 Zsk 32),Ztk,Zuk⟩⟩⟩,⟨⟨⟨⟨(R u1 Zvk 1),Zwk,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,Zxk,(R u32 Zyk 32),(R u127 Zzk 127)⟩,⟨⟨ZAk,ZBk,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u20 ZCk 20),(R u37 ZDk 37),ZEk⟩,⟨⟨(R ZFk u106 106),ZGk,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,ZHk,ZIk,(R u57 ZJk 57)⟩,⟨ZKk,(R u21 ZLk 21),(R (R ZMk u106 106) u124 124),(R u127 ZNk 127)⟩⟩,⟨⟨⟨(R u65 ZOk 65),ZPk,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u32 ZQk 32),ZRk,ZSk⟩,⟨⟨(R ZTk u69 69),ZUk,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u21 ZVk 21),ZWk,(R ZXk u53 53)⟩,⟨⟨ZYk,(R (R ZZk u60 60) u124 124),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,Zal,(R u121 Zbl 121),(R u121 Zcl 121)⟩,⟨(R Zdl u69 69),(R u32 Zel 32),Zfl,Zgl⟩⟩,⟨⟨⟨(R u20 Zhl 20),Zil,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u20 Zjl 20),Zkl,Zll⟩,⟨⟨(R u1 Zml 1),Znl,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u85 Zol 85),(R u101 Zpl 101),(R u127 Zql 127)⟩,⟨Zrl,Zsl,Ztl,(R u57 Zul 57)⟩,⟨Zvl,Zwl,Zxl,Zyl⟩⟩,⟨⟨⟨(R Zzl u84 84),ZAl,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,ZBl,ZCl,ZDl⟩,⟨⟨ZEl,ZFl,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u85 ZGl 85),ZHl,ZIl⟩,⟨ZJl,ZKl,ZLl,(R ZMl u58 58)⟩,⟨ZNl,ZOl,ZPl,ZQl⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 ZRl 65),ZSl,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,ZTl,(R u127 ZUl 127),(R u127 ZVl 127)⟩,⟨⟨ZWl,ZXl,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,ZYl,ZZl,Zam⟩,⟨⟨(R u42 Zbm 42),Zcm,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,Zdm,Zem,Zfm⟩,⟨Zgm,(R u32 Zhm 32),Zim,Zjm⟩⟩,⟨⟨⟨(R u65 Zkm 65),Zlm,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,Zmm,(R u42 Znm 42),Zom⟩,⟨⟨Zpm,Zqm,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u20 Zrm 20),(R u37 Zsm 37),(R (R (R Ztm u114 114) u124 124) u84 84)⟩,⟨⟨Zum,Zvm,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,Zwm,Zxm,(R u121 Zym 121)⟩,⟨Zzm,(R u85 ZAm 85),(R u37 ZBm 37),(R u127 ZCm 127)⟩⟩,⟨⟨⟨(R u65 ZDm 65),ZEm,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,ZFm,(R ZGm u33 33),ZHm⟩,⟨⟨ZIm,ZJm,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u21 ZKm 21),(R u37 ZLm 37),(R (R ZMm u117 117) u114 114)⟩,⟨⟨ZNm,(R (R ZOm u60 60) u124 124),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R ZPm u58 58),(R u42 ZQm 42),(R u57 ZRm 57)⟩,⟨ZSm,(R u32 ZTm 32),(R u42 ZUm 42),ZVm⟩⟩,⟨⟨⟨ZWm,ZXm,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,ZYm,ZZm,(R u50 Zan 50)⟩,⟨⟨(R u65 Zbn 65),Zcn,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u21 Zdn 21),Zen,(R Zfn u117 117)⟩,⟨Zgn,Zhn,Zin,(R u121 Zjn 121)⟩,⟨Zkn,(R Zln u96 96),Zmn,Znn⟩⟩⟩,⟨⟨⟨⟨(R u1 Zon 1),Zpn,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,Zqn,(R u32 Zrn 32),Zsn⟩,⟨⟨(R Ztn u5 5),Zun,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u20 Zvn 20),(R (R (R (R u37 Zwn 37) u33 33) u53 53) u5 5),Zxn⟩,⟨⟨Zyn,Zzn,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u32 (R u20 ZAn 20) 32),ZBn,(R u57 ZCn 57)⟩,⟨ZDn,(R u20 (R u32 ZEn 32) 20),(R u42 ZFn 42),ZGn⟩⟩,⟨⟨⟨ZHn,ZIn,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u32 ZJn 32),(R (R (R ZKn u97 97) u106 106) u114 114),ZLn⟩,⟨⟨(R ZMn u5 5),ZNn,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R (R (R (R u21 ZOn 21) u17 17) u5 5) u53 53),(R u101 ZPn 101),(R u50 ZQn 50)⟩,⟨⟨ZRn,ZSn,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u57 ZTn 57),(R u57 (R u42 ZUn 42) 57),(R u121 ZVn 121)⟩,⟨(R ZWn u5 5),(R u85 ZXn 85),(R u37 ZYn 37),ZZn⟩⟩,⟨⟨⟨(R u65 Zao 65),Zbo,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,Zco,Zdo,Zeo⟩,⟨⟨Zfo,Zgo,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u85 Zho 85),(R u37 Zio 37),Zjo⟩,⟨Zko,Zlo,(R (R u42 Zmo 42) u58 58),(R u127 (R u121 Zno 121) 127)⟩,⟨Zoo,Zpo,(R u42 Zqo 42),Zro⟩⟩,⟨⟨⟨Zso,Zto,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u20 Zuo 20),Zvo,(R (R u50 Zwo 50) u58 58)⟩,⟨⟨(R u65 Zxo 65),Zyo,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u21 Zzo 21),ZAo,ZBo⟩,⟨ZCo,ZDo,ZEo,ZFo⟩,⟨ZGo,(R u32 ZHo 32),(R ZIo u106 106),ZJo⟩⟩⟩,⟨⟨⟨⟨(R u1 ZKo 1),ZLo,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,ZMo,(R u32 ZNo 32),(R u127 ZOo 127)⟩,⟨⟨ZPo,ZQo,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u20 ZRo 20),(R (R (R (R u101 ZSo 101) u97 97) u117 117) u69 69),(R u50 ZTo 50)⟩,⟨⟨ZUo,ZVo,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u32 (R u20 ZWo 20) 32),ZXo,(R u57 ZYo 57)⟩,⟨ZZo,(R (R (R Zap u96 96) u84 84) u124 124),Zbp,(R u127 Zcp 127)⟩⟩,⟨⟨⟨(R u1 Zdp 1),Zep,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u32 Zfp 32),Zgp,Zhp⟩,⟨⟨Zip,Zjp,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R (R (R (R u85 Zkp 85) u81 81) u69 69) u117 117),(R u101 Zlp 101),Zmp⟩,⟨⟨Znp,Zop,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u121 Zpp 121),(R u57 Zqp 57),(R u121 Zrp 121)⟩,⟨Zsp,Ztp,(R u101 Zup 101),(R u127 Zvp 127)⟩⟩,⟨⟨⟨(R u20 Zwp 20),Zxp,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R Zyp u96 96),Zzp,ZAp⟩,⟨⟨ZBp,ZCp,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u85 ZDp 85),(R u101 ZEp 101),(R u127 ZFp 127)⟩,⟨ZGp,ZHp,ZIp,(R u121 ZJp 121)⟩,⟨ZKp,ZLp,(R u42 ZMp 42),ZNp⟩⟩,⟨⟨⟨ZOp,ZPp,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u20 ZQp 20),ZRp,ZSp⟩,⟨⟨(R u42 ZTp 42),ZUp,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u85 ZVp 85),ZWp,ZXp⟩,⟨ZYp,ZZp,Zaq,Zbq⟩,⟨Zcq,Zdq,Zeq,Zfq⟩⟩⟩,⟨⟨⟨⟨(R u65 Zgq 65),Zhq,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u32 Ziq 32),(R u32 Zjq 32),Zkq⟩,⟨⟨Zlq,Zmq,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u20 Znq 20),(R u37 Zoq 37),(R u50 Zpq 50)⟩,⟨⟨Zqq,Zrq,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R (R Zsq u84 84) u96 96),Ztq,(R u57 Zuq 57)⟩,⟨Zvq,(R u21 Zwq 21),(R (R Zxq u106 106) u124 124),(R u127 Zyq 127)⟩⟩,⟨⟨⟨(R u65 Zzq 65),ZAq,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u32 ZBq 32),ZCq,ZDq⟩,⟨⟨(R ZEq u69 69),ZFq,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u21 ZGq 21),ZHq,ZIq⟩,⟨⟨ZJq,ZKq,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,ZLq,(R (R ZMq u106 106) u97 97),(R u121 ZNq 121)⟩,⟨(R ZOq u69 69),ZPq,(R u42 ZQq 42),(R (R ZRq u124 124) u96 96)⟩⟩,⟨⟨⟨(R u20 ZSq 20),ZTq,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u50 (R u20 ZUq 20) 50),(R ZVq u97 97),ZWq⟩,⟨⟨(R u1 ZXq 1),ZYq,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,ZZq,(R u101 Zar 101),(R u127 Zbr 127)⟩,⟨Zcr,Zdr,Zer,(R u57 Zfr 57)⟩,⟨Zgr,Zhr,Zir,Zjr⟩⟩,⟨⟨⟨(R Zkr u84 84),Zlr,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R Zmr u17 17),Znr,Zor⟩,⟨⟨Zpr,Zqr,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u85 Zrr 85),Zsr,Ztr⟩,⟨Zur,Zvr,(R u42 Zwr 42),(R Zxr u58 58)⟩,⟨Zyr,(R u127 Zzr 127),ZAr,ZBr⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 ZCr 65),ZDr,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,ZEr,(R u127 ZFr 127),ZGr⟩,⟨⟨ZHr,ZIr,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R (R ZJr u84 84) u81 81),(R u37 ZKr 37),ZLr⟩,⟨⟨(R u42 ZMr 42),ZNr,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u32 (R u20 ZOr 20) 32),ZPr,ZQr⟩,⟨ZRr,ZSr,ZTr,ZUr⟩⟩,⟨⟨⟨(R u65 ZVr 65),ZWr,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u32 ZXr 32),(R u50 (R u42 ZYr 42) 50),ZZr⟩,⟨⟨Zas,Zbs,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u20 Zcs 20),(R u37 Zds 37),(R (R (R Zes u114 114) u124 124) u84 84)⟩,⟨⟨Zfs,(R (R Zgs u60 60) u124 124),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u57 Zhs 57),Zis,(R u121 Zjs 121)⟩,⟨Zks,(R u85 Zls 85),(R u37 Zms 37),(R u127 Zns 127)⟩⟩,⟨⟨⟨(R u65 Zos 65),Zps,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,Zqs,(R Zrs u33 33),Zss⟩,⟨⟨Zts,Zus,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u21 Zvs 21),(R u37 Zws 37),(R (R Zxs u117 117) u114 114)⟩,⟨⟨Zys,(R (R Zzs u60 60) u124 124),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R ZAs u58 58),(R (R u42 ZBs 42) u58 58),(R u57 ZCs 57)⟩,⟨ZDs,(R u32 ZEs 32),ZFs,ZGs⟩⟩,⟨⟨⟨(R u20 ZHs 20),ZIs,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R (R (R ZJs u81 81) u84 84) u114 114),ZKs,(R u50 ZLs 50)⟩,⟨⟨(R u65 ZMs 65),ZNs,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u21 ZOs 21),ZPs,ZQs⟩,⟨ZRs,ZSs,ZTs,(R u121 (R u127 ZUs 127) 121)⟩,⟨ZVs,(R ZWs u96 96),ZXs,ZYs⟩⟩⟩,⟨⟨⟨⟨(R u1 ZZs 1),Zat,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,Zbt,(R u32 Zct 32),(R u127 Zdt 127)⟩,⟨⟨(R Zet u5 5),Zft,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u20 Zgt 20),(R u101 Zht 101),Zit⟩,⟨⟨Zjt,Zkt,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u20 Zlt 20),Zmt,(R u57 Znt 57)⟩,⟨Zot,(R u32 Zpt 32),Zqt,Zrt⟩⟩,⟨⟨⟨(R u1 Zst 1),Ztt,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,Zut,(R (R (R Zvt u97 97) u106 106) u114 114),Zwt⟩,⟨⟨Zxt,Zyt,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u85 Zzt 85),(R u101 ZAt 101),(R u50 ZBt 50)⟩,⟨⟨ZCt,(R (R ZDt u60 60) u124 124),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u57 ZEt 57),(R u57 (R u42 ZFt 42) 57),(R u121 ZGt 121)⟩,⟨(R ZHt u5 5),(R u85 ZIt 85),ZJt,(R u32 ZKt 32)⟩⟩,⟨⟨⟨ZLt,ZMt,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,ZNt,ZOt,ZPt⟩,⟨⟨ZQt,ZRt,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u85 ZSt 85),(R u101 ZTt 101),ZUt⟩,⟨ZVt,ZWt,(R (R u42 ZXt 42) u58 58),(R u127 (R u121 ZYt 121) 127)⟩,⟨ZZt,Zau,Zbu,Zcu⟩⟩,⟨⟨⟨Zdu,Zeu,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u20 Zfu 20),Zgu,(R (R u50 Zhu 50) u58 58)⟩,⟨⟨Ziu,Zju,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u85 Zku 85),Zlu,Zmu⟩,⟨Znu,Zou,Zpu,Zqu⟩,⟨Zru,(R u32 Zsu 32),Ztu,Zuu⟩⟩⟩,⟨⟨⟨⟨(R u1 Zvu 1),Zwu,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,Zxu,(R u32 Zyu 32),Zzu⟩,⟨⟨ZAu,ZBu,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u20 ZCu 20),ZDu,(R u50 ZEu 50)⟩,⟨⟨ZFu,ZGu,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u20 ZHu 20),ZIu,(R u57 ZJu 57)⟩,⟨ZKu,(R (R (R ZLu u96 96) u84 84) u124 124),ZMu,(R u127 ZNu 127)⟩⟩,⟨⟨⟨(R u1 ZOu 1),ZPu,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u32 ZQu 32),ZRu,ZSu⟩,⟨⟨ZTu,ZUu,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,ZVu,(R u101 ZWu 101),(R u50 ZXu 50)⟩,⟨⟨ZYu,(R (R ZZu u60 60) u124 124),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u121 Zav 121),(R u121 Zbv 121),(R u121 Zcv 121)⟩,⟨Zdv,(R u32 Zev 32),(R u101 Zfv 101),(R u127 Zgv 127)⟩⟩,⟨⟨⟨Zhv,Ziv,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R Zjv u96 96),Zkv,Zlv⟩,⟨⟨Zmv,Znv,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u85 Zov 85),(R u101 Zpv 101),Zqv⟩,⟨Zrv,Zsv,Ztv,Zuv⟩,⟨Zvv,Zwv,(R u42 Zxv 42),Zyv⟩⟩,⟨⟨⟨Zzv,ZAv,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u20 ZBv 20),ZCv,ZDv⟩,⟨⟨(R u42 ZEv 42),ZFv,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u85 ZGv 85),ZHv,ZIv⟩,⟨ZJv,ZKv,ZLv,(R ZMv u58 58)⟩,⟨ZNv,ZOv,ZPv,ZQv⟩⟩⟩,⟨⟨⟨⟨(R u65 ZRv 65),ZSv,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,ZTv,ZUv,(R u127 ZVv 127)⟩,⟨⟨ZWv,ZXv,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u20 ZYv 20),(R u37 ZZv 37),(R u20 (R u50 Zaw 50) 20)⟩,⟨⟨Zbw,(R (R Zcw u60 60) u124 124),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R (R Zdw u84 84) u96 96),Zew,(R u57 Zfw 57)⟩,⟨Zgw,(R u21 Zhw 21),(R (R Ziw u106 106) u124 124),(R u127 Zjw 127)⟩⟩,⟨⟨⟨(R u65 Zkw 65),Zlw,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,Zmw,Znw,Zow⟩,⟨⟨Zpw,Zqw,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u21 Zrw 21),(R u37 Zsw 37),Ztw⟩,⟨⟨Zuw,(R (R Zvw u60 60) u124 124),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R Zww u58 58),(R u42 Zxw 42),(R u121 Zyw 121)⟩,⟨(R Zzw u69 69),ZAw,ZBw,ZCw⟩⟩,⟨⟨⟨ZDw,ZEw,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u20 ZFw 20),(R ZGw u97 97),ZHw⟩,⟨⟨(R u1 ZIw 1),ZJw,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,ZKw,(R u101 ZLw 101),(R u127 ZMw 127)⟩,⟨ZNw,ZOw,ZPw,(R (R ZQw u63 63) u53 53)⟩,⟨ZRw,ZSw,ZTw,ZUw⟩⟩,⟨⟨⟨(R ZVw u84 84),ZWw,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,ZXw,ZYw,ZZw⟩,⟨⟨(R u42 Zax 42),Zbx,(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Zua 1) u5 5) u17 17) u33 33)⟩,(R u85 Zcx 85),Zdx,Zex⟩,⟨Zfx,Zgx,(R u42 Zhx 42),(R Zix u58 58)⟩,⟨Zjx,(R u127 Zkx 127),(R Zlx u63 63),Zmx⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2749050 ok2749050)
