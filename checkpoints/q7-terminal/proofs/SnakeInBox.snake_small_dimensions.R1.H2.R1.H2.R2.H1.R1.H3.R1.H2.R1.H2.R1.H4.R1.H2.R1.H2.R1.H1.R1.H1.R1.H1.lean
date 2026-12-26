import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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

theorem RR {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Zaa:= m.pinC 0 0 (by decide)
  have Zba:= m.pinC 0 1 (by decide)
  have Zca:= m.upC 3 0 [11,19,35] (by decide)
  have Zda:= m.sepC 19 (by decide)
  have Zea:= m.pinC 20 0 (by decide)
  have Zfa:= m.pinC 20 1 (by decide)
  have Zga:= m.sepC 35 (by decide)
  have Zha:= m.pinC 36 0 (by decide)
  have Zia:= m.pinC 36 1 (by decide)
  have Zja:= m.pinC 56 0 (by decide)
  have Zka:= m.pinC 56 1 (by decide)
  have Zla:= m.unitC 4 0 (by decide)
  have Zma:= m.unitC 4 1 (by decide)
  have Zna:= m.lowC 0 0 [1,2,4,8,16,32] (by decide)
  have Zoa:= m.upC 0 1 [1,16] (by decide)
  have Zpa:= m.upC 0 1 [1,32] (by decide)
  have Zqa:= m.upC 0 1 [2,8] (by decide)
  have Zra:= m.upC 0 1 [2,16] (by decide)
  have Zsa:= m.upC 0 1 [2,32] (by decide)
  have Zta:= m.upC 0 1 [8,16] (by decide)
  have Zua:= m.upC 0 1 [8,32] (by decide)
  have Zva:= m.lowC 0 1 [1,2,4,8,16,32] (by decide)
  have Zwa:= m.upC 1 0 [0,5,17] (by decide)
  have Zxa:= m.upC 1 1 [0,9,17] (by decide)
  have Zya:= m.upC 2 1 [3,0,18] (by decide)
  have Zza:= m.upC 2 1 [0,6,18] (by decide)
  have ZAa:= m.upC 2 1 [0,10,18] (by decide)
  have ZBa:= m.upC 2 1 [0,18,34] (by decide)
  have ZCa:= m.lowC 5 0 [4,7,1,21,37] (by decide)
  have ZDa:= m.upC 5 1 [7,21,37] (by decide)
  have ZEa:= m.lowC 6 1 [4,2,14,22,38] (by decide)
  have ZFa:= m.sepC 7 (by decide)
  have ZGa:= m.lowC 7 1 [6,5,3,23,39] (by decide)
  have ZHa:= m.upC 8 1 [9,10,0] (by decide)
  have ZIa:= m.sepC 9 (by decide)
  have ZJa:= m.upC 9 0 [11,13,1] (by decide)
  have ZKa:= m.upC 9 0 [11,13,25] (by decide)
  have ZLa:= m.upC 9 0 [11,13,41] (by decide)
  have ZMa:= m.upC 9 0 [11,1,41] (by decide)
  have ZNa:= m.upC 9 0 [11,25,41] (by decide)
  have ZOa:= m.lowC 9 1 [8,11,13,1,41] (by decide)
  have ZPa:= m.sepC 10 (by decide)
  have ZQa:= m.upC 10 1 [8,26,42] (by decide)
  have ZRa:= m.upC 10 1 [14,26,42] (by decide)
  have ZSa:= m.lowC 11 0 [10,9,15,3,43] (by decide)
  have ZTa:= m.lowC 11 0 [9,15,3,27,43] (by decide)
  have ZUa:= m.upC 12 0 [13,14,44] (by decide)
  have ZVa:= m.upC 13 0 [9,5,29] (by decide)
  have ZWa:= m.lowC 13 0 [12,15,9,29,45] (by decide)
  have ZXa:= m.lowC 13 0 [15,9,5,29,45] (by decide)
  have ZYa:= m.upC 13 1 [15,9,45] (by decide)
  have ZZa:= m.sepC 14 (by decide)
  have Zab:= m.sepC 15 (by decide)
  have Zbb:= m.upC 15 0 [14,11,47] (by decide)
  have Zcb:= m.upC 15 1 [14,13,31] (by decide)
  have Zdb:= m.upC 15 1 [14,7,31] (by decide)
  have Zeb:= m.upC 15 1 [13,7,31] (by decide)
  have Zfb:= m.lowC 15 1 [14,13,11,7,47] (by decide)
  have Zgb:= m.sepC 16 (by decide)
  have Zhb:= m.upC 16 0 [17,20,0] (by decide)
  have Zib:= m.upC 16 0 [18,20,0] (by decide)
  have Zjb:= m.upC 16 0 [20,0,48] (by decide)
  have Zkb:= m.upC 16 1 [17,20,0] (by decide)
  have Zlb:= m.upC 16 1 [18,20,0] (by decide)
  have Zmb:= m.upC 16 1 [20,24,0] (by decide)
  have Znb:= m.upC 16 1 [20,0,48] (by decide)
  have Zob:= m.sepC 17 (by decide)
  have Zpb:= m.upC 17 0 [19,25,49] (by decide)
  have Zqb:= m.lowC 17 1 [16,19,21,1,49] (by decide)
  have Zrb:= m.lowC 18 1 [19,16,22,2,50] (by decide)
  have Zsb:= m.lowC 19 0 [18,17,27,3,51] (by decide)
  have Ztb:= m.upC 20 1 [21,22] (by decide)
  have Zub:= m.upC 20 1 [21,28] (by decide)
  have Zvb:= m.upC 20 1 [22,28] (by decide)
  have Zwb:= m.upC 20 1 [16,28] (by decide)
  have Zxb:= m.lowC 20 1 [21,22,16,28,4,52] (by decide)
  have Zyb:= m.upC 21 0 [20,5,53] (by decide)
  have Zzb:= m.upC 21 1 [20,23,17] (by decide)
  have ZAb:= m.upC 21 1 [20,17,53] (by decide)
  have ZBb:= m.upC 21 1 [20,29,5] (by decide)
  have ZCb:= m.upC 21 1 [20,29,53] (by decide)
  have ZDb:= m.lowC 21 1 [23,17,29,5,53] (by decide)
  have ZEb:= m.upC 22 1 [23,20,18] (by decide)
  have ZFb:= m.upC 22 1 [20,18,30] (by decide)
  have ZGb:= m.upC 22 1 [20,18,6] (by decide)
  have ZHb:= m.upC 22 1 [20,18,54] (by decide)
  have ZIb:= m.upC 22 1 [20,30,54] (by decide)
  have ZJb:= m.upC 23 1 [22,31,55] (by decide)
  have ZKb:= m.upC 23 1 [21,31,55] (by decide)
  have ZLb:= m.upC 23 1 [31,7,55] (by decide)
  have ZMb:= m.upC 24 1 [25,26,56] (by decide)
  have ZNb:= m.upC 24 1 [25,28,56] (by decide)
  have ZOb:= m.upC 24 1 [26,28,56] (by decide)
  have ZPb:= m.upC 24 1 [26,8,56] (by decide)
  have ZQb:= m.lowC 25 0 [24,27,29,17,9] (by decide)
  have ZRb:= m.lowC 25 0 [24,27,29,9,57] (by decide)
  have ZSb:= m.lowC 25 0 [24,27,17,9,57] (by decide)
  have ZTb:= m.lowC 25 0 [24,29,17,9,57] (by decide)
  have ZUb:= m.lowC 25 0 [27,29,17,9,57] (by decide)
  have ZVb:= m.lowC 25 1 [24,27,29,17,9] (by decide)
  have ZWb:= m.lowC 25 1 [24,27,29,17,57] (by decide)
  have ZXb:= m.lowC 25 1 [24,27,29,9,57] (by decide)
  have ZYb:= m.lowC 25 1 [24,27,17,9,57] (by decide)
  have ZZb:= m.lowC 25 1 [27,29,17,9,57] (by decide)
  have Zac:= m.lowC 26 1 [27,24,30,18,10] (by decide)
  have Zbc:= m.lowC 26 1 [27,24,30,18,58] (by decide)
  have Zcc:= m.lowC 26 1 [27,24,30,10,58] (by decide)
  have Zdc:= m.lowC 26 1 [27,24,18,10,58] (by decide)
  have Zec:= m.lowC 26 1 [27,30,18,10,58] (by decide)
  have Zfc:= m.upC 27 0 [25,19,11] (by decide)
  have Zgc:= m.upC 28 1 [29,30,20] (by decide)
  have Zhc:= m.sepC 29 (by decide)
  have Zic:= m.upC 29 0 [25,13,61] (by decide)
  have Zjc:= m.upC 29 1 [28,31,25] (by decide)
  have Zkc:= m.upC 29 1 [28,31,13] (by decide)
  have Zlc:= m.upC 29 1 [28,31,61] (by decide)
  have Zmc:= m.upC 29 1 [31,25,21] (by decide)
  have Znc:= m.upC 29 1 [31,25,13] (by decide)
  have Zoc:= m.upC 29 1 [31,25,61] (by decide)
  have Zpc:= m.upC 29 1 [31,21,13] (by decide)
  have Zqc:= m.upC 29 1 [31,21,61] (by decide)
  have Zrc:= m.upC 29 1 [31,13,61] (by decide)
  have Zsc:= m.lowC 29 1 [28,25,21,13,61] (by decide)
  have Ztc:= m.upC 30 1 [31,28,26] (by decide)
  have Zuc:= m.upC 30 1 [31,28,62] (by decide)
  have Zvc:= m.upC 30 1 [31,26,22] (by decide)
  have Zwc:= m.upC 30 1 [31,26,14] (by decide)
  have Zxc:= m.upC 30 1 [31,26,62] (by decide)
  have Zyc:= m.upC 30 1 [31,22,62] (by decide)
  have Zzc:= m.upC 30 1 [31,14,62] (by decide)
  have ZAc:= m.upC 30 1 [28,26,62] (by decide)
  have ZBc:= m.upC 30 1 [26,22,62] (by decide)
  have ZCc:= m.upC 30 1 [26,14,62] (by decide)
  have ZDc:= m.lowC 31 1 [30,29,27,23,63] (by decide)
  have ZEc:= m.lowC 31 1 [30,29,27,15,63] (by decide)
  have ZFc:= m.lowC 31 1 [30,29,23,15,63] (by decide)
  have ZGc:= m.lowC 31 1 [30,27,23,15,63] (by decide)
  have ZHc:= m.lowC 31 1 [29,27,23,15,63] (by decide)
  have ZIc:= m.upC 32 0 [36,40,0] (by decide)
  have ZJc:= m.upC 32 1 [34,36,0] (by decide)
  have ZKc:= m.upC 32 1 [36,48,0] (by decide)
  have ZLc:= m.upC 33 0 [35,41,49] (by decide)
  have ZMc:= m.sepC 34 (by decide)
  have ZNc:= m.upC 34 0 [35,38,50] (by decide)
  have ZOc:= m.upC 34 0 [35,50,2] (by decide)
  have ZPc:= m.lowC 34 1 [35,32,38,50,2] (by decide)
  have ZQc:= m.lowC 35 0 [34,33,39,43,51] (by decide)
  have ZRc:= m.lowC 35 0 [34,33,43,51,3] (by decide)
  have ZSc:= m.lowC 35 0 [33,39,43,51,3] (by decide)
  have ZTc:= m.lowC 36 0 [37,38,32,44,52,4] (by decide)
  have ZUc:= m.lowC 36 1 [37,38,32,44,52,4] (by decide)
  have ZVc:= m.upC 37 0 [36,53,5] (by decide)
  have ZWc:= m.lowC 37 0 [39,33,45,53,5] (by decide)
  have ZXc:= m.upC 37 1 [36,45,53] (by decide)
  have ZYc:= m.upC 38 1 [36,46,54] (by decide)
  have ZZc:= m.sepC 39 (by decide)
  have Zad:= m.upC 39 0 [38,35,47] (by decide)
  have Zbd:= m.upC 39 0 [37,35,47] (by decide)
  have Zcd:= m.upC 39 0 [35,47,7] (by decide)
  have Zdd:= m.upC 40 0 [41,44,56] (by decide)
  have Zed:= m.upC 40 0 [41,56,8] (by decide)
  have Zfd:= m.upC 40 1 [42,44,56] (by decide)
  have Zgd:= m.lowC 41 0 [40,43,45,33,57] (by decide)
  have Zhd:= m.lowC 41 0 [40,43,45,33,9] (by decide)
  have Zid:= m.lowC 41 0 [40,43,45,57,9] (by decide)
  have Zjd:= m.lowC 41 0 [40,43,33,57,9] (by decide)
  have Zkd:= m.lowC 41 0 [40,45,33,57,9] (by decide)
  have Zld:= m.lowC 41 0 [43,45,33,57,9] (by decide)
  have Zmd:= m.upC 42 1 [43,46,10] (by decide)
  have Znd:= m.lowC 42 1 [40,46,34,58,10] (by decide)
  have Zod:= m.upC 44 1 [45,46,36] (by decide)
  have Zpd:= m.sepC 45 (by decide)
  have Zqd:= m.upC 45 0 [47,41,61] (by decide)
  have Zrd:= m.upC 45 0 [47,41,13] (by decide)
  have Zsd:= m.upC 45 0 [41,61,13] (by decide)
  have Ztd:= m.upC 46 1 [44,42,62] (by decide)
  have Zud:= m.upC 46 1 [42,38,62] (by decide)
  have Zvd:= m.upC 46 1 [42,62,14] (by decide)
  have Zwd:= m.upC 46 1 [38,62,14] (by decide)
  have Zxd:= m.upC 48 0 [49,50,56] (by decide)
  have Zyd:= m.lowC 49 0 [48,51,53,57,33] (by decide)
  have Zzd:= m.lowC 49 0 [48,51,57,33,17] (by decide)
  have ZAd:= m.sepC 51 (by decide)
  have ZBd:= m.upC 51 0 [50,49,35] (by decide)
  have ZCd:= m.upC 51 0 [49,35,19] (by decide)
  have ZDd:= m.lowC 51 1 [50,49,55,35,19] (by decide)
  have ZEd:= m.upC 52 1 [54,36,20] (by decide)
  have ZFd:= m.upC 52 1 [60,36,20] (by decide)
  have ZGd:= m.sepC 53 (by decide)
  have ZHd:= m.upC 53 1 [55,61,37] (by decide)
  have ZId:= m.upC 53 1 [55,61,21] (by decide)
  have ZJd:= m.upC 54 1 [55,62,38] (by decide)
  have ZKd:= m.upC 54 1 [55,62,22] (by decide)
  have ZLd:= m.lowC 54 1 [55,52,50,38,22] (by decide)
  have ZMd:= m.upC 55 1 [54,53,23] (by decide)
  have ZNd:= m.upC 55 1 [54,51,39] (by decide)
  have ZOd:= m.upC 55 1 [54,51,23] (by decide)
  have ZPd:= m.lowC 55 1 [54,53,63,39,23] (by decide)
  have ZQd:= m.upC 56 0 [57,60] (by decide)
  have ZRd:= m.upC 56 0 [57,40] (by decide)
  have ZSd:= m.upC 56 0 [57,24] (by decide)
  have ZTd:= m.upC 56 0 [60,48] (by decide)
  have ZUd:= m.upC 56 0 [60,40] (by decide)
  have ZVd:= m.upC 56 0 [48,40] (by decide)
  have ZWd:= m.upC 56 0 [48,24] (by decide)
  have ZXd:= m.upC 56 0 [40,24] (by decide)
  have ZYd:= m.upC 56 1 [57,60] (by decide)
  have ZZd:= m.upC 56 1 [57,24] (by decide)
  have Zae:= m.upC 56 1 [60,40] (by decide)
  have Zbe:= m.upC 56 1 [60,24] (by decide)
  have Zce:= m.lowC 56 1 [57,58,60,48,40,24] (by decide)
  have Zde:= m.upC 57 0 [56,61,41] (by decide)
  have Zee:= m.upC 57 0 [56,61,25] (by decide)
  have Zfe:= m.upC 57 0 [56,49,41] (by decide)
  have Zge:= m.upC 57 0 [56,49,25] (by decide)
  have Zhe:= m.upC 57 0 [56,41,25] (by decide)
  have Zie:= m.upC 57 1 [56,59,61] (by decide)
  have Zje:= m.upC 57 1 [56,59,25] (by decide)
  have Zke:= m.upC 57 1 [56,61,25] (by decide)
  have Zle:= m.lowC 59 1 [58,57,63,51,27] (by decide)
  have Zme:= m.lowC 59 1 [58,57,63,43,27] (by decide)
  have Zne:= m.upC 60 1 [61,62,56] (by decide)
  have Zoe:= m.upC 60 1 [61,56,44] (by decide)
  have Zpe:= m.upC 60 1 [62,56,28] (by decide)
  have Zqe:= m.sepC 61 (by decide)
  have Zre:= m.upC 61 0 [53,45,29] (by decide)
  have Zse:= m.lowC 61 0 [60,57,53,45,29] (by decide)
  have Zte:= m.lowC 61 1 [60,63,57,53,45] (by decide)
  have Zue:= m.lowC 61 1 [60,63,57,53,29] (by decide)
  have Zve:= m.lowC 61 1 [60,63,57,45,29] (by decide)
  have Zwe:= m.lowC 61 1 [60,63,53,45,29] (by decide)
  have Zxe:= m.lowC 61 1 [63,57,53,45,29] (by decide)
  have Zye:= m.lowC 62 1 [63,60,58,54,46] (by decide)
  have Zze:= m.lowC 62 1 [63,60,58,54,30] (by decide)
  have ZAe:= m.lowC 62 1 [63,60,58,46,30] (by decide)
  have ZBe:= m.lowC 62 1 [63,58,54,46,30] (by decide)
  have ZCe:= m.upC 63 1 [62,61,59] (by decide)
  have ZDe:= m.upC 63 1 [62,61,55] (by decide)
  have ZEe:= m.upC 63 1 [62,59,55] (by decide)
  have ZFe:= m.upC 63 1 [62,59,31] (by decide)
  have ZGe:= m.upC 63 1 [61,59,55] (by decide)
  have ZHe:= m.upC 63 1 [61,59,31] (by decide)
  have ZIe:= m.upC 63 1 [59,55,31] (by decide)
  have ZJe:= m.conC 0 (by decide)
  have ZKe:= m.bitC 0 2 (by decide)
  have ZLe:= m.conC 2 (by decide)
  have ZMe:= m.conC 7 (by decide)
  have ZNe:= m.conC 9 (by decide)
  have ZOe:= m.conC 10 (by decide)
  have ZPe:= m.conC 11 (by decide)
  have ZQe:= m.bitC 5 0 (by decide)
  have ZRe:= m.bitC 11 1 (by decide)
  have ZSe:= m.bitC 11 5 (by decide)
  have ZTe:= m.bitC 13 5 (by decide)
  have ZUe:= m.bitC 19 1 (by decide)
  have ZVe:= m.bitC 25 1 (by decide)
  have ZWe:= m.bitC 25 3 (by decide)
  have ZXe:= m.bitC 25 4 (by decide)
  have ZYe:= m.bitC 25 5 (by decide)
  have ZZe:= m.bitC 35 1 (by decide)
  have Zaf:= m.bitC 35 3 (by decide)
  have Zbf:= m.bitC 36 0 (by decide)
  have Zcf:= m.bitC 36 2 (by decide)
  have Zdf:= m.bitC 37 4 (by decide)
  have Zef:= m.bitC 41 1 (by decide)
  have Zff:= m.bitC 41 3 (by decide)
  have Zgf:= m.bitC 41 4 (by decide)
  have Zhf:= m.bitC 41 5 (by decide)
  have Zif:= m.bitC 49 1 (by decide)
  have Zjf:= m.bitC 49 3 (by decide)
  have Zkf:= m.bitC 49 4 (by decide)
  have Zlf:= m.bitC 49 5 (by decide)
  have Zmf:= m.bitC 61 3 (by decide)
  have Znf:= m.pairC 7 0 26 0 (by decide)
  have Zof:= m.pairC 7 0 62 0 (by decide)
  have Zpf:= m.pairC 13 0 26 0 (by decide)
  have Zqf:= m.pairC 13 0 47 0 (by decide)
  have Zrf:= m.pairC 13 0 55 0 (by decide)
  have Zsf:= m.pairC 13 0 61 0 (by decide)
  have Ztf:= m.pairC 13 0 62 0 (by decide)
  have Zuf:= m.pairC 14 0 26 0 (by decide)
  have Zvf:= m.pairC 14 0 49 0 (by decide)
  have Zwf:= m.pairC 14 0 62 0 (by decide)
  have Zxf:= m.pairC 16 0 25 0 (by decide)
  have Zyf:= m.pairC 16 1 25 0 (by decide)
  have Zzf:= m.pairC 16 0 26 0 (by decide)
  have ZAf:= m.pairC 16 1 26 0 (by decide)
  have ZBf:= m.pairC 16 0 32 1 (by decide)
  have ZCf:= m.pairC 16 1 32 1 (by decide)
  have ZDf:= m.pairC 16 1 47 0 (by decide)
  have ZEf:= m.pairC 16 0 49 0 (by decide)
  have ZFf:= m.pairC 16 1 49 0 (by decide)
  have ZGf:= m.pairC 16 1 50 0 (by decide)
  have ZHf:= m.pairC 16 0 52 1 (by decide)
  have ZIf:= m.pairC 16 1 52 1 (by decide)
  have ZJf:= m.pairC 16 0 55 0 (by decide)
  have ZKf:= m.pairC 16 1 55 0 (by decide)
  have ZLf:= m.pairC 16 1 61 0 (by decide)
  have ZMf:= m.pairC 16 0 62 0 (by decide)
  have ZNf:= m.pairC 16 1 62 0 (by decide)
  have ZOf:= m.pairC 25 0 26 0 (by decide)
  have ZPf:= m.pairC 25 0 32 1 (by decide)
  have ZQf:= m.pairC 25 0 55 0 (by decide)
  have ZRf:= m.pairC 25 0 61 0 (by decide)
  have ZSf:= m.pairC 25 0 62 0 (by decide)
  have ZTf:= m.pairC 26 0 32 1 (by decide)
  have ZUf:= m.pairC 26 0 47 0 (by decide)
  have ZVf:= m.pairC 26 0 49 0 (by decide)
  have ZWf:= m.pairC 26 0 50 0 (by decide)
  have ZXf:= m.pairC 26 0 52 1 (by decide)
  have ZYf:= m.pairC 26 0 55 0 (by decide)
  have ZZf:= m.pairC 26 0 61 0 (by decide)
  have Zag:= m.pairC 26 0 62 0 (by decide)
  have Zbg:= m.pairC 32 1 47 0 (by decide)
  have Zcg:= m.pairC 32 1 49 0 (by decide)
  have Zdg:= m.pairC 32 1 50 0 (by decide)
  have Zeg:= m.pairC 32 1 55 0 (by decide)
  have Zfg:= m.pairC 32 1 61 0 (by decide)
  have Zgg:= m.pairC 32 0 62 0 (by decide)
  have Zhg:= m.pairC 47 0 49 0 (by decide)
  have Zig:= m.pairC 47 0 50 0 (by decide)
  have Zjg:= m.pairC 47 0 55 0 (by decide)
  have Zkg:= m.pairC 47 0 61 0 (by decide)
  have Zlg:= m.pairC 47 0 62 0 (by decide)
  have Zmg:= m.pairC 49 0 55 0 (by decide)
  have Zng:= m.pairC 49 0 61 0 (by decide)
  have Zog:= m.pairC 49 0 62 0 (by decide)
  have Zpg:= m.pairC 50 0 62 0 (by decide)
  have Zqg:= m.pairC 52 1 61 0 (by decide)
  have Zrg:= m.pairC 52 1 62 0 (by decide)
  have Zsg:= m.pairC 55 0 62 0 (by decide)
  have Ztg:= m.pairC 61 0 62 0 (by decide)
  have Zug:= m.sepC 31 (by decide)
  have Zvg:= m.sepC 41 (by decide)
  have Zwg:= m.sepC 55 (by decide)
  have Zxg:= m.upC 0 1 [1,2] (by decide)
  have Zyg:= m.upC 0 1 [1,8] (by decide)
  have Zzg:= m.sepC 1 (by decide)
  have ZAg:= m.upC 1 0 [0,3,5] (by decide)
  have ZBg:= m.upC 1 1 [0,5,9] (by decide)
  have ZCg:= m.upC 1 1 [0,5,17] (by decide)
  have ZDg:= m.upC 2 0 [0,18,34] (by decide)
  have ZEg:= m.upC 2 1 [0,6,34] (by decide)
  have ZFg:= m.sepC 3 (by decide)
  have ZGg:= m.upC 3 0 [2,11,19] (by decide)
  have ZHg:= m.upC 3 0 [2,19,35] (by decide)
  have ZIg:= m.upC 3 0 [1,11,19] (by decide)
  have ZJg:= m.upC 3 0 [7,11,19] (by decide)
  have ZKg:= m.upC 3 0 [7,11,35] (by decide)
  have ZLg:= m.upC 3 1 [2,7,35] (by decide)
  have ZMg:= m.upC 3 1 [1,7,35] (by decide)
  have ZNg:= m.lowC 3 1 [2,1,11,19,35] (by decide)
  have ZOg:= m.upC 5 1 [7,1,13] (by decide)
  have ZPg:= m.upC 6 1 [7,2,14] (by decide)
  have ZQg:= m.upC 6 1 [7,14,22] (by decide)
  have ZRg:= m.lowC 7 1 [6,5,3,15,23] (by decide)
  have ZSg:= m.lowC 7 1 [6,5,15,23,39] (by decide)
  have ZTg:= m.lowC 7 1 [6,3,15,23,39] (by decide)
  have ZUg:= m.lowC 7 1 [5,3,15,23,39] (by decide)
  have ZVg:= m.lowC 8 1 [9,10,12,24,40] (by decide)
  have ZWg:= m.upC 9 0 [8,11,41] (by decide)
  have ZXg:= m.upC 9 0 [8,25,41] (by decide)
  have ZYg:= m.upC 9 0 [13,25,41] (by decide)
  have ZZg:= m.upC 9 0 [1,25,41] (by decide)
  have Zah:= m.upC 9 1 [8,13,25] (by decide)
  have Zbh:= m.upC 9 1 [13,1,25] (by decide)
  have Zch:= m.upC 10 0 [11,8,14] (by decide)
  have Zdh:= m.upC 10 0 [11,14,2] (by decide)
  have Zeh:= m.upC 10 1 [8,14,42] (by decide)
  have Zfh:= m.upC 10 1 [14,2,26] (by decide)
  have Zgh:= m.upC 10 1 [14,2,42] (by decide)
  have Zhh:= m.upC 10 1 [2,26,42] (by decide)
  have Zih:= m.lowC 10 1 [11,8,14,2,26] (by decide)
  have Zjh:= m.lowC 10 1 [11,8,14,2,42] (by decide)
  have Zkh:= m.lowC 11 0 [10,9,15,27,43] (by decide)
  have Zlh:= m.lowC 11 0 [10,9,3,27,43] (by decide)
  have Zmh:= m.lowC 11 0 [10,15,3,27,43] (by decide)
  have Znh:= m.upC 12 1 [13,14,8] (by decide)
  have Zoh:= m.upC 12 1 [13,14,44] (by decide)
  have Zph:= m.lowC 12 1 [13,8,4,28,44] (by decide)
  have Zqh:= m.lowC 13 1 [12,15,9,5,29] (by decide)
  have Zrh:= m.lowC 13 1 [15,9,5,29,45] (by decide)
  have Zsh:= m.upC 14 1 [15,10,46] (by decide)
  have Zth:= m.upC 14 1 [10,30,46] (by decide)
  have Zuh:= m.lowC 14 1 [15,10,6,30,46] (by decide)
  have Zvh:= m.lowC 14 1 [12,10,6,30,46] (by decide)
  have Zwh:= m.upC 15 0 [14,13,47] (by decide)
  have Zxh:= m.upC 15 0 [14,7,47] (by decide)
  have Zyh:= m.upC 15 0 [13,11,47] (by decide)
  have Zzh:= m.upC 15 0 [13,7,47] (by decide)
  have ZAh:= m.upC 15 0 [11,7,47] (by decide)
  have ZBh:= m.upC 16 0 [20,24,0] (by decide)
  have ZCh:= m.upC 17 0 [19,21,25] (by decide)
  have ZDh:= m.upC 17 0 [19,21,49] (by decide)
  have ZEh:= m.upC 17 0 [21,25,49] (by decide)
  have ZFh:= m.sepC 18 (by decide)
  have ZGh:= m.upC 18 0 [19,22,50] (by decide)
  have ZHh:= m.upC 18 0 [19,2,50] (by decide)
  have ZIh:= m.upC 19 0 [18,17,23] (by decide)
  have ZJh:= m.upC 19 0 [18,17,27] (by decide)
  have ZKh:= m.upC 19 0 [17,23,27] (by decide)
  have ZLh:= m.lowC 19 0 [18,17,23,27,51] (by decide)
  have ZMh:= m.lowC 19 0 [18,23,27,3,51] (by decide)
  have ZNh:= m.lowC 19 0 [17,23,27,3,51] (by decide)
  have ZOh:= m.lowC 20 0 [21,22,16,28,4,52] (by decide)
  have ZPh:= m.upC 20 1 [21,16] (by decide)
  have ZQh:= m.upC 20 1 [22,52] (by decide)
  have ZRh:= m.upC 21 0 [20,23,53] (by decide)
  have ZSh:= m.upC 21 0 [20,17,29] (by decide)
  have ZTh:= m.upC 21 1 [20,23,53] (by decide)
  have ZUh:= m.upC 21 1 [20,17,29] (by decide)
  have ZVh:= m.upC 21 1 [20,17,5] (by decide)
  have ZWh:= m.sepC 22 (by decide)
  have ZXh:= m.upC 22 0 [20,18,30] (by decide)
  have ZYh:= m.upC 22 0 [20,30,54] (by decide)
  have ZZh:= m.upC 22 1 [23,20,30] (by decide)
  have Zai:= m.upC 22 1 [23,20,54] (by decide)
  have Zbi:= m.lowC 22 1 [23,18,30,6,54] (by decide)
  have Zci:= m.sepC 23 (by decide)
  have Zdi:= m.upC 23 0 [22,19,55] (by decide)
  have Zei:= m.upC 23 0 [21,19,55] (by decide)
  have Zfi:= m.upC 23 0 [19,7,55] (by decide)
  have Zgi:= m.upC 23 1 [22,31,7] (by decide)
  have Zhi:= m.upC 23 1 [21,31,7] (by decide)
  have Zii:= m.sepC 24 (by decide)
  have Zji:= m.upC 24 0 [25,28,56] (by decide)
  have Zki:= m.upC 24 0 [25,8,56] (by decide)
  have Zli:= m.upC 24 1 [25,8,56] (by decide)
  have Zmi:= m.sepC 25 (by decide)
  have Zni:= m.lowC 25 0 [24,27,29,17,57] (by decide)
  have Zoi:= m.upC 26 1 [24,18,10] (by decide)
  have Zpi:= m.upC 28 0 [29,30,20] (by decide)
  have Zqi:= m.upC 28 0 [29,24,20] (by decide)
  have Zri:= m.upC 29 0 [28,25,61] (by decide)
  have Zsi:= m.upC 29 0 [25,21,61] (by decide)
  have Zti:= m.lowC 29 0 [28,31,25,21,13] (by decide)
  have Zui:= m.lowC 29 0 [28,31,21,13,61] (by decide)
  have Zvi:= m.upC 29 1 [28,25,61] (by decide)
  have Zwi:= m.upC 29 1 [25,21,61] (by decide)
  have Zxi:= m.sepC 30 (by decide)
  have Zyi:= m.upC 30 0 [22,14,62] (by decide)
  have Zzi:= m.upC 30 1 [31,28,14] (by decide)
  have ZAi:= m.upC 30 1 [31,22,14] (by decide)
  have ZBi:= m.upC 30 1 [28,26,14] (by decide)
  have ZCi:= m.upC 30 1 [26,22,14] (by decide)
  have ZDi:= m.upC 31 1 [30,29,23] (by decide)
  have ZEi:= m.upC 31 1 [30,29,63] (by decide)
  have ZFi:= m.upC 31 1 [30,23,63] (by decide)
  have ZGi:= m.upC 31 1 [29,23,63] (by decide)
  have ZHi:= m.upC 31 1 [29,15,63] (by decide)
  have ZIi:= m.lowC 31 1 [30,29,27,23,15] (by decide)
  have ZJi:= m.upC 32 0 [33,36,0] (by decide)
  have ZKi:= m.upC 32 0 [34,36,0] (by decide)
  have ZLi:= m.upC 32 0 [36,48,0] (by decide)
  have ZMi:= m.upC 32 1 [33,36,0] (by decide)
  have ZNi:= m.upC 32 1 [36,40,0] (by decide)
  have ZOi:= m.sepC 33 (by decide)
  have ZPi:= m.upC 33 0 [35,37,41] (by decide)
  have ZQi:= m.upC 33 0 [41,49,1] (by decide)
  have ZRi:= m.lowC 33 0 [32,35,37,49,1] (by decide)
  have ZSi:= m.lowC 33 1 [32,37,41,49,1] (by decide)
  have ZTi:= m.lowC 34 0 [35,32,38,42,2] (by decide)
  have ZUi:= m.upC 34 1 [35,38,42] (by decide)
  have ZVi:= m.upC 34 1 [35,42,2] (by decide)
  have ZWi:= m.lowC 35 0 [34,39,43,51,3] (by decide)
  have ZXi:= m.upC 35 1 [34,39,51] (by decide)
  have ZYi:= m.upC 35 1 [34,51,3] (by decide)
  have ZZi:= m.lowC 35 1 [34,33,39,43,3] (by decide)
  have Zaj:= m.upC 36 1 [37,38] (by decide)
  have Zbj:= m.upC 36 1 [37,32] (by decide)
  have Zcj:= m.upC 36 1 [37,44] (by decide)
  have Zdj:= m.upC 36 1 [37,52] (by decide)
  have Zej:= m.upC 36 1 [38,32] (by decide)
  have Zfj:= m.upC 36 1 [38,44] (by decide)
  have Zgj:= m.upC 36 1 [38,52] (by decide)
  have Zhj:= m.upC 36 1 [32,44] (by decide)
  have Zij:= m.upC 36 1 [44,52] (by decide)
  have Zjj:= m.upC 37 0 [36,33,5] (by decide)
  have Zkj:= m.upC 38 0 [39,36,34] (by decide)
  have Zlj:= m.upC 38 0 [39,36,46] (by decide)
  have Zmj:= m.upC 38 0 [39,36,54] (by decide)
  have Znj:= m.upC 38 0 [36,34,46] (by decide)
  have Zoj:= m.upC 38 0 [36,46,54] (by decide)
  have Zpj:= m.upC 38 1 [39,36,46] (by decide)
  have Zqj:= m.upC 38 1 [36,34,54] (by decide)
  have Zrj:= m.upC 38 1 [36,34,6] (by decide)
  have Zsj:= m.upC 39 0 [38,47,55] (by decide)
  have Ztj:= m.upC 39 0 [37,47,55] (by decide)
  have Zuj:= m.upC 39 0 [35,47,55] (by decide)
  have Zvj:= m.upC 39 0 [35,55,7] (by decide)
  have Zwj:= m.upC 39 0 [47,55,7] (by decide)
  have Zxj:= m.upC 39 1 [37,35,7] (by decide)
  have Zyj:= m.lowC 39 1 [38,37,35,47,55] (by decide)
  have Zzj:= m.sepC 40 (by decide)
  have ZAj:= m.upC 40 1 [42,56,8] (by decide)
  have ZBj:= m.upC 41 0 [40,43,45] (by decide)
  have ZCj:= m.upC 41 0 [43,45,33] (by decide)
  have ZDj:= m.upC 41 0 [45,33,9] (by decide)
  have ZEj:= m.upC 42 1 [40,46,34] (by decide)
  have ZFj:= m.upC 42 1 [40,46,10] (by decide)
  have ZGj:= m.lowC 42 1 [43,40,46,34,58] (by decide)
  have ZHj:= m.lowC 42 1 [43,40,46,58,10] (by decide)
  have ZIj:= m.lowC 42 1 [43,40,34,58,10] (by decide)
  have ZJj:= m.lowC 42 1 [43,46,34,58,10] (by decide)
  have ZKj:= m.sepC 43 (by decide)
  have ZLj:= m.upC 43 0 [41,47,35] (by decide)
  have ZMj:= m.upC 43 0 [41,47,11] (by decide)
  have ZNj:= m.upC 43 0 [41,35,11] (by decide)
  have ZOj:= m.upC 43 0 [47,35,11] (by decide)
  have ZPj:= m.upC 43 1 [42,35,59] (by decide)
  have ZQj:= m.upC 44 1 [46,36,60] (by decide)
  have ZRj:= m.upC 45 0 [44,47,41] (by decide)
  have ZSj:= m.upC 45 0 [44,41,61] (by decide)
  have ZTj:= m.upC 45 0 [47,41,37] (by decide)
  have ZUj:= m.upC 45 0 [47,37,61] (by decide)
  have ZVj:= m.upC 45 0 [47,61,13] (by decide)
  have ZWj:= m.upC 45 0 [41,37,61] (by decide)
  have ZXj:= m.upC 45 1 [37,61,13] (by decide)
  have ZYj:= m.lowC 45 1 [44,47,41,37,61] (by decide)
  have ZZj:= m.lowC 45 1 [44,47,41,37,13] (by decide)
  have Zak:= m.sepC 46 (by decide)
  have Zbk:= m.upC 46 0 [47,44,62] (by decide)
  have Zck:= m.upC 46 0 [47,44,14] (by decide)
  have Zdk:= m.upC 46 0 [47,38,62] (by decide)
  have Zek:= m.upC 46 0 [47,38,14] (by decide)
  have Zfk:= m.upC 46 0 [47,62,14] (by decide)
  have Zgk:= m.lowC 46 1 [47,44,42,38,14] (by decide)
  have Zhk:= m.lowC 46 1 [47,44,38,62,14] (by decide)
  have Zik:= m.upC 47 0 [46,45,39] (by decide)
  have Zjk:= m.upC 47 0 [46,39,15] (by decide)
  have Zkk:= m.lowC 47 0 [46,45,43,39,63] (by decide)
  have Zlk:= m.lowC 47 0 [46,45,43,63,15] (by decide)
  have Zmk:= m.lowC 47 0 [46,43,39,63,15] (by decide)
  have Znk:= m.lowC 47 0 [45,43,39,63,15] (by decide)
  have Zok:= m.lowC 48 1 [49,50,52,32,16] (by decide)
  have Zpk:= m.lowC 49 0 [48,51,53,57,17] (by decide)
  have Zqk:= m.lowC 49 0 [51,53,57,33,17] (by decide)
  have Zrk:= m.lowC 50 0 [51,48,54,58,34] (by decide)
  have Zsk:= m.lowC 50 0 [51,48,54,58,18] (by decide)
  have Ztk:= m.lowC 50 0 [51,48,58,34,18] (by decide)
  have Zuk:= m.lowC 50 0 [51,54,58,34,18] (by decide)
  have Zvk:= m.upC 51 0 [50,49,55] (by decide)
  have Zwk:= m.upC 51 0 [50,55,35] (by decide)
  have Zxk:= m.upC 51 0 [50,55,19] (by decide)
  have Zyk:= m.upC 51 0 [49,55,35] (by decide)
  have Zzk:= m.upC 51 0 [49,55,19] (by decide)
  have ZAk:= m.upC 51 0 [55,35,19] (by decide)
  have ZBk:= m.upC 52 0 [53,36,20] (by decide)
  have ZCk:= m.upC 52 0 [54,36,20] (by decide)
  have ZDk:= m.upC 52 0 [48,36,20] (by decide)
  have ZEk:= m.upC 52 0 [60,36,20] (by decide)
  have ZFk:= m.upC 52 1 [53,36,20] (by decide)
  have ZGk:= m.upC 52 1 [48,36,20] (by decide)
  have ZHk:= m.upC 53 0 [55,49,61] (by decide)
  have ZIk:= m.upC 53 0 [55,49,37] (by decide)
  have ZJk:= m.upC 53 0 [55,49,21] (by decide)
  have ZKk:= m.upC 53 0 [55,61,37] (by decide)
  have ZLk:= m.upC 53 0 [55,61,21] (by decide)
  have ZMk:= m.lowC 53 0 [52,49,61,37,21] (by decide)
  have ZNk:= m.lowC 53 1 [52,55,49,37,21] (by decide)
  have ZOk:= m.upC 54 0 [55,50,62] (by decide)
  have ZPk:= m.upC 54 0 [55,50,38] (by decide)
  have ZQk:= m.upC 54 0 [55,50,22] (by decide)
  have ZRk:= m.upC 54 0 [50,62,38] (by decide)
  have ZSk:= m.upC 54 0 [50,62,22] (by decide)
  have ZTk:= m.lowC 55 0 [54,53,51,63,39] (by decide)
  have ZUk:= m.lowC 55 0 [54,53,51,63,23] (by decide)
  have ZVk:= m.lowC 55 0 [54,51,63,39,23] (by decide)
  have ZWk:= m.lowC 55 0 [53,51,63,39,23] (by decide)
  have ZXk:= m.upC 56 0 [57,58] (by decide)
  have ZYk:= m.upC 56 0 [58,60] (by decide)
  have ZZk:= m.upC 56 0 [58,40] (by decide)
  have Zal:= m.upC 56 0 [60,24] (by decide)
  have Zbl:= m.lowC 56 0 [57,58,60,48,40,24] (by decide)
  have Zcl:= m.upC 56 1 [40,24] (by decide)
  have Zdl:= m.upC 57 0 [56,61,49] (by decide)
  have Zel:= m.upC 58 0 [56,62,50] (by decide)
  have Zfl:= m.lowC 59 1 [58,57,63,51,43] (by decide)
  have Zgl:= m.lowC 59 1 [58,57,51,43,27] (by decide)
  have Zhl:= m.sepC 60 (by decide)
  have Zil:= m.upC 60 0 [61,62,56] (by decide)
  have Zjl:= m.upC 60 0 [61,56,44] (by decide)
  have Zkl:= m.upC 60 0 [61,56,28] (by decide)
  have Zll:= m.upC 60 0 [62,56,44] (by decide)
  have Zml:= m.upC 60 0 [62,56,28] (by decide)
  have Znl:= m.upC 60 1 [61,56,28] (by decide)
  have Zol:= m.lowC 60 1 [61,62,52,44,28] (by decide)
  have Zpl:= m.lowC 61 0 [60,63,57,53,45] (by decide)
  have Zql:= m.lowC 61 0 [60,63,57,53,29] (by decide)
  have Zrl:= m.lowC 61 0 [60,63,57,45,29] (by decide)
  have Zsl:= m.lowC 61 0 [60,63,53,45,29] (by decide)
  have Ztl:= m.lowC 61 0 [63,57,53,45,29] (by decide)
  have Zul:= m.sepC 62 (by decide)
  have Zvl:= m.lowC 62 0 [63,60,58,54,46] (by decide)
  have Zwl:= m.lowC 62 0 [63,60,58,54,30] (by decide)
  have Zxl:= m.lowC 62 0 [63,60,58,46,30] (by decide)
  have Zyl:= m.lowC 62 0 [63,60,54,46,30] (by decide)
  have Zzl:= m.lowC 62 0 [63,58,54,46,30] (by decide)
  have ZAl:= m.upC 62 1 [63,60,46] (by decide)
  have ZBl:= m.lowC 62 1 [60,58,54,46,30] (by decide)
  have ZCl:= m.sepC 63 (by decide)
  have ZDl:= m.upC 63 0 [62,61,55] (by decide)
  have ZEl:= m.upC 63 0 [62,61,47] (by decide)
  have ZFl:= m.upC 63 0 [62,55,47] (by decide)
  have ZGl:= m.upC 63 0 [61,55,47] (by decide)
  have ZHl:= m.conC 1 (by decide)
  have ZIl:= m.conC 3 (by decide)
  have ZJl:= m.conC 4 (by decide)
  have ZKl:= m.bitC 0 5 (by decide)
  have ZLl:= m.conC 5 (by decide)
  have ZMl:= m.conC 8 (by decide)
  have ZNl:= m.conC 6 (by decide)
  have ZOl:= m.bitC 11 0 (by decide)
  have ZPl:= m.bitC 11 2 (by decide)
  have ZQl:= m.bitC 11 3 (by decide)
  have ZRl:= m.bitC 19 2 (by decide)
  have ZSl:= m.bitC 19 3 (by decide)
  have ZTl:= m.bitC 20 2 (by decide)
  have ZUl:= m.bitC 20 3 (by decide)
  have ZVl:= m.bitC 20 4 (by decide)
  have ZWl:= m.bitC 20 5 (by decide)
  have ZXl:= m.bitC 25 0 (by decide)
  have ZYl:= m.bitC 25 2 (by decide)
  have ZZl:= m.bitC 29 2 (by decide)
  have Zam:= m.bitC 29 3 (by decide)
  have Zbm:= m.bitC 33 2 (by decide)
  have Zcm:= m.bitC 34 1 (by decide)
  have Zdm:= m.bitC 34 2 (by decide)
  have Zem:= m.bitC 35 0 (by decide)
  have Zfm:= m.bitC 35 2 (by decide)
  have Zgm:= m.bitC 35 4 (by decide)
  have Zhm:= m.bitC 36 1 (by decide)
  have Zim:= m.bitC 36 4 (by decide)
  have Zjm:= m.bitC 36 5 (by decide)
  have Zkm:= m.bitC 41 2 (by decide)
  have Zlm:= m.bitC 47 0 (by decide)
  have Zmm:= m.bitC 47 1 (by decide)
  have Znm:= m.bitC 47 2 (by decide)
  have Zom:= m.bitC 47 3 (by decide)
  have Zpm:= m.bitC 47 4 (by decide)
  have Zqm:= m.bitC 47 5 (by decide)
  have Zrm:= m.bitC 49 0 (by decide)
  have Zsm:= m.bitC 49 2 (by decide)
  have Ztm:= m.bitC 50 0 (by decide)
  have Zum:= m.bitC 50 1 (by decide)
  have Zvm:= m.bitC 50 2 (by decide)
  have Zwm:= m.bitC 50 4 (by decide)
  have Zxm:= m.bitC 50 5 (by decide)
  have Zym:= m.bitC 53 4 (by decide)
  have Zzm:= m.bitC 53 5 (by decide)
  have ZAm:= m.bitC 55 0 (by decide)
  have ZBm:= m.bitC 55 1 (by decide)
  have ZCm:= m.bitC 55 2 (by decide)
  have ZDm:= m.bitC 55 3 (by decide)
  have ZEm:= m.bitC 55 5 (by decide)
  have ZFm:= m.bitC 56 3 (by decide)
  have ZGm:= m.bitC 61 0 (by decide)
  have ZHm:= m.bitC 61 1 (by decide)
  have ZIm:= m.bitC 61 2 (by decide)
  have ZJm:= m.bitC 61 4 (by decide)
  have ZKm:= m.bitC 61 5 (by decide)
  have ZLm:= m.bitC 62 0 (by decide)
  have ZMm:= m.bitC 62 1 (by decide)
  have ZNm:= m.bitC 62 2 (by decide)
  have ZOm:= m.bitC 62 3 (by decide)
  have ZPm:= m.bitC 62 4 (by decide)
  have ZQm:= m.bitC 62 5 (by decide)
  have ZRm:= m.pairC 7 0 11 0 (by decide)
  have ZSm:= m.pairC 7 0 14 0 (by decide)
  have ZTm:= m.pairC 7 0 16 1 (by decide)
  have ZUm:= m.pairC 7 0 25 0 (by decide)
  have ZVm:= m.pairC 7 0 32 1 (by decide)
  have ZWm:= m.pairC 7 0 35 0 (by decide)
  have ZXm:= m.pairC 7 0 42 0 (by decide)
  have ZYm:= m.pairC 7 0 49 0 (by decide)
  have ZZm:= m.pairC 7 0 50 0 (by decide)
  have Zan:= m.pairC 7 0 52 0 (by decide)
  have Zbn:= m.pairC 7 0 52 1 (by decide)
  have Zcn:= m.pairC 7 0 61 0 (by decide)
  have Zdn:= m.pairC 11 0 13 0 (by decide)
  have Zen:= m.pairC 11 0 14 0 (by decide)
  have Zfn:= m.pairC 11 0 16 0 (by decide)
  have Zgn:= m.pairC 11 0 16 1 (by decide)
  have Zhn:= m.pairC 11 0 25 0 (by decide)
  have Zin:= m.pairC 11 0 26 0 (by decide)
  have Zjn:= m.pairC 11 0 32 0 (by decide)
  have Zkn:= m.pairC 11 0 32 1 (by decide)
  have Zln:= m.pairC 11 0 35 0 (by decide)
  have Zmn:= m.pairC 11 0 42 0 (by decide)
  have Znn:= m.pairC 11 0 47 0 (by decide)
  have Zon:= m.pairC 11 0 49 0 (by decide)
  have Zpn:= m.pairC 11 0 50 0 (by decide)
  have Zqn:= m.pairC 11 0 52 0 (by decide)
  have Zrn:= m.pairC 11 0 52 1 (by decide)
  have Zsn:= m.pairC 11 0 61 0 (by decide)
  have Ztn:= m.pairC 11 0 62 0 (by decide)
  have Zun:= m.pairC 13 0 14 0 (by decide)
  have Zvn:= m.pairC 13 0 16 0 (by decide)
  have Zwn:= m.pairC 13 0 16 1 (by decide)
  have Zxn:= m.pairC 13 0 25 0 (by decide)
  have Zyn:= m.pairC 13 0 32 1 (by decide)
  have Zzn:= m.pairC 13 0 35 0 (by decide)
  have ZAn:= m.pairC 13 0 42 0 (by decide)
  have ZBn:= m.pairC 13 0 49 0 (by decide)
  have ZCn:= m.pairC 13 0 50 0 (by decide)
  have ZDn:= m.pairC 13 0 52 0 (by decide)
  have ZEn:= m.pairC 13 0 52 1 (by decide)
  have ZFn:= m.pairC 14 0 16 0 (by decide)
  have ZGn:= m.pairC 14 0 16 1 (by decide)
  have ZHn:= m.pairC 14 0 25 0 (by decide)
  have ZIn:= m.pairC 14 0 32 1 (by decide)
  have ZJn:= m.pairC 14 0 35 0 (by decide)
  have ZKn:= m.pairC 14 0 42 0 (by decide)
  have ZLn:= m.pairC 14 0 50 0 (by decide)
  have ZMn:= m.pairC 14 0 52 0 (by decide)
  have ZNn:= m.pairC 14 0 52 1 (by decide)
  have ZOn:= m.pairC 14 0 61 0 (by decide)
  have ZPn:= m.pairC 16 0 35 0 (by decide)
  have ZQn:= m.pairC 16 1 35 0 (by decide)
  have ZRn:= m.pairC 16 0 42 0 (by decide)
  have ZSn:= m.pairC 16 1 42 0 (by decide)
  have ZTn:= m.pairC 16 0 47 0 (by decide)
  have ZUn:= m.pairC 16 0 50 0 (by decide)
  have ZVn:= m.pairC 16 1 52 0 (by decide)
  have ZWn:= m.pairC 16 0 61 0 (by decide)
  have ZXn:= m.pairC 25 0 32 0 (by decide)
  have ZYn:= m.pairC 25 0 35 0 (by decide)
  have ZZn:= m.pairC 25 0 42 0 (by decide)
  have Zao:= m.pairC 25 0 47 0 (by decide)
  have Zbo:= m.pairC 25 0 49 0 (by decide)
  have Zco:= m.pairC 25 0 50 0 (by decide)
  have Zdo:= m.pairC 25 0 52 0 (by decide)
  have Zeo:= m.pairC 25 0 52 1 (by decide)
  have Zfo:= m.pairC 26 0 32 0 (by decide)
  have Zgo:= m.pairC 26 0 35 0 (by decide)
  have Zho:= m.pairC 26 0 42 0 (by decide)
  have Zio:= m.pairC 26 0 52 0 (by decide)
  have Zjo:= m.pairC 32 0 35 0 (by decide)
  have Zko:= m.pairC 32 1 35 0 (by decide)
  have Zlo:= m.pairC 32 0 42 0 (by decide)
  have Zmo:= m.pairC 32 1 42 0 (by decide)
  have Zno:= m.pairC 32 0 47 0 (by decide)
  have Zoo:= m.pairC 32 0 50 0 (by decide)
  have Zpo:= m.pairC 32 1 52 0 (by decide)
  have Zqo:= m.pairC 32 1 52 1 (by decide)
  have Zro:= m.pairC 32 0 61 0 (by decide)
  have Zso:= m.pairC 32 1 62 0 (by decide)
  have Zto:= m.pairC 35 0 47 0 (by decide)
  have Zuo:= m.pairC 35 0 49 0 (by decide)
  have Zvo:= m.pairC 35 0 50 0 (by decide)
  have Zwo:= m.pairC 35 0 52 0 (by decide)
  have Zxo:= m.pairC 35 0 52 1 (by decide)
  have Zyo:= m.pairC 35 0 61 0 (by decide)
  have Zzo:= m.pairC 35 0 62 0 (by decide)
  have ZAo:= m.pairC 42 0 47 0 (by decide)
  have ZBo:= m.pairC 42 0 49 0 (by decide)
  have ZCo:= m.pairC 42 0 50 0 (by decide)
  have ZDo:= m.pairC 42 0 52 0 (by decide)
  have ZEo:= m.pairC 42 0 52 1 (by decide)
  have ZFo:= m.pairC 42 0 61 0 (by decide)
  have ZGo:= m.pairC 42 0 62 0 (by decide)
  have ZHo:= m.pairC 47 0 52 0 (by decide)
  have ZIo:= m.pairC 47 0 52 1 (by decide)
  have ZJo:= m.pairC 49 0 50 0 (by decide)
  have ZKo:= m.pairC 49 0 52 0 (by decide)
  have ZLo:= m.pairC 49 0 52 1 (by decide)
  have ZMo:= m.pairC 50 0 52 0 (by decide)
  have ZNo:= m.pairC 50 0 52 1 (by decide)
  have ZOo:= m.pairC 50 0 61 0 (by decide)
  have ZPo:= m.pairC 52 0 61 0 (by decide)
  have ZQo:= m.pairC 52 0 62 0 (by decide)
  have ZRo:= m.sepC 42 (by decide)
  have ZSo:= m.upC 40 0 [41,42,56] (by decide)
  have ZTo:= m.upC 2 1 [3,0,10] (by decide)
  have ZUo:= m.upC 2 1 [0,6,10] (by decide)
  have ZVo:= m.lowC 3 0 [2,1,7,11,35] (by decide)
  have ZWo:= m.upC 6 0 [7,2,14] (by decide)
  have ZXo:= m.upC 10 0 [11,8,42] (by decide)
  have ZYo:= m.upC 10 0 [11,14,42] (by decide)
  have ZZo:= m.upC 10 0 [11,2,42] (by decide)
  have Zap:= m.lowC 10 1 [11,8,14,26,42] (by decide)
  have Zbp:= m.lowC 12 0 [14,8,4,28,44] (by decide)
  have Zcp:= m.sepC 13 (by decide)
  have Zdp:= m.lowC 14 0 [15,10,6,30,46] (by decide)
  have Zep:= m.upC 15 0 [14,13,11] (by decide)
  have Zfp:= m.upC 15 0 [14,11,7] (by decide)
  have Zgp:= m.upC 15 0 [13,11,7] (by decide)
  have Zhp:= m.upC 17 0 [19,25,1] (by decide)
  have Zip:= m.lowC 17 1 [16,19,25,1,49] (by decide)
  have Zjp:= m.upC 19 0 [18,17,3] (by decide)
  have Zkp:= m.upC 21 0 [20,17,5] (by decide)
  have Zlp:= m.upC 21 1 [20,23,29] (by decide)
  have Zmp:= m.upC 22 0 [23,20,18] (by decide)
  have Znp:= m.upC 22 0 [20,18,54] (by decide)
  have Zop:= m.upC 23 0 [22,19,7] (by decide)
  have Zpp:= m.upC 23 0 [21,19,7] (by decide)
  have Zqp:= m.upC 25 0 [27,29,9] (by decide)
  have Zrp:= m.upC 25 0 [29,17,9] (by decide)
  have Zsp:= m.upC 26 1 [30,18,10] (by decide)
  have Ztp:= m.upC 28 1 [29,24,20] (by decide)
  have Zup:= m.upC 28 1 [29,20,60] (by decide)
  have Zvp:= m.lowC 28 1 [29,30,24,12,60] (by decide)
  have Zwp:= m.upC 29 0 [25,21,13] (by decide)
  have Zxp:= m.upC 33 0 [37,41,49] (by decide)
  have Zyp:= m.upC 34 0 [35,42,50] (by decide)
  have Zzp:= m.upC 34 0 [38,50,2] (by decide)
  have ZAp:= m.upC 34 0 [42,50,2] (by decide)
  have ZBp:= m.upC 37 1 [36,39,53] (by decide)
  have ZCp:= m.upC 38 0 [39,36,6] (by decide)
  have ZDp:= m.upC 38 1 [36,46,6] (by decide)
  have ZEp:= m.upC 39 1 [38,35,55] (by decide)
  have ZFp:= m.upC 39 1 [37,35,55] (by decide)
  have ZGp:= m.upC 39 1 [35,55,7] (by decide)
  have ZHp:= m.lowC 42 0 [43,40,46,34,58] (by decide)
  have ZIp:= m.lowC 42 0 [43,40,46,34,10] (by decide)
  have ZJp:= m.lowC 42 0 [43,40,46,58,10] (by decide)
  have ZKp:= m.lowC 42 0 [43,40,34,58,10] (by decide)
  have ZLp:= m.lowC 43 1 [42,41,47,35,11] (by decide)
  have ZMp:= m.sepC 44 (by decide)
  have ZNp:= m.upC 44 0 [46,36,12] (by decide)
  have ZOp:= m.upC 44 1 [46,36,12] (by decide)
  have ZPp:= m.upC 46 0 [47,44,42] (by decide)
  have ZQp:= m.upC 46 0 [47,42,38] (by decide)
  have ZRp:= m.upC 46 0 [47,42,14] (by decide)
  have ZSp:= m.upC 46 0 [42,38,14] (by decide)
  have ZTp:= m.lowC 47 0 [46,45,43,39,15] (by decide)
  have ZUp:= m.upC 51 0 [50,35,19] (by decide)
  have ZVp:= m.upC 51 1 [49,55,59] (by decide)
  have ZWp:= m.upC 51 1 [49,59,35] (by decide)
  have ZXp:= m.upC 51 1 [55,59,35] (by decide)
  have ZYp:= m.upC 53 1 [55,37,21] (by decide)
  have ZZp:= m.lowC 53 1 [52,49,61,37,21] (by decide)
  have Zaq:= m.sepC 54 (by decide)
  have Zbq:= m.upC 55 0 [54,53,39] (by decide)
  have Zcq:= m.upC 55 0 [53,51,39] (by decide)
  have Zdq:= m.lowC 55 1 [54,53,51,63,23] (by decide)
  have Zeq:= m.lowC 55 1 [54,51,63,39,23] (by decide)
  have Zfq:= m.lowC 55 1 [53,51,63,39,23] (by decide)
  have Zgq:= m.upC 56 0 [58,24] (by decide)
  have Zhq:= m.upC 57 1 [56,59,49] (by decide)
  have Ziq:= m.upC 58 0 [56,50,42] (by decide)
  have Zjq:= m.lowC 59 1 [58,63,51,43,27] (by decide)
  have Zkq:= m.bitC 0 0 (by decide)
  have Zlq:= m.bitC 0 3 (by decide)
  have Zmq:= m.bitC 3 0 (by decide)
  have Znq:= m.bitC 5 5 (by decide)
  have Zoq:= m.bitC 12 3 (by decide)
  have Zpq:= m.bitC 13 1 (by decide)
  have Zqq:= m.bitC 14 5 (by decide)
  have Zrq:= m.bitC 19 5 (by decide)
  have Zsq:= m.bitC 33 0 (by decide)
  have Ztq:= m.bitC 41 0 (by decide)
  have Zuq:= m.bitC 42 0 (by decide)
  have Zvq:= m.bitC 42 1 (by decide)
  have Zwq:= m.bitC 42 3 (by decide)
  have Zxq:= m.bitC 42 5 (by decide)
  have Zyq:= m.bitC 50 3 (by decide)
  have Zzq:= m.pairC 7 0 13 0 (by decide)
  have ZAq:= m.pairC 7 0 47 0 (by decide)
  have ZBq:= m.pairC 7 0 55 0 (by decide)
  have ZCq:= m.pairC 11 0 55 0 (by decide)
  have ZDq:= m.pairC 14 0 47 0 (by decide)
  have ZEq:= m.pairC 14 0 55 0 (by decide)
  have ZFq:= m.pairC 32 0 49 0 (by decide)
  have ZGq:= m.pairC 32 0 55 0 (by decide)
  have ZHq:= m.pairC 35 0 55 0 (by decide)
  have ZIq:= m.pairC 50 0 55 0 (by decide)
  have ZJq:= m.pairC 52 0 55 0 (by decide)
  have ZKq:= m.pairC 59 0 62 0 (by decide)
  have ZLq:= m.upC 27 0 [19,11,59] (by decide)
  have ZMq:= m.upC 43 0 [41,59,11] (by decide)
  have ZNq:= m.upC 51 0 [49,59,19] (by decide)
  have ZOq:= m.upC 1 0 [0,5,9] (by decide)
  have ZPq:= m.upC 1 0 [0,9,33] (by decide)
  have ZQq:= m.lowC 1 0 [3,5,9,17,33] (by decide)
  have ZRq:= m.upC 1 1 [0,3,5] (by decide)
  have ZSq:= m.upC 1 1 [0,3,9] (by decide)
  have ZTq:= m.upC 1 1 [0,3,33] (by decide)
  have ZUq:= m.lowC 1 1 [3,5,9,17,33] (by decide)
  have ZVq:= m.upC 2 0 [3,0,34] (by decide)
  have ZWq:= m.upC 2 0 [0,10,18] (by decide)
  have ZXq:= m.lowC 2 0 [3,6,10,18,34] (by decide)
  have ZYq:= m.upC 2 1 [3,0,6] (by decide)
  have ZZq:= m.upC 2 1 [0,10,34] (by decide)
  have Zar:= m.lowC 2 1 [3,6,10,18,34] (by decide)
  have Zbr:= m.lowC 3 1 [2,7,11,19,35] (by decide)
  have Zcr:= m.lowC 3 1 [1,7,11,19,35] (by decide)
  have Zdr:= m.lowC 5 0 [4,1,13,21,37] (by decide)
  have Zer:= m.upC 5 1 [7,13,21] (by decide)
  have Zfr:= m.upC 5 1 [7,13,37] (by decide)
  have Zgr:= m.lowC 5 1 [4,7,13,21,37] (by decide)
  have Zhr:= m.upC 6 0 [2,14,22] (by decide)
  have Zir:= m.lowC 6 0 [7,4,2,22,38] (by decide)
  have Zjr:= m.upC 6 1 [7,14,38] (by decide)
  have Zkr:= m.lowC 6 1 [7,4,2,14,22] (by decide)
  have Zlr:= m.lowC 6 1 [7,4,2,14,38] (by decide)
  have Zmr:= m.lowC 6 1 [7,4,2,22,38] (by decide)
  have Znr:= m.upC 7 0 [6,23,39] (by decide)
  have Zor:= m.upC 7 0 [5,23,39] (by decide)
  have Zpr:= m.lowC 7 0 [6,5,3,15,39] (by decide)
  have Zqr:= m.sepC 8 (by decide)
  have Zrr:= m.upC 8 0 [9,10,0] (by decide)
  have Zsr:= m.upC 8 0 [9,12,0] (by decide)
  have Ztr:= m.upC 8 0 [10,0,40] (by decide)
  have Zur:= m.upC 8 1 [9,12,0] (by decide)
  have Zvr:= m.upC 8 1 [10,12,0] (by decide)
  have Zwr:= m.upC 8 1 [12,0,24] (by decide)
  have Zxr:= m.lowC 9 1 [8,11,13,25,41] (by decide)
  have Zyr:= m.lowC 9 1 [8,11,1,25,41] (by decide)
  have Zzr:= m.lowC 9 1 [11,13,1,25,41] (by decide)
  have ZAr:= m.lowC 10 0 [8,14,2,26,42] (by decide)
  have ZBr:= m.upC 11 0 [10,9,3] (by decide)
  have ZCr:= m.upC 12 0 [14,28,44] (by decide)
  have ZDr:= m.lowC 12 0 [13,8,4,28,44] (by decide)
  have ZEr:= m.upC 12 1 [13,14,28] (by decide)
  have ZFr:= m.upC 12 1 [13,8,44] (by decide)
  have ZGr:= m.upC 12 1 [13,28,44] (by decide)
  have ZHr:= m.upC 12 1 [14,28,44] (by decide)
  have ZIr:= m.upC 12 1 [8,28,44] (by decide)
  have ZJr:= m.lowC 12 1 [13,14,8,4,28] (by decide)
  have ZKr:= m.lowC 12 1 [14,8,4,28,44] (by decide)
  have ZLr:= m.upC 13 0 [9,5,45] (by decide)
  have ZMr:= m.upC 13 1 [12,15,9] (by decide)
  have ZNr:= m.upC 13 1 [12,15,29] (by decide)
  have ZOr:= m.upC 13 1 [12,15,45] (by decide)
  have ZPr:= m.upC 13 1 [15,5,45] (by decide)
  have ZQr:= m.lowC 13 1 [12,15,5,29,45] (by decide)
  have ZRr:= m.lowC 13 1 [12,9,5,29,45] (by decide)
  have ZSr:= m.upC 14 0 [12,10,30] (by decide)
  have ZTr:= m.upC 14 0 [12,10,46] (by decide)
  have ZUr:= m.upC 14 0 [10,6,46] (by decide)
  have ZVr:= m.upC 14 0 [10,30,46] (by decide)
  have ZWr:= m.lowC 14 0 [15,12,10,6,46] (by decide)
  have ZXr:= m.lowC 14 0 [15,12,10,30,46] (by decide)
  have ZYr:= m.lowC 14 0 [15,12,6,30,46] (by decide)
  have ZZr:= m.upC 14 1 [15,12,10] (by decide)
  have Zas:= m.upC 14 1 [15,12,46] (by decide)
  have Zbs:= m.upC 14 1 [15,10,6] (by decide)
  have Zcs:= m.upC 15 1 [14,13,7] (by decide)
  have Zds:= m.upC 15 1 [14,31,47] (by decide)
  have Zes:= m.upC 15 1 [13,31,47] (by decide)
  have Zfs:= m.upC 15 1 [7,31,47] (by decide)
  have Zgs:= m.upC 17 0 [19,1,49] (by decide)
  have Zhs:= m.lowC 17 1 [16,19,21,25,49] (by decide)
  have Zis:= m.lowC 18 0 [16,22,26,2,50] (by decide)
  have Zjs:= m.upC 18 1 [22,26,2] (by decide)
  have Zks:= m.upC 18 1 [22,26,50] (by decide)
  have Zls:= m.upC 18 1 [26,2,50] (by decide)
  have Zms:= m.upC 19 0 [17,23,3] (by decide)
  have Zns:= m.upC 20 0 [21,22] (by decide)
  have Zos:= m.upC 20 0 [21,28] (by decide)
  have Zps:= m.upC 20 0 [22,28] (by decide)
  have Zqs:= m.upC 21 0 [20,23,17] (by decide)
  have Zrs:= m.upC 21 0 [20,23,29] (by decide)
  have Zss:= m.upC 21 0 [20,23,5] (by decide)
  have Zts:= m.upC 21 0 [20,29,53] (by decide)
  have Zus:= m.upC 21 1 [20,5,53] (by decide)
  have Zvs:= m.upC 22 0 [23,20,30] (by decide)
  have Zws:= m.upC 22 0 [23,20,6] (by decide)
  have Zxs:= m.upC 22 1 [20,6,54] (by decide)
  have Zys:= m.lowC 23 0 [22,21,31,7,55] (by decide)
  have Zzs:= m.lowC 24 0 [25,26,28,16,8] (by decide)
  have ZAs:= m.lowC 25 1 [24,29,17,9,57] (by decide)
  have ZBs:= m.upC 26 1 [27,24,10] (by decide)
  have ZCs:= m.upC 26 1 [27,30,18] (by decide)
  have ZDs:= m.upC 26 1 [27,30,10] (by decide)
  have ZEs:= m.upC 26 1 [27,18,10] (by decide)
  have ZFs:= m.upC 26 1 [27,10,58] (by decide)
  have ZGs:= m.lowC 26 1 [24,30,18,10,58] (by decide)
  have ZHs:= m.upC 27 1 [26,25,31] (by decide)
  have ZIs:= m.sepC 28 (by decide)
  have ZJs:= m.upC 28 0 [29,20,60] (by decide)
  have ZKs:= m.upC 28 0 [30,20,12] (by decide)
  have ZLs:= m.upC 28 0 [24,20,12] (by decide)
  have ZMs:= m.lowC 28 0 [29,30,24,12,60] (by decide)
  have ZNs:= m.upC 28 1 [29,20,12] (by decide)
  have ZOs:= m.upC 28 1 [30,20,12] (by decide)
  have ZPs:= m.upC 28 1 [24,20,12] (by decide)
  have ZQs:= m.lowC 29 0 [28,31,25,21,61] (by decide)
  have ZRs:= m.lowC 29 0 [31,25,21,13,61] (by decide)
  have ZSs:= m.upC 29 1 [25,13,61] (by decide)
  have ZTs:= m.lowC 30 0 [31,28,26,22,62] (by decide)
  have ZUs:= m.upC 31 1 [30,27,23] (by decide)
  have ZVs:= m.upC 31 1 [30,27,15] (by decide)
  have ZWs:= m.upC 31 1 [30,23,15] (by decide)
  have ZXs:= m.upC 31 1 [29,23,15] (by decide)
  have ZYs:= m.upC 31 1 [27,23,15] (by decide)
  have ZZs:= m.upC 31 1 [27,15,63] (by decide)
  have Zat:= m.upC 33 1 [35,37,1] (by decide)
  have Zbt:= m.lowC 33 1 [32,35,37,41,49] (by decide)
  have Zct:= m.upC 34 0 [35,42,2] (by decide)
  have Zdt:= m.upC 34 0 [38,42,50] (by decide)
  have Zet:= m.lowC 34 0 [35,32,38,42,50] (by decide)
  have Zft:= m.lowC 34 0 [35,32,38,50,2] (by decide)
  have Zgt:= m.upC 34 1 [35,38,50] (by decide)
  have Zht:= m.upC 34 1 [35,42,50] (by decide)
  have Zit:= m.upC 34 1 [35,50,2] (by decide)
  have Zjt:= m.lowC 34 1 [35,32,38,42,2] (by decide)
  have Zkt:= m.upC 35 1 [34,33,39] (by decide)
  have Zlt:= m.upC 35 1 [34,33,51] (by decide)
  have Zmt:= m.upC 35 1 [34,39,3] (by decide)
  have Znt:= m.lowC 35 1 [34,33,39,43,51] (by decide)
  have Zot:= m.lowC 35 1 [34,33,39,51,3] (by decide)
  have Zpt:= m.lowC 35 1 [34,33,43,51,3] (by decide)
  have Zqt:= m.lowC 35 1 [34,39,43,51,3] (by decide)
  have Zrt:= m.upC 36 0 [37,38] (by decide)
  have Zst:= m.upC 36 0 [37,44] (by decide)
  have Ztt:= m.upC 36 0 [38,44] (by decide)
  have Zut:= m.upC 37 0 [36,39,33] (by decide)
  have Zvt:= m.upC 37 0 [36,39,45] (by decide)
  have Zwt:= m.upC 37 0 [36,39,53] (by decide)
  have Zxt:= m.upC 37 0 [36,39,5] (by decide)
  have Zyt:= m.upC 37 0 [36,33,45] (by decide)
  have Zzt:= m.upC 37 0 [36,33,53] (by decide)
  have ZAt:= m.upC 37 0 [36,45,53] (by decide)
  have ZBt:= m.upC 37 1 [36,33,45] (by decide)
  have ZCt:= m.upC 37 1 [36,33,53] (by decide)
  have ZDt:= m.upC 37 1 [36,45,5] (by decide)
  have ZEt:= m.upC 37 1 [36,53,5] (by decide)
  have ZFt:= m.lowC 37 1 [39,33,45,53,5] (by decide)
  have ZGt:= m.sepC 38 (by decide)
  have ZHt:= m.upC 38 0 [36,34,54] (by decide)
  have ZIt:= m.upC 38 0 [36,46,6] (by decide)
  have ZJt:= m.upC 38 1 [39,36,34] (by decide)
  have ZKt:= m.upC 38 1 [36,54,6] (by decide)
  have ZLt:= m.lowC 38 1 [39,34,46,54,6] (by decide)
  have ZMt:= m.upC 39 0 [38,47,7] (by decide)
  have ZNt:= m.lowC 39 0 [38,37,35,47,7] (by decide)
  have ZOt:= m.lowC 39 0 [38,37,35,55,7] (by decide)
  have ZPt:= m.lowC 39 0 [38,37,47,55,7] (by decide)
  have ZQt:= m.upC 39 1 [38,35,47] (by decide)
  have ZRt:= m.upC 39 1 [38,35,7] (by decide)
  have ZSt:= m.upC 39 1 [38,47,55] (by decide)
  have ZTt:= m.upC 39 1 [37,35,47] (by decide)
  have ZUt:= m.upC 39 1 [35,47,55] (by decide)
  have ZVt:= m.upC 39 1 [35,47,7] (by decide)
  have ZWt:= m.upC 39 1 [47,55,7] (by decide)
  have ZXt:= m.lowC 39 1 [38,37,35,55,7] (by decide)
  have ZYt:= m.upC 40 1 [44,56,8] (by decide)
  have ZZt:= m.upC 42 1 [43,34,10] (by decide)
  have Zau:= m.upC 42 1 [46,34,10] (by decide)
  have Zbu:= m.lowC 42 1 [43,40,46,34,10] (by decide)
  have Zcu:= m.upC 43 1 [42,47,35] (by decide)
  have Zdu:= m.upC 44 0 [45,46,36] (by decide)
  have Zeu:= m.upC 44 0 [45,36,60] (by decide)
  have Zfu:= m.upC 44 0 [46,40,36] (by decide)
  have Zgu:= m.upC 44 0 [46,36,60] (by decide)
  have Zhu:= m.lowC 44 0 [45,46,40,60,12] (by decide)
  have Ziu:= m.upC 44 1 [45,36,60] (by decide)
  have Zju:= m.upC 44 1 [45,36,12] (by decide)
  have Zku:= m.lowC 44 1 [45,46,40,60,12] (by decide)
  have Zlu:= m.upC 45 0 [44,41,13] (by decide)
  have Zmu:= m.lowC 45 0 [44,47,37,61,13] (by decide)
  have Znu:= m.upC 45 1 [44,47,61] (by decide)
  have Zou:= m.upC 45 1 [44,47,13] (by decide)
  have Zpu:= m.upC 45 1 [44,61,13] (by decide)
  have Zqu:= m.upC 45 1 [47,37,61] (by decide)
  have Zru:= m.upC 45 1 [47,37,13] (by decide)
  have Zsu:= m.upC 45 1 [47,61,13] (by decide)
  have Ztu:= m.lowC 45 1 [44,41,37,61,13] (by decide)
  have Zuu:= m.upC 46 0 [44,42,14] (by decide)
  have Zvu:= m.lowC 46 0 [44,42,38,62,14] (by decide)
  have Zwu:= m.upC 46 1 [47,44,42] (by decide)
  have Zxu:= m.upC 46 1 [47,42,38] (by decide)
  have Zyu:= m.upC 46 1 [47,42,14] (by decide)
  have Zzu:= m.upC 46 1 [44,42,14] (by decide)
  have ZAu:= m.upC 46 1 [42,38,14] (by decide)
  have ZBu:= m.sepC 47 (by decide)
  have ZCu:= m.upC 47 0 [46,45,63] (by decide)
  have ZDu:= m.upC 47 0 [46,45,15] (by decide)
  have ZEu:= m.upC 47 0 [46,39,63] (by decide)
  have ZFu:= m.upC 47 0 [46,63,15] (by decide)
  have ZGu:= m.upC 47 0 [45,39,63] (by decide)
  have ZHu:= m.upC 47 0 [45,39,15] (by decide)
  have ZIu:= m.upC 47 0 [45,63,15] (by decide)
  have ZJu:= m.upC 47 1 [46,45,15] (by decide)
  have ZKu:= m.upC 47 1 [45,43,15] (by decide)
  have ZLu:= m.lowC 47 1 [46,45,43,39,63] (by decide)
  have ZMu:= m.lowC 47 1 [46,45,43,39,15] (by decide)
  have ZNu:= m.lowC 47 1 [46,45,43,63,15] (by decide)
  have ZOu:= m.lowC 47 1 [46,45,39,63,15] (by decide)
  have ZPu:= m.lowC 47 1 [46,43,39,63,15] (by decide)
  have ZQu:= m.lowC 47 1 [45,43,39,63,15] (by decide)
  have ZRu:= m.upC 49 0 [48,53,33] (by decide)
  have ZSu:= m.upC 49 0 [53,33,17] (by decide)
  have ZTu:= m.sepC 50 (by decide)
  have ZUu:= m.lowC 50 1 [51,48,54,58,34] (by decide)
  have ZVu:= m.lowC 50 1 [51,48,54,58,18] (by decide)
  have ZWu:= m.lowC 50 1 [51,48,54,34,18] (by decide)
  have ZXu:= m.lowC 50 1 [51,48,58,34,18] (by decide)
  have ZYu:= m.lowC 50 1 [51,54,58,34,18] (by decide)
  have ZZu:= m.upC 51 1 [50,55,35] (by decide)
  have Zav:= m.lowC 51 1 [50,49,55,59,19] (by decide)
  have Zbv:= m.lowC 51 1 [49,55,59,35,19] (by decide)
  have Zcv:= m.upC 53 0 [49,61,37] (by decide)
  have Zdv:= m.upC 53 0 [49,61,21] (by decide)
  have Zev:= m.lowC 53 0 [52,55,61,37,21] (by decide)
  have Zfv:= m.lowC 54 0 [55,52,62,38,22] (by decide)
  have Zgv:= m.upC 54 1 [55,50,38] (by decide)
  have Zhv:= m.upC 54 1 [55,50,22] (by decide)
  have Ziv:= m.lowC 54 1 [55,52,62,38,22] (by decide)
  have Zjv:= m.lowC 54 1 [52,50,62,38,22] (by decide)
  have Zkv:= m.upC 55 0 [54,53,63] (by decide)
  have Zlv:= m.upC 55 0 [53,39,23] (by decide)
  have Zmv:= m.upC 55 1 [54,53,51] (by decide)
  have Znv:= m.upC 55 1 [54,53,39] (by decide)
  have Zov:= m.upC 55 1 [53,51,39] (by decide)
  have Zpv:= m.upC 55 1 [53,39,23] (by decide)
  have Zqv:= m.upC 56 0 [58,48] (by decide)
  have Zrv:= m.upC 56 1 [57,58] (by decide)
  have Zsv:= m.upC 56 1 [57,48] (by decide)
  have Ztv:= m.upC 56 1 [57,40] (by decide)
  have Zuv:= m.upC 56 1 [58,60] (by decide)
  have Zvv:= m.upC 56 1 [58,40] (by decide)
  have Zwv:= m.upC 56 1 [58,24] (by decide)
  have Zxv:= m.upC 56 1 [60,48] (by decide)
  have Zyv:= m.upC 56 1 [48,24] (by decide)
  have Zzv:= m.lowC 57 1 [59,61,49,41,25] (by decide)
  have ZAv:= m.sepC 58 (by decide)
  have ZBv:= m.upC 58 0 [59,56,50] (by decide)
  have ZCv:= m.upC 58 0 [59,56,42] (by decide)
  have ZDv:= m.upC 58 1 [56,50,42] (by decide)
  have ZEv:= m.upC 58 1 [56,50,26] (by decide)
  have ZFv:= m.upC 58 1 [56,42,26] (by decide)
  have ZGv:= m.lowC 59 0 [58,57,63,51,43] (by decide)
  have ZHv:= m.lowC 59 0 [58,57,51,43,27] (by decide)
  have ZIv:= m.lowC 59 0 [57,63,51,43,27] (by decide)
  have ZJv:= m.lowC 61 1 [60,57,53,45,29] (by decide)
  have ZKv:= m.upC 63 0 [61,59,55] (by decide)
  have ZLv:= m.upC 63 0 [61,59,47] (by decide)
  have ZMv:= m.upC 63 0 [59,55,47] (by decide)
  have ZNv:= m.upC 63 1 [61,55,47] (by decide)
  have ZOv:= m.upC 63 1 [61,55,31] (by decide)
  have ZPv:= m.upC 63 1 [61,47,31] (by decide)
  have ZQv:= m.upC 63 1 [55,47,31] (by decide)
  have ZRv:= m.lowC 63 1 [62,61,59,55,47] (by decide)
  have ZSv:= m.bitC 0 1 (by decide)
  have ZTv:= m.bitC 0 4 (by decide)
  have ZUv:= m.bitC 1 3 (by decide)
  have ZVv:= m.bitC 2 0 (by decide)
  have ZWv:= m.bitC 5 2 (by decide)
  have ZXv:= m.bitC 6 0 (by decide)
  have ZYv:= m.bitC 6 2 (by decide)
  have ZZv:= m.bitC 6 3 (by decide)
  have Zaw:= m.bitC 7 5 (by decide)
  have Zbw:= m.bitC 10 3 (by decide)
  have Zcw:= m.bitC 11 4 (by decide)
  have Zdw:= m.bitC 12 2 (by decide)
  have Zew:= m.bitC 14 0 (by decide)
  have Zfw:= m.bitC 18 0 (by decide)
  have Zgw:= m.bitC 18 1 (by decide)
  have Zhw:= m.bitC 18 4 (by decide)
  have Ziw:= m.bitC 20 0 (by decide)
  have Zjw:= m.bitC 23 0 (by decide)
  have Zkw:= m.bitC 23 1 (by decide)
  have Zlw:= m.bitC 23 2 (by decide)
  have Zmw:= m.bitC 23 4 (by decide)
  have Znw:= m.bitC 24 4 (by decide)
  have Zow:= m.bitC 28 5 (by decide)
  have Zpw:= m.bitC 29 0 (by decide)
  have Zqw:= m.bitC 29 4 (by decide)
  have Zrw:= m.bitC 30 2 (by decide)
  have Zsw:= m.bitC 30 3 (by decide)
  have Ztw:= m.bitC 34 5 (by decide)
  have Zuw:= m.bitC 39 0 (by decide)
  have Zvw:= m.bitC 39 1 (by decide)
  have Zww:= m.bitC 39 2 (by decide)
  have Zxw:= m.bitC 39 3 (by decide)
  have Zyw:= m.bitC 39 4 (by decide)
  have Zzw:= m.bitC 44 0 (by decide)
  have ZAw:= m.bitC 44 5 (by decide)
  have ZBw:= m.bitC 45 0 (by decide)
  have ZCw:= m.bitC 46 0 (by decide)
  have ZDw:= m.bitC 46 1 (by decide)
  have ZEw:= m.bitC 53 0 (by decide)
  have ZFw:= m.bitC 53 1 (by decide)
  have ZGw:= m.bitC 53 2 (by decide)
  have ZHw:= m.bitC 54 1 (by decide)
  have ZIw:= m.bitC 56 0 (by decide)
  have ZJw:= m.bitC 59 0 (by decide)
  have ZKw:= m.bitC 59 1 (by decide)
  have ZLw:= m.bitC 59 2 (by decide)
  have ZMw:= m.bitC 59 3 (by decide)
  have ZNw:= m.bitC 59 4 (by decide)
  have ZOw:= m.bitC 59 5 (by decide)
  have ZPw:= m.pairC 35 0 42 0 (by decide)
  have ZQw:= m.pairC 55 0 61 0 (by decide)
  have ZRw:= m.upC 1 0 [0,3,33] (by decide)
  have ZSw:= m.upC 2 0 [0,10,34] (by decide)
  have ZTw:= m.upC 3 0 [2,11,35] (by decide)
  have ZUw:= m.upC 3 0 [1,11,35] (by decide)
  have ZVw:= m.upC 3 0 [7,19,35] (by decide)
  have ZWw:= m.upC 9 0 [8,11,13] (by decide)
  have ZXw:= m.upC 9 0 [8,11,25] (by decide)
  have ZYw:= m.upC 9 0 [11,1,25] (by decide)
  have ZZw:= m.upC 11 0 [10,3,27] (by decide)
  have Zax:= m.upC 17 1 [19,21,25] (by decide)
  have Zbx:= m.lowC 18 0 [19,16,22,26,2] (by decide)
  have Zcx:= m.upC 18 1 [19,22,26] (by decide)
  have Zdx:= m.lowC 19 1 [18,17,23,27,3] (by decide)
  have Zex:= m.upC 23 1 [22,19,31] (by decide)
  have Zfx:= m.upC 23 1 [21,19,31] (by decide)
  have Zgx:= m.upC 23 1 [19,31,7] (by decide)
  have Zhx:= m.upC 23 1 [19,31,55] (by decide)
  have Zix:= m.upC 25 0 [24,17,9] (by decide)
  have Zjx:= m.upC 25 1 [29,17,9] (by decide)
  have Zkx:= m.sepC 27 (by decide)
  have Zlx:= m.upC 27 1 [26,25,19] (by decide)
  have Zmx:= m.upC 27 1 [26,31,19] (by decide)
  have Znx:= m.upC 27 1 [26,31,59] (by decide)
  have Zox:= m.upC 27 1 [25,31,19] (by decide)
  have Zpx:= m.upC 27 1 [25,31,59] (by decide)
  have Zqx:= m.upC 27 1 [31,19,59] (by decide)
  have Zrx:= m.upC 29 1 [28,25,13] (by decide)
  have Zsx:= m.upC 29 1 [25,21,13] (by decide)
  have Ztx:= m.upC 33 0 [35,37,49] (by decide)
  have Zux:= m.lowC 33 0 [32,37,41,49,1] (by decide)
  have Zvx:= m.upC 34 0 [35,38,42] (by decide)
  have Zwx:= m.upC 39 0 [38,35,55] (by decide)
  have Zxx:= m.upC 39 0 [37,35,55] (by decide)
  have Zyx:= m.upC 40 0 [42,44,56] (by decide)
  have Zzx:= m.upC 40 0 [42,56,8] (by decide)
  have ZAx:= m.lowC 42 0 [43,46,34,58,10] (by decide)
  have ZBx:= m.upC 43 0 [42,41,47] (by decide)
  have ZCx:= m.upC 43 0 [42,41,35] (by decide)
  have ZDx:= m.upC 43 0 [42,41,11] (by decide)
  have ZEx:= m.upC 43 0 [42,47,35] (by decide)
  have ZFx:= m.upC 43 0 [42,47,11] (by decide)
  have ZGx:= m.upC 43 0 [42,35,11] (by decide)
  have ZHx:= m.upC 45 0 [44,47,61] (by decide)
  have ZIx:= m.upC 49 0 [48,33,17] (by decide)
  have ZJx:= m.upC 51 1 [55,59,19] (by decide)
  have ZKx:= m.upC 58 1 [59,56,62] (by decide)
  have ZLx:= m.upC 58 1 [59,56,26] (by decide)
  have ZMx:= m.upC 58 1 [56,62,26] (by decide)
  have ZNx:= m.lowC 59 1 [57,63,51,43,27] (by decide)
  have ZOx:= m.upC 61 0 [60,53,45] (by decide)
  have ZPx:= m.lowC 62 1 [63,60,54,46,30] (by decide)
  have ZQx:= m.bitC 18 2 (by decide)
  have ZRx:= m.bitC 33 5 (by decide)
  have ZSx:= m.bitC 35 5 (by decide)
  have ZTx:= m.bitC 42 4 (by decide)
  have ZUx:= m.bitC 55 4 (by decide)
  have ZVx:= m.bitC 56 1 (by decide)
  have ZWx:= m.pairC 11 0 41 0 (by decide)
  have ZXx:= m.pairC 13 0 41 0 (by decide)
  have ZYx:= m.pairC 14 0 32 0 (by decide)
  have ZZx:= m.pairC 16 1 41 0 (by decide)
  have Zay:= m.pairC 19 0 26 0 (by decide)
  have Zby:= m.pairC 19 0 62 0 (by decide)
  have Zcy:= m.pairC 26 0 41 0 (by decide)
  have Zdy:= m.pairC 32 1 41 0 (by decide)
  have Zey:= m.pairC 35 0 41 0 (by decide)
  have Zfy:= m.pairC 41 0 47 0 (by decide)
  have Zgy:= m.pairC 41 0 50 0 (by decide)
  have Zhy:= m.pairC 41 0 52 1 (by decide)
  have Ziy:= m.pairC 41 0 61 0 (by decide)
  have Zjy:= m.pairC 41 0 62 0 (by decide)
  have Zky:= m.sepC 11 (by decide)
  have Zly:= m.upC 1 1 [0,3,17] (by decide)
  have Zmy:= m.upC 3 1 [1,19,35] (by decide)
  have Zny:= m.upC 3 1 [7,19,35] (by decide)
  have Zoy:= m.lowC 17 1 [16,21,25,1,49] (by decide)
  have Zpy:= m.lowC 19 1 [18,17,23,27,51] (by decide)
  have Zqy:= m.lowC 19 1 [18,23,27,3,51] (by decide)
  have Zry:= m.lowC 19 1 [17,23,27,3,51] (by decide)
  have Zsy:= m.upC 35 1 [39,43,3] (by decide)
  have Zty:= m.upC 38 1 [39,36,54] (by decide)
  have Zuy:= m.upC 51 1 [59,35,19] (by decide)
  have Zvy:= m.pairC 41 0 42 0 (by decide)
  have Zwy:= m.upC 63 1 [62,59,47] (by decide)
  have Zxy:= m.upC 43 1 [47,35,59] (by decide)
  have Zyy:= m.lowC 5 0 [4,7,13,21,37] (by decide)
  have Zzy:= m.upC 8 0 [10,12,0] (by decide)
  have ZAy:= m.upC 10 0 [11,14,26] (by decide)
  have ZBy:= m.upC 10 0 [11,2,26] (by decide)
  have ZCy:= m.upC 11 0 [10,9,15] (by decide)
  have ZDy:= m.lowC 12 0 [13,14,8,4,44] (by decide)
  have ZEy:= m.upC 15 0 [14,11,31] (by decide)
  have ZFy:= m.upC 15 0 [13,11,31] (by decide)
  have ZGy:= m.upC 15 0 [11,7,31] (by decide)
  have ZHy:= m.upC 18 0 [19,22,26] (by decide)
  have ZIy:= m.upC 18 0 [19,26,2] (by decide)
  have ZJy:= m.upC 18 0 [19,26,50] (by decide)
  have ZKy:= m.lowC 19 0 [18,17,23,3,51] (by decide)
  have ZLy:= m.upC 21 0 [20,17,53] (by decide)
  have ZMy:= m.upC 23 0 [22,19,31] (by decide)
  have ZNy:= m.upC 23 0 [21,19,31] (by decide)
  have ZOy:= m.upC 23 0 [19,31,7] (by decide)
  have ZPy:= m.upC 23 0 [19,31,55] (by decide)
  have ZQy:= m.upC 24 0 [25,26,56] (by decide)
  have ZRy:= m.upC 24 0 [26,28,56] (by decide)
  have ZSy:= m.lowC 26 0 [27,24,30,18,10] (by decide)
  have ZTy:= m.lowC 26 0 [27,24,30,18,58] (by decide)
  have ZUy:= m.lowC 26 0 [27,24,30,10,58] (by decide)
  have ZVy:= m.lowC 26 0 [27,24,18,10,58] (by decide)
  have ZWy:= m.lowC 26 0 [27,30,18,10,58] (by decide)
  have ZXy:= m.upC 27 0 [26,25,19] (by decide)
  have ZYy:= m.upC 27 0 [26,19,11] (by decide)
  have ZZy:= m.upC 27 0 [31,19,11] (by decide)
  have Zaz:= m.upC 29 0 [28,31,61] (by decide)
  have Zbz:= m.upC 30 0 [31,28,26] (by decide)
  have Zcz:= m.upC 30 0 [31,26,22] (by decide)
  have Zdz:= m.upC 31 0 [30,23,15] (by decide)
  have Zez:= m.lowC 31 0 [30,29,27,23,63] (by decide)
  have Zfz:= m.lowC 34 0 [32,38,42,50,2] (by decide)
  have Zgz:= m.upC 45 0 [41,37,13] (by decide)
  have Zhz:= m.upC 47 1 [46,43,15] (by decide)
  have Ziz:= m.upC 50 0 [54,34,18] (by decide)
  have Zjz:= m.upC 51 1 [50,55,59] (by decide)
  have Zkz:= m.upC 58 0 [56,50,26] (by decide)
  have Zlz:= m.upC 63 0 [61,55,31] (by decide)
  have Zmz:= m.bitC 1 5 (by decide)
  have Znz:= m.bitC 26 1 (by decide)
  have Zoz:= m.bitC 26 3 (by decide)
  have Zpz:= m.bitC 26 5 (by decide)
  have Zqz:= m.bitC 31 5 (by decide)
  have Zrz:= m.bitC 39 5 (by decide)
  have Zsz:= m.pairC 31 0 42 0 (by decide)
  have Ztz:= m.pairC 42 0 55 0 (by decide)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro h12 h20 h27 h32 h36 h42 h43 h44 h53 h56 h63 h76 h92 h96 h106 h107 h112 h114 h115 h123 h124
    have u12:= posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
    have u20:= posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
    have u27:= negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
    have u32:= negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
    have u36:= posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
    have u42:= posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
    have u43:= negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
    have u44:= negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
    have u53:= negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
    have u56:= negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
    have u63:= negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
    have u76:= negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
    have u92:= negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
    have u96:= posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
    have u106:= negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
    have u107:= posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
    have u112:= negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
    have u114:= negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
    have u115:= negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
    have u123:= negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
    have u124:= posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
    have u1:= Zaa
    have u65:= Zba
    have u4:= (RR u36 (RR u20 (RR u12 Zca 12) 20) 36)
    have u84:= (RR u20 Zda 20)
    have u21:= Zea
    have u85:= Zfa
    have u100:= (RR u36 Zga 36)
    have u37:= Zha
    have u101:= Zia
    have u57:= Zja
    have u121:= Zka
    have u5:= Zla
    have u69:= Zma
    have Tda:= RR u65 Zqa 65
    have Tia:= RR (RR u65 Zva 65) u69 69
    have Tka:= RR u65 Zxa 65
    have Tna:= RR u65 ZAa 65
    have Tua:= RR u65 ZHa 65
    have Txa:= RR u12 ZKa 12
    have Tya:= RR u42 (RR u12 ZLa 12) 42
    have TAa:= RR u42 (RR u12 ZNa 12) 42
    have TBa:= RR (RR ZOa u76 76) u106 106
    have TEa:= RR u107 ZRa 107
    have TFa:= RR (RR (RR u12 ZSa 12) u4 4) u44 44
    have TGa:= RR (RR (RR u12 ZTa 12) u4 4) u44 44
    have TRa:= RR u96 Zeb 96
    have TSa:= RR (RR Zfb u76 76) u112 112
    have TUa:= RR u1 (RR u21 Zhb 21) 1
    have TXa:= RR u65 (RR u85 Zkb 85) 65
    have TYa:= RR u65 (RR u85 Zlb 85) 65
    have TZa:= RR u65 (RR u85 Zmb 85) 65
    have Tcb:= RR u20 Zpb 20
    have Tdb:= RR (RR Zqb u84 84) u114 114
    have Tgb:= RR u85 Ztb 85
    have Tkb:= RR (RR u85 Zxb 85) u69 69
    have Tsb:= RR u85 ZFb 85
    have Tub:= RR u85 ZHb 85
    have Tvb:= RR u85 ZIb 85
    have Twb:= RR u96 ZJb 96
    have Txb:= RR u96 ZKb 96
    have Tyb:= RR u96 ZLb 96
    have Tzb:= RR u121 ZMb 121
    have TAb:= RR u121 ZNb 121
    have TBb:= RR u121 ZOb 121
    have TJb:= RR ZWb u92 92
    have TKb:= RR ZXb u92 92
    have TOb:= RR (RR Zbc u92 92) u123 123
    have TPb:= RR (RR Zcc u92 92) u123 123
    have TQb:= RR (RR Zdc u92 92) u123 123
    have TRb:= RR (RR Zec u92 92) u123 123
    have TSb:= RR u12 (RR u20 Zfc 20) 12
    have TZb:= RR u96 Zmc 96
    have Tbc:= RR u96 Zoc 96
    have Tcc:= RR u96 Zpc 96
    have Tdc:= RR u96 Zqc 96
    have Tgc:= RR u96 Ztc 96
    have Tic:= RR u96 Zvc 96
    have Tkc:= RR u96 Zxc 96
    have Tmc:= RR u96 Zzc 96
    have Tqc:= RR (RR u96 ZDc 96) u92 92
    have Trc:= RR (RR u96 ZEc 96) u92 92
    have Ttc:= RR (RR u96 ZGc 96) u92 92
    have Tuc:= RR (RR u96 ZHc 96) u92 92
    have Tyc:= RR u42 (RR u36 ZLc 36) 42
    have TBc:= RR u36 ZOc 36
    have TEc:= RR (RR (RR u36 ZRc 36) u44 44) u4 4
    have TFc:= RR (RR (RR u36 ZSc 36) u44 44) u4 4
    have TGc:= RR (RR (RR u37 ZTc 37) u53 53) u5 5
    have THc:= RR (RR u101 ZUc 101) u69 69
    have TKc:= RR u101 ZXc 101
    have TLc:= RR u101 ZYc 101
    have TNc:= RR u36 Zad 36
    have TOc:= RR u36 Zbd 36
    have TPc:= RR u36 Zcd 36
    have TSc:= RR u121 (RR u107 Zfd 107) 121
    have TTc:= RR (RR u42 Zgd 42) u44 44
    have TWc:= RR (RR u42 Zjd 42) u44 44
    have TXc:= RR u42 Zkd 42
    have TZc:= RR u107 Zmd 107
    have Tad:= RR (RR u107 Znd 107) u123 123
    have Tdd:= RR u42 Zqd 42
    have Ted:= RR u42 Zrd 42
    have Tfd:= RR u42 Zsd 42
    have Tgd:= RR u107 Ztd 107
    have Thd:= RR u107 Zud 107
    have Tid:= RR u107 Zvd 107
    have Tkd:= RR u57 Zxd 57
    have Tod:= RR u36 ZBd 36
    have Tpd:= RR u20 (RR u36 ZCd 36) 20
    have Tqd:= RR (RR (RR (RR ZDd u115 115) u114 114) u100 100) u84 84
    have Trd:= RR u85 (RR u101 ZEd 101) 85
    have Tsd:= RR u85 (RR u101 ZFd 101) 85
    have TId:= RR u57 ZVd 57
    have TKd:= RR u57 ZXd 57
    have TLd:= RR u121 ZYd 121
    have TMd:= RR u121 ZZd 121
    have TNd:= RR u121 Zae 121
    have TOd:= RR u121 Zbe 121
    have TQd:= RR u42 (RR u57 Zde 57) 42
    have TSd:= RR u42 (RR u57 Zfe 57) 42
    have TTd:= RR u57 Zge 57
    have TUd:= RR u42 (RR u57 Zhe 57) 42
    have TVd:= RR u124 (RR u121 Zie 121) 124
    have TWd:= RR u124 (RR u121 Zje 121) 124
    have TXd:= RR u121 Zke 121
    have TYd:= RR (RR (RR u124 Zle 124) u123 123) u92 92
    have TZd:= RR (RR (RR u124 Zme 124) u123 123) u92 92
    have Tae:= RR u121 Zne 121
    have Tme:= RR Zze u123 123
    have Tne:= RR ZAe u123 123
    have Toe:= RR ZBe u123 123
    have Tpe:= RR u124 ZCe 124
    have Tre:= RR u124 ZEe 124
    have Tse:= RR u96 (RR u124 ZFe 124) 96
    have Tte:= RR u124 ZGe 124
    have Tue:= RR u96 (RR u124 ZHe 124) 96
    have Tve:= RR u96 (RR u124 ZIe 124) 96
    have Taf:= RR Znf u27 27
    have Tcf:= RR Zpf u27 27
    have Tgf:= RR Ztf u63 63
    have Thf:= RR Zuf u27 27
    have Tnf:= RR ZAf u27 27
    have Tzf:= RR ZMf u63 63
    have TAf:= RR ZNf u63 63
    have TBf:= RR ZOf u27 27
    have TDf:= RR ZQf u56 56
    have TFf:= RR ZSf u63 63
    have THf:= RR (RR ZUf u27 27) u112 112
    have TIf:= RR (RR ZVf u27 27) u114 114
    have TKf:= RR ZXf u27 27
    have TLf:= RR (RR ZYf u27 27) u56 56
    have TMf:= RR ZZf u27 27
    have TNf:= RR (RR Zag u27 27) u63 63
    have TUf:= RR (RR Zhg u112 112) u114 114
    have TYf:= RR (RR Zlg u112 112) u63 63
    have Tbg:= RR (RR Zog u114 114) u63 63
    have Teg:= RR Zrg u63 63
    have Tfg:= RR (RR Zsg u56 56) u63 63
    have Tjg:= RR TPb Tzb 89
    have Tlg:= RR (RR Tkb (RR u96 Zyc 96) 87) (RR u96 Zuc 96) 93
    have Tmg:= RR Zif ZMe 207
    have Tug:= RR (RR Zve Tpe 128) Tae 125
    have Tvg:= RR Tdb TXa 81
    have TAg:= RR Zef ZMe 207
    have TCg:= RR Zue Tae 125
    have TDg:= RR TYd TWd 122
    have THg:= RR (RR (RR u42 Zhd 42) u44 44) (RR (RR (RR u42 Zld 42) u44 44) (RR u57 ZRd 57) 58) 41
    have TJg:= RR ZVe ZMe 207
    have TLg:= RR Zjf (RR Zff ZNe 212) 211
    have TRg:= RR Zgf ZOe 213
    have TUg:= RR (RR Zye u123 123) Tae 125
    have Toh:= RR ZSe ZPe 215
    have Tph:= RR THg Tyc 34
    have Tuh:= RR (RR Tuc TRa 80) Tyb 88
    have Txh:= RR TEc Tpd 52
    have Tyh:= RR TIf Tyc 50
    have Tzh:= RR TJb Tzb 89
    have TAh:= RR ZYe ZPe 215
    have TNh:= RR (RR Tkb (RR u121 Zpe 121) 93) Tsd 117
    have TOh:= RR Tme Tae 125
    have TQh:= RR (RR Tkb (RR u96 Zjc 96) 93) TZb 86
    have Tai:= RR (RR Tkb Tcc 86) (RR u96 Zkc 96) 93
    have Tbi:= RR (RR (RR Zrb u84 84) u115 115) TYa 81
    have Tmi:= RR Ttc (RR Tuc (RR Tai Tic 87) 94) 95
    have Tvi:= RR Zjf ZNe 211
    have TBi:= RR TOb Tkc 95
    have TDi:= RR (RR Tme Tkc 95) TLd 125
    have TNi:= RR Tjg Tkc 95
    have TQi:= RR (RR Tkb (RR u96 Zlc 96) 93) Tdc 86
    have TSi:= RR (RR Zsc (RR u85 Zvb 85) 93) Tgb 86
    have TVi:= RR Toe (RR Tne (RR TNh ZKd 87) 125) 119
    have TZi:= RR (RR Tuc Txb 88) TZb 94
    have Tcj:= RR (RR (RR ZPc u100 100) u115 115) (RR u65 (RR u101 ZJc 101) 65) 97
    have Ttj:= RR THc (RR u65 Zua 65) 97
    have Tvj:= RR THc (RR u65 Zpa 65) 97
    have Twj:= RR THc (RR u65 Zsa 65) 97
    have TAj:= RR (RR (RR Tzh (RR TKb Tka 74) 82) Tzb 89) TWd 122
    have TBj:= RR (RR Tia (RR Zcg u114 114) 97) (RR ZFf u114 114) 81
    have TCj:= RR (RR Tia Zfg 97) ZLf 81
    have TEj:= RR (RR Tia (RR ZTf u27 27) 97) Tnf 81
    have TXj:= RR Tne Tae 125
    have Tlk:= RR TXj Tpe 128
    have Tmk:= RR TCg Tpe 128
    have TWk:= RR TFc TPc 40
    have Twl:= RR TMf Tdd 62
    have TAl:= RR TZd Tse 128
    have TKl:= RR (RR TOb Tub 83) Tvb 95
    have TOl:= RR (RR THg Tya 10) Tyc 34
    have TUl:= RR (RR Toe (RR Tne (RR TNh TKl 87) 125) 119) (RR (RR Tkb ZAc 93) ZBc 87) 95
    have Tkn:= RR Tme Tse 128
    have Ton:= RR Teg (RR (RR (RR Tkn (RR TKf (RR Teg Tkc 127) 91) 95) Trd 119) Tsd 125) 127
    have Tqn:= RR TOb (RR TPb (RR Tbi Tna 67) 75) 83
    have Ttn:= RR (RR (RR (RR Zxe (RR Zwe TLd 125) 122) (RR Zve (RR (RR TJb (RR TKb (RR (RR Tvg (RR u85 ZAb 85) 86) Tka 66) 74) 82) TOd 89) 125) 118) TXd 122) Tbc 94
    have TBn:= RR (RR TPb (RR TQb (RR (RR (RR Tkb TYa 81) Tic 87) Tgc 93) 83) 95) Ton 117
    have TCn:= RR Tlg Ton 117
    have TGn:= RR Tmi Ton 117
    have TJn:= RR Tvj Ton 117
    have TKn:= RR Twj Ton 117
    have TLn:= RR Ttj Ton 117
    have TOn:= RR (RR (RR Tkb Twb 87) Txb 86) Ton 117
    have Tyo:= RR (RR (RR (RR (RR TGc (RR (RR (RR u1 Zna 1) u5 5) (RR Zcf (RR ZKe ZLe 197) 198) 129) 165) (RR u57 (RR u42 Zdd 42) 57) 45) (RR u57 (RR u42 Zed 42) 57) 9) (RR (RR Zxf (RR (RR (RR ZEf u114 114) (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR u20 Zsb 20) u4 4) TUa 18) (RR u1 (RR u21 Zib 21) 1) 19) (RR Zzd (RR ZUe Tmg 208) 178) 148) (RR u1 (RR u21 Zjb 21) 1) 49) TUa 18) TSb 28) Tpd 52) Tyc 34) 50) TUd 58) 26) (RR (RR Zzf u27 27) (RR (RR Tzf TNi 127) (RR (RR (RR Tzf TBi 127) (RR (RR (RR (RR (RR (RR TKb (RR (RR (RR Tia ZBf 97) Zgb 81) Tua 73) 74) TAj 66) (RR (RR (RR (RR (RR TZd (RR (RR (RR (RR Tzf TUl 127) TZc 111) Zgb 81) ZHf 117) 108) (RR Tzf (RR (RR ZJf u56 56) Tre 120) 127) 128) Tzb 89) TWd 122) TZb 86) 94) Tna 67) Tzb 89) TWd 122) 83) Tzb 89) 75) 91) 90) 17) (RR u1 (RR u37 ZIc 37) 1) 33
    have TQo:= RR (RR TCn (RR (RR Tmk TVd 122) ZId 118) 86) (RR (RR (RR (RR (RR TOh Tpe 128) (RR TQi ZKd 87) 119) Ton 117) TCn 95) Tdc 86) 94
    have TXo:= RR (RR (RR (RR (RR (RR ZSb (RR Zzd (RR Zlf TAh 216) 178) 154) TTd 58) (RR (RR (RR Zzd (RR TWc TLg 170) 178) TSd 58) TKd 41) 25) Tyc 34) Tpd 52) Tcb 18
    have Tqp:= RR TAf (RR (RR (RR (RR (RR (RR TEj TBi 91) TYa 83) (RR u65 Zra 65) 67) (RR u65 Zoa 65) 66) TZa 89) (RR u65 Zta 65) 73) 127
    have Tar:= RR TFf (RR TDf (RR (RR TBf (RR (RR (RR (RR (RR TFf (RR ZRf (RR (RR Tlk (RR (RR (RR (RR (RR (RR (RR (RR Tia ZPf 97) Zyf 81) TJn 66) TKn 67) TLn 73) Tgd 109) Thd 103) (RR (RR (RR (RR (RR Tmk (RR Zve TKc 110) 118) Tae 125) Tpe 128) TVd 122) (RR (RR TOh (RR (RR (RR TQi Ton 117) (RR TBf (RR (RR (RR (RR TZd Tue 128) TVd 122) (RR TRb TZc 75) 108) Tub 83) 91) 87) Zyf 81) 119) Tpe 128) 94) 102) 111) (RR ZRf (RR (RR TDf TQo 120) Zyf 81) 126) 95) 126) 127) (RR (RR (RR (RR (RR Ttc (RR Tqc (RR (RR (RR TSa (RR Tqn (RR (RR Tne Tid 111) TOd 125) 89) 79) TSi 87) (RR (RR (RR (RR (RR Tai Ton 117) (RR (RR (RR (RR TVi Tkc 95) (RR (RR Tme (RR TAl (RR (RR TBn TZc 75) TOd 89) 108) 125) TDi 122) 111) ZKd 119) Tcc 86) 87) Zyf 81) Tse 128) Tkc 95) 78) 94) 80) Tse 128) Tkc 95) (RR (RR (RR (RR (RR Ttc (RR Tqc (RR (RR (RR Tqn (RR (RR (RR (RR Tne (RR Tme (RR TAl (RR TYd (RR (RR Tkb Ton 117) (RR (RR (RR (RR (RR TRb (RR Tbi (RR (RR ZGa (RR u65 Zya 65) 68) (RR (RR (RR ZEa u69 69) (RR u85 ZGb 85) 87) (RR u65 Zza 65) 67) 71) 67) 83) TZc 75) (RR u85 ZBb 85) 70) ZNd 104) TLc 103) 86) 116) 108) 119) 111) TBb 93) TMd 122) TOd 125) 89) (RR u96 Zdb 96) 79) TSi 87) 94) 80) (RR TGn TRa 80) 78) Tyb 88) Tse 128) Tkc 95) 72) Zqe 126) 62) Zyf 81) (RR TOn (RR (RR Tqn TBb 89) Twb 87) 93) 88) Tkc 95) 91) Zyf 81) 120) 127
    have Tdr:= RR (RR (RR TUg ZDe 128) Thd 111) ZJd 119
    have Tnr:= RR (RR (RR (RR (RR TTc (RR Zzd TId 49) 41) Tmg 178) TAg 170) TSd 58) Tyc 34
    have Twr:= RR (RR (RR (RR (RR (RR (RR TXo (RR (RR (RR TWc TSd 58) Tyc 34) TId 41) 49) TAa 10) TSb 28) (RR TXo (RR Zhf (RR (RR (RR (RR ZSb TAa 10) TUd 58) TAh 154) (RR u57 ZWd 57) 25) 216) 49) 170) Tcb 18) TAa 10) TSb 28
    have Txr:= RR (RR Zng u114 114) Twr 50
    have TEr:= RR Tar Tbc 90
    have Tas:= RR Tbg Twr 50
    have Tks:= RR TBj Twr 50
    have Tus:= RR Tar (RR u96 Znc 96) 90
    have Txs:= RR Tar (RR ZYb u92 92) 90
    have Tys:= RR Tar TWd 90
    have TAs:= RR Tar Tzb 90
    have THs:= RR Tar (RR (RR (RR TKb Tzb 89) Tbc 94) TXd 122) 90
    have TJs:= RR Tar (RR (RR Tug TXd 122) Tbc 94) 90
    have Tdt:= RR (RR Tph (RR (RR (RR Zff (RR (RR Zzd Tkd 49) Tvi 178) 212) Tod 52) Tyc 34) 170) TSd 58
    have Tet:= RR (RR (RR (RR Zyd Tkd 49) Tyc 34) TSd 58) Tod 52
    have Tzu:= RR (RR (RR (RR TEj (RR (RR (RR (RR (RR Tia (RR Zbg u112 112) 97) (RR ZDf u112 112) 81) (RR (RR TCj (RR (RR (RR TEj (RR (RR Tar (RR Ttn Tue 128) 90) (RR (RR (RR THs (RR (RR Tar (RR (RR Tzh Tbc 94) TXd 122) 90) (RR (RR Tvg (RR (RR (RR Tar (RR (RR (RR (RR TKb (RR (RR (RR Tzh (RR Tvg TAj 66) 82) TWd 122) (RR TBa (RR (RR (RR (RR TQb Tua 75) Tbi 83) Tda 67) Tgb 87) 73) 86) 74) TAj 66) Tzb 89) TWd 122) 90) (RR TGn ZYa 80) 78) (RR u85 Zzb 85) 88) 86) Tka 66) 82) 74) TEr 94) Tue 128) 110) 91) (RR TCj (RR TAf (RR (RR (RR Tia (RR Zeg u56 56) 97) (RR ZKf u56 56) 81) (RR (RR TBj (RR (RR (RR (RR (RR (RR (RR THc ZCf 97) ZIf 117) (RR (RR (RR (RR TJs (RR Tmk TKc 118) 110) TEr 94) (RR Tar TXd 90) 122) Twr 26) 102) (RR (RR (RR (RR u121 Zce 121) u123 123) (RR u121 Zoe 121) 125) TSc 105) 109) TVd 122) (RR (RR Tia (RR u65 (RR u101 ZKc 101) 65) 97) (RR u65 (RR u85 Znb 85) 65) 81) 113) TZa 89) 50) Tdr 103) 120) 127) 126) 81) Tks 26) 126) (RR (RR (RR (RR (RR Tia (RR Zdg u115 115) 97) (RR ZGf u115 115) 81) (RR TBj (RR (RR (RR (RR (RR (RR (RR (RR (RR TFc Tyc 34) Tpd 52) (RR Txh (RR (RR (RR (RR (RR THg (RR (RR TTc Tyo 41) (RR u42 (RR u12 ZMa 12) 42) 2) 10) (RR Zff (RR (RR (RR (RR Zzd Tyc 34) TSd 58) (RR (RR Txs (RR (RR Tar Tzh 90) (RR TBa Tus 78) 94) 74) Zob 82) 18) Tvi 178) 212) 170) TBc 3) TOc 38) TNc 39) 35) 40) ZZe 164) (RR (RR Tnr (RR Tph (RR (RR Txs ZIa 74) Zob 82) 10) 18) TAg 170) 208) Tyc 34) TQd 58) Tod 52) Tkd 49) 50) 51) TAs 89) Tdd 46) 62) 48) Tys 122) Tks 26) 91) TJn 66) TKn 67) TLn 73
    have TSu:= RR (RR (RR (RR (RR (RR Zte Tae 125) Tpe 128) TVd 122) (RR (RR (RR (RR (RR Tlk (RR (RR TUg Tpe 128) (RR (RR (RR Zve (RR Zte (RR (RR Tkb (RR u85 Zgc 85) 93) (RR u85 ZCb 85) 86) 118) 94) Ton 117) Tvb 87) 119) 95) Tae 125) Tpe 128) TVd 122) (RR (RR Tzu ZHd 102) Tgd 109) 111) 118) Tdr 103) Tqp 81
    have TMv:= RR (RR (RR (RR (RR (RR TOh (RR (RR (RR Tqc (RR Tmk ZMd 118) 88) TQi 94) ZKd 87) 119) Tpe 128) Ton 117) TQo 95) TVd 122) Tqp 81
    have TOv:= RR (RR (RR (RR TOb (RR Tqn (RR (RR Tqc (RR u85 ZEb 85) 88) Tsb 95) 87) 83) (RR Tqc (RR TOn TBb 93) 88) 89) Tkc 95) Tqp 81
    have TQv:= RR THg (RR TFc (RR Zef (RR ZZe ZMe 208) 207) 164) 170
    have Tnw:= RR (RR TUf Twr 50) (RR (RR (RR (RR Zmg u114 114) u56 56) Twr 50) (RR Tas (RR (RR (RR (RR (RR Txr (RR (RR (RR TIf Twr 50) (RR TOv (RR (RR (RR (RR (RR (RR (RR Zvf u114 114) (RR (RR TGa (RR u12 Zbb 12) 16) ZRe 140) 15) (RR (RR (RR (RR (RR (RR u42 Zid 42) u44 44) (RR ZRb TKd 25) 41) TAg 170) TJg 154) TUd 58) 208) Twr 50) TSb 28) TAa 10) Zhc 30) 94) 91) (RR (RR (RR (RR (RR Thf (RR (RR Tcf (RR (RR (RR (RR (RR (RR (RR TVi (RR (RR u96 ZFc 96) Txb 88) 86) (RR u96 Zcb 96) 80) Tmc 95) Tre 128) (RR TVi Tcc 86) 94) Tmc 95) Tre 128) 78) (RR TNf (RR Thf Tid 79) 127) 111) 79) Tqp 81) (RR TIf (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR ZTb (RR TXc TKd 41) 25) Tfd 46) Zic 30) Txa 10) ZWe 154) Zff 170) TQd 58) (RR (RR ZUb (RR ZQb (RR u57 ZSd 57) 25) 58) (RR (RR ZXe (RR (RR (RR (RR Zzd Tpd 52) Tcb 18) TTd 58) (RR (RR TXc TRg 170) TId 41) 49) 214) Tvi 178) 154) 212) Txa 10) Zic 30) Tcb 18) Tfd 46) (RR u57 Zee 57) 58) Tyc 34) 50) 14) (RR (RR (RR (RR (RR (RR Tne (RR (RR Tne (RR Toe (RR (RR (RR Tad Tcj 99) ZJd 103) TNd 105) 119) 125) (RR (RR (RR (RR Zac u92 92) TOd 89) (RR (RR Tad Tna 75) (RR Tcj (RR u65 ZBa 65) 67) 99) 83) TNd 105) 67) 125) (RR (RR (RR Toe Zwd 111) ZJd 119) Tre 128) 103) TEa 75) ZCc 95) Tre 128) Tid 111) 91) ZZa 15) 79) 62) TSb 28) Tre 128) TMv 126) (RR (RR (RR TYf (RR (RR (RR (RR Zkg u112 112) (RR (RR (RR Zqf u112 112) (RR THf (RR (RR (RR (RR (RR (RR Zig u112 112) u115 115) (RR (RR (RR (RR (RR TPb (RR (RR (RR Toe (RR TAl TZc 108) 111) TDi 122) (RR Tqn TKl 87) 119) 75) (RR (RR (RR (RR (RR Tne Tse 128) (RR Tkn (RR TAl (RR (RR (RR TRb (RR (RR (RR ZLd u115 115) Trd 117) Tub 87) 83) TZc 75) TLc 103) 108) 119) 111) TMd 122) TOd 125) Tkc 95) 89) Tkc 95) Tse 128) (RR (RR (RR Tmi (RR (RR (RR Tkb (RR (RR Trc Tgc 95) Tai 94) 93) Twb 87) Txb 86) 88) Ton 117) (RR (RR TUf (RR (RR TGa ZRe 140) (RR (RR (RR (RR (RR Tet (RR (RR (RR (RR (RR (RR (RR ZRb (RR TWc TKd 41) 25) TAg 170) TJg 154) TUd 58) Tyc 34) TAa 10) (RR THg Zre 46) 30) 54) Tyc 34) TAa 10) TAg 170) Tmg 178) 208) 50) Zab 16) 80) 120) 51) TAa 10) TSb 28) Tqp 81) 91) 78) Tfd 14) 62) (RR (RR (RR (RR TYd Tqd 116) TVd 122) Tue 128) TSu 120) 126) (RR (RR (RR Zjg u112 112) u56 56) Tve 120) 128) 127) (RR (RR Txr Tdd 62) (RR (RR (RR (RR (RR Tfg (RR (RR (RR Zrf u56 56) Ted 14) (RR Tug (RR u96 Zrc 96) 94) 78) 127) Zpd 110) TVd 122) (RR Tas TSu 127) 120) Zpd 110) 126) 48) Zpd 110) 46) 127) 120) 48
    have Tow:= RR Tus Tnw 26
    have Tuw:= RR TAs Tnw 26
    have Tww:= RR (RR Tar (RR Tzh TWd 122) 90) Tnw 26
    have TFw:= RR THs Tnw 26
    have THw:= RR (RR Tar (RR TDg Tse 128) 90) Tnw 26
    have TAx:= RR (RR (RR (RR Tet (RR (RR (RR Zkf (RR (RR (RR (RR (RR (RR (RR (RR (RR TTc Tyc 34) TSd 58) (RR Tph (RR Zse (RR (RR (RR Tyo (RR (RR (RR ZWc Zdf 166) ZOe 213) TOc 40) 38) ZVa 6) (RR u12 ZJa 12) 2) 30) 10) 41) (RR TEc TBc 35) 3) (RR (RR (RR (RR u36 ZQc 36) u44 44) (RR u36 ZNc 36) 35) TNc 40) 39) Zmf 190) TRg 170) ZZe 164) Tvi 212) 214) (RR (RR (RR (RR (RR TTc (RR Zyd TId 49) 41) Zif 178) Zef 170) ZMe 207) TSd 58) 208) (RR (RR (RR (RR (RR TTc (RR Zyd TLg 178) 170) Tyc 34) (RR u57 ZQd 57) 58) (RR u57 ZTd 57) 49) (RR u57 ZUd 57) 41) 61) 178) TSd 58) Tyc 34) Tpd 52
    exact Cert003456.empty f (RR (RR (RR (RR Tbg (RR TNf (RR (RR (RR Zpg u115 115) u63 63) (RR TYf (RR Tfg (RR (RR (RR (RR (RR (RR (RR (RR (RR Tar (RR (RR (RR Tuc (RR Ttc (RR TQh Tic 87) 95) 94) (RR (RR Trc (RR Tuc (RR (RR (RR Tkb Txb 86) Tic 87) Tgc 93) 88) 95) (RR TQh Twb 87) 94) 88) Ton 117) 90) Tqp 81) Tnw 26) (RR (RR Zwf u63 63) (RR (RR (RR (RR (RR Tgf (RR (RR (RR Zsf (RR (RR TOl (RR Tdt (RR Zhf (RR (RR (RR (RR (RR Tar (RR Tzh (RR (RR (RR (RR TQh Zqg 117) Tbc 126) ZLf 81) Tbc 126) 94) 90) Tnw 26) (RR TFa (RR (RR (RR Tar (RR (RR Tjg (RR TQb Tsb 83) 95) Tzb 89) 90) Tnw 26) ZPa 75) 11) 87) Toh 140) Zob 82) 216) 18) 170) Tya 10) 14) (RR TSa (RR Tph (RR Tdt (RR TQv (RR TAx (RR (RR Zhf (RR (RR (RR (RR (RR Tww (RR (RR ZWa (RR ZXa (RR (RR (RR (RR (RR (RR ZCa u5 5) (RR u37 ZVc 37) 38) (RR u21 Zyb 21) 22) (RR TGc (RR ZQe (RR Zbf ZJe 193) 194) 165) 134) (RR u1 Zwa 1) 2) ZUa 45) 6) 13) Zhc 30) 94) (RR ZTe ZPe 215) 142) TOc 38) TNc 39) Zob 82) 216) ZFa 8) 54) 40) 18) 170) 72) 62) (RR (RR (RR (RR Tgf Ted 14) (RR (RR (RR Zsf Ted 14) Tdd 62) TJs 126) 127) Zpd 110) Tnw 26) 46) 14) (RR Tgf Tya 14) 10) (RR (RR (RR TFw (RR TBa (RR (RR Tar TAj 90) Tnw 26) 66) 74) (RR (RR (RR (RR TBn (RR TQb (RR Tbi Tgb 87) 83) 86) (RR u107 ZQa 107) 75) (RR u121 ZPb 121) 89) Tda 67) 73) (RR TEr Tnw 26) 94) 126) (RR (RR TNf (RR Tbg (RR (RR (RR (RR (RR Tww (RR (RR Zof u63 63) (RR (RR (RR (RR TWk (RR ZZe Tnr 208) 164) Tyc 34) Tpd 52) Zob 18) 8) 82) (RR (RR Ztg u63 63) Tdd 62) 46) Tuh 72) Tow 94) (RR TFw (RR (RR (RR (RR (RR Tar (RR (RR Tuc (RR (RR (RR TOn (RR (RR TKb (RR (RR (RR (RR (RR TJb Tdb 82) TAb 89) (RR u85 Zub 85) 86) (RR u85 Zwb 85) 81) (RR (RR TJb Tka 82) TAb 89) 66) 74) TAb 89) 93) TXd 122) Tbc 94) 88) Tbc 94) 90) Tte 128) (RR Zyf (RR (RR (RR Zyf (RR (RR TJb TXa 82) TZa 89) 90) TXd 122) Tbc 94) 90) 81) Tnw 26) (RR (RR (RR Tar (RR Ttn Tte 128) 90) Tnw 26) ZYa 110) 80) 74) 126) 50) 91) Tve 128) 78) Zab 16) 15) 80) Tve 128) (RR (RR TPb (RR u96 Zwc 96) 95) TEa 75) 79) Tuw 89) Tpd 52) (RR Tbg Tyc 50) 34) 120) 48) 51) 91) 50) (RR Zgg u63 63) 33) (RR Tys Tnw 26) 122) (RR (RR THw (RR (RR (RR (RR Tar TDg 90) Tnw 26) Tqd 116) (RR (RR (RR (RR (RR (RR Tar (RR (RR (RR (RR (RR Trc Tlg 95) TZi 86) (RR (RR TQh (RR (RR Ttc Twb 88) Tlg 95) 87) TZi 86) 94) Tre 128) Ton 117) 90) Tqp 81) Tnw 26) (RR (RR (RR (RR (RR (RR (RR ZWf u27 27) u115 115) (RR THf (RR TIf (RR (RR (RR Tar (RR (RR TMf (RR TNf (RR (RR (RR (RR Tug (RR TCg (RR (RR TNf (RR (RR (RR TLf (RR (RR Tmk (RR (RR TXj Tlg 95) ZId 86) 118) Tte 128) 120) Tnf 81) TKf 117) 127) (RR (RR (RR (RR (RR (RR TEj Ttj 73) Twj 67) Tvj 66) Thd 103) TKc 102) (RR u101 Zod 101) 109) 111) 118) 110) Tbc 94) TXd 122) TKf 117) 127) 126) (RR TMf (RR TLf Tte 120) 126) 128) 90) Tnw 26) (RR (RR (RR Tcf (RR (RR TOl (RR TAx (RR Tdt (RR TQv (RR Zhf (RR Zff (RR (RR (RR (RR (RR (RR (RR ZPd (RR Taf (RR TFa (RR Txh (RR (RR (RR (RR (RR (RR (RR Tqc (RR Tzu (RR (RR (RR TCn Tnf 81) Tkc 91) (RR ZDb ZDa 70) 86) 102) 95) (RR (RR Tad TSc 105) Tgd 111) 109) (RR (RR (RR Tar (RR TQh Ton 117) 90) Tqp 81) Tnw 26) 94) ZMc 99) ZPa 75) ZJd 103) ZKd 87) 35) 11) 72) 119) (RR Zaf ZNe 211) 164) Toh 140) TPc 8) ZZc 104) Zob 82) ZGd 118) 212) 216) 40) 18) 54) 170) (RR Tcf Tya 14) 10) 14) Twl 46) Tyh 34) 62) 50) 48) 51) (RR (RR (RR (RR (RR Tar TNi 90) Tnw 26) (RR (RR (RR (RR Tar (RR TZd TWd 122) 90) Tnw 26) (RR TBi (RR Tbi (RR (RR (RR (RR TUl Ton 117) Tqp 81) TZc 111) Tgb 86) 87) 83) 108) (RR (RR Tar (RR (RR TBi (RR TNi Tna 75) 83) Tzb 89) 90) Tnw 26) 67) 75) Tuw 89) Tse 128) 91) (RR (RR THw (RR (RR (RR (RR (RR (RR Taf (RR THf (RR TIf (RR (RR (RR TWk (RR ZZe (RR (RR Tar (RR (RR (RR (RR THg (RR TTc (RR (RR (RR Zzd (RR (RR (RR ZVb u92 92) (RR (RR ZZb u92 92) TMd 122) 89) Zob 82) 18) TId 49) ZIa 74) 41) 10) TSd 58) Tmg 178) TAg 170) 90) Tnw 26) 208) 164) Twl 46) Tyh 34) 50) 48) 8) (RR TOv Tre 128) 91) Tuh 72) Tow 94) Tse 128) ZAd 52) 116) TMv 126) 78) Zab 16) TMv 126) 80) (RR (RR (RR (RR (RR (RR (RR (RR Tme TNh 125) Tlg 95) Twb 87) Txb 86) Tre 128) Ton 117) ZOd 119) Tqp 81) 88) ZAd 52) 120) 116) Tse 128) 127)
  · intro h20 h27 h42 h43 h56 h60 h76 h92 h96 h112 h114 h115 h122 h123 h124
    have u20:= posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
    have u27:= negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
    have u42:= posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
    have u43:= negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
    have u56:= posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
    have u60:= negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
    have u76:= negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
    have u92:= negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
    have u96:= posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
    have u112:= negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
    have u114:= negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
    have u115:= negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
    have u122:= negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
    have u123:= negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
    have u124:= posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
    have u1:= Zaa
    have u65:= Zba
    have u84:= (RR u20 Zda 20)
    have u21:= Zea
    have u85:= Zfa
    have u32:= (RR u96 Zug 96)
    have u37:= Zha
    have u101:= Zia
    have u106:= (RR u42 Zvg 42)
    have u120:= (RR u56 Zwg 56)
    have u57:= Zja
    have u121:= Zka
    have u5:= Zla
    have u69:= Zma
    have Taa:= RR (RR u1 Zna 1) u5 5
    have Tda:= RR u65 Zoa 65
    have Tfa:= RR u65 Zqa 65
    have Tga:= RR u65 Zra 65
    have Tia:= RR u65 Zta 65
    have Tka:= RR (RR u65 Zva 65) u69 69
    have Tpa:= RR u65 Zxa 65
    have Tsa:= RR u65 Zza 65
    have Tua:= RR u65 ZAa 65
    have Tva:= RR u65 ZBa 65
    have Txa:= RR u20 ZGg 20
    have Tza:= RR u20 ZIg 20
    have TAa:= RR u20 ZJg 20
    have TCa:= RR u20 Zca 20
    have TOa:= RR u65 ZHa 65
    have TRa:= RR u42 ZWg 42
    have TUa:= RR u42 ZLa 42
    have TVa:= RR u42 ZMa 42
    have TWa:= RR u42 ZNa 42
    have TXa:= RR u42 ZYg 42
    have Tbb:= RR (RR ZOa u76 76) u106 106
    have Tmb:= RR Zjh u76 76
    have TJb:= RR u96 Zcb 96
    have TKb:= RR u96 Zdb 96
    have TLb:= RR u96 Zeb 96
    have TNb:= RR u1 (RR u21 Zhb 21) 1
    have TRb:= RR u65 (RR u85 Zkb 85) 65
    have TSb:= RR u65 (RR u85 Zlb 85) 65
    have TTb:= RR u65 (RR u85 Zmb 85) 65
    have TUb:= RR u65 (RR u85 Znb 85) 65
    have TYb:= RR u20 Zpb 20
    have Tac:= RR (RR Zqb u84 84) u114 114
    have Tcc:= RR u20 ZGh 20
    have Tdc:= RR u20 ZHh 20
    have Tfc:= RR u20 ZIh 20
    have Tjc:= RR u20 Zsb 20
    have Tkc:= RR u20 ZMh 20
    have Tlc:= RR u20 ZNh 20
    have Tmc:= RR (RR u21 ZOh 21) u5 5
    have Tnc:= RR u85 Ztb 85
    have Tpc:= RR u85 Zub 85
    have Tqc:= RR u85 Zvb 85
    have Trc:= RR u85 ZQh 85
    have Ttc:= RR (RR u85 Zxb 85) u69 69
    have Tuc:= RR u21 ZRh 21
    have Twc:= RR u85 Zzb 85
    have Txc:= RR u85 ZTh 85
    have TAc:= RR u85 ZAb 85
    have TBc:= RR u85 ZCb 85
    have TFc:= RR u85 ZEb 85
    have TGc:= RR u85 ZZh 85
    have THc:= RR u85 Zai 85
    have TJc:= RR u85 ZGb 85
    have TKc:= RR u85 ZHb 85
    have TLc:= RR u85 ZIb 85
    have TOc:= RR u56 (RR u20 Zdi 20) 56
    have TPc:= RR u56 (RR u20 Zei 20) 56
    have TQc:= RR u56 (RR u20 Zfi 20) 56
    have TRc:= RR u96 Zgi 96
    have TSc:= RR u96 Zhi 96
    have TWc:= RR u121 ZMb 121
    have TXc:= RR u121 ZNb 121
    have TZc:= RR u121 ZOb 121
    have Tad:= RR u121 ZPb 121
    have Tgd:= RR (RR ZWb u92 92) u122 122
    have Thd:= RR (RR ZXb u92 92) u122 122
    have Tid:= RR (RR ZYb u92 92) u122 122
    have Tjd:= RR (RR ZZb u92 92) u122 122
    have Tmd:= RR (RR Zbc u92 92) u123 123
    have Tnd:= RR (RR Zcc u92 92) u123 123
    have Tod:= RR (RR Zdc u92 92) u123 123
    have Tpd:= RR (RR Zec u92 92) u123 123
    have Tqd:= RR u20 Zfc 20
    have TCd:= RR u96 Zlc 96
    have TEd:= RR u96 Zmc 96
    have TFd:= RR u96 Znc 96
    have TGd:= RR u96 Zoc 96
    have THd:= RR u96 Zpc 96
    have TId:= RR u96 Zqc 96
    have TJd:= RR u96 Zrc 96
    have TNd:= RR u96 Ztc 96
    have TQd:= RR u96 Zvc 96
    have TRd:= RR u96 Zwc 96
    have TSd:= RR u96 Zxc 96
    have TUd:= RR u96 Zyc 96
    have TVd:= RR u96 Zzc 96
    have Tbe:= RR u96 ZDi 96
    have Tce:= RR u96 ZEi 96
    have Tee:= RR u96 ZGi 96
    have Tfe:= RR u96 ZHi 96
    have Tge:= RR (RR u96 ZIi 96) u92 92
    have The:= RR (RR u96 ZDc 96) u92 92
    have Tie:= RR (RR u96 ZEc 96) u92 92
    have Tke:= RR (RR u96 ZGc 96) u92 92
    have Tle:= RR (RR u96 ZHc 96) u92 92
    have Tme:= RR u1 (RR u37 ZJi 37) 1
    have Tne:= RR u1 (RR u37 ZKi 37) 1
    have Tre:= RR u65 (RR u101 ZJc 101) 65
    have Tte:= RR u65 (RR u101 ZKc 101) 65
    have Tve:= RR u42 ZPi 42
    have Twe:= RR u42 ZLc 42
    have TPe:= RR (RR u37 ZTc 37) u5 5
    have TQe:= RR u101 Zaj 101
    have TTe:= RR u101 Zdj 101
    have TVe:= RR u101 Zfj 101
    have TWe:= RR u101 Zgj 101
    have TYe:= RR u101 Zij 101
    have TZe:= RR (RR u101 ZUc 101) u69 69
    have Tcf:= RR u37 Zlj 37
    have Tef:= RR u37 Znj 37
    have Tif:= RR u101 Zrj 101
    have Tjf:= RR u101 ZYc 101
    have Tmf:= RR u56 Zsj 56
    have Tnf:= RR u56 Ztj 56
    have Tof:= RR u56 Zuj 56
    have Tqf:= RR u56 Zwj 56
    have Tuf:= RR u57 (RR u42 Zdd 42) 57
    have Txf:= RR u121 ZAj 121
    have TBf:= RR u42 Zgd 42
    have TDf:= RR u42 Zid 42
    have TEf:= RR u42 Zjd 42
    have TFf:= RR u42 Zld 42
    have TJf:= RR ZGj u123 123
    have TKf:= RR ZHj u123 123
    have TLf:= RR ZIj u123 123
    have TMf:= RR ZJj u123 123
    have TNf:= RR Znd u123 123
    have TPf:= RR u42 ZLj 42
    have TQf:= RR u42 ZMj 42
    have TRf:= RR u42 ZNj 42
    have TTf:= RR u124 ZPj 124
    have TVf:= RR u101 ZQj 101
    have TXf:= RR u42 ZRj 42
    have TYf:= RR u42 ZSj 42
    have TZf:= RR u42 ZTj 42
    have Tag:= RR u42 Zqd 42
    have Tbg:= RR u42 Zrd 42
    have Teg:= RR u42 ZWj 42
    have Tfg:= RR u42 Zsd 42
    have Tig:= RR (RR ZZj u112 112) u106 106
    have Tqg:= RR Zgk u112 112
    have Trg:= RR Zhk u112 112
    have Tyg:= RR u57 Zxd 57
    have TJg:= RR u56 Zvk 56
    have TKg:= RR u56 Zwk 56
    have TLg:= RR u20 (RR u56 Zxk 56) 20
    have TMg:= RR u56 Zyk 56
    have TNg:= RR u20 (RR u56 Zzk 56) 20
    have TOg:= RR u20 (RR u56 ZAk 56) 20
    have TPg:= RR (RR (RR (RR ZDd u115 115) u114 114) u120 120) u84 84
    have TQg:= RR u21 (RR u37 ZBk 37) 21
    have TRg:= RR u21 (RR u37 ZCk 37) 21
    have TSg:= RR u21 (RR u37 ZDk 37) 21
    have TTg:= RR u21 (RR u37 ZEk 37) 21
    have TUg:= RR u85 (RR u101 ZFk 101) 85
    have TVg:= RR u85 (RR u101 ZEd 101) 85
    have TXg:= RR u85 (RR u101 ZFd 101) 85
    have TZg:= RR u56 ZHk 56
    have Tch:= RR u56 ZKk 56
    have Tgh:= RR u56 ZOk 56
    have Tih:= RR u56 ZQk 56
    have Tmh:= RR u56 ZTk 56
    have Tnh:= RR u56 ZUk 56
    have Toh:= RR u56 ZVk 56
    have Tph:= RR u56 ZWk 56
    have Tth:= RR u57 ZYk 57
    have Tuh:= RR u57 ZZk 57
    have Tvh:= RR u57 ZTd 57
    have Twh:= RR u57 ZUd 57
    have Txh:= RR u57 Zal 57
    have Tyh:= RR u57 ZVd 57
    have Tzh:= RR u57 ZWd 57
    have TAh:= RR u57 ZXd 57
    have TCh:= RR u121 Zbe 121
    have TDh:= RR u121 Zcl 121
    have TEh:= RR (RR (RR u121 Zce 121) u122 122) u123 123
    have TFh:= RR u57 Zdl 57
    have TGh:= RR u42 (RR u57 Zde 57) 42
    have THh:= RR u57 Zee 57
    have TIh:= RR u42 (RR u57 Zfe 57) 42
    have TJh:= RR u57 Zge 57
    have TKh:= RR u42 (RR u57 Zhe 57) 42
    have TLh:= RR u57 Zel 57
    have TNh:= RR (RR (RR (RR u124 Zle 124) u123 123) u122 122) u92 92
    have TOh:= RR (RR (RR (RR u124 Zme 124) u123 123) u122 122) u92 92
    have TPh:= RR (RR (RR (RR u124 Zgl 124) u123 123) u122 122) u92 92
    have TRh:= RR u57 Zil 57
    have TTh:= RR u57 Zkl 57
    have TVh:= RR u57 Zml 57
    have TWh:= RR u121 Zne 121
    have TYh:= RR u121 Znl 121
    have Thi:= RR Zte u122 122
    have Tii:= RR Zue u122 122
    have Tji:= RR Zve u122 122
    have Tki:= RR Zxe u122 122
    have Tti:= RR Zze u123 123
    have Tui:= RR ZAe u123 123
    have Tvi:= RR ZBe u123 123
    have Twi:= RR ZBl u123 123
    have Tyi:= RR u56 ZDl 56
    have TAi:= RR u56 ZFl 56
    have TBi:= RR u56 ZGl 56
    have TCi:= RR u124 ZCe 124
    have TDi:= RR u96 (RR u124 ZFe 124) 96
    have TEi:= RR u96 (RR u124 ZHe 124) 96
    have Tpk:= RR ZRm u76 76
    have Ttk:= RR Znf u27 27
    have Twk:= RR ZXm u43 43
    have Txk:= RR ZYm u114 114
    have TDk:= RR Zdn u76 76
    have TEk:= RR Zen u76 76
    have TFk:= RR Zfn u76 76
    have TGk:= RR Zgn u76 76
    have THk:= RR Zhn u76 76
    have TIk:= RR (RR Zin u76 76) u27 27
    have TJk:= RR Zjn u76 76
    have TLk:= RR Zln u76 76
    have TMk:= RR (RR Zmn u76 76) u43 43
    have TNk:= RR (RR Znn u76 76) u112 112
    have TOk:= RR (RR Zon u76 76) u114 114
    have TPk:= RR (RR Zpn u76 76) u115 115
    have TQk:= RR Zqn u76 76
    have TRk:= RR Zrn u76 76
    have TSk:= RR Zsn u76 76
    have TTk:= RR Ztn u76 76
    have TYk:= RR Zpf u27 27
    have Tbl:= RR ZAn u43 43
    have Tcl:= RR ZBn u114 114
    have Tnl:= RR ZKn u43 43
    have Tol:= RR Zvf u114 114
    have Tpl:= RR ZLn u115 115
    have Txl:= RR ZAf u27 27
    have TBl:= RR ZRn u43 43
    have TCl:= RR ZSn u43 43
    have TDl:= RR ZTn u112 112
    have TEl:= RR ZDf u112 112
    have TFl:= RR ZEf u114 114
    have TIl:= RR ZGf u115 115
    have TQl:= RR ZOf u27 27
    have TUl:= RR ZZn u43 43
    have TVl:= RR Zao u112 112
    have TWl:= RR Zbo u114 114
    have TXl:= RR Zco u115 115
    have Tcm:= RR Zfo u27 27
    have Tem:= RR Zgo u27 27
    have Tfm:= RR (RR Zho u27 27) u43 43
    have Tgm:= RR (RR ZUf u27 27) u112 112
    have Thm:= RR (RR ZVf u27 27) u114 114
    have Tim:= RR (RR ZWf u27 27) u115 115
    have Tjm:= RR Zio u27 27
    have Tkm:= RR ZXf u27 27
    have Tlm:= RR ZZf u27 27
    have Tmm:= RR Zag u27 27
    have Tpm:= RR Zlo u43 43
    have Trm:= RR Zno u112 112
    have TDm:= RR Zuo u114 114
    have TEm:= RR Zvo u115 115
    have TJm:= RR (RR ZAo u43 43) u112 112
    have TKm:= RR (RR ZBo u43 43) u114 114
    have TLm:= RR (RR ZCo u43 43) u115 115
    have TMm:= RR ZDo u43 43
    have TNm:= RR ZEo u43 43
    have TOm:= RR ZFo u43 43
    have TPm:= RR ZGo u43 43
    have TQm:= RR (RR Zhg u112 112) u114 114
    have TRm:= RR (RR Zig u112 112) u115 115
    have TSm:= RR ZHo u112 112
    have TTm:= RR ZIo u112 112
    have TUm:= RR Zkg u112 112
    have TVm:= RR Zlg u112 112
    have TWm:= RR (RR ZJo u114 114) u115 115
    have TXm:= RR ZKo u114 114
    have TYm:= RR ZLo u114 114
    have TZm:= RR Zng u114 114
    have Tan:= RR Zog u114 114
    have Tbn:= RR ZMo u115 115
    have Tcn:= RR ZNo u115 115
    have Tdn:= RR ZOo u115 115
    have Ten:= RR Zpg u115 115
    have Tln:= RR ZPl (RR Znm ZMl 210) 209
    have Tmn:= RR Tnd TWc 89
    have Tnn:= RR Zxl TRh 61
    have TBn:= RR (RR Ttc TUd 87) (RR u96 Zuc 96) 93
    have TEn:= RR Zif ZMe 207
    have TGn:= RR ZHm ZMe 207
    have THn:= RR Zmm TGn 208
    have TJn:= RR Zlk (RR Zpl THn 190) 176
    have TLn:= RR ZLm ZNl 205
    have TMn:= RR ZGm TLn 206
    have TNn:= RR ZBm TGn 208
    have TPn:= RR Tmh (RR Zpl TNn 190) 184
    have TTn:= RR TOh TEi 128
    have TWn:= RR (RR Ttc (RR u96 ZAi 96) 87) (RR u96 Zzi 96) 93
    have TZn:= RR (RR Tji TCi 128) TWh 125
    have Tbo:= RR (RR Ztg TEi 126) TDi 127
    have Tdo:= RR ZLm (RR Zlm ZNl 206) 205
    have Teo:= RR Zmk Tdo 176
    have Tho:= RR Zef ZMe 207
    have Tio:= RR Zmm Tho 208
    have Tjo:= RR Zpm ZOe 213
    have Tko:= RR Tnd TSd 95
    have Tno:= RR Zkm ZMl 209
    have Tuo:= RR ZAm ZNl 206
    have Tzo:= RR Tmc (RR TPe (RR ZVl (RR Zim ZJl 201) 202) 165) 149
    have TBo:= RR (RR u42 Zhd 42) (RR TFf (RR u57 ZRd 57) 58) 41
    have TGo:= RR Thd TWc 89
    have TIo:= RR ZVe ZMe 207
    have TNo:= RR Zjf (RR Zff ZNe 212) 211
    have TSo:= RR TFf (RR Znk Tio 176) 170
    have TWo:= RR Ztm ZNl 205
    have TXo:= RR ZLm Tuo 205
    have Tap:= RR (RR Tka ZIn 97) ZGn 81
    have Tmp:= RR Zql TZg 54
    have Tqp:= RR Zfm ZMl 209
    have Trp:= RR Znm Tqp 210
    have Tup:= RR ZKe ZLe 197
    have Tzp:= RR ZCm (RR ZRl ZMl 209) 210
    have TAp:= RR (RR Ttc Zwi 86) Zvi 93
    have TDp:= RR TPe (RR Taa (RR Zcf Tup 198) 129) 165
    have TGp:= RR Zrl THn 190
    have Taq:= RR Thm TZg 50
    have Tbq:= RR Zlk TGp 176
    have Tdq:= RR ZSe ZPe 215
    have Tiq:= RR (RR Tle (RR Tke (RR TWn THd 86) 95) 94) TJb 80
    have Tlq:= RR ZIm Tno 210
    have Tvq:= RR (RR Taa ZKe 129) ZLe 197
    have Twq:= RR (RR ZYl (RR ZXe (RR (RR (RR (RR (RR Zrl (RR TDf Twh 41) 61) Zgf 170) ZIm 190) ZOe 213) ZMl 210) 214) 209) TGh 58
    have TGq:= RR Zzo (RR Tan Twe 50) 36
    have TSq:= RR ZYn (RR TWl Twe 50) 36
    have TVq:= RR Tgd TWc 89
    have TYq:= RR ZYe ZPe 215
    have Tbr:= RR ZRb Twq 154
    have Ter:= RR TDf Tlq 170
    have Tjr:= RR TPe Zcf 165
    have Tor:= RR ZDm ZNe 211
    have Tpr:= RR Zom Tor 212
    have Trr:= RR Znk (RR Tph Tpr 184) 176
    have Twr:= RR (RR ZSb TWa 10) TKh 58
    have Txr:= RR TNh TEi 128
    have TFr:= RR ZSl ZNe 211
    have THr:= RR Twr TYq 154
    have TLr:= RR Tti TWh 125
    have TUr:= RR (RR Ttc (RR u96 Zjc 96) 93) TEd 86
    have Tas:= RR Zpk Tzh 49
    have Tbs:= RR ZSb Tas 25
    have TVs:= RR (RR TVq (RR Thd Tpa 74) 82) TWc 89
    have Tct:= RR Zsm (RR ZIm ZMl 210) 209
    have Tht:= RR (RR TUr Zqg 117) TGd 126
    have Tkt:= RR (RR Ttc THd 86) (RR u96 Zkc 96) 93
    have Tlt:= RR (RR (RR Zrb u84 84) u115 115) TSb 81
    have Ttt:= RR Zgm (RR Zwm ZOe 214) 213
    have THt:= RR Zsm ZMl 209
    have TJt:= RR Zvm (RR ZNm ZMl 210) 209
    have TMt:= RR Zjf ZNe 211
    have TNt:= RR Tke TFc 88
    have TTt:= RR Tie (RR Tle (RR TWn TSc 86) 88) 95
    have Tcu:= RR Tmd TSd 95
    have Tnu:= RR Taa (RR ZKl ZLl 203) 129
    have Tpu:= RR (RR Tmd TNt 83) TQd 95
    have Tqu:= RR (RR Ttc ZAc 93) ZBc 87
    have Tru:= RR Tmd TKc 83
    have Txu:= RR (RR Tmn (RR Tod (RR u85 ZFb 85) 83) 95) TWc 89
    have Tzu:= RR Zsk Tyg 49
    have TEu:= RR Tmn TSd 95
    have TGu:= RR (RR TAp (RR (RR (RR Tti Tru 119) ZBc 95) TWh 125) 87) TWc 89
    have TKu:= RR Zvm ZMl 209
    have TMu:= RR (RR Ttc TCd 93) TId 86
    have Tjv:= RR (RR (RR ZLd u120 120) u115 115) TVg 117
    have Tkv:= RR (RR ZPc u115 115) Tre 97
    have Tnv:= RR (RR (RR ZNk u120 120) u114 114) TUg 117
    have Tov:= RR Tac TRb 81
    have Tpv:= RR ZMk TQg 53
    have Tqv:= RR (RR ZTi u43 43) Tne 33
    have Tsv:= RR (RR TDf Tfg 46) TGh 58
    have Ttv:= RR (RR (RR Tii (RR (RR Tgd Twc 82) TCh 89) 125) Txc 118) Zwi 94
    have Twv:= RR TTt TKb 80
    have TFv:= RR TPe Zjm 165
    have TJv:= RR Zdm ZLe 197
    have TNv:= RR Tka (RR u101 Zej 101) 97
    have TOv:= RR Tka (RR u65 (RR u101 ZNi 101) 65) 97
    have TRv:= RR Tka Tre 97
    have TTv:= RR Tka (RR u101 Zbj 101) 97
    have TUv:= RR Tka (RR u101 Zhj 101) 97
    have Thw:= RR TZe (RR u65 Zua 65) 97
    have Tiw:= RR TZe (RR u65 Zpa 65) 97
    have Tjw:= RR TZe (RR u65 Zsa 65) 97
    have Tmw:= RR (RR Tka ZBf 97) Zgb 81
    have Tnw:= RR (RR Tka Zpo 97) ZVn 81
    have Tpw:= RR (RR Tka (RR Zcg u114 114) 97) (RR ZFf u114 114) 81
    have Tqw:= RR (RR Tka Zko 97) ZQn 81
    have Trw:= RR (RR Tka Zfg 97) ZLf 81
    have Tsw:= RR (RR Tka Zso 97) ZNf 81
    have Tuw:= RR (RR Tka (RR ZTf u27 27) 97) Txl 81
    have Tvw:= RR (RR Tka (RR Zdg u115 115) 97) TIl 81
    have Tww:= RR (RR Tka (RR Zkn u76 76) 97) TGk 81
    have Tyw:= RR (RR Tka ZPf 97) Zyf 81
    have Tzw:= RR (RR Tka ZVm 97) ZTm 81
    have TBw:= RR (RR (RR (RR (RR (RR (RR (RR (RR Zsk (RR Zql (RR Ztm (RR ZGm ZNl 206) 205) 190) 179) TZg 54) Tyg 49) TFh 58) Tyi 64) Tgh 55) TRh 61) TJg 52) TLh 59
    have TOw:= RR (RR (RR (RR (RR Zql (RR ZKm (RR ZIm (RR (RR (RR Zni Tas 25) THt 178) TYq 154) 210) 216) 190) TZg 54) TNg 52) TYb 18) THh 58
    have TPw:= RR Tmp TFh 58
    have TSw:= RR TXl Tgh 51
    have TTw:= RR Thi (RR Tnv (RR Tji TBc 94) 86) 118
    have Tax:= RR ZWe (RR Zpk TMt 178) 212
    have Twx:= RR (RR (RR (RR (RR Tgd Tac 82) TXc 89) Tpc 86) (RR u85 Zwb 85) 81) (RR (RR Tgd Tpa 82) TXc 89) 66
    have TDx:= RR (RR (RR (RR Tie (RR Thd (RR (RR Tle (RR Thd (RR Tjd (RR (RR (RR Ttc Twc 86) TGc 87) TXc 93) 82) 89) 88) (RR (RR Tii TUg 118) TCh 125) 117) 89) 95) TGd 94) (RR Tle (RR Tie (RR (RR (RR Ttc Twx 93) TGc 87) Ttv 86) 95) 88) 74) TGd 94
    have TKx:= RR (RR TDp Tuf 45) (RR u57 (RR u42 Zed 42) 57) 9
    have TLx:= RR ZSc Tof 40
    have TRx:= RR TLx Twe 34
    have TVx:= RR ZTa (RR TBo (RR ZRe Tho 208) 170) 140
    have TXx:= RR (RR TVx TUa 10) Tbg 46
    have Tay:= RR (RR Trr Tnf 40) (RR u56 ZIk 56) 54
    have Thy:= RR (RR (RR (RR TBo (RR TBf (RR (RR (RR Zzd (RR Tjd Zob 82) 18) Tyh 49) ZIa 74) 41) 10) TIh 58) TEn 178) Tho 170
    have Tiy:= RR TKx Txa 3
    have TSy:= RR (RR (RR (RR Zrl (RR ZRb (RR ZIm (RR (RR (RR TDf Zkm 170) ZMl 209) TAh 41) 210) 25) 190) Twq 154) TGh 58) (RR (RR Tbr TGh 58) Txh 25) 61
    have TVy:= RR Tui TWh 125
    have Tcz:= RR Tki (RR Tji (RR (RR Tgd (RR Thd (RR (RR Tov TAc 86) Tpa 66) 74) 82) TCh 89) 125) 118
    have Tez:= RR (RR Thd Twx 74) TXc 89
    have Tgz:= RR (RR Ttc TRc 87) TSc 86
    have Tkz:= RR ZEm Tdq 216
    have TDz:= RR Tnd TRd 95
    have TEz:= RR TDz ZRa 75
    have TFz:= RR TEz TWc 89
    have TIz:= RR (RR Zlk Zck 47) TXf 46
    have TJz:= RR Zkh Zch 11
    have TKz:= RR TJz TRa 10
    have TRz:= RR Zlk (RR Zmm (RR Zlm (RR (RR (RR TDf (RR (RR Zxl Twh 61) Tuh 59) 41) TLn 191) Tho 170) 206) 208) 176
    have TeA:= RR (RR ZSc Twe 34) TCa 4
    have TgA:= RR (RR ZUg ZMg 68) ZOg 70
    have ThA:= RR TVy TCi 128
    have TjA:= RR (RR Zrk Tgh 55) Tyg 49
    have TnA:= RR Thm TFz 91
    have TsA:= RR (RR Zmh Zdh 11) Txa 4
    have TvA:= RR (RR (RR TFl Zpk 50) (RR u1 (RR u21 Zjb 21) 1) 49) TNb 18
    have TIA:= RR (RR (RR (RR (RR (RR Zpk (RR Zpl Tvh 61) 49) TGn 190) TEn 178) TFh 58) Tag 46) TZg 54
    have TJA:= RR Zpl Tag 46
    have TUA:= RR (RR ZTa TVa 10) Tza 4
    have TYA:= RR (RR Zsf TFd 78) TGd 126
    have TZA:= RR TGo TGd 94
    have TbB:= RR Zyd Tyg 49
    have TdB:= RR TVq TGd 94
    have TgB:= RR (RR Zvl TRg 55) TTg 61
    have TvB:= RR (RR Tmn (RR (RR Tmd (RR Zmh (RR (RR ZQl (RR Tkc TFr 148) 212) ZFh 19) 140) 83) ZPa 11) 75) TWc 89
    have TBB:= RR ZJn (RR Tem TFz 91) 79
    have TKB:= RR (RR (RR (RR (RR (RR Tka (RR Zmo u43 43) 97) TCl 81) Tjw 67) Tiw 66) Thw 73) TNm 117
    have TXB:= RR (RR Zmk (RR ZSc Trp 164) 176) Twe 34
    have TZB:= RR Zzl (RR Zyl Tth 61) 59
    have TdC:= RR The Zxi 95
    have TqC:= RR (RR TVq (RR (RR Thd (RR Tov (RR (RR (RR Tki (RR TRz Zpd 46) 110) ZIa 10) TAc 118) 86) 74) TVs 66) 82) TWc 89
    have TKC:= RR ZOn (RR Ztg Zfk 63) 15
    have TMC:= RR TVq (RR Tov TVs 66) 82
    have TPC:= RR (RR (RR Tvq TUA 2) TKz 9) TsA 3
    have TSC:= RR (RR Tjr Zbk 45) Zdk 39
    have ThD:= RR (RR Twv (RR (RR (RR TTt (RR (RR TUr (RR (RR (RR (RR Zbi ZQg 71) TRc 88) TWn 95) (RR (RR TUr (RR TNt TWn 95) 87) TEd 86) 83) 87) TEd 86) 94) TKb 80) (RR (RR Tke (RR Tie (RR TUr TRc 87) 94) 88) (RR TUr TLc 87) 95) 119) 94) TKb 80
    have TFD:= RR (RR TVq (RR TGo (RR (RR (RR ZTa (RR ZRe (RR (RR (RR TEf (RR Zzd Tyh 49) 41) TEn 178) Tho 170) 208) 140) ZIa 10) Zob 18) 74) 82) TIh 58
    have TWD:= RR (RR Tgd TRb 82) TTb 89
    have TXD:= RR Tdn Tag 62
    have TjE:= RR TNh TPg 116
    have TkE:= RR TjE (RR (RR Tbo (RR (RR Zzo (RR (RR (RR (RR (RR (RR (RR ZSc (RR Znk Trp 176) 164) TGq 34) Tag 46) TCa 4) ZOj 44) Tof 40) TOg 52) 36) TDi 127) 62) ZCl 64) 128
    have THE:= RR TDm (RR Zyo (RR (RR (RR (RR (RR (RR Zpl (RR ZJm (RR (RR Zlk (RR TBB Zfk 15) 47) Tjo 176) 214) 190) Tag 46) (RR TDm TZg 50) 54) TRh 61) TQf 44) TIh 58) 62) 50
    have TJE:= RR ZTa (RR Zmk Tln 176) 140
    have TME:= RR Tlm Tag 62
    have TaF:= RR THE (RR (RR (RR (RR (RR Thm (RR (RR Tol (RR (RR TGo (RR (RR TJE Zfk 47) ZIa 10) 74) Tof 40) 15) TnA 79) 91) (RR (RR (RR (RR (RR TVx (RR (RR (RR (RR (RR Thd (RR Zmh (RR ZRc (RR (RR (RR TNf ZMc 99) ZPa 75) TDh 105) 35) 11) 89) ZZe 164) ZRe 140) ZIa 74) Thy 208) 10) Twe 34) (RR TME TFD 91) 46) Twe 34) ZOj 44) 50) ZOj 44) TCa 4) TOg 52) 36
    have TtH:= RR (RR TkE (RR (RR TOh (RR TNh (RR (RR (RR (RR (RR THE (RR (RR TDm (RR (RR TOh (RR (RR TBB (RR Tem (RR (RR TVq (RR TMC (RR TqC (RR TdC Twc 88) 31) 86) 82) Zfk 47) 91) 15) ZKj 44) 108) TIh 58) 50) TGd 94) 126) TAi 64) (RR (RR (RR (RR TaF TAi 64) (RR Tcz (RR (RR (RR (RR (RR Znk (RR ZWi Trp 164) 176) (RR Znk (RR (RR Zqm (RR (RR Zmh (RR ZTa (RR (RR (RR TNf (RR Thd TDh 89) 105) ZIa 74) ZPa 75) 10) 11) Tdq 140) 216) ZMc 99) 176) 35) TAi 64) Tof 40) Zpd 46) 110) 126) TCa 4) (RR (RR (RR (RR (RR (RR TZm (RR (RR (RR (RR Znk TGp 176) Tag 46) TGh 58) TRh 61) 62) (RR (RR (RR TOh (RR (RR (RR (RR TYk TXx 14) (RR TOh (RR (RR (RR (RR (RR TNh (RR (RR (RR TOh (RR (RR (RR (RR (RR (RR TNh (RR (RR TvB (RR (RR (RR The (RR (RR TYA (RR (RR Tbq TRh 61) Tag 46) 62) Zhc 30) 94) Zci 88) (RR (RR (RR (RR Tmn (RR Tmd (RR (RR (RR Zmh (RR ZQl (RR (RR (RR Tjc (RR TeA (RR (RR (RR (RR Tid TWc 89) (RR TVx ZIa 10) 74) Zik 46) Zob 82) 40) 18) (RR Zaf ZNe 211) 164) TFr 148) 212) 140) ZFh 19) ZPa 11) 83) 75) TWc 89) TMg 52) Twe 34) 47) 24) ZAd 52) 116) TIh 58) TXx 14) Twe 34) TCa 4) ZKj 44) 108) (RR (RR (RR TFD (RR (RR (RR (RR Ttc Zwn 81) ZEn 117) TEd 86) TFd 78) 94) TNd 93) TQd 87) 95) ZAd 52) 116) TXx 14) Twe 34) TCa 4) ZKj 44) 108) 91) Twe 34) ZKj 44) 108) TCa 4) TFd 78) 50) TAi 64) Tof 40) TGd 126) Zhc 30) 94) 36) ZAd 52) ZKj 44) 116) 108) (RR TkE (RR (RR (RR THE (RR (RR TaF (RR (RR (RR (RR TZm (RR (RR (RR (RR (RR Znk (RR (RR (RR Zrl Tag 46) ZCl 64) THn 190) 176) Tag 46) TGh 58) TRh 61) Tof 40) 62) (RR (RR (RR (RR (RR (RR (RR (RR (RR TYk (RR (RR ZCn u115 115) (RR TYA (RR (RR Ztf (RR Tcl (RR (RR (RR (RR (RR (RR Zqk (RR Zql Tct 190) 178) TZg 54) Twe 34) TGh 58) Tyi 64) TRh 61) 50) 63) (RR TvB (RR TBw Tfc 19) 24) 18) 62) 51) 91) TXx 14) Twe 34) Zul 127) ZOj 44) TCa 4) TOg 52) Zhc 30) TFd 78) 50) Tce 95) Zhc 30) 94) ZOj 44) 36) TEi 126) ZCl 64) 63) 128) 63) (RR TjE (RR (RR (RR TjE (RR (RR (RR Zzo (RR Tan (RR (RR (RR (RR TXB TCa 4) ZOj 44) Tof 40) TOg 52) 50) 36) TDi 127) ZCl 64) 128) Zak 47) (RR (RR (RR (RR THE (RR (RR (RR (RR (RR TZm (RR (RR (RR (RR (RR Zmk (RR Tbq (RR Zqm (RR (RR (RR ZTa (RR (RR Thm TGo 91) ZIa 74) 10) Tdq 140) Zhc 94) 216) 30) 176) Tag 46) TGh 58) TRh 61) Tof 40) 62) (RR (RR (RR TXB Tof 40) ZCl 64) ZOj 44) 50) TOg 52) TCa 4) ZOj 44) 36) TEi 126) ZCl 64) Zak 47) 63) 128) 111
    have TvH:= RR (RR (RR (RR (RR (RR TBf (RR (RR Zyd TZg 54) Tyh 49) 41) Zif 178) Zef 170) ZMe 207) Tag 46) TIh 58
    have TJH:= RR TBB Zbb 15
    have TeI:= RR (RR (RR (RR (RR TRx TCa 4) ZZe 164) Thy 208) Twe 34) ZOj 44
    have TEI:= RR Zwn (RR TWD TFd 94) 78
    have TnJ:= RR TtH (RR (RR (RR (RR (RR (RR TOh (RR TNh (RR (RR (RR (RR (RR (RR ZJn (RR ZWm ThD 72) 79) Zxo 117) ZQn 81) (RR (RR (RR (RR (RR (RR (RR Tol (RR Zun (RR (RR (RR ZOn (RR TeI Tag 46) 62) TFd 94) TDx 126) 78) 50) ZNn 117) Zbb 15) Zyh 14) Zab 80) (RR (RR (RR (RR (RR Txk ThD 72) TYm 117) (RR (RR TeA (RR ZZe (RR (RR (RR Tle (RR (RR Ttk (RR (RR Tgz Txl 81) Tkm 117) 72) Tez 93) 88) TYA 94) TvH 62) 208) 164) Twe 34) 50) Tof 40) TFz 91) 79) TEI 81) 36) ZAd 52) ZKj 44) 116) 108) (RR TtH (RR (RR (RR TJH (RR (RR (RR (RR Tcl (RR Zsf (RR (RR Zzn (RR TRx (RR Zzn TCa 36) 4) 36) (RR (RR ZZe TvH 208) Twe 34) 164) 62) 50) ZOj 44) (RR TtH (RR (RR TJH (RR (RR (RR (RR (RR Tol TnA 79) TeI 50) (RR TtH (RR (RR (RR (RR (RR (RR Ztf (RR Tbo (RR Zzo (RR Tan (RR (RR (RR (RR (RR (RR (RR (RR TeA ZZe 164) Thy 208) TGq 34) ZOj 44) Tof 40) TOg 52) Tag 46) TFd 94) 50) 36) 62) 78) TDi 127) (RR TJH (RR (RR (RR (RR (RR (RR (RR Zyo (RR TLx TCa 4) 36) (RR Zyo (RR TZm Twe 50) 36) 34) (RR TZm (RR ZOn (RR ZZe (RR (RR (RR (RR Tlm (RR (RR (RR Zpl TRh 61) Tag 46) Taq 54) 62) TGn 190) TFz 91) TIh 58) 208) 79) 50) 164) Tag 62) ZCl 64) ZOj 44) TOg 52) 36) 63) Zbb 15) Zyh 14) TEi 126) 16) 46) TFd 94) TOg 52) 36) Zbb 15) 16) 78) TOg 52) 36) TEi 126) Zyh 14) 16) 128) ZAh 8) Zbb 15) Zyh 14) Zab 80) 16
    have TGJ:= RR (RR ZKm (RR ZJm (RR (RR (RR (RR Znk (RR (RR (RR (RR (RR TFv Tnf 38) Tmf 39) (RR Tnu TKz 9) 204) TIz 45) TQf 44) 40) TsA 3) Tjo 176) Tdq 140) 214) 216) TQf 44
    have TVJ:= RR Zlk (RR TDf Tio 170) 176
    have TWJ:= RR TOh TTf 108
    have TcK:= RR Zpk (RR Tzu (RR Tnh Tfc 24) 19) 18
    have TdK:= RR TcK Tor 184
    have TwK:= RR (RR TMf Zhh 75) ZVi 99
    have TrL:= RR Tpl (RR Tdn (RR (RR Tbq Tag 46) Zfk 47) 62) 15
    have TjM:= RR (RR (RR TWD (RR Tmd Tce 95) 94) TSb 83) TWc 89
    have TOM:= RR Zlk (RR Zvl Tdo 191) 176
    have TmO:= RR Zvl TRh 61
    have TEP:= RR TnJ (RR (RR (RR TnJ (RR (RR TPh (RR (RR TOh (RR (RR (RR (RR (RR (RR Thm (RR (RR (RR Tim (RR Tmm (RR Tlm (RR (RR (RR (RR (RR (RR (RR (RR TPn (RR TJn (RR Zpl (RR (RR ZGm (RR (RR TjA (RR Tzu (RR (RR (RR TSC (RR Tqv TJv 163) 198) Zdk 39) Tdc 3) 19) 35) TWo 179) 206) Tnf 38) 190) 47) 40) TQf 44) TFh 58) TRh 61) Tag 46) Taq 54) TLh 59) Tgh 55) 62) 63) 51) Tjm 53) Tcm 33) 50) (RR (RR (RR TOh (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR Tan (RR Ztg (RR Zwf (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR TEh (RR TKf (RR (RR (RR Zpl (RR Tsw (RR TGJ Zzg 2) 66) 190) ZQa 73) Zhl 61) 75) 125) (RR (RR TLf Zhh 75) ZVi 99) 67) Zgg 33) ZQo 53) ZMf 17) Tag 46) (RR (RR TOv Txf 73) TwK 67) 105) ZNf 81) (RR (RR Zlk (RR TJn (RR Zqm (RR Zmm (RR (RR (RR (RR (RR (RR (RR TDf (RR Ztl (RR (RR (RR Zti u32 32) TUa 14) ZZl 158) 30) 10) TPC 198) TGn 190) Tho 170) Tdq 140) TTh 29) Twh 41) 208) 216) 61) 176) Zak 47) 111) (RR (RR (RR TVs (RR (RR Ztl Zhc 30) TGJ 190) 94) Zzg 2) Tag 46) 66) (RR (RR (RR (RR (RR (RR (RR (RR Trr (RR (RR (RR (RR (RR (RR (RR (RR TFv (RR (RR Tnu TJz 9) (RR TDp TRa 9) 10) 204) TsA 3) TIz 45) TUA 2) Zmm 176) ZRe 140) Tmf 39) TIA 208) 40) Tay 38) (RR u20 ZDh 20) 18) TPc 24) TQf 44) Tag 46) TNg 52) TZg 54) 22) Tag 46) TQf 44) TZg 54) TIh 58) 15) 62) 50) ZMf 17) ZQo 53) Zgg 33) Zmi 26) TTf 108) TWc 89) (RR (RR (RR Tol (RR TZm (RR TWm (RR (RR (RR (RR (RR (RR TOM TLh 59) Tgh 55) TRh 61) Tag 46) Zfk 47) TQf 44) 51) 62) 15) (RR (RR (RR (RR TOh (RR (RR (RR (RR TPh (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR TPh (RR (RR TOh (RR (RR (RR TEh (RR TJf (RR TKf (RR (RR (RR (RR (RR (RR (RR (RR TRv (RR Tap (RR Trw (RR TWD (RR (RR (RR Tbq Zhc 30) Tag 46) Zfk 47) 94) 62) 15) 81) (RR TVs (RR (RR (RR (RR (RR Tmd (RR (RR (RR (RR TrL (RR (RR (RR (RR Ztk (RR (RR (RR TYA (RR (RR (RR (RR (RR Zxm (RR Zum (RR Zwm (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR ZTa (RR TDf (RR Tiy Tza 2) 41) 4) TUa 10) Tbg 46) TQf 44) (RR Znk Tmf 40) 39) Tbg 46) (RR Tay TZf 46) 38) TIh 58) Tjo 176) Tho 170) Tdq 140) 214) 208) 216) TQf 44) TNg 52) (RR Zcn TQc 8) 24) Zro 33) 14) ZWn 17) ZPo 53) 179) TBw 62) TLh 59) Tyg 49) 51) ZTg 72) (RR (RR (RR ZEa u69 69) TJc 87) Tsa 67) 71) ZFh 19) 83) Tee 88) Tce 95) Tfe 80) Zhc 30) 94) 66) ZQa 73) ZXi 104) ZYi 68) ZUi 103) ZMc 35) Zhl 61) 75) 99) 125) ZCl 64) TEi 126) 128) ZAd 52) 116) TWc 89) TFz 79) TwK 67) TTf 108) TQf 44) TIh 58) (RR (RR TOv (RR TVs (RR (RR (RR Tmd (RR (RR (RR Tdn (RR TrL TRh 61) 62) (RR (RR (RR (RR Tzu (RR (RR (RR (RR Zsf (RR Tht (RR (RR Txu (RR Zkh ZPa 11) 75) TUa 10) 87) 14) ZLf 81) TFd 78) (RR Zxm Tdq 216) 140) 179) TBw 62) TLh 59) Tgh 55) 51) ZFh 19) 83) Tce 95) Zhc 30) 94) 66) Txf 73) 105) TIh 58) TQf 44) ZCl 64) TEi 126) ZAd 52) 116) TWc 89) TFz 79) TjM 81) 128) TwK 67) TTf 108) (RR (RR TEh (RR (RR (RR (RR (RR Trg (RR (RR Tod (RR (RR (RR (RR (RR (RR TOv (RR (RR ZZi (RR (RR (RR ZSi u106 106) u114 114) (RR u65 (RR u101 ZMi 101) 65) 97) 98) (RR u65 Zya 65) 68) 67) TVs 66) TUr 94) (RR u101 Zpj 101) 104) TQe 102) TWe 117) 83) Txu 87) 103) ZEj 99) ZFj 75) (RR u121 Zfd 121) 109) Txf 73) 105) (RR (RR (RR (RR (RR (RR Zol TXg 117) Tez 93) TUr 94) TVf 109) (RR (RR (RR (RR Zol ZAl 127) TVf 109) Tqc 93) Trc 117) 87) TXg 117) 125) 111) 50) TjM 81) 63) TFz 79) TWc 89) ZCl 64) TEi 126) TDi 127) 128) (RR (RR (RR (RR (RR Zok u114 114) u115 115) Tte 97) TUb 81) (RR u85 (RR u101 ZGk 101) 85) 117) 113) TTf 108) 91) Zga 36) ZCl 64) TEi 126) TDi 127) 128) ZAd 52) 116) TTf 108) 100) (RR (RR (RR (RR (RR TOh (RR TPh (RR (RR (RR (RR (RR (RR (RR Zwf (RR Tol (RR Zun (RR (RR Tpl (RR ZOn (RR ZSm (RR (RR (RR (RR (RR (RR (RR (RR (RR Tge (RR (RR Zwl (RR ZMm (RR ZNm (RR ZOm (RR (RR TdK TKu 179) TEn 178) 212) 210) 208) 191) Zxi 31) 95) (RR Tgz Tez 93) 88) TZg 54) TFh 58) TRh 61) TLh 59) Tyg 49) Tgh 55) TFd 94) 72) 62) 51) ZNn 117) 78) 50) 63) TEI 81) ZCl 64) (RR (RR (RR (RR (RR (RR Ttk (RR (RR (RR (RR Zun (RR (RR TYk TFz 91) Zyh 14) 79) Zbb 15) Zyh 14) (RR (RR (RR (RR (RR (RR (RR (RR (RR TJf (RR TLf (RR (RR Tge Zth 95) Tgz 88) 75) 111) (RR (RR Tka Zqo 97) ZIf 81) 117) TRv 99) (RR (RR TLf ZVi 99) Zgh 75) 67) (RR (RR TOv (RR Tgd (RR (RR (RR (RR Tov (RR ZRg Twc 88) 86) (RR (RR (RR Tac (RR u85 ZVh 85) 86) (RR u65 ZCg 65) 66) TRb 81) 70) ZLg 68) ZPg 71) 82) 67) TDh 89) 105) (RR (RR (RR (RR Zrh (RR Zqh (RR (RR (RR (RR ZYj u112 112) u106 106) (RR (RR (RR TgA Tgz 88) Zxj 104) TTe 117) 102) Zoh 109) 77) 110) ZOg 70) Zbh 74) TFd 94) 66) (RR (RR (RR (RR (RR ZVg Zeh 75) Txf 105) (RR u121 Zli 121) 89) Znh 77) Zah 74) 73) Tez 93) TFd 94) 78) 72) Zab 80) ZAh 8) TEI 81) Zyh 14) TFz 91) 79) ZAd 52) TDi 127) TEi 126) 116) 128) ZAh 8) Zbb 15) Zyh 14) Zab 80) 16) TTf 108) 100
    have TmQ:= RR (RR (RR TKm (RR (RR (RR (RR (RR (RR TPm (RR (RR Zpl (RR ZGm (RR ZIm (RR Zmf (RR (RR (RR (RR TLm (RR (RR (RR TcK Tgh 55) TLh 59) Tyg 49) 51) Tor 184) THt 178) TWo 179) 212) 210) 206) 190) TRh 61) 63) TDi 127) TNg 52) TFh 58) TBi 64) TZg 54) 50) Tag 46) TEP 107
    have TlR:= RR (RR Tfm (RR (RR TKm (RR (RR (RR (RR TOm (RR (RR (RR TDx (RR (RR (RR TOh (RR TMC (RR (RR Tnl (RR TPm (RR (RR (RR (RR (RR The (RR (RR TqC Zxi 31) TIh 58) 95) TAi 64) Zfk 47) Ttv 88) ZKj 44) 63) 15) Zab 16) 86) 108) (RR (RR (RR (RR (RR TMC TGu 94) (RR Tii (RR TVq TAc 82) 118) 86) TGu 94) TWh 125) TCi 128) 127) (RR (RR TZA (RR TdB (RR (RR The TRd 95) (RR (RR Tov Tpa 66) Ttv 86) 88) 82) 74) TGd 94) 79) 80) TGd 94) TEi 128) 126) (RR (RR (RR (RR (RR (RR (RR TOh (RR (RR (RR (RR TKm (RR (RR (RR (RR TGo (RR TMC (RR TVq (RR (RR (RR (RR The (RR (RR TPm (RR (RR (RR Tnl (RR (RR Tnn (RR Zlk Tdo 176) 191) Zfk 47) 15) TRd 79) Zxi 31) 63) TSd 127) 95) (RR (RR (RR (RR Zpl Ter 190) Tuh 41) Tth 61) TGh 58) 59) Twc 88) ZIa 10) 82) 86) 74) (RR (RR (RR (RR (RR (RR (RR TOm (RR (RR (RR (RR Ztl (RR ZKm (RR ZIm (RR ZJm (RR (RR (RR (RR (RR (RR Tbl (RR (RR (RR Tsv (RR ZXa (RR Zlk (RR Znk (RR ZTa (RR TBo (RR (RR (RR Tiy Tcf 39) (RR u37 Zjj 37) 38) (RR u1 ZAg 1) 2) 34) 4) 40) 47) 6) 41) TUa 10) Zyh 16) 14) TFd 78) Tjo 176) Tno 170) (RR ZTe ZPe 215) 142) Tdq 140) 214) 210) 216) 190) Tag 46) TZg 54) TBi 64) 62) TGd 126) TIh 58) TBl 17) Tpm 33) TMm 53) Zhc 30) 94) TBi 64) TZg 54) 50) Tag 46) TEP 107) ZKj 44) 108) TmQ 128) (RR (RR (RR Tnl (RR Twk ThD 72) 79) ZAh 8) Zbb 15) 16) TmQ 128) TNm 117) TCl 81) TEP 107) 62) TNm 117) TCl 81) 50) TEP 107) 91) TEP 107
    have TvR:= RR TZB Tgh 55
    have TyR:= RR (RR (RR TPn TRh 61) Tgh 55) Tyi 64
    have TCR:= RR (RR (RR (RR (RR Zvl (RR Tnh TXo 184) 191) TRh 61) Tyi 64) Tgh 55) TLh 59
    have TDR:= RR Tmd Tlt 83
    have TER:= RR TOh TDi 128
    have TRR:= RR Toh (RR Znk Tpr 176) 184
    have TTR:= RR Ztl (RR Znk THn 176) 190
    have TYR:= RR Tru TLc 95
    have TaS:= RR (RR Tmn (RR Tmd Tua 83) 75) TWc 89
    have TbS:= RR Tjv TKc 87
    have TeS:= RR (RR Zvl Tgh 55) TLh 59
    have TrS:= RR (RR Tvi (RR Tui (RR (RR (RR Ttc (RR u121 Zpe 121) 93) TXg 117) TYR 87) 125) 119) Tqu 95
    have THS:= RR (RR TDR TaS 67) TWc 89
    have TJS:= RR (RR Zpk TJg 52) Tyg 49
    have TLS:= RR Zlf TYq 216
    have TWS:= RR TZB Teo 191
    have TeT:= RR (RR (RR (RR TJn TRh 61) Tag 46) ZEl 64) TGh 58
    have TiT:= RR (RR TOM TRh 61) Tag 46
    have TmT:= RR (RR (RR (RR Tww Thw 73) Tjw 67) Tiw 66) TRk 117
    have TzT:= RR Thd (RR (RR Tmw (RR TBl Zhh 107) 67) TOa 73) 74
    have TFT:= RR (RR (RR (RR (RR (RR TzT TWc 89) TVs 66) TAp 94) TQd 87) ZHf 117) Zgb 81
    have TjU:= RR TZA (RR (RR Tmn (RR (RR (RR Tmw (RR TVs TGd 94) 66) TOa 73) TaS 67) 75) (RR (RR (RR (RR (RR (RR Tgd (RR (RR (RR (RR Ttc Tez 93) TAp 94) (RR (RR (RR (RR (RR (RR Tod Tlt 83) TFT 75) TQd 87) TWc 89) (RR (RR (RR Thd (RR (RR (RR (RR (RR Tle (RR (RR TVq (RR Tji (RR Tki (RR (RR (RR Ttc Txu 87) TAc 86) TYh 93) 118) 125) 82) (RR Tbb ZYa 78) 110) 80) TEi 128) Zgb 81) ZHf 117) TVs 66) 74) TWc 89) Tfa 73) 67) Twc 88) 86) TFT 75) 82) TAp 94) TQd 87) ZHf 117) Zgb 81) TWc 89) 95) 74
    have TjV:= RR (RR (RR (RR (RR Tmd (RR (RR (RR TzT TVs 66) TUr 94) TQd 87) 95) (RR (RR (RR (RR (RR Thd (RR Tmw TOa 73) 74) TVs 66) (RR (RR (RR TUr (RR (RR ZUn u115 115) (RR (RR (RR Zvn (RR (RR (RR ZWn (RR (RR (RR TDl (RR (RR (RR (RR TOh (RR TBl (RR (RR (RR (RR (RR (RR (RR ZFn (RR (RR (RR (RR ZMf (RR (RR (RR (RR Tbq (RR TRz (RR TdC Zhc 94) 31) 30) TRh 61) ZEl 64) Zfk 47) 63) TUa 10) TGh 58) TrS 127) 15) Zmd 111) ZRa 79) Zgb 81) ZHf 117) Zyh 16) ZVj 46) 107) 108) (RR (RR (RR ZMf (RR (RR (RR (RR TOM (RR (RR TBl (RR ZFn ZRa 79) 107) Zfk 15) 47) Tgh 55) TLh 59) TRh 61) 63) TDi 127) ZCl 64) 128) ZVj 46) Zyh 16) 48) (RR TDl TQf 48) 44) TWc 89) 62) TjU 126) TEd 86) 14) TFd 78) TFc 88) 51) 87) ZHf 117) Zgb 81) 94) Tua 67) TWc 89) 83) Zgb 81) ZHf 117) TWc 89
    have TjW:= RR (RR Zzf u27 27) (RR TFk (RR (RR ZWn (RR (RR (RR ZMf (RR (RR (RR ZWn (RR TFl (RR (RR (RR TNh (RR (RR (RR ZWn (RR (RR TFl (RR (RR (RR ZMf (RR (RR TvA (RR (RR (RR Zpl (RR TDl Tag 48) 46) Zmf 190) TMt 212) 178) TRh 61) 63) TEu 127) TFh 58) 50) TjV 75) 62) TjU 126) ZAd 52) 116) (RR (RR ZWn (RR (RR Tmn (RR TFl (RR (RR (RR ZMf (RR (RR ZFn (RR (RR TDl (RR (RR (RR (RR (RR TvA (RR Zkf (RR (RR (RR Zlk Tag 46) TQf 44) Tjo 176) 214) 178) Zfk 47) Zbb 16) TNg 52) TZg 54) 48) ZCl 64) 15) TRd 79) 63) TEu 127) TFh 58) 50) 95) TjV 75) 62) TjU 126) 128) TZg 54) 50) 62) TjU 126) Tyi 64) 63) TEu 127) TjV 75) 62) TjU 126) 12) 91
    have TyW:= RR (RR Znk Tnf 40) TZf 46
    have TVW:= RR ZWe (RR (RR TBl (RR (RR Zxf (RR (RR TFk (RR ZPn (RR (RR (RR (RR (RR Tjc TCa 4) (RR u1 (RR u21 Zib 21) 1) 19) TNb 18) TOg 52) Tqd 28) 36) 12) TTf 100) 26) TjW 90) 107) TFr 148) 212
    have TiX:= RR (RR TFk (RR (RR Zxf (RR (RR (RR Twr (RR u1 (RR u21 ZBh 21) 1) 25) TNb 18) Tqd 28) 26) TjW 90) 12) (RR (RR (RR (RR (RR (RR u124 Zfl 124) u123 123) u122 122) (RR (RR (RR (RR Zxf (RR (RR (RR (RR (RR ZMf (RR ZWn (RR TDl (RR (RR (RR Zpl (RR TFl TZg 50) 54) Tag 46) TRh 61) 48) 62) 63) TEi 126) TDi 127) ZCl 64) TKh 58) 26) TjW 90) ZKm 190) TYq 216) 128) TVW 108) (RR (RR TOh TVW 108) (RR (RR ZWn (RR (RR (RR Zxf (RR (RR (RR TFl (RR TvA TZg 54) 50) ZAd 52) THh 58) 26) TjW 90) TLS 178) 62) TEi 126) 128) 116) 154
    have TqX:= RR (RR (RR Tpv Zym 182) (RR (RR TPe Zim 165) ZJl 201) 202) TQg 53
    have THX:= RR (RR ZSb (RR Zzd TLS 178) 154) TJh 58
    have TNX:= RR (RR (RR (RR Tpw Tjw 67) Thw 73) Tiw 66) TYm 117
    have TPX:= RR Tnl (RR TPm Zfk 63) 15
    have TUX:= RR Tmh (RR Toh (RR TqX Tuc 22) 24) 54
    have TdY:= RR Tzo TiX 17
    have TeY:= RR TPC TiX 17
    have ToY:= RR (RR (RR (RR (RR (RR Tka (RR Zbg u112 112) 97) TEl 81) Tjw 67) Tiw 66) Thw 73) TTm 117
    have TrY:= RR (RR Tii TXg 125) TUg 118
    have TtY:= RR Tkm (RR Zrg TSd 127) 91
    have TvY:= RR (RR Zwl Tgh 55) TRh 61
    have TBY:= RR TtY TLh 63
    have TKY:= RR TYm (RR Tcn (RR (RR (RR (RR (RR Zqg (RR Tcn (RR (RR Tcn (RR (RR (RR TtY (RR (RR (RR (RR (RR Tnh (RR Zwl TXo 191) 184) Tyi 64) TZg 54) Tgh 55) TRh 61) 63) Zci 24) Zxi 31) 51) TBY 59) 51) 62) TrY 126) Tbe 94) (RR u96 ZFi 96) 128) TJg 52) 51) 50
    have TSY:= RR Tti TDi 128
    have TXY:= RR TrY TEi 128
    have Tcab:= RR TRk Tqd 12
    have Toab:= RR Tcn (RR (RR (RR (RR TYm (RR (RR Zeo (RR (RR (RR (RR (RR TKB (RR (RR Zrg (RR TYm (RR (RR (RR (RR (RR (RR Tlc (RR (RR u20 ZLh 20) (RR (RR Tkm (RR Tpd (RR (RR TmT (RR ZNn (RR (RR Zxo (RR TWJ (RR (RR Zqg (RR ToY (RR (RR TCR Zfk 47) TZg 54) 48) 62) TEi 126) 128) 100) TCa 36) 15) 12) ZRa 79) 75) 91) ZFh 83) 19) 4) (RR TYm (RR (RR (RR (RR (RR (RR ZUe (RR (RR (RR Zpk (RR Tkm (RR (RR Zni (RR (RR Tmd (RR Tnd (RR Tlt Tua 67) 75) 83) Zii 89) 25) (RR (RR (RR Zqg TZg 62) TXY 126) Zhc 94) 30) 91) 54) TEn 178) TIo 154) 208) Trc 87) TKY 95) Tyg 49) TJg 52) TYb 18) 50) 148) TYb 18) Zci 24) TKY 95) TJg 52) 50) 63) (RR (RR (RR TSY TKY 95) TVg 119) TXg 125) 127) 107) TYe 109) TWe 103) TTe 102) TJh 58) 26) (RR (RR (RR (RR TmT (RR ToY TlR 48) 12) TYe 109) TWe 103) TTe 102) 90) 50) (RR (RR Zeo (RR Tkm THS 91) 90) Tcab 26) 28) Trc 87) TKY 95) 51
    have TPab:= RR TNm (RR (RR TNh (RR (RR Zqg (RR TTm (RR (RR (RR (RR Zrg (RR Tcn (RR (RR (RR (RR Zxo (RR (RR (RR TYm (RR TPn TZg 54) 50) TKg 52) Tof 40) 36) ZCl 64) TRh 61) Tgh 55) 51) 63) TDi 127) TGh 58) Tag 46) 48) 62) TEi 126) 128) (RR TPh TTf 108) 100) 107
    have TVab:= RR (RR TXY (RR (RR (RR (RR Thi (RR (RR Tig TTe 102) TYe 109) 110) TUg 118) TXg 125) TJd 78) 94) TEi 128
    have TAbb:= RR (RR ZGm (RR ZIm (RR Zmf (RR (RR TdK THt 178) TWo 179) 212) 210) 206) Tyg 49
    have Ttcb:= RR TYm (RR TTm (RR (RR Zqg (RR (RR TPab (RR (RR (RR Tcn (RR (RR Tcn (RR (RR Zqg (RR TPab (RR (RR TNm (RR (RR Zxo (RR (RR (RR (RR (RR Zrg (RR TSY (RR Tkm TSd 91) 95) 127) TXg 125) TVg 119) (RR (RR (RR TyR Tof 40) TZg 54) TFh 58) 63) (RR (RR (RR Zqg (RR (RR Thi TXg 125) TUg 118) 126) Tag 62) Zpd 110) 46) 36) TWJ 100) 107) ZAd 52) 116) 62) TVab 126) 51) (RR (RR (RR Zrg (RR (RR (RR (RR (RR TRk (RR (RR (RR Zeo (RR TPw (RR (RR (RR (RR TJS (RR (RR ZEn (RR Zrm (RR Zbn (RR (RR (RR Tge (RR TvY Zxi 31) 95) TLn 191) TLb 80) 72) 206) 78) (RR (RR (RR (RR Tlc (RR Tph Tzp 184) 148) Tqf 40) TAa 4) TQc 24) 8) 178) Zhc 94) (RR (RR (RR (RR (RR Zrl ZVj 46) Zic 30) TRh 61) THh 58) ZEl 64) 14) TYb 18) 30) 26) TAbb 190) TlR 90) 12) Tgh 55) TZg 54) TLh 59) TRh 61) 63) TDi 127) ZCl 64) 128) 51) Toab 88) ZAd 52) 116) TFh 58) 62) TVab 126) 48) 50
    have Tcdb:= RR (RR Tcn (RR Ttcb (RR (RR TTm (RR (RR Ttcb (RR (RR Zeo Tcab 26) (RR (RR Zqg (RR TrY (RR (RR Tht ZLf 81) TGd 126) 94) 126) Trc 87) 90) 28) (RR (RR TRk (RR (RR Zeo (RR Tkm (RR (RR THS (RR (RR (RR (RR TOh (RR Zrg (RR ZNn (RR (RR (RR TiT Zfk 47) Tgh 55) ZKj 44) 15) 63) 108) TRd 79) TSd 127) TBY 59) 95) (RR (RR (RR (RR Tle (RR ZEn TFd 78) 94) Zyh 14) Zab 80) Toab 88) 16) 91) 90) Tqd 26) 12) TBi 64) 62) 48) Trc 87) 28) 51) (RR (RR Zqg (RR TTm (RR TYm (RR Tcn (RR (RR Zrg (RR (RR (RR (RR (RR TPab (RR (RR (RR (RR TJA TAbb 190) ZAd 52) TFh 58) ZCl 64) 116) TRh 61) TLh 59) TZg 54) Tgh 55) 63) TDi 127) 51) 50) 48) 62) TEi 126) 128
    have Tgdb:= RR ZSc TCa 4
    have Tmdb:= RR (RR TeS (RR Zsk Tvh 49) 61) Tgh 55
    have Tzdb:= RR (RR Tnd (RR Tod (RR (RR (RR Ttc TSb 81) TQd 87) TNd 93) 83) 95) Tcdb 117
    have TEdb:= RR (RR Tmd TSb 83) TTb 89
    have TFdb:= RR Tui TSd 95
    have TIdb:= RR Ttc Tcdb 117
    have TMdb:= RR Tkt Tcdb 117
    have TNdb:= RR (RR Tke (RR Tle (RR Tkt TQd 87) 94) 95) Tcdb 117
    have TQdb:= RR Tiw Tcdb 117
    have TRdb:= RR (RR Tle (RR Tie (RR (RR (RR Ttc TNd 93) TSc 86) TRc 87) 95) 88) Tcdb 117
    have TUdb:= RR Tgz Tcdb 117
    have TVdb:= RR Tjw Tcdb 117
    have TWdb:= RR Thw Tcdb 117
    have TYdb:= RR TrS Tcdb 117
    have TZdb:= RR (RR (RR Tge Tgz 88) TKb 80) Tcdb 117
    have Tveb:= RR (RR (RR (RR (RR Tka Zyn 97) Zwn 81) TVdb 67) TWdb 73) TQdb 66
    have Tyeb:= RR (RR TIdb TNd 93) TQd 87
    have TMeb:= RR TUm Tyi 62
    have TQeb:= RR (RR Znk Tqf 40) ZAh 16
    have Tbfb:= RR (RR ZTa TAa 4) ZAh 16
    have Tlfb:= RR (RR (RR TRdb (RR Tke (RR TUdb TCd 93) 88) 94) TKb 80) TRd 95
    have Tzfb:= RR (RR TeS TRh 61) Tyi 64
    have TCfb:= RR (RR (RR Zvl ZRk 55) Zdk 47) TLh 59
    have TEfb:= RR (RR Zpl TZg 54) TFh 58
    have TGfb:= RR (RR (RR TdY (RR u56 ZLk 56) 22) Tch 38) TQg 53
    have THfb:= RR (RR (RR Tmdb TLn 191) TWo 179) TLh 59
    have TIfb:= RR TiT ZEl 64
    have TJfb:= RR (RR Zzd (RR TEf TNo 170) 178) TIh 58
    have TKfb:= RR (RR (RR (RR TeS Teo 191) Zbb 16) Zfk 47) TAi 64
    have TMfb:= RR TAbb TLg 52
    have TNfb:= RR (RR TvY TLh 59) Tyi 64
    have TZfb:= RR Tii (RR Tle (RR Tnv Txc 86) 88) 118
    have Tsgb:= RR (RR (RR (RR TEk (RR (RR (RR TDk (RR Tpk (RR TRdb TJd 94) 72) 78) Zxh 8) Zwh 14) 15) (RR (RR (RR (RR (RR Tie (RR Tpk (RR (RR TDk Zzh 14) TJd 78) 8) 94) Tlfb 72) TRd 95) TGk 81) Zab 80) 79) Zab 80) TGk 81
    have Tygb:= RR (RR (RR (RR Tod (RR (RR Tmb Tga 67) Tia 73) 75) TSb 83) TTb 89) (RR TEdb TRd 95) 79
    have Tzgb:= RR (RR ZSb TYb 18) TJh 58
    have TAgb:= RR (RR TDm TNg 50) TOg 36
    have TGgb:= RR TIk Tsgb 91
    have TPgb:= RR (RR (RR (RR THX (RR TJfb TAh 41) 25) Twe 34) TMg 52) TYb 18
    have TQgb:= RR TXm TPgb 50
    have TKhb:= RR (RR Tkv Tif 103) (RR u65 ZEg 65) 67
    have TLhb:= RR TSm TAi 48
    have TMhb:= RR Tbn TLh 51
    have TQhb:= RR (RR TPh (RR (RR Zwo TOg 36) TTf 100) 108) ZAd 116
    have TShb:= RR (RR Tnw Zhh 67) ZQa 73
    have Tejb:= RR TOM Tbg 46
    have Tzkb:= RR Tjm (RR TMm (RR (RR TQk (RR (RR Tbn (RR ZQo (RR TMm (RR Tjm (RR (RR TSm (RR (RR Zdo (RR (RR TER (RR (RR Zwo (RR (RR (RR Tmn (RR (RR (RR (RR Tnw (RR TYdb (RR TVs TEd 94) 86) 66) Zmd 111) ZQa 73) TaS 67) 75) TSd 95) (RR (RR (RR (RR (RR (RR ZPo (RR (RR (RR (RR TPn Tof 40) TKg 52) Tag 46) TGh 58) 62) TCi 126) ZCl 64) TQg 54) TTg 61) TRg 55) 128) 36) TTf 100) 108) TWc 89) 90) (RR (RR ZQo (RR (RR (RR TER (RR (RR Zwo TQgb 36) TTf 100) 108) TWa 10) TSg 49) 127) Tqd 28) 26) 48) ZVn 81) 91) 107) 127) 51) (RR TQk (RR TSm TQf 48) 12) 44) 12) (RR TQk (RR (RR TSm (RR (RR Zdo (RR (RR Zwo (RR (RR Zdo (RR (RR (RR TQgb TWa 10) ZOj 44) Tqd 28) 26) TSg 49) 36) (RR (RR (RR (RR (RR (RR (RR TgB (RR ZQm (RR (RR (RR TLf (RR (RR (RR Zkh TWa 10) TQf 44) ZPa 11) 75) (RR ZPm (RR (RR ZMm (RR (RR ZQm (RR (RR (RR (RR (RR (RR (RR ZTa (RR Zmk (RR (RR ZZi ZZc 104) ZFg 68) 40) 4) (RR TEf ZOi 34) 98) TWa 10) TKh 58) TQf 44) Zzj 41) Tdq 140) 216) Tho 170) 208) Tjo 176) 214) 105) Tdq 140) 216) 191) Tqd 28) (RR (RR (RR (RR (RR (RR (RR ZMn (RR Zan (RR ZDn (RR (RR (RR TDz (RR Tpd (RR (RR (RR (RR (RR TPh (RR TLf (RR Tnw (RR (RR TgA ZXi 104) TUdb 88) 66) 99) 116) (RR (RR TLf Tua 75) Tva 99) 67) TZc 93) Tad 73) TDh 105) 83) 89) TRd 95) ZRa 75) 78) 72) 79) Zyh 14) ZAh 8) Zbb 15) Zab 80) ZVn 81) TTf 108) 16) (RR (RR (RR TMf (RR ZMn ZRa 79) 75) Zfk 15) Zak 111) 47) (RR Tbn (RR (RR (RR TXm (RR (RR (RR ZPo (RR (RR (RR TjA TJg 52) TLh 59) (RR (RR (RR Zum (RR TJA TGn 190) 208) TQg 54) TTg 61) 179) 62) TTn 126) TJh 58) 50) TTf 108) ZMc 35) 51) 99) TTf 108) TMhb 59) 100) 26) (RR (RR TSm (RR TMm (RR (RR (RR TMm (RR (RR (RR (RR (RR TVq (RR (RR (RR Tmn (RR (RR Zwl (RR ZMm (RR (RR (RR TXm (RR (RR Zpk TSg 49) TQg 54) 50) TQhb 52) TEn 178) 208) 191) Zxi 31) 95) TShb 75) Zob 18) 82) TVs 66) TTg 61) TRg 55) (RR (RR (RR (RR ZMn (RR (RR (RR (RR ZPo Zql 62) TTg 61) TQg 54) (RR (RR ZGm (RR TgB TLn 191) 206) Zfk 47) 190) 15) TGd 126) TFz 79) Zhc 30) 94) 107) TMhb 59) (RR (RR (RR (RR (RR (RR (RR (RR (RR Tmn (RR Tod (RR (RR (RR Zwl (RR ZNm (RR (RR (RR Tbn Zsk 51) TQhb 52) TKu 179) 210) 191) ZFh 19) Zxi 31) 83) 95) TShb 75) TVs 66) TTg 61) TRg 55) TSg 49) TWc 89) (RR (RR (RR (RR (RR (RR (RR (RR ZMn (RR ZDn (RR ZPo (RR (RR (RR TmO (RR Zsl TMn 190) 191) ZVj 46) Zfk 47) 62) 14) 15) TGd 126) TFd 78) TFz 79) TQg 54) TTg 61) TRg 55) Zhc 30) 94) (RR u57 ZXk 57) 59) 58) 107) 48) TLhb 64) 90) 48) TLhb 64) 12) 63) 107) 91
    have TJkb:= RR (RR TJf TOv 105) TRv 99
    have TYkb:= RR (RR Tko (RR Tpd (RR (RR (RR Tui TDi 128) (RR TSY (RR TbS Tjf 103) 119) 111) TCh 125) 83) 89) TSd 95
    have TZkb:= RR Tmb TOa 73
    have Tglb:= RR (RR (RR Tvq TiX 17) (RR u42 ZZg 42) 2) (RR u42 ZXg 42) 9
    have TJlb:= RR Zsk (RR Zrk (RR Tqv (RR u1 ZDg 1) 3) 35) 19
    have Tlmb:= RR TEl (RR TGk (RR (RR (RR ZQn (RR (RR (RR (RR (RR (RR Tuw (RR (RR (RR (RR Tzdb TTb 89) (RR u85 ZPh 85) 86) (RR Tygb (RR (RR ZLf (RR (RR (RR ZNf (RR Tap (RR (RR TeT Zfk 47) Zbb 16) 15) 63) ZRa 79) (RR (RR (RR (RR ZLf (RR Tpw TZg 50) 62) Tia 73) Tda 66) Tga 67) 54) 62) Tcu 127) 107) 75) (RR TTn (RR Tygb TTf 107) 108) 126) 91) Tia 73) TTb 89) Tda 66) Tga 67) TSb 83) 100) (RR (RR (RR (RR (RR Tuw (RR TEdb (RR (RR Tap (RR (RR ZNf (RR (RR (RR (RR (RR Tww (RR (RR Zmk (RR Zlm (RR (RR TIl TvR 51) TLn 191) 206) 176) Zbb 16) 12) Tof 40) Zxi 31) TAi 64) Zfk 47) 63) TSd 127) 15) TRd 79) 95) 91) Tda 66) Tga 67) Tia 73) TPf 44) 36) (RR TGk TQf 12) 44) 12) 48
    have Tnmb:= RR (RR (RR (RR (RR Zkk Zmm 176) (RR (RR TvH Twe 34) TMg 52) 208) Tag 46) Tof 40) TPf 44
    have Tgob:= RR (RR (RR (RR (RR (RR (RR Tuw (RR ToY (RR (RR (RR (RR (RR (RR Tuw (RR ToY (RR (RR (RR Tyw (RR Tvw (RR Tww (RR (RR (RR (RR (RR (RR Tyw (RR (RR (RR (RR (RR (RR ToY (RR (RR (RR (RR (RR (RR (RR (RR TNf (RR TJkb (RR (RR (RR (RR Tqw (RR (RR Zlh TWa 10) TCa 4) 36) TTf 100) ZKj 44) ZPa 11) 108) 75) TRv 99) TOv 105) (RR Trg (RR (RR TLf (RR (RR Tqw (RR (RR TNX (RR (RR TeA TMg 52) TRf 44) 50) Tof 40) 36) TTf 100) 108) ZRa 75) 79) 111) Zem 164) ZOl 140) TRv 99) TOv 105) 48) TNv 103) TTv 102) TUv 109) Tlmb 81) Tqd 28) 26) (RR (RR THfb (RR (RR (RR Trw (RR Tpd (RR TTn (RR (RR (RR (RR Tap (RR Tqw (RR (RR (RR (RR TJE TWa 10) TCa 4) Tof 40) Zbb 16) 36) 15) TTf 100) ZKj 44) ZRa 79) 108) 75) 126) ZFh 83) Tzfb 62) 19) TLn 191) 206) TLg 52) Tqd 28) Zul 127) Zxi 95) 12) 51) 26) (RR Tuw (RR (RR (RR (RR (RR ToY (RR Tvw (RR Tww (RR (RR (RR (RR (RR (RR Tap (RR (RR TEh (RR TJkb (RR (RR (RR TKfb (RR (RR (RR (RR (RR Tqw TVdb 67) TQdb 66) TWdb 73) TTf 100) Tof 36) 40) ZKj 44) Zhl 61) 108) 125) Trg 111) 15) TWc 89) TFz 79) (RR (RR Tka Tte 97) TUb 81) 113) TOv 105) Zul 127) 12) 51) 48) TNv 103) TTv 102) TUv 109) Tlmb 81) 91) 90) TAi 64) 48) 91) TNv 103) TTv 102) TUv 109) Tlmb 81) (RR (RR (RR TNf (RR Tap ZRa 79) 75) Zfk 15) Zak 111) 47) 48) 91) TRv 99) TOv 105) TNv 103) TUv 109) TTv 102) Tlmb 81
    have Tqpb:= RR Tuw (RR (RR (RR (RR (RR ToY (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR TLf (RR TNf (RR (RR (RR (RR Trg (RR Tww (RR (RR (RR (RR TDz (RR Tyw (RR (RR (RR (RR (RR Tveb (RR (RR (RR (RR (RR Tzw (RR TZdb (RR (RR ZTg (RR TMdb ZQg 87) 71) TUdb 88) 94) 72) (RR (RR (RR (RR Zmk Tqf 40) TAi 64) (RR Tbfb Tln 140) 176) ZAh 16) 8) Tqd 28) (RR (RR ZNg u76 76) u84 84) 68) TJb 80) 78) (RR (RR (RR (RR TRz TUa 10) Tbg 46) Zyh 16) TQf 44) 14) TKh 58) TWa 10) TZc 93) 26) 89) TFz 90) TRd 95) (RR (RR Zyj u112 112) u120 120) 104) 12) 79) Zak 47) TTf 100) ZKj 44) 111) 108) (RR (RR (RR (RR (RR (RR (RR (RR Tww (RR Tap (RR (RR (RR (RR TJkb (RR (RR (RR Tqw (RR (RR Zmk (RR Zlm (RR (RR Tvw TvR 51) TLn 191) 206) 176) Tof 40) 36) TTf 100) ZKj 44) 108) Zbb 16) Zfk 47) Trg 111) 15) 12) ZRa 79) TUv 109) TNv 103) Tlmb 81) Zul 127) Tgob 31) TAi 64) 75) TAi 64) TRv 99) TOv 105) Zul 127) Tgob 31) TNv 103) TUv 109) TTv 102) Tlmb 81) 48) TNv 103) TUv 109) TTv 102) Tlmb 81) 91
    have TRqb:= RR (RR (RR (RR (RR TBf (RR Zyd TNo 178) 170) Twe 34) (RR u57 ZQd 57) 58) Tvh 49) Twh 41
    have Tdrb:= RR Ztg Tag 62
    have TIrb:= RR ZRf (RR (RR TUl (RR ZYn (RR ZRf (RR TTn TTf 108) 126) 100) 107) (RR (RR Txr TPg 116) Zga 100) 36) 126
    have Txsb:= RR (RR (RR ZSf (RR TUl (RR ZYn (RR TWJ TDi 128) 100) 107) 127) (RR TVl (RR TIrb (RR (RR (RR TWl (RR (RR TEfb Tag 46) (RR TIrb (RR TWl (RR (RR (RR TXl (RR (RR TMfb TLh 59) TSw 55) 51) TFh 58) TZg 54) 50) 62) 190) 50) ZEl 64) TRh 61) 62) 48) 63) (RR TIrb (RR TVl (RR (RR (RR TWl (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR Zqk (RR Zsm (RR Zjf (RR (RR (RR (RR (RR Zpl (RR TBf Twh 41) 61) Zff 170) ZIm 190) ZNe 212) ZMl 210) 211) 209) 178) TMg 52) Twe 34) TZg 54) TGh 58) Tag 46) TBi 64) TPf 44) (RR (RR (RR Zpl (RR Tph TNn 184) 190) (RR u20 ZKh 20) 24) TRqb 61) 18) Tag 46) TOg 52) Tof 40) TBi 64) TFh 58) TZg 54) 50) (RR ZYn TPf 36) 44) Zga 100) 48) 62) 36
    have Tetb:= RR (RR (RR (RR TUl (RR TVl (RR THk (RR (RR TIrb (RR (RR (RR (RR (RR (RR Tie (RR (RR ZUm (RR (RR TQeb (RR Znm (RR (RR (RR (RR ZYn (RR Tgdb (RR TWl TMg 50) 52) 36) TSq 34) TWJ 100) Tqp 164) 210) 176) Tqf 40) 8) TLb 72) 80) TMdb 94) Zyf 81) TDi 128) TBi 64) Tag 46) 62) TQf 44) 12) 48) 107) (RR (RR (RR Tti (RR (RR TQl Tcu 91) TCh 89) 125) TFc 83) THc 119) 87) TDi 128) (RR TQl TSd 91) 95
    have Tjub:= RR TUl (RR (RR (RR ZYn TWJ 100) (RR TVl (RR (RR (RR Zxn (RR (RR (RR THk (RR (RR (RR TXx Zyh 16) TQf 44) TCa 4) 12) TSq 34) Txsb 28) 14) (RR (RR (RR (RR (RR ZHn (RR Tiq Tcdb 117) 79) (RR (RR THk (RR TIrb (RR TVl (RR (RR (RR (RR (RR (RR (RR (RR TQl (RR (RR (RR The (RR ZUm (RR (RR (RR (RR (RR (RR (RR (RR (RR Znk Tag 46) TQf 44) (RR TTR (RR Zqm (RR TXl (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR TMdb (RR (RR Ztl (RR Zrl (RR (RR TGfb (RR u57 Zjl 57) 45) TTh 29) 61) 54) ZWh 23) 87) Zhc 30) (RR Tjr (RR ZJm (RR TIz Tjo 176) 214) 45) 190) TeY 198) TQf 44) Tag 46) TGh 58) TBi 64) Zbb 16) (RR (RR TIrb (RR (RR TNh (RR TOh (RR (RR TRR ZKj 44) ZAd 52) 108) 116) TBi 64) 62) (RR u56 ZPk 56) 55) 39) Tdq 140) Tch 38) 51) 216) 54) 176) TQf 44) Tag 46) TGh 58) Tqf 40) TQc 24) Zhc 30) 8) 94) (RR TNdb TLb 80) 72) TSd 95) 91) Zbb 16) ZXn 33) Zdo 53) Zyf 81) Txsb 28) TDi 128) TBi 64) 48) 62) 12) Tetb 88) 15) Zyf 81) TDi 128) Tetb 88) 78) Zga 100) 48) 36) TDi 128) 107
    have Tqub:= RR (RR (RR ZHn (RR (RR (RR TKf (RR Tnd TDh 89) 105) ZRa 75) TRd 95) 79) Zfk 15) Zak 111
    have Ttub:= RR (RR TWl (RR (RR TeT TZg 54) TQf 44) 50) Zbb 16
    have Tdvb:= RR TJlb (RR Zcm (RR (RR (RR (RR TPe Zhm 165) ZHl 195) (RR (RR TeS (RR u57 Zll 57) 61) TSC 47) 45) TJv 198) 196) 163
    have TBvb:= RR TVl (RR (RR (RR TUl (RR TQl (RR (RR ZSf (RR TIrb (RR (RR (RR (RR ZHn (RR (RR TDz (RR Tpd (RR (RR (RR TLf (RR (RR TXl (RR (RR (RR Tzfb (RR Zuk TJt 179) 191) TLh 59) TSw 55) 51) ZMc 35) 99) ZFh 19) TDh 105) 83) 89) TRd 95) 79) (RR TQl (RR (RR ZSf (RR (RR (RR ZSf (RR TIrb (RR THk Ttub 12) 62) 63) Tjub 127) Tqub 47) 63) Tjub 127) 91) 15) (RR (RR ZSf (RR TIrb (RR (RR THk (RR ZHn Ttub 15) 12) ZRa 79) 62) 63) Tjub 127) 75) Tqub 47) 62) 63) Tjub 127) 91) 107) (RR TXl (RR TWl TJg 50) 51) 52) (RR (RR ZYn (RR TUl TTf 107) 100) (RR TUl (RR (RR TQl (RR (RR ZSf (RR (RR TIrb (RR (RR TWl Tnmb 50) ZEl 64) 62) (RR (RR (RR ZHn (RR TEz (RR (RR (RR (RR Tpd (RR TNf (RR (RR Tkv Tva 67) (RR (RR (RR Zuh (RR Zvh (RR (RR (RR (RR Zph u69 69) TZc 93) Tad 73) TJb 78) 77) 80) Tif 71) TVe 109) 103) 99) 83) TDh 105) ZRa 75) TRd 95) 89) 79) Zfk 15) Zak 111) 47) 63) Tjub 127) 91) Zga 100) 107) 36) 108) 48
    have TKvb:= RR (RR Zkk Zad 40) Zdk 47
    have Tiwb:= RR (RR TPw Tyi 64) TRh 61
    have Tkwb:= RR (RR TEfb Tyi 64) TRh 61
    have Tzwb:= RR (RR (RR (RR (RR (RR (RR (RR (RR TPgb (RR (RR (RR TEf TIh 58) Twe 34) Tyh 41) 49) TWa 10) TRf 44) Tqd 28) (RR TPgb (RR Zhf (RR THr Tzh 25) 216) 49) 170) TYb 18) TWa 10) TRf 44) Tqd 28
    have TIwb:= RR TBvb TGd 90
    have TQwb:= RR (RR (RR (RR (RR (RR (RR TKB (RR (RR (RR (RR (RR ToY (RR TmT (RR (RR (RR (RR Tsw (RR (RR (RR (RR (RR (RR (RR TNX (RR (RR (RR (RR (RR (RR Tsw (RR (RR (RR Tqw (RR (RR (RR (RR (RR (RR (RR (RR Trw (RR (RR Tnmb (RR (RR (RR Tveb (RR TNf (RR (RR (RR Zih u76 76) (RR (RR Tiq (RR (RR (RR Tie (RR Tvi (RR Tkt THc 87) 119) 94) TVd 95) TJb 80) 88) Tcdb 117) 79) TFdb 91) 75) 78) Zak 111) (RR (RR (RR (RR TSo TUa 10) Tbg 46) Zyh 16) TQf 44) 14) 47) TBi 64) 62) (RR (RR (RR (RR (RR Tsw (RR (RR TTn (RR (RR TNh TCi 128) (RR (RR TTw (RR (RR Tqw (RR Tig (RR (RR (RR (RR TZfb (RR (RR (RR Tzw (RR (RR ZSc (RR u56 Zvj 56) 40) ZKg 4) 8) TLb 72) ZZe 164) 80) (RR (RR (RR (RR (RR (RR Tii TWh 125) TCi 128) (RR Tji (RR (RR (RR (RR (RR (RR TBf (RR Zyd Tyh 49) 41) Zif 178) Zef 170) ZMe 207) Zpd 46) ZGd 54) 110) 118) TWh 125) TIh 58) TCi 128) 208) TJd 94) Twe 34) 78) 36) ZAd 52) 110) TTf 100) 116) 108) TDi 128) 127) Tqpb 63) TUv 109) TTv 102) Tlmb 81) 126) Twe 34) TIh 58) TRv 99) TOv 105) TQf 44) Tof 40) 36) TWJ 100) TDi 128) 127) Tqpb 63) TNv 103) TUv 109) TTv 102) Tlmb 81) 50) TNv 103) TUv 109) TTv 102) Tlmb 81) (RR (RR TOh (RR Tuw (RR (RR Tnd (RR (RR TYdb (RR Tvi (RR Tjv Tnc 87) 119) 86) Zmd 111) 75) TSd 95) 91) 108) TCh 89) 125) TDi 128) 127) Tqpb 63) TNv 103) Tlmb 81) 12) 48) TNv 103) TUv 109) TTv 102) Tlmb 81) 107) TNv 103) TTv 102) TUv 109) Tlmb 81) ZQa 73) Zhh 67
    have TRwb:= RR TEfb (RR (RR ZKm (RR ZIm (RR (RR (RR (RR Tbs Zsm 178) ZYe 154) ZMl 209) ZPe 215) 210) 216) TJh 58) 190
    have TTwb:= RR (RR Ztg TBi 62) TAi 63
    have Texb:= RR (RR Zsf Tbg 14) Tag 62
    have Tixb:= RR Tbfb (RR TQeb Tln 176) 140
    have TFxb:= RR TBvb TFd 90
    have TIxb:= RR (RR Tzfb (RR ZPm (RR Zkk Tjo 176) 214) 191) TAi 64
    have TNxb:= RR (RR (RR (RR (RR (RR (RR (RR (RR (RR Tzfb (RR (RR (RR (RR (RR (RR (RR (RR (RR TEfb (RR TPn (RR ZGm (RR (RR (RR Tdvb TLn 191) TWo 179) Tnf 38) 206) 40) 190) TJg 52) TZg 54) Tgh 55) TLh 59) Tyg 49) TRh 61) (RR (RR (RR Tdvb (RR Tmh (RR Ztm Tuo 205) 184) 179) Zik 40) ZUj 38) 46) TCfb 39) 47) TLh 59) Tyg 49) TJg 52) TRh 61) TZg 54) Tgh 55) (RR Tkwb TMn 190) 191) TFh 58) TBi 64
    have TTxb:= RR TBvb TWc 90
    have Tayb:= RR (RR (RR TDk (RR THk TXa 26) 14) (RR (RR Zxn TUa 14) TWa 26) 12) Zmi 90
    have Tnyb:= RR (RR (RR (RR (RR Zpl TRqb 61) TIh 58) (RR (RR (RR TbB Twe 34) TIh 58) Tct 178) 190) TZg 54) TKg 52
    have Tsyb:= RR (RR TNxb (RR (RR (RR Tnyb TBi 64) Tag 46) TPf 44) 36) Tag 46
    have Tuzb:= RR (RR (RR TTk (RR (RR TSk (RR TOk (RR TNk (RR (RR (RR (RR TEfb (RR ZGm (RR (RR TPk TNfb 51) TLn 191) 206) 190) TRh 61) Tag 46) ZEl 64) 48) 50) 62) (RR (RR TEk (RR (RR (RR (RR TTk (RR TNk (RR (RR TMk (RR TTn (RR (RR TPk (RR (RR (RR TLk (RR (RR (RR TWS Tof 40) Tgh 55) TAi 64) 36) ZKj 44) Tsgb 16) 51) TWJ 100) 108) 107) Zfk 47) 48) 63) TEi 128) Zxi 31) TSd 127) 15) TRd 79) 126) 63) TSd 127) Zxi 31
    have TKzb:= RR (RR TBvb (RR (RR Tcz TGd 94) TEi 128) 90) (RR (RR (RR (RR TBvb TZA 90) (RR (RR TBvb TdB 90) (RR (RR Tov (RR (RR (RR TBvb (RR (RR (RR Thd (RR TMC (RR Tbb (RR (RR (RR (RR Tod TOa 75) Tlt 83) Tfa 67) Tnc 87) 73) 86) 74) TVs 66) TWc 89) 90) (RR TNdb ZYa 80) 78) Twc 88) 86) Tpa 66) 82) 74) TIwb 94) TEi 128) 110
    have TQzb:= RR (RR TKm (RR (RR (RR (RR (RR (RR (RR TBvb TlR 90) (RR (RR (RR (RR ZTa (RR Tlc (RR ZQl TFr 212) 148) 140) TQc 24) TWa 10) TYb 18) 26) TAa 4) ZAh 16) TQf 44) (RR (RR Tfm TKzb 91) Tqd 26) 28) (RR TKm (RR TLm TJg 51) 50) 52) 50) TCl 81
    have TuAb:= RR (RR TMk (RR TLm (RR (RR (RR TJm (RR (RR (RR Tji (RR (RR Tie (RR Tle (RR (RR (RR Tki (RR Tji (RR (RR Ttc TYh 93) Txc 86) 125) 118) Tcdb 117) TGc 87) 88) 95) (RR TPm (RR (RR (RR (RR TOh (RR Twk (RR Tnl (RR (RR TKfb Tqf 40) ZKj 44) 15) 8) 108) TJb 79) TLb 72) Zhl 61) 63) 80) 125) TZn 127) (RR (RR TJm (RR (RR (RR TMk (RR (RR (RR Twk (RR (RR (RR (RR (RR Tle Tgz 88) TLb 80) Tcdb 117) (RR TZfb TYh 125) 93) TLb 80) 72) TQzb 8) ZXj 102) 12) TEi 128) TJd 94) 48) TCl 81) 110) 48) TJd 94) TCl 81) 51) 12) TEi 128
    have TXAb:= RR (RR (RR Tejb Zyh 16) ZKj 44) TAi 64
    have TYAb:= RR (RR Tke TKb 80) TUdb 88
    have TQCb:= RR TMk (RR TLm (RR (RR (RR (RR Tbl (RR TJm (RR (RR (RR Tbl (RR (RR TMk (RR (RR TJm (RR (RR TMk (RR (RR (RR TLm (RR (RR (RR Tji (RR TPm (RR (RR (RR (RR (RR TOh (RR (RR (RR Twk (RR (RR Tejb TPX 47) (RR Twv Tcdb 117) 79) 72) (RR (RR (RR (RR (RR (RR (RR (RR TRR Tbg 46) Tqf 40) TQc 24) TLg 52) Zyh 16) Tgh 55) TAi 64) ZKj 44) 8) ZKj 44) 108) TAi 64) Tgh 55) TLh 59) Zhl 61) 63) 125) TZn 127) TCl 81) 51) TEi 128) Zyh 16) 12) (RR (RR TIwb (RR (RR (RR TMu Tcdb 117) (RR (RR (RR (RR Thi (RR (RR (RR TMk (RR (RR TLm (RR (RR (RR TPm (RR (RR (RR (RR Tfm (RR TTn (RR (RR (RR (RR Twk (RR (RR Tnl (RR (RR TXAb (RR (RR (RR (RR (RR (RR TDf TXa 10) Tbg 46) TKh 58) (RR (RR Zlk Tio 176) Zwh 16) 170) Tbg 46) Twh 41) 61) TPX 47) 15) TYAb 79) 72) (RR (RR Tbfb (RR (RR Tph Tqf 40) Tkz 184) 140) TQc 24) 8) ZKj 44) Tyeb 95) 108) 91) TAi 64) Tgh 55) TLh 59) 63) TCl 81) TLg 52) 51) TEi 128) 12) (RR (RR (RR (RR (RR ThA (RR (RR (RR (RR Zye u123 123) TWh 125) TCi 128) (RR (RR (RR Tji (RR Thi (RR (RR Ttc (RR u85 Zgc 85) 93) TBc 86) 118) 94) Tcdb 117) TLc 87) 119) 95) TWh 125) TCi 128) (RR (RR TLr TCi 128) (RR (RR (RR (RR Tqg (RR Tfm (RR (RR ThA (RR (RR (RR (RR (RR Tie (RR TMu (RR (RR Tke TUd 95) (RR (RR (RR TMu (RR TLr THc 119) 87) Tee 128) Tbe 95) 88) 87) 94) TSd 95) TCi 128) Tcdb 117) (RR (RR Tpd ZCc 95) Zsh 75) 80) 111) TVd 95) 91) 79) (RR (RR TTw (RR u121 Zoe 121) 125) (RR u101 Zcj 101) 102) 109) TKc 83) (RR (RR Tti (RR TVy Tjf 111) 119) TWh 125) 103) 119) 111) (RR TBn Tcdb 117) 95) 127) ZGd 54) 118) (RR (RR TLm (RR (RR TMk (RR (RR (RR (RR TOh (RR TPm (RR (RR (RR (RR (RR TXAb (RR TPX (RR (RR (RR Twk (RR (RR (RR Tbfb (RR Toh Tkz 184) 140) Tqf 40) TQc 24) 8) TYAb 72) (RR TWn Tcdb 117) 95) 79) 47) TAi 64) Tgh 55) TLh 59) ZKj 44) 63) 108) TWh 127) Zhl 61) TCl 81) 12) TLg 52) 51) TEi 128) 125) Tqd 28) (RR TMk (RR Tbl ZKa 14) 12) 10) 87) TCd 93) 26) TId 86) 94) 48) TCl 81) 12) TEi 128) 14) TuAb 78) (RR (RR (RR Tfm (RR (RR (RR TKzb (RR Twk (RR (RR (RR (RR (RR (RR (RR TPm (RR (RR (RR (RR (RR (RR Zlk (RR TOM (RR Zqm (RR THr Txh 25) 216) 61) 176) TQf 44) TAi 64) Tgh 55) TLh 59) TPX 47) 63) ThA 127) (RR Tqg (RR u101 Zod 101) 109) 111) Tlfb 79) (RR TKm TYb 50) 18) (RR TLm (RR (RR (RR (RR Tnl (RR (RR TPm (RR (RR (RR (RR (RR (RR (RR Zlk (RR Zlm (RR TZB TLn 191) 206) 176) (RR TOm (RR TTn ZKj 108) 126) 44) (RR (RR (RR (RR (RR Tnn (RR (RR ZMm (RR (RR Zrl ZHm 190) ZMe 207) 208) TRh 61) 191) Zic 30) ZVj 46) ZEl 64) THh 58) 62) Tgh 55) TAi 64) TLh 59) Zwh 16) 63) TPX 47) 15) TSd 127) TRd 79) Zxi 31) 51) 95) Tqd 28) 72) 26) TQzb 8) (RR (RR Tig TVe 109) TQe 102) 103) 91) Zpd 46) Zyh 16) 110) 48) 14) TuAb 78) TEi 128) TCl 81) 51) 12
    have TRCb:= RR TVJ (RR TOM Twh 61) 41
    have TWCb:= RR (RR TyR ZUj 46) Tch 54
    have TYCb:= RR (RR (RR (RR (RR (RR Tzfb (RR (RR TCR (RR ZMm (RR ZNm (RR (RR (RR TJS (RR Zsk Tfc 19) 18) TKu 179) TEn 178) 210) 208) 24) Tgh 55) 191) Tyg 49) TFh 58) TZg 54) TJg 52) TLh 59
    have TcDb:= RR (RR (RR Toh Tih 55) TOc 24) TLg 52
    have TdDb:= RR (RR (RR TSy Tag 46) TWa 10) TQf 44
    have TmDb:= RR (RR (RR (RR TDf (RR (RR (RR Tzgb Tax 154) Tyh 49) TAh 25) 41) (RR Zhf (RR Zff (RR (RR (RR (RR Tbs TYb 18) TJh 58) TMt 178) TYq 154) 212) 216) 170) TKh 58) TYb 18
    have TxEb:= RR (RR (RR (RR ZWi TOg 52) Tof 40) (RR u20 ZHg 20) 4) ZOc 35
    have TDEb:= RR TOm TQCb 126
    have TJEb:= RR (RR Zoo u115 115) (RR (RR Zjo (RR (RR (RR (RR (RR (RR (RR (RR Zjo ZQc 36) Tme 34) Tne 35) (RR Zrk Ttt 179) 164) TKg 52) Tgh 55) Tne 35) (RR u1 (RR u37 ZLi 37) 1) 49) 36) TLh 59) 51
    have TVEb:= RR (RR (RR (RR (RR TJE Tof 40) TCa 4) ZOj 44) Zbb 16) Zfk 47
    have TjFb:= RR (RR TTn (RR TjE TTf 100) 108) TEi 128
    have TuGb:= RR (RR (RR (RR (RR (RR (RR (RR (RR TZm (RR (RR (RR (RR (RR (RR (RR ZOn (RR (RR (RR (RR TeS TTwb 64) (RR (RR ZSb (RR ZXl (RR ZXe (RR (RR (RR (RR (RR (RR Tjr (RR TJlb TJv 163) 198) (RR (RR Zmk (RR (RR Zrk (RR u37 Zoj 37) 55) Tef 35) 47) (RR (RR Zrk (RR u37 Zkj 37) 35) (RR u37 Zmj 37) 55) 40) 39) TyW 38) (RR (RR Zlk Zbk 47) TXf 46) 45) Tjo 176) TWo 179) 214) 206) 154) Txh 25) 61) (RR (RR ZQm (RR ZPm (RR (RR (RR (RR (RR (RR Tjr TeY 198) TIz 45) (RR (RR Zmk Zek 47) Tmf 40) 39) TyW 38) Tjo 176) Tdq 140) 214) 216) TQf 44) 191) (RR ZOn (RR TSk Zbb 12) 15) 16) 15) (RR (RR TDz (RR (RR (RR (RR TvR (RR (RR Tmdb TLh 59) (RR (RR Tpd Zxi 95) ZFh 83) 19) 31) ZMm 191) Zum 179) (RR (RR (RR ZSb ZVe 154) ZMe 207) Zii 25) 208) 89) ZRa 75) 79) TYb 18) Tyg 49) TWa 10) TQf 44) TKh 58) 50) Zro 33) Zul 127) TAi 64) TLh 59) Tgh 55) TLg 52) Tqd 28) Tzkb 53
    have TVGb:= RR (RR (RR TNk (RR TUm (RR (RR (RR (RR (RR TRm (RR (RR (RR (RR (RR TQm (RR (RR TOw (RR (RR (RR (RR (RR (RR TOw (RR Zni (RR Tax Tvh 49) 154) 61) TNg 52) TJh 58) TYb 18) TZg 54) Txh 25) 61) (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR Zpl (RR Zpk (RR Zqk (RR (RR ZSb (RR u42 ZDj 42) 10) Tzh 25) 34) 49) 46) Zrm 178) ZXl 154) ZGm 190) THh 58) TYb 18) TNg 52) TZg 54) (RR (RR (RR (RR (RR (RR (RR (RR Zwl (RR (RR Zrk Tyg 49) (RR TmO (RR (RR TdY Tef 39) (RR (RR Zsk (RR u21 ZYh 21) 55) (RR u21 ZXh 21) 19) 23) 47) 35) 31) (RR (RR (RR (RR Tzo ZSk 23) ZRk 39) TRg 53) TiX 17) 55) Tyg 49) TLh 59) TRh 61) TLn 191) TWo 179) Zri 29) 206) (RR (RR (RR (RR (RR TJS (RR Zlf (RR (RR (RR (RR Zni (RR Tmp Txh 61) 25) Zmf 190) TYq 154) TMt 212) 216) 178) TZg 54) THh 58) ZEh 18) Zsi 30) 22) 30) 50) Tqd 28) TLg 52) TSm 53) Trm 33) 51) TRh 61) TYf 45) Teg 38) TMeb 64) 62) 12) (RR (RR TSk Tag 62) (RR TME (RR TXD (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR Zyo (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR TeS (RR (RR Zrk Tvh 49) Tgh 55) 61) TLh 59) Zwm 179) ZPm 191) (RR (RR ZWi Zgm 164) ZOe 213) 214) TKg 52) (RR (RR (RR ZOn (RR TUX (RR (RR (RR ZAm (RR Tpd (RR THfb ZFh 19) 83) 206) ZRa 75) TRd 95) 184) 79) ZNc 39) (RR (RR (RR (RR TKfb (RR TWS (RR (RR Tmh (RR Zmk Tpr 176) 184) (RR (RR Zmk (RR Toh Tpr 184) 176) (RR (RR (RR (RR (RR (RR Tpv Zzm 182) (RR (RR Tmc (RR ZWl ZLl 203) 149) TiX 17) 204) TQg 53) Tuc 22) Zyi 23) TVh 29) 24) 54) 31) 61) Zbb 16) Tgh 55) Zfk 47) 15) 35) TCa 4) Tof 40) TZf 38) TXf 45) 36) Zro 33) TAi 64) Tgh 55) TLg 52) Tag 62) (RR (RR Zyo (RR TZm (RR TSk Tzwb 12) 50) 36) TYCb 62) 50) (RR (RR TLk TPf 36) TQf 12) 44) (RR (RR TuGb Tag 62) Zga 36) 100) (RR Texb (RR (RR (RR (RR TKC Tag 62) Zul 127) (RR (RR (RR (RR Zuh (RR Tpd (RR (RR Tlt TJc 87) Tsa 67) 83) 71) TJb 80) ZRa 75) TRd 95) 79) Zak 111) 78) 47) 51) 91) 12) 48) TjFb 126
    have TjHb:= RR (RR (RR (RR (RR (RR (RR (RR Tko (RR (RR (RR Tpd (RR Tnd (RR Twi (RR (RR (RR TNf Zoi 75) TDh 105) (RR Tjv (RR u101 Zqj 101) 103) 99) 119) 89) 83) (RR (RR (RR (RR (RR Twi Tqu 95) Tcdb 117) (RR Tpd TKc 83) 119) ZBc 95) Tnc 86) 87) TCh 125) 89) Tlmb 81) (RR TFdb (RR Tvi (RR (RR (RR (RR Tcu Tlt 83) TYR 87) TCh 89) Zhh 67) 119) 125) 75) TDi 128) TSd 95) (RR (RR (RR Tnd (RR Tpd (RR (RR Tti TbS 119) TCh 125) 83) 89) (RR TOh Zmd 108) 75) Zud 103) 111) TSd 95) TDi 128
    have ToHb:= RR Tgm TjHb 91
    have TrHb:= RR (RR (RR TVm ToHb 127) (RR (RR (RR Tdrb (RR TME TjHb 91) 127) TjFb 126) TVGb 63) 48) TVGb 63
    have TDHb:= RR TYdb Tlmb 81
    have TEHb:= RR TZdb Tlmb 81
    have TJHb:= RR TCfb (RR TKvb Tdo 176) 191
    have TcIb:= RR (RR TRCb Zbb 16) Zfk 47
    have TfIb:= RR TcDb (RR (RR (RR Tkc Tzp 148) Tcc 19) TOc 24) 184
    have TrIb:= RR (RR (RR (RR (RR (RR Tgdb (RR (RR Zkk (RR (RR Tmh (RR (RR TqX Zbk 45) Tve 38) 54) (RR Toh (RR Tmh Tuc 54) 24) 22) 47) TKvb 39) 34) ZBm 184) Zmm 176) ZZe 164) TAi 64) Tof 40
    have TZIb:= RR (RR TEz (RR TEHb TZc 93) 89) TRd 95
    have TaJb:= RR TZIb Zhc 94
    have ThJb:= RR (RR (RR Tdn (RR Tpl (RR (RR ZZm u115 115) (RR TSy (RR Tim TaJb 91) 30) 72) 79) 62) TWa 10) Tqd 28
    have TPJb:= RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR ThJb (RR (RR (RR (RR (RR (RR (RR (RR ThJb (RR (RR (RR ZOn (RR Zcn (RR TrIb (RR (RR (RR (RR (RR TDf (RR ZRb TAh 25) 41) Tho 170) TIo 154) TKh 58) (RR Tlm TaJb 91) 30) 208) 72) 79) Tzwb 50) Tgh 55) 51) Tixb 8) TVEb 15) TWa 10) TAi 64) Tqd 28) (RR (RR TIxb (RR TyR (RR TSy (RR (RR (RR TGfb Zri 29) Zbk 45) TJHb 39) 30) 54) 47) TRh 61) 62) TfIb 23) 51) (RR (RR (RR (RR (RR (RR (RR (RR (RR Znk Tof 40) ZOj 44) TAi 64) (RR Zqm (RR ZTa Tdq 140) 216) 176) (RR (RR (RR (RR (RR (RR (RR (RR (RR TWm (RR (RR (RR TrIb (RR (RR (RR TBo (RR TDf (RR (RR (RR (RR (RR Twr (RR (RR (RR (RR (RR (RR (RR Zwl (RR Tmh TXo 184) 191) Tgh 55) TLh 59) (RR (RR ZRb (RR ZSb (RR (RR (RR (RR Zui u32 32) (RR Zam (RR (RR (RR Tmc ZUl 149) ZIl 199) TiX 17) 200) 158) (RR u21 ZSh 21) 22) (RR u21 Zpi 21) 29) 18) 30) Tzkb 53) 31) TqX 54) (RR u20 ZCh 20) 22) TJHb 39) 18) Tuf 45) Twh 61) TAh 25) Tve 38) 41) 34) Tho 170) TIo 154) 208) TfIb 23) Tgh 55) 51) Zqe 62) TAgb 52) TKh 58) TJEb 33) Tof 40) Tzwb 50) TAi 64) Zyh 14) 16) TCa 4) Tqd 28) TWa 10) ZKj 44) 126) Tixb 8) TVEb 15) TCa 4) Tqd 28) TWa 10) TAgb 52) TKh 58) TAi 64) TJEb 33) Tof 40) ZKj 44
    have TzLb:= RR (RR (RR (RR (RR (RR (RR (RR TPk (RR (RR (RR (RR TSk (RR TIxb (RR (RR TSC (RR (RR TPk (RR (RR TIxb (RR (RR TEk (RR (RR (RR TDk (RR TIk (RR (RR (RR (RR Zuh (RR (RR TNf (RR (RR (RR Zac u92 92) (RR (RR Tlt Tsa 67) (RR Tnd ZCi 95) 87) 83) TDh 89) 105) TKhb 99) 71) TJb 80) (RR TEk ZRa 79) 75) Tuzb 95) 91) 78) (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR Tbr TXa 10) Zic 30) THh 58) Tfg 46) (RR (RR (RR (RR (RR (RR Zrl (RR Tsv Tlq 170) 190) TAh 41) Txh 61) TGh 58) Tfg 46) TXa 10) 25) Zic 30) (RR (RR (RR (RR ZTb (RR (RR (RR Zrl Ter 190) TAh 41) Txh 61) 25) Twq 154) TGh 58) (RR (RR (RR (RR (RR (RR TDf (RR Zkm (RR (RR (RR Zrl Tyi 64) ZIm 190) ZMl 210) 209) 170) Tfg 46) TRh 61) TGh 58) (RR (RR (RR Zsk Tyh 49) Zum 179) (RR u20 ZJh 20) 19) 41) (RR (RR (RR (RR (RR (RR TDf Tag 46) TGh 58) (RR Zrl Twh 61) 41) TGn 190) Tho 170) Tag 46) 208) 18) 28) Zic 30) TKh 58) TAi 64) Tgh 55) TLh 59) 14) Zak 111) 79) Zfk 15) 47) Tof 40) 51) (RR Tglb (RR (RR TxEb (RR (RR Zuk Ttt 179) Tdc 19) 164) ZOc 35) 3) 10) 198) TWCb 38) 47) 62) (RR (RR (RR (RR (RR (RR (RR (RR TPk (RR (RR (RR (RR (RR (RR (RR Znk (RR TSo (RR TRCb (RR (RR (RR Zom (RR (RR (RR TUX Tor 184) Zbk 45) Zdk 39) 212) Tve 38) Twe 50) 47) 34) 176) TAi 64) Tof 40) (RR TGgb TEi 128) 16) Zqe 62) TLh 59) Tgh 55) 51) TJEb 33) Tof 40) TKh 58) TAgb 52) (RR Tayb (RR TPk (RR (RR (RR (RR (RR (RR (RR Tayb (RR (RR (RR (RR (RR (RR Znk (RR TRR (RR Zlm (RR Znm (RR (RR (RR Tpk TQc 8) (RR (RR (RR (RR (RR (RR u96 ZFc 96) (RR (RR (RR (RR (RR (RR (RR Tmc ZTl 149) TiX 17) TOc 23) TPc 22) (RR Zwl TVh 61) 29) Zxi 31) Tglb 198) 95) TxEb 3) TLb 80) Tqp 164) TLn 191) 72) Zci 88) 210) 206) 24) 176) TAi 64) Tof 40) TQk 53) Tgh 55) TLh 59) 78) TGgb 16) TJd 94) TEi 128) TAgb 52) TJEb 33) Tof 40) 51) 78) 10) TPJb 12) ZKj 44) 126) TLh 59) Tgh 55) 51) TQk 53) TPJb 12) TJEb 33) Tof 40) TAgb 52) TKh 58) ZKj 44
    have TfNb:= RR (RR TPh TPg 116) (RR (RR (RR (RR Tan (RR Zzo (RR TTk Tzwb 12) 36) 50) (RR (RR (RR Zto u112 112) (RR TNk (RR TQm Tzwb 50) 12) 36) (RR (RR (RR (RR (RR (RR TLk (RR (RR (RR TEm (RR (RR (RR (RR (RR (RR (RR ZWm (RR ZJn (RR (RR (RR Zyo (RR TdDb (RR (RR (RR (RR (RR TIxb (RR (RR TyR (RR (RR (RR TdY (RR TcDb (RR TfIb (RR ZBm (RR (RR (RR (RR (RR TBo (RR (RR TBf (RR (RR TKx TiX 17) (RR u1 (RR u37 ZIc 37) 1) 33) 41) TVa 2) 10) (RR (RR (RR (RR (RR ZRi (RR TPe (RR Zbm (RR Zcf ZLe 198) 197) 165) 162) Tch 38) TZg 50) TQg 53) Tme 33) 34) Tho 170) Tza 2) Txa 3) 208) 4) 184) 23) Zbk 45) Zdk 39) 54) TWCb 38) 47) TAi 64) (RR (RR (RR (RR TEm (RR (RR TIfb (RR (RR Tem (RR TEz (RR (RR (RR (RR Zuh (RR TNf TKhb 99) 71) TDh 105) ZRa 75) TRd 95) 89) 91) Zak 111) 47) TLh 59) 51) (RR (RR Tzfb (RR ZMm (RR ZNm (RR (RR (RR TDf (RR (RR (RR TdY (RR (RR (RR Zsk Tcc 19) Tih 55) TLg 52) 23) Tuf 45) Tyh 49) 41) TKu 179) Tho 170) 210) 208) 191) Zjk 47) 16) Tnf 38) Tmf 39) 40) Zsi 22) Zri 29) 30) 62) (RR (RR (RR (RR TLk (RR (RR TEm (RR (RR (RR (RR (RR ZJn (RR (RR (RR ZWm (RR (RR Tem (RR Tlfb Tlmb 81) 91) TEi 128) 72) Tixb 8) Tqd 28) 79) TcIb 15) TWa 10) Tgh 55) TLh 59) 51) TKh 58) 12) TAi 64) ZKj 44) TzLb 36) 126) TKb 80) 79) 72) TcIb 15) Tixb 8) TLh 59) Tgh 55) Tqd 28) TWa 10) 51) Zwo 53) Zjo 33) 12) TzLb 36) TAi 64) TAgb 52) TKh 58) ZKj 44) 48) 63) TrHb 46) (RR (RR Tem TjHb 91) (RR (RR TIk (RR (RR Thm TjHb 91) Tzwb 50) 12) TjHb 91) 36) 127) 108
    have TGNb:= RR (RR TPk (RR Ten (RR (RR (RR (RR Tdn (RR (RR TWm (RR (RR (RR (RR TRwb TWa 10) TZg 54) TNg 52) TYb 18) 50) TRh 61) 62) TTn 126) TAi 64) Tqd 28) 63) 12) TTf 108
    have THNb:= RR TZm TTn 126
    have TpOb:= RR (RR (RR Ztg TTn 126) (RR (RR (RR THNb (RR (RR TGNb (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR TmDb (RR (RR (RR (RR (RR (RR (RR THX Tyg 49) TYb 18) TJg 52) (RR (RR (RR (RR ZSb (RR ZXe (RR (RR TEf Zgf 170) ZOe 213) 214) 154) TKh 58) (RR TJfb Tzh 49) 25) TAh 41) 25) TYb 18) TJg 52) (RR (RR (RR (RR (RR Tzu (RR (RR (RR (RR TDf (RR ZSb (RR Zgf (RR ZXe ZOe 214) 213) 154) 170) TYb 18) (RR (RR (RR (RR (RR (RR Tmc (RR Taa (RR ZTl Tup 198) 129) 149) Tdc 3) Tcc 23) TiX 17) (RR u57 Zki 57) 9) (RR u57 Zji 57) 29) 25) (RR (RR (RR (RR (RR (RR (RR TJf (RR Zrk ZMc 35) 99) Tyh 49) Zzj 105) Tuh 59) (RR TeS Zak 47) 111) Twh 61) Tgh 55) 41) 19) (RR u42 ZQi 42) 2) (RR u56 ZJk 56) 22) ZMm 191) Zum 179) 34) 54) (RR (RR (RR (RR Tzgb (RR TDf TAh 41) 25) Tho 170) TIo 154) TKh 58) 208) TQf 44) Tcm 33) Tzkb 53) TLg 52) Tqd 28) TLh 59) Tgh 55) TJh 58) (RR (RR (RR (RR TSk (RR Ztg (RR Tlm (RR (RR (RR (RR (RR (RR ZOn TcIb 15) TEz 79) Tgh 55) TLh 59) TQf 44) TWa 10) 91) 63) 12) TTwb 64) (RR TuGb (RR (RR (RR TKC (RR TKf ZRa 75) 79) Zak 111) TDh 105) 47) 89) TTn 126) 91) Zga 36) 51) TJh 58) 50) TTf 108) TWa 10) 63) TTf 108
    have TrOb:= RR (RR TRwb TZg 54) TYb 18
    have TaPb:= RR (RR TGNb (RR (RR (RR (RR (RR (RR TTk (RR (RR TSk (RR TOk TNxb 50) 62) TTn 126) 63) TJk 33) Zga 36) TTf 108) Tzkb 53) (RR (RR TGNb (RR (RR (RR TpOb (RR (RR (RR (RR Tan (RR TmDb TZg 54) 50) TQf 44) TWa 10) (RR TpOb (RR (RR (RR TGNb (RR (RR (RR (RR (RR (RR Thm TNxb 50) Tcm 33) Tzkb 53) (RR (RR (RR TdDb (RR (RR (RR (RR (RR (RR TOk (RR TWm (RR Tol (RR (RR (RR (RR (RR TRCb TAi 64) Zfk 47) TLh 59) Tgh 55) Zbb 16) 15) 51) 12) (RR TOk TWa 12) 10) TKh 58) (RR (RR Txk TZIb 72) Zhc 94) 79) Tixb 8) TrOb 50) 30) TQf 44) TWa 10) 91) TRh 61) TLg 52) 51) Zga 36) Tqd 28) 62) 63) 62) Tqd 28) TLg 52) 51) (RR TTwb TTn 126) 64) 12) 51) TTf 108
    have TFPb:= RR TfNb (RR (RR (RR TfNb (RR (RR (RR TNk (RR (RR (RR (RR (RR TUm TTn 126) TTf 108) TaPb 48) (RR TVm (RR (RR TRm (RR (RR (RR (RR (RR TQm TrOb 50) Tqd 28) TLg 52) TWa 10) TRh 61) 51) Tyi 64) 63) 62) TaPb 48) 12) TaPb 48) TrHb 46) 100) (RR (RR TIk TjHb 91) (RR ToHb (RR (RR (RR Tlm (RR Thm (RR (RR (RR (RR (RR TmDb TQf 44) (RR TIk TWa 12) 10) TZg 54) TNg 52) Tqd 28) 50) 62) (RR TWJ TCi 128) 126) TjHb 91) 48) 12) 127) TrHb 46) 100
    have TzQb:= RR (RR TMk (RR (RR TDEb TFPb 107) (RR (RR (RR (RR TJm (RR (RR Tbl TFPb 107) (RR (RR (RR TOm (RR (RR (RR (RR (RR TOm (RR TMk (RR TdDb Tqd 28) 12) 62) TQCb 126) TFPb 107) TBi 64) Zic 30) 62) TQCb 126) TFPb 107) 14) 48) TFPb 107) (RR (RR TJm (RR TLm (RR (RR (RR (RR (RR (RR (RR TdDb (RR Twk (RR (RR (RR (RR TPm (RR (RR (RR (RR Tfm (RR Tnl (RR (RR TEHb (RR (RR (RR (RR (RR (RR (RR TIdb (RR Tnd TZc 89) 93) (RR (RR TIdb ZBi 93) ZCi 87) 95) Tlmb 81) (RR TDR Zfh 67) 75) TZc 89) Tqc 87) Tpc 86) 93) TRd 95) 79) 91) TcIb 15) Tgh 55) TLh 59) 63) (RR (RR (RR (RR Tie (RR Tle (RR TBn TSc 86) 88) 95) Tcdb 117) TDi 128) Tlmb 81) 127) TLb 80) Zhc 94) 72) 30) Tixb 8) Tqd 28) Tag 46) TWa 10) TQf 44) TBi 64) 51) 48) TFPb 107) 78) THh 58) 62) 12) TFPb 107
    have TCQb:= RR (RR TBvb TEd 90) TzQb 26
    have TDQb:= RR TTxb TzQb 26
    have TFQb:= RR (RR TBvb TVq 90) TzQb 26
    have TGQb:= RR (RR TBvb TVs 90) TzQb 26
    have TKQb:= RR (RR TBvb (RR (RR Tcu (RR TEu Tua 75) 83) TWc 89) 90) TzQb 26
    have TLQb:= RR (RR (RR (RR Tmd Tyeb 95) TTxb 89) Tlmb 81) TzQb 26
    have TMQb:= RR (RR (RR TBvb (RR (RR Thd (RR Tid (RR (RR (RR TJS (RR Ztl Tct 190) 178) Zob 18) Zhc 30) 82) 94) TZg 54) 90) TFh 58) TzQb 26
    have TNQb:= RR (RR TBvb TFz 90) TzQb 26
    have TOQb:= RR (RR (RR TBvb Tmn 90) TQwb 75) TzQb 26
    have TPQb:= RR (RR (RR TVm (RR (RR (RR (RR TRm (RR (RR (RR TOh (RR TPh (RR (RR (RR TUm TEi 126) (RR (RR TQm (RR (RR (RR TYCb (RR (RR (RR (RR Tkwb (RR Tiwb (RR (RR (RR (RR (RR Tnh (RR ZBm (RR TbB TEn 178) 208) 184) TJg 52) (RR (RR Zyd (RR Tmh (RR ZBm TEn 208) 184) 178) (RR (RR Zyd (RR (RR (RR u57 Zbl 57) ZFm 185) TMt 212) 178) (RR (RR (RR (RR (RR (RR TdY TYf 45) Teg 38) (RR u21 Zqi 21) 29) Tcf 39) TOc 23) TPc 22) 25) 40) 24) (RR u42 ZBj 42) 41) (RR u42 ZCj 42) 34) 30) 46) TMfb 190) Tyg 49) TZg 54) 47) TRh 61) TGh 58) 50) ZAd 52) 62) ZCl 64) 116) 128) TLh 59) Tgh 55) 51) Trm 33) TSm 53) ZKj 108) 63) (RR TER ZKj 108) 127) TQf 48
    have TfRb:= RR (RR (RR TOk (RR TPk (RR TIk (RR (RR TOQb (RR TGQb (RR (RR TSk (RR TIwb TzQb 26) 126) Tsyb 62) 94) 66) Tuzb 95) 91) 51) 50) TJk 33) Tzkb 53
    have TVSb:= RR (RR (RR TDEb (RR TLm (RR TKm (RR (RR TJm Tsyb 48) TMm 53) 50) 51) 62) Tpm 33) (RR (RR TQm (RR TRm (RR (RR (RR (RR TUm (RR (RR (RR (RR (RR Tiwb (RR (RR Tgm (RR (RR TFQb (RR TOQb (RR (RR (RR TJS (RR TNfb (RR ZLm (RR Zrm ZNl 206) 205) 191) 178) Zxi 31) Zob 18) 95) 82) TGQb 66) 91) Zhc 94) 30) TMfb 190) TZg 54) TFh 58) TMeb 64) 62) TjFb 126) Tgh 55) TLh 59) 51) 50) (RR (RR TfRb (RR (RR (RR Tdn (RR TWm (RR Tim (RR (RR (RR (RR (RR Tpl (RR (RR (RR (RR TJn TPQb 44) Zfk 47) Zbb 16) TXD 46) 15) TNQb 79) TZg 54) TFh 58) TRh 61) 91) 50) 62) (RR (RR TfRb (RR (RR (RR (RR (RR (RR (RR (RR TfRb (RR Thm (RR (RR Tol (RR (RR (RR (RR (RR TZm (RR THNb (RR Txr (RR TPg TTf 100) 116) 108) 126) TIfb 62) TPQb 44) Zfk 47) Zbb 16) 15) TNQb 79) 91) 12) TLh 59) Tgh 55) (RR (RR (RR (RR Tlm Tsyb 62) Tcm 33) Tzkb 53) (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR TFQb (RR (RR TOQb (RR (RR (RR (RR TBvb (RR Tod TWc 89) 90) TzQb 26) (RR (RR (RR Tzu (RR (RR (RR (RR (RR (RR Zsk (RR TZB TJt 191) 179) TLh 59) TJg 52) Tgh 55) Tyg 49) (RR Zum (RR TKC (RR TIA TBi 64) 62) 208) 47) 179) ZFh 19) Zxi 31) 83) Zob 18) 95) TQwb 75) 82) TGQb 66) Zul 127) TAi 64) TLh 59) Tgh 55) TNQb 79) (RR (RR (RR (RR (RR TLQb (RR (RR Tzu (RR (RR Zwm (RR Zsf (RR ZOn (RR (RR (RR Zlk Zfk 47) Zwh 16) Tjo 176) 15) 14) 214) TBw 62) 179) ZFh 19) 83) Texb 46) TCQb 86) (RR TFxb TzQb 26) 78) Zhc 30) 94) TPQb 44) TNQb 79) 91) 50) Tgh 55) TLg 52) TLh 59) TAi 64) 12) TjFb 126) 51) TjFb 126) 12) TAi 64) 48) 107
    have TZSb:= RR TjE TWJ 100
    exact Cert003456.empty f (RR (RR (RR (RR TTk TVSb 63) (RR TIk (RR (RR (RR TYkb (RR (RR TOh (RR Tcu (RR Tlt (RR (RR Tpu (RR TDHb (RR (RR (RR (RR (RR (RR (RR TBvb Tid 90) TzQb 26) (RR Tov (RR (RR TBvb (RR Tid (RR Thd (RR u85 ZUh 85) 94) 82) 90) TzQb 26) 86) 82) TZkb 74) (RR (RR Tmb (RR u65 Zxg 65) 67) (RR u65 Zyg 65) 73) 66) Zsh 79) Zmd 107) 111) 80) Tnc 86) 87) 83) 108) TKQb 67) 75) TDQb 89) TDi 128) 91) 127) (RR (RR (RR Tan (RR Tmm (RR Ten (RR TVm (RR TPm (RR (RR (RR (RR TZSb (RR (RR Zwf (RR (RR Tbo (RR (RR (RR (RR (RR TMQb (RR Zzo (RR (RR (RR (RR TJn (RR TVJ Twh 41) 61) (RR (RR (RR (RR Tsw (RR (RR (RR Tzdb (RR Tod (RR Tlt Tnc 87) 83) 86) ZQa 75) Tad 89) 73) (RR TGQb (RR (RR (RR (RR (RR (RR (RR (RR TBvb (RR TUr Tcdb 117) 90) (RR (RR (RR (RR TBvb (RR (RR Tid TRb 82) TTb 89) 90) Tbb 74) Tda 66) Tia 73) 81) TFxb 78) TzQb 26) (RR (RR (RR TTR (RR TLQb (RR (RR (RR (RR Zof ZSg 72) Tqf 8) ZZc 104) TJc 71) 83) 40) Tfe 80) Tee 88) 87) TCQb 86) Zhc 30) (RR u65 ZBg 65) 70) 94) 66) TwK 67) Zak 111) 47) TTf 108) ZIa 10) 100) 74) TZg 54) Tnyb 36) Zbb 16) Tdrb 46) 62) ZCl 64) 15) TjFb 126) 128) TEz 79) TDQb 89) TIh 58) 107) 48) 51) 91) 50) TPQb 44) TVSb 63) 12) (RR (RR (RR TDEb (RR TJm (RR TKm (RR TLm (RR Tfm (RR (RR (RR (RR TYkb (RR (RR TMQb (RR Tcu (RR TZkb (RR Tlt (RR (RR Tpu (RR TDHb Zsh 111) 80) Tnc 86) 87) 79) 83) 74) TKQb 67) 75) TDQb 89) TBi 64) Tag 46) 91) 51) 50) 48) 62) TZSb 107) TDi 128) 127)
  · intro h20 h27 h42 h43 h44 h58 h62 h76 h92 h96 h112 h115 h123 h124 h127
    have u20:= posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
    have u27:= negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
    have u42:= posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
    have u43:= posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
    have u44:= negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
    have u58:= negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
    have u62:= posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
    have u76:= negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
    have u92:= negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
    have u96:= posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
    have u112:= negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
    have u115:= negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
    have u123:= negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
    have u124:= posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
    have u127:= posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
    have u1:= Zaa
    have u65:= Zba
    have u84:= (RR u20 Zda 20)
    have u21:= Zea
    have u85:= Zfa
    have u37:= Zha
    have u101:= Zia
    have u106:= (RR u42 Zvg 42)
    have u107:= (RR u43 ZRo 43)
    have u57:= Zja
    have u121:= Zka
    have u126:= (RR u62 Zqe 62)
    have u128:= (RR u96 (RR u124 (RR u127 ZFe 127) 124) 96)
    have u5:= Zla
    have u69:= Zma
    have u41:= (RR u57 (RR u43 (RR u42 ZSo 42) 43) 57)
    have Taa:= RR (RR u1 Zna 1) u5 5
    have Tda:= RR u65 Zoa 65
    have Tfa:= RR u65 Zra 65
    have Tha:= RR u65 Zta 65
    have Tja:= RR (RR u65 Zva 65) u69 69
    have Tka:= RR u1 Zwa 1
    have Tqa:= RR u65 ZAa 65
    have Tsa:= RR u20 ZJg 20
    have Tta:= RR u20 Zca 20
    have Tya:= RR ZEa u69 69
    have TAa:= RR u65 ZHa 65
    have TDa:= RR u42 ZXg 42
    have TFa:= RR u42 ZLa 42
    have THa:= RR u42 ZNa 42
    have TIa:= RR u42 ZYg 42
    have TJa:= RR u42 ZZg 42
    have TMa:= RR u43 ZXo 43
    have TNa:= RR u43 ZYo 43
    have TOa:= RR u43 ZZo 43
    have TPa:= RR (RR Zjh u76 76) u107 107
    have TRa:= RR Zkh u44 44
    have TSa:= RR Zlh u44 44
    have TTa:= RR Zmh u44 44
    have TUa:= RR ZTa u44 44
    have Tmb:= RR u96 Zcb 96
    have Tnb:= RR u96 Zdb 96
    have Tob:= RR u96 Zeb 96
    have Ttb:= RR u65 (RR u85 Zkb 85) 65
    have Tub:= RR u65 (RR u85 Zlb 85) 65
    have Tvb:= RR u65 (RR u85 Zmb 85) 65
    have Txb:= RR u20 ZCh 20
    have Tyb:= RR u20 Zhp 20
    have Tzb:= RR u20 Zpb 20
    have TAb:= RR Zqb u84 84
    have TDb:= RR u20 ZGh 20
    have TMb:= RR (RR u21 ZOh 21) u5 5
    have TNb:= RR u85 Ztb 85
    have TPb:= RR (RR u85 Zxb 85) u69 69
    have TRb:= RR u85 Zlp 85
    have TSb:= RR u85 ZUh 85
    have TTb:= RR u85 ZBb 85
    have TVb:= RR u21 Zmp 21
    have TXb:= RR u85 ZEb 85
    have TZb:= RR u85 Zai 85
    have Tcc:= RR u85 ZHb 85
    have Tdc:= RR u85 ZIb 85
    have Thc:= RR u20 Zfi 20
    have Tic:= RR u96 Zgi 96
    have Tjc:= RR u96 ZJb 96
    have Tkc:= RR u96 Zhi 96
    have Tlc:= RR u96 ZKb 96
    have Tmc:= RR u96 ZLb 96
    have Toc:= RR u57 Zji 57
    have Tpc:= RR u57 Zki 57
    have Tqc:= RR u121 ZMb 121
    have Tsc:= RR u121 ZOb 121
    have Ttc:= RR u121 ZPb 121
    have Tyc:= RR ZRb u58 58
    have Tzc:= RR ZSb u58 58
    have TAc:= RR ZTb u58 58
    have TBc:= RR ZUb u58 58
    have TCc:= RR ZWb u92 92
    have TDc:= RR ZXb u92 92
    have TEc:= RR ZYb u92 92
    have TGc:= RR (RR Zbc u92 92) u123 123
    have THc:= RR (RR Zcc u92 92) u123 123
    have TIc:= RR (RR Zec u92 92) u123 123
    have TJc:= RR u20 Zfc 20
    have TKc:= RR u85 Zgc 85
    have TPc:= RR u62 Zri 62
    have TRc:= RR u62 Zic 62
    have TUc:= RR u96 Zmc 96
    have TVc:= RR u96 Znc 96
    have TWc:= RR u96 Zpc 96
    have TZc:= RR u96 Ztc 96
    have Tbd:= RR u127 (RR u96 Zuc 96) 127
    have Tcd:= RR u96 Zvc 96
    have Tdd:= RR u96 Zwc 96
    have Ted:= RR u127 (RR u96 Zxc 96) 127
    have Thd:= RR u127 (RR u96 Zzc 96) 127
    have Tid:= RR (RR (RR u96 ZDc 96) u92 92) u128 128
    have Tjd:= RR (RR (RR u96 ZEc 96) u92 92) u128 128
    have Tkd:= RR (RR (RR u96 ZGc 96) u92 92) u128 128
    have Tld:= RR (RR (RR u96 ZHc 96) u92 92) u128 128
    have Tmd:= RR u1 (RR u37 ZJi 37) 1
    have Tod:= RR u42 ZLc 42
    have Trd:= RR u43 Zyp 43
    have Ttd:= RR u43 ZAp 43
    have Tvd:= RR ZRc u44 44
    have Twd:= RR ZWi u44 44
    have Txd:= RR (RR u37 ZTc 37) u5 5
    have Tyd:= RR (RR u101 ZUc 101) u69 69
    have TBd:= RR u101 ZYc 101
    have TNd:= RR (RR (RR (RR u42 Zgd 42) u41 41) u44 44) u58 58
    have TOd:= RR (RR (RR (RR u42 Zid 42) u41 41) u44 44) u58 58
    have TPd:= RR (RR (RR (RR u42 Zjd 42) u41 41) u44 44) u58 58
    have TQd:= RR (RR (RR u43 ZHp 43) u44 44) u41 41
    have TRd:= RR (RR (RR u43 ZIp 43) u44 44) u41 41
    have TSd:= RR (RR (RR u43 ZJp 43) u44 44) u41 41
    have TTd:= RR (RR (RR u43 ZKp 43) u44 44) u41 41
    have TUd:= RR (RR (RR (RR ZLp u107 107) u106 106) u112 112) u76 76
    have TYd:= RR u42 ZRj 42
    have TZd:= RR u62 (RR u42 ZSj 42) 62
    have Tae:= RR u62 (RR u42 Zqd 42) 62
    have Tbe:= RR u42 Zrd 42
    have Tce:= RR u62 (RR u42 ZWj 42) 62
    have Tde:= RR u62 (RR u42 Zsd 42) 62
    have Tfe:= RR u43 ZPp 43
    have Tge:= RR u43 ZQp 43
    have The:= RR u43 ZRp 43
    have Tje:= RR u127 Zwd 127
    have Tle:= RR Zkk u44 44
    have Tme:= RR ZTp u44 44
    have Tne:= RR Zlk u44 44
    have Toe:= RR Zmk u44 44
    have Tpe:= RR Znk u44 44
    have Tqe:= RR u57 Zxd 57
    have Tre:= RR Zpk u58 58
    have Tse:= RR Zzd u58 58
    have TBe:= RR u20 Zxk 20
    have TCe:= RR u20 ZUp 20
    have TEe:= RR u20 ZCd 20
    have TGe:= RR u124 ZVp 124
    have THe:= RR u124 ZWp 124
    have TIe:= RR u124 ZXp 124
    have TKe:= RR u21 (RR u37 ZBk 37) 21
    have TNe:= RR u85 (RR u101 ZEd 101) 85
    have TOe:= RR u85 (RR u101 ZFd 101) 85
    have TPe:= RR u62 ZHk 62
    have TQe:= RR u62 ZKk 62
    have TRe:= RR u62 ZLk 62
    have TXe:= RR u127 ZJd 127
    have TYe:= RR u127 ZKd 127
    have Tif:= RR Zeq u128 128
    have Tjf:= RR Zfq u128 128
    have Tkf:= RR u57 ZYk 57
    have Tlf:= RR u57 Zgq 57
    have Tmf:= RR u57 ZTd 57
    have Tnf:= RR u57 Zal 57
    have Tof:= RR u57 ZWd 57
    have Tpf:= RR u121 ZYd 121
    have Tqf:= RR u121 ZZd 121
    have Trf:= RR u121 Zbe 121
    have Tsf:= RR u124 (RR u121 Zhq 121) 124
    have Ttf:= RR u124 (RR u121 Zje 121) 124
    have Tuf:= RR u43 (RR u57 Ziq 57) 43
    have Tvf:= RR (RR (RR (RR u124 Zle 124) u123 123) u128 128) u92 92
    have Twf:= RR (RR (RR (RR u124 Zme 124) u123 123) u128 128) u92 92
    have Txf:= RR (RR (RR (RR u124 Zjq 124) u123 123) u128 128) u92 92
    have Tzf:= RR u57 (RR u62 Zjl 62) 57
    have TAf:= RR u57 (RR u62 Zkl 62) 57
    have TCf:= RR (RR u62 Zpl 62) u58 58
    have TDf:= RR (RR u62 Zrl 62) u58 58
    have TEf:= RR (RR u62 Ztl 62) u58 58
    have TFf:= RR (RR (RR u127 Zze 127) u128 128) u123 123
    have TGf:= RR (RR (RR u127 ZAe 127) u128 128) u123 123
    have THf:= RR (RR (RR u127 ZBe 127) u128 128) u123 123
    have TIf:= RR u62 ZGl 62
    have TYg:= RR ZRm u76 76
    have Tch:= RR Znf u27 27
    have Teh:= RR ZAq u112 112
    have Tfh:= RR ZZm u115 115
    have Thh:= RR Zdn u76 76
    have Tih:= RR Zen u76 76
    have Tjh:= RR Zfn u76 76
    have Tlh:= RR Zhn u76 76
    have Tmh:= RR (RR Zin u76 76) u27 27
    have Tnh:= RR Zjn u76 76
    have Toh:= RR Zln u76 76
    have Tph:= RR (RR Znn u76 76) u112 112
    have Trh:= RR (RR Zpn u76 76) u115 115
    have Tsh:= RR Zqn u76 76
    have Tth:= RR ZCq u76 76
    have Txh:= RR Zpf u27 27
    have Tzh:= RR Zqf u112 112
    have TBh:= RR ZCn u115 115
    have TEh:= RR Zuf u27 27
    have TGh:= RR ZDq u112 112
    have TIh:= RR ZLn u115 115
    have TRh:= RR ZTn u112 112
    have TSh:= RR ZUn u115 115
    have TWh:= RR ZOf u27 27
    have Tai:= RR Zao u112 112
    have Tci:= RR Zco u115 115
    have Thi:= RR Zgo u27 27
    have Tii:= RR (RR ZUf u27 27) u112 112
    have Tji:= RR ZVf u27 27
    have Tki:= RR (RR ZWf u27 27) u115 115
    have Tmi:= RR ZYf u27 27
    have Toi:= RR Zno u112 112
    have Tqi:= RR Zoo u115 115
    have Tui:= RR Zhg u112 112
    have Tvi:= RR (RR Zig u112 112) u115 115
    have Twi:= RR ZHo u112 112
    have Txi:= RR Zjg u112 112
    have Tyi:= RR ZJo u115 115
    have TAi:= RR ZIq u115 115
    have THi:= RR (RR TPb (RR u127 (RR u96 Zyc 96) 127) 87) Tbd 93
    have TIi:= RR Zif ZMe 207
    have TJi:= RR Zuq ZNl 205
    have TKi:= RR ZHm ZMe 207
    have TLi:= RR Zmm TKi 208
    have TMi:= RR ZOl TJi 206
    have TTi:= RR (RR TPb (RR u96 ZAi 96) 87) (RR u96 Zzi 96) 93
    have TYi:= RR Zuq (RR Ztq ZNl 206) 205
    have Taj:= RR TGf Thd 95
    have Tcj:= RR Zyq (RR Zwq ZNe 212) 211
    have Tdj:= RR THc Tdd 95
    have Tej:= RR Zef ZMe 207
    have Tfj:= RR Zmm Tej 208
    have Tnj:= RR Tvf Ttf 122
    have Tvj:= RR ZVe ZMe 207
    have TAj:= RR Tse (RR TPd (RR Zjf (RR Zff ZNe 212) 211) 170) 178
    have TDj:= RR Zgf ZOe 213
    have TEj:= RR Ztm ZNl 205
    have TLj:= RR Twd (RR Znm (RR Zfm ZMl 209) 210) 164
    have TNj:= RR ZKe ZLe 197
    have TTj:= RR TDf TLi 190
    have Tak:= RR (RR TOd TIa 10) Tbe 46
    have Tik:= RR Tne TTj 176
    have Tmk:= RR ZSe ZPe 215
    have Tqk:= RR (RR Tld (RR Tkd (RR TTi TWc 86) 95) 94) Tmb 80
    have Tvk:= RR (RR TOd Zgf 170) ZOe 213
    have Twk:= RR ZXe Tvk 214
    have Txk:= RR ZJm Tvk 214
    have Tyk:= RR TDf Txk 190
    have Tzk:= RR (RR TOd THa 10) Tae 46
    have TFk:= RR (RR Tid TXb 88) (RR u85 ZFb 85) 95
    have TKk:= RR TNd Tae 46
    have TLk:= RR TCc Tqc 89
    have TNk:= RR (RR TOd Zef 170) ZMe 207
    have TRk:= RR ZYe ZPe 215
    have TSk:= RR TMb (RR Taa (RR ZTl TNj 198) 129) 149
    have TTk:= RR Tyc Twk 154
    have TZk:= RR Txd Zcf 165
    have Tbl:= RR ZDm ZNe 211
    have Tcl:= RR Zom Tbl 212
    have Thl:= RR ZVe (RR ZRe ZMe 208) 207
    have Tkl:= RR Tzc THa 10
    have Tll:= RR Zaf ZNe 211
    have Tql:= RR ZRe Tej 208
    have Tsl:= RR (RR Taa Zkq 129) ZJe 193
    have Tul:= RR ZQl (RR ZSl ZNe 211) 212
    have TAl:= RR (RR TPb (RR u121 (RR u127 Zpe 127) 121) 93) TOe 117
    have TCl:= RR TOd (RR TRa Tql 140) 170
    have THl:= RR TEh TNa 15
    have TTl:= RR (RR Tak (RR Tpe Tfj 176) 170) Tbe 46
    have TXl:= RR (RR TPb (RR u96 Zjc 96) 93) TUc 86
    have TYl:= RR (RR (RR TTk TIa 10) TRc 30) Tde 46
    have Tam:= RR TGc Ted 95
    have Tem:= RR (RR TTd Tuf 59) Trd 35
    have Tim:= RR TOd Tde 46
    have Tjm:= RR Tim TFa 10
    have Tom:= RR (RR TPb Tcd 87) TZc 93
    have Tqm:= RR (RR TPa (RR u65 Zxg 65) 67) (RR u65 Zyg 65) 73
    have TKm:= RR TSd (RR TOd TYi 170) 171
    have TTm:= RR (RR TPb TWc 86) (RR u96 Zkc 96) 93
    have TUm:= RR (RR (RR Zrb u84 84) u115 115) Tub 81
    have Tdn:= RR Tkd (RR Tld (RR TTm Tcd 87) 94) 95
    have Tnn:= RR Zjf ZNe 211
    have Ton:= RR Tkd TXb 88
    have Tun:= RR Tjd (RR Tld (RR TTi Tkc 86) 88) 95
    have TJn:= RR (RR TGc Ton 83) Tcd 95
    have TXn:= RR (RR THc Tqc 89) Ted 95
    have Tco:= RR (RR (RR Zsc u126 126) (RR u85 Zvb 85) 93) TNb 86
    have Tpo:= RR (RR Tld Tlc 88) TUc 94
    have Tro:= RR (RR ZLd u115 115) TNe 117
    have Two:= RR (RR (RR (RR Ztk Tqe 49) Trd 35) Tuf 59) ZBd 52
    have TFo:= RR ZTe ZPe 215
    have Top:= RR TOd Zhf 170
    have Twp:= RR (RR TEh Thd 79) Ted 91
    have TGp:= RR TGf Ted 95
    have TWp:= RR (RR (RR TNd Zef 170) ZMe 207) Tae 46
    have TYp:= RR TEf Zhc 30
    have Tdq:= RR Twf TUd 108
    have Thq:= RR Tne (RR Zlm (RR (RR TSd Zuq 171) ZNl 205) 206) 176
    have Tiq:= RR TOd Tae 46
    have Tjq:= RR (RR (RR TQd Trd 35) Tuf 59) TJi 171
    have Tuq:= RR (RR TGc Tcc 83) Tdc 95
    have TAq:= RR TUm Tqa 67
    have TBq:= RR TAq Tuq 87
    have TDq:= RR Tam (RR THc TBq 75) 83
    have TFq:= RR (RR (RR (RR TFf Ted 95) Tpf 125) TDq 119) Ted 95
    have TWq:= RR TGf (RR THf (RR (RR (RR Tam TUm 83) Tuq 87) Trf 89) 119) 125
    have Tar:= RR (RR Tvf TGe 116) Tsf 122
    have Tzr:= RR (RR Tpe TLj 176) Zuj 40
    have Tos:= RR (RR Zzf u27 27) (RR Tjh (RR TXn (RR (RR Tam (RR (RR (RR (RR (RR (RR TDc (RR (RR (RR Tja ZBf 97) Zgb 81) TAa 73) 74) (RR (RR (RR TLk (RR TDc (RR u65 Zxa 65) 74) 82) Tqc 89) Ttf 122) 66) (RR (RR (RR (RR (RR Zvn (RR TSh (RR (RR TSh (RR (RR Zvn (RR TRh (RR (RR (RR Tnj (RR (RR (RR (RR (RR TEc Tqc 89) Ttf 122) (RR (RR (RR TXl (RR (RR (RR (RR (RR (RR (RR (RR Zip u84 84) (RR TAb (RR (RR (RR TDc (RR (RR (RR (RR Zap u76 76) u107 107) Tqc 91) (RR u121 Zli 121) 73) 89) TSb 94) Ttf 122) 86) 90) (RR (RR TPa Tfa 67) Tha 73) 81) Tqm 66) (RR TWq (RR (RR Tld (RR Tkd (RR TXl Tcd 87) 95) 94) Zsh 80) 111) 79) Zsp 95) Tqa 67) TXb 88) 87) ZHf 117) Zgb 81) 82) (RR (RR (RR ZPn (RR ZJf (RR (RR (RR Tzr TIf 64) Trd 35) Tta 4) 56) 36) TGe 120) THe 100) 114) ZAd 52) 116) Tbe 46) Zyh 16) 48) 14) TVc 78) 51) (RR (RR (RR (RR TKm (RR TWq Zak 111) 47) Tuf 59) Tde 46) ZIa 10) 74) 51) 14) TVc 78) ZPa 11) Zsp 95) Tqa 67) 94) Tqa 67) Tqc 89) Ttf 122) 83) Tqc 89) 75) 12) 91
    have TFs:= RR Tjh (RR (RR Zxf (RR (RR (RR (RR Tkl (RR u1 (RR u21 ZBh 21) 1) 25) (RR u1 (RR u21 Zhb 21) 1) 18) TJc 28) (RR (RR Zxf (RR (RR TRh (RR Twk Tae 46) 48) THa 10) 26) Tos 90) 154) 26) Tos 90) 12
    have Tet:= RR (RR (RR TSk (RR u20 ZHh 20) 3) TDb 23) TFs 17
    have Tht:= RR (RR (RR Taa ZKe 129) ZLe 197) TFs 17
    have Tit:= RR (RR TMb ZTl 149) TFs 17
    have Tjt:= RR (RR TMb (RR Txd (RR ZVl (RR Zim ZJl 201) 202) 165) 149) TFs 17
    have Txt:= RR (RR (RR TFf TOe 125) TNe 119) (RR (RR ZXf u27 27) Ted 91) 95
    have Tzt:= RR TGc (RR THc TAq 75) 83
    have Tpu:= RR THi Txt 117
    have Tqu:= RR TPb Txt 117
    have Ttu:= RR TTm Txt 117
    have Tuu:= RR Tdn Txt 117
    have Tzu:= RR (RR Tld (RR Tjd (RR (RR (RR TPb TZc 93) Tkc 86) Tic 87) 95) 88) Txt 117
    have TEu:= RR (RR (RR (RR Tun Tnb 80) (RR (RR (RR Tun (RR (RR TXl (RR (RR (RR (RR Zbi ZQg 71) Tic 88) TTi 95) (RR (RR TXl (RR Ton TTi 95) 87) TUc 86) 83) 87) TUc 86) 94) Tnb 80) (RR (RR Tkd (RR Tjd (RR TXl Tic 87) 94) 88) (RR TXl Tdc 87) 95) 119) 94) Tnb 80) Txt 117
    have TFu:= RR (RR (RR TPb Tjc 87) Tlc 86) Txt 117
    have TMu:= RR (RR (RR Tzt TJn 87) Ted 95) Tqc 89
    have TSu:= RR Tzh (RR TGh Tmb 79) 78
    have TZu:= RR (RR (RR (RR (RR (RR (RR (RR Tja (RR ZTf u27 27) 97) (RR ZAf u27 27) 81) Tam 91) Tub 83) Tfa 67) Tda 66) Tvb 89) Tha 73
    have Tgv:= RR (RR (RR THc Twp 95) ZPa 75) TNa 15
    have Tkv:= RR Tik (RR Thq Tkf 59) 61
    have Tmv:= RR Zxq (RR TSa Tmk 140) 216
    have Tvv:= RR (RR (RR ZEq Tdj 79) TNa 15) ZPa 75
    have TGv:= RR (RR Tle (RR Zlm Tjq 206) 176) Zuj 40
    have TQv:= RR (RR TUa Tsa 4) ZAh 16
    have TTv:= RR TSd Tmv 171
    have TYv:= RR (RR (RR Thq Zbb 16) The 47) TNa 11
    have Taw:= RR TGc (RR Tzt TFk 87) 83
    have Tbw:= RR (RR (RR TBc (RR Tyc (RR (RR (RR TSk Toc 29) Tpc 9) Tyb 2) 25) 18) TFs 17) (RR (RR TBc Zwp 30) Txb 18) 22
    have Tow:= RR (RR (RR (RR (RR ZRi Tmd 33) Zsq 162) Tsl 194) TFs 17) Tmd 33
    have Tuw:= RR Tuu Tob 80
    have TAw:= RR (RR TRa (RR TSd TMi 171) 140) (RR TRa (RR ZRe (RR (RR (RR Tyc ZVe 154) ZMe 207) Tlf 25) 208) 140) 59
    have TEw:= RR TUa (RR ZQl (RR Twd Tll 164) 212) 140
    have TFw:= RR TUa (RR TBc Thl 154) 140
    have TJw:= RR TBh (RR Trh Zyh 12) 14
    have TYw:= RR TFu Tsc 93
    have Tdx:= RR (RR (RR (RR Tjd (RR Tld (RR (RR (RR TPb Tlc 86) Tcd 87) TZc 93) 88) 95) Txt 117) (RR (RR Tzt (RR Tkd TYw 88) 89) Tco 87) 94) Ted 95
    have Tjx:= RR (RR THc (RR TGf Trf 125) 89) Ted 95
    have Tux:= RR Txf TGe 116
    have THx:= RR (RR TIc (RR TUm (RR (RR ZGa (RR u65 Zya 65) 68) (RR (RR Tya (RR u85 ZGb 85) 87) (RR u65 Zza 65) 67) 71) 67) 83) (RR (RR (RR (RR Zfb u76 76) u112 112) (RR (RR TPa (RR ZGa (RR u65 ZTo 65) 68) 67) (RR (RR Tya (RR u65 ZUo 65) 67) (RR u101 ZDp 101) 103) 71) 72) Zsh 79) 75
    have Tgz:= RR (RR (RR TWh (RR (RR (RR Tlh (RR Tai (RR (RR (RR ZUm (RR (RR (RR Tci (RR Tid (RR (RR Zxn (RR (RR (RR Tzt (RR (RR TGf (RR (RR (RR Tme Zlm 176) Tjq 206) Zak 47) 111) Trf 125) 89) Tbe 46) Tco 87) 14) (RR (RR Tci (RR (RR Zbo (RR (RR Ttu (RR (RR (RR (RR (RR THf (RR TGf (RR TAl TYe 87) 125) 119) Ted 95) (RR TFf (RR (RR (RR TGc (RR THc (RR (RR (RR (RR Two (RR TRd Tcj 171) 179) Trd 35) ZPa 11) ZFh 19) 75) 83) Trf 89) Zak 47) 125) 111) TYe 119) TWc 86) 87) Zyf 81) 50) Tar 114) 51) Ted 95) 78) 94) 51) Ted 95) ZAh 16) 8) (RR (RR (RR (RR Tkd (RR Tid (RR (RR (RR Tzt (RR (RR (RR (RR (RR TGf (RR TFf (RR Tvf (RR Tqu (RR (RR (RR THx TTb 70) ZNd 104) TBd 103) 86) 116) 119) 111) Ttc 73) Tsc 93) Tqf 122) Trf 125) 89) Tnb 79) Tco 87) 94) 80) Tuw 78) Tmc 88) Ted 95) 72) Zyf 81) 48) 12) (RR TFu (RR (RR Tzt Tsc 89) Tjc 87) 93) 88) Ted 95) 91) Zyf 81) (RR Tai (RR (RR (RR (RR ZUm (RR (RR TWh (RR (RR (RR Tdx (RR Tid (RR (RR (RR Tzt (RR (RR (RR (RR TGf (RR TFf (RR Tqu (RR (RR THx TBd 103) TTb 70) 86) 119) 111) Ttc 73) Tsc 93) Trf 125) 89) Tnb 79) Tco 87) 94) 80) Tuw 78) Ted 95) 91) Tmc 88) 72) Zcd 8) ZZc 104) Zyf 81) 48) 40
    have TTz:= RR Tai (RR (RR (RR Tai (RR (RR ZQf (RR (RR Tlh (RR (RR (RR TWh (RR (RR (RR Twd (RR u20 ZAk 20) 52) Zuj 40) (RR (RR Zem (RR TFf (RR THf (RR (RR (RR (RR TRd Tgv 11) Zak 47) Trf 89) TJi 171) 111) 125) 206) Ted 95) 164) 91) Tta 4) (RR ZYn (RR Tci Trd 51) 36) 35) 12) Zga 100) 56) Tgz 120) 48) (RR TWh (RR (RR TGp (RR Tjx (RR (RR Tam TBq 83) Trf 89) 75) 125) (RR (RR ZQf (RR (RR (RR (RR ZQf (RR Tci (RR Tro (RR (RR (RR Tkd (RR TIc (RR (RR (RR (RR (RR TRd (RR Toe (RR Zuq (RR Zlm ZNl 206) 205) 176) 171) ZPa 11) Trd 35) Zuj 40) Zab 16) 75) 80) Tcc 83) TZb 88) 87) 51) 56) Zak 47) TBd 103) TIf 64) 56) Ted 95) 111) 91) 119) Tgz 120) 48
    have TZz:= RR (RR (RR (RR (RR TFf (RR Tid (RR Tro TZb 87) 88) 119) TYp 94) (RR (RR (RR ZGm (RR ZIm (RR Zmf (RR (RR (RR (RR Tre (RR (RR Zsk Tqe 49) (RR ZUk (RR u20 ZIh 20) 24) 19) 18) Tbl 184) (RR Zsm ZMl 209) 178) TEj 179) 212) 210) 206) Tqe 49) TBe 52) 190) TBd 103) Zaq 55
    have TYB:= RR (RR (RR ZYn (RR Tai (RR (RR ZQf (RR (RR (RR Tlh (RR Tvf (RR Zbo (RR Tci (RR (RR (RR (RR (RR (RR (RR (RR (RR TSd (RR Zxn (RR (RR Zuq (RR (RR (RR TOd Ztq 170) ZNl 206) Tde 46) 205) (RR (RR Zxn TFa 14) THa 26) 10) 14) 171) Ttf 90) (RR (RR Tai (RR (RR (RR (RR (RR ZUm (RR (RR (RR TFf (RR TGf (RR Tjd (RR Tid (RR (RR (RR TFu (RR (RR (RR Zgk u112 112) u107 107) (RR Zvp (RR u101 ZOp 101) 77) 109) 93) Tmb 79) TXe 103) 88) 80) 111) 119) (RR (RR (RR (RR Tpu (RR (RR (RR ZHn (RR (RR (RR (RR (RR (RR (RR (RR (RR Tja ZPf 97) Zyf 81) (RR (RR Tyd (RR u65 Zpa 65) 97) Txt 117) 66) (RR (RR Tyd (RR u65 Zsa 65) 97) Txt 117) 67) (RR (RR Tyd (RR u65 Zua 65) 97) Txt 117) 73) (RR TKm (RR TSd (RR (RR Zxq (RR Zvq (RR (RR (RR (RR (RR Zdp (RR TNd (RR Tme (RR (RR (RR (RR (RR (RR (RR Txd (RR Taa (RR Zcf TNj 198) 129) 165) (RR u42 ZWg 42) 9) TFs 17) (RR u42 ZMa 42) 2) (RR u42 Zxp 42) 38) ZWo 3) (RR u37 ZCp 37) 39) 40) 34) 7) Zlm 176) Tej 170) (RR Zqq ZPe 215) 143) TJi 206) 208) 216) ZMp 45) 171) 10) 109) (RR (RR Tif ZEp 104) TXe 119) 103) THl 11) (RR (RR Tjf ZFp 104) ZYp 118) 102) 15) TFu 88) Ted 91) 86) Thd 79) Tbd 93) Zxi 31) 95) ZAh 16) 8) (RR (RR Tld Tob 80) Tmc 88) 72) ZXn 33) Zdo 53) Zyf 81) 48) (RR Ttu (RR (RR Ttu (RR (RR (RR (RR (RR Zdq u128 128) (RR Tif (RR (RR ZZp u126 126) (RR u101 ZBp 101) 102) 104) 118) Txt 117) TYe 119) TWc 86) 87) Tjc 88) 87) 94) 78) (RR TWh Tgv 91) 11) Tuf 59) (RR (RR (RR ZHn Taj 79) The 15) Zak 111) 47) Tqf 89) Tpf 125) Tae 46) 51) 50) 122) 12) Tar 114) TIe 116) 120) (RR (RR ZYn (RR Tai (RR (RR Tci (RR (RR (RR Tvf (RR (RR Tlh (RR (RR Zbo (RR (RR TWh (RR ZHn (RR (RR (RR (RR (RR TGp (RR TFf TZz 119) 111) Zwg 120) TPe 54) (RR (RR Tzt (RR Taw (RR TJn (RR Tco Tmb 78) 80) 94) 87) Trf 89) 125) Twp 95) 79) 91) TYv 15) 50) Tae 46) 12) THe 114) 116) (RR Tci (RR (RR (RR (RR (RR (RR Zbo (RR (RR (RR (RR TFf (RR TGf TZz 111) 119) (RR TWh Ted 91) 95) Tae 46) TPe 54) 50) Tsf 114) Tpf 125) Zwg 120) TIf 64) Tuf 59) 51) 122) Tuf 59) 51) TIf 64) 48) 100) TTz 36) 56) 48) 100) TTz 36) Zyf 81
    have TfC:= RR Tuu (RR Tzu (RR Ttu Tic 87) 94) 88
    have TgC:= RR TYv Tae 46
    have TkC:= RR (RR TUa Zgp 16) ZKa 10
    have TnC:= RR (RR TRa (RR Tim Tql 170) 140) TFa 10
    have TpC:= RR Tnj TIe 116
    have TgD:= RR TCl TJc 28
    have TmD:= RR (RR (RR (RR (RR (RR TPd Tod 34) THa 10) (RR (RR (RR (RR TAj Tod 34) TEe 52) Tzb 18) (RR Zhf (RR (RR Tkl TRk 154) Tof 25) 216) 49) 170) Tzb 18) THa 10) TJc 28
    have TyD:= RR TYB (RR (RR Tmi (RR (RR (RR (RR (RR (RR Tjd THi 95) Tpo 86) (RR (RR TXl (RR (RR Tkd THi 95) Tjc 88) 87) Tpo 86) 94) Txt 117) (RR (RR (RR (RR (RR TEc Ttb 82) Tvb 89) (RR (RR (RR TCc Ttb 82) Tvb 89) (RR (RR (RR ZOa u76 76) u106 106) TVc 78) 94) 74) Tda 66) Tha 73) 81) Ttf 122) 120) TMu 91) 90
    have TSD:= RR TyD (RR Txi (RR Tth (RR (RR (RR TOd (RR Zhf (RR (RR (RR (RR ZBq (RR Txi (RR (RR Tmi (RR (RR Zrf (RR (RR Zrf TYl 14) (RR (RR (RR TnC Tvv 11) Zii 89) Zyh 16) 25) 14) TfC 78) 91) TZu 81) 48) 72) TQv 8) TJc 28) Tmk 140) 216) 170) Tae 46) THa 10) 12) 48) 26
    have ThE:= RR (RR (RR Tyk (RR TTk Tnf 25) 61) Tae 46) THa 10
    have TwE:= RR Tdx (RR (RR Tdn (RR (RR (RR TPb (RR (RR Tjd TZc 95) TTm 94) 93) Tjc 87) Tlc 86) 88) Txt 117) 78
    have TRE:= RR (RR TSD (RR TyD (RR (RR Tii (RR (RR TwE (RR (RR TGc Tub 83) Tvb 89) 81) Ted 95) 91) Zmi 90) 26) 120) (RR TSD (RR TyD (RR (RR (RR (RR Tmh TwE 91) Zmi 90) (RR Zgn u76 76) 81) (RR (RR TyD (RR TSD (RR Thi (RR (RR TwE Zmi 90) ZQn 81) 91) 120) 26) (RR TyD (RR TSD (RR (RR (RR (RR (RR Tkd (RR Tld (RR (RR (RR (RR (RR Tjf (RR Tif (RR (RR Tqu Tdc 87) (RR u85 ZCb 85) 86) 119) 118) TKc 93) (RR (RR (RR Tqu (RR u85 ZZh 85) 87) TRb 86) TKc 93) 88) (RR (RR Tpu (RR (RR (RR (RR (RR Twp (RR (RR TAw TNa 11) THa 10) 15) (RR Twp The 15) 47) (RR (RR ZSm (RR Zun Zzh 14) 8) (RR (RR Zzq Zxh 8) Zwh 14) 15) 16) Thd 79) TWc 78) 86) ZGp 72) 104) Zhc 30) 94) 95) TIe 116) TJc 28) (RR TFu (RR (RR Tjd (RR (RR (RR (RR (RR (RR (RR Tmi (RR Tch Tmc 72) 120) (RR Tiq (RR Zhf (RR TQv Tmk 140) 216) 170) 8) Tzt 91) TJc 28) Tjc 87) THa 10) (RR u85 Ztp 85) 89) 94) Tbd 95) 93) 88) TZu 81) 120) 26) 100) 12) 26) 120) 48
    have TVE:= RR (RR Twf (RR (RR Thi TFq 91) Tqf 89) 122) TUd 108
    have TWF:= RR (RR TYB (RR (RR Tdq (RR TYB TpC 90) 100) Ttf 122) 90) (RR (RR Toh (RR (RR Tvf (RR (RR Tmh TFq 91) Tqf 89) 122) TIe 116) 100) (RR (RR TRE (RR TVE (RR (RR (RR TRE (RR (RR Tii (RR (RR (RR (RR Tiq (RR Zhf (RR TgD (RR (RR THl (RR (RR Tch Tnb 72) TQv 8) 79) Tmk 140) 11) 216) 170) Tae 46) THa 10) Zab 16) 48) TJc 28) 80) (RR Tvf (RR (RR (RR (RR (RR (RR (RR Tui (RR (RR (RR TGh (RR TSu (RR Tdj (RR TnC ZPa 11) 75) 14) 79) Zab 16) (RR (RR TRa (RR ZRe (RR ZOl (RR (RR (RR (RR Tzc Tzb 18) (RR (RR TSd Tlf 59) (RR TGp Zak 111) 47) 25) TJi 171) Tvj 154) 206) 208) 140) TNa 11) 15) 50) (RR (RR TCl Tae 46) Tgv 11) 48) Zab 16) THa 10) TJc 28) Tqf 89) Tpf 125) 122) 91) TIe 116) 100) 80) (RR TVE (RR (RR Tvf Tsf 122) TIe 116) 100) 114) 12) 26
    have TCG:= RR (RR Txi (RR (RR TYB (RR (RR Tth (RR TRE (RR (RR (RR (RR Tiq (RR Zhf (RR (RR (RR TgD (RR (RR (RR ZBq (RR ZEq Tnb 79) 72) TNa 15) TQv 8) 11) TJc 28) Tmk 140) 216) 170) Tae 46) THa 10) Zab 16) 80) 12) TWF 120) 26) (RR (RR Tth (RR (RR Tmi (RR (RR Txi (RR (RR (RR (RR (RR (RR Tiq (RR (RR (RR Twf (RR TMu (RR (RR TUd (RR (RR (RR TAi (RR (RR Tne (RR Zmm (RR (RR Thq (RR (RR (RR Tnj (RR Tyi THe 114) 116) (RR TCf TPe 54) 50) Tkf 61) 59) TKi 190) 208) 176) (RR TAi (RR (RR (RR (RR TIh (RR (RR (RR Tnj (RR Tfh (RR THf (RR (RR (RR (RR (RR ZVk (RR Tpe Tcl 176) 184) (RR TAi (RR Tfh Thc 8) 56) 24) Zaq 55) Zwj 40) ZAd 52) 119) 8) 116) Thd 95) TEu 72) 79) The 15) Zak 111) (RR ZGf u115 115) 81) 56) 47) 56) TpC 120) (RR (RR TAi TpC 120) TIf 56) 64) 100) Zab 16) 80) 108) Ttf 122) (RR (RR Zef (RR (RR (RR TSd (RR THf Zak 111) 47) Zvq 171) ZMe 208) 207) Tuf 59) 51) 170) TDq 119) Tae 46) Ted 95) (RR (RR (RR Zrf (RR Tth TFa 12) 14) (RR (RR TDc Tqc 89) TVc 94) 78) ZIa 74) 10) Tvv 11) 48) Tqc 89) 91) Ttf 122) 12) TWF 120) 90) 48) TWF 120
    have TKG:= RR TQv (RR (RR (RR Tpe Zwj 40) ZAh 16) (RR ZPl (RR Znm ZMl 210) 209) 176) 140
    have TnH:= RR (RR TDf TZd 46) Tzf 61
    have TDH:= RR (RR (RR (RR (RR (RR TSa TOa 11) (RR u20 ZGg 20) 4) (RR TTd TMi 171) 140) Ttd 35) TOa 11) Tuf 59
    have TWH:= RR (RR TGc TFk 83) Tcd 95
    have TnI:= RR (RR (RR (RR THf (RR TGf (RR TAl Tuq 87) 125) 119) Tom 95) Txt 117) TZu 81
    have TpI:= RR (RR TfC Tob 80) TZu 81
    have TtI:= RR (RR Tkd (RR Tjd (RR TGf (RR THf (RR (RR TAl TZb 87) TRb 86) 119) 125) 94) 88) TZu 81
    have TuI:= RR (RR (RR Tkd Tnb 80) (RR (RR (RR TPb Tic 87) Tkc 86) Txt 117) 88) TZu 81
    have TuJ:= RR (RR (RR Tpe TTj 176) Tbe 46) TRc 30
    have TgL:= RR (RR Tzu TZu 81) (RR TtI (RR Tkd (RR TuI (RR (RR (RR (RR (RR (RR (RR TFf (RR Tom Txt 117) 95) TZu 81) Tro 119) (RR u85 Zup 85) 125) Tkc 86) Tje 103) (RR Tco Zmi 90) 87) 93) 88) 111) 94
    have ThM:= RR (RR Zzn (RR Thi (RR ZHq (RR (RR (RR (RR (RR Toh (RR (RR (RR (RR (RR (RR Tne Zyh 16) Tbe 46) (RR (RR (RR (RR (RR Tik TRc 30) Tbe 46) Zyh 16) (RR Tkv (RR (RR Tne (RR ZWa (RR Zmm (RR Zpq ZMe 207) 208) 142) 176) (RR Zqm (RR (RR (RR (RR (RR (RR (RR Zbp u5 5) (RR (RR (RR Zoq (RR TAc (RR ZXa (RR (RR (RR (RR Taa Zlq 129) ZIl 199) TFs 17) Tka 2) 6) 18) 200) TFo 142) TRk 154) 141) TNa 15) TOa 3) TMa 9) TAf 29) Tnf 25) 216) 13) 11) 61) (RR (RR Tik TYd 46) Tzf 61) 45) 176) (RR (RR ZHq (RR (RR (RR (RR ZJn (RR (RR Taj (RR TtI (RR (RR (RR TuJ (RR (RR ZBq (RR (RR ZHq Zcd 36) Zwj 56) 8) (RR (RR ZWm Zwj 8) Zuj 36) 56) 40) Tnb 72) Zhl 61) 80) 125) Tdd 95) 79) The 15) Zak 111) TIf 64) 56) Zyh 16) 47) Zyh 16) ZKa 10) 12) Zjo 33) TRc 30) Tbe 46) TIf 64) 56) 91) 14) (RR (RR Thh (RR Zrf (RR Txh (RR (RR Txh (RR (RR TBh (RR (RR (RR (RR (RR (RR (RR Toe TLj 176) (RR (RR Twd (RR TTa (RR ZQl Tll 212) 140) 164) (RR (RR Tjx ZPa 75) Zak 111) 11) 47) Tta 4) TJc 28) Zuj 40) Trd 35) Zwk 52) 51) TIf 64) 91) (RR (RR (RR (RR (RR Zun (RR Zzq TgL 72) 79) Ted 95) ZAh 8) Zbb 15) Zab 80) 16) 91) 56) 12) (RR (RR Tmi (RR Tki (RR Tmh (RR (RR (RR (RR (RR (RR Tzr Tta 4) Zyh 16) Trd 35) Zwk 52) Tbe 46) TIf 64) 12) 51) 56) (RR (RR TAi (RR (RR (RR Tth (RR (RR (RR (RR (RR Tem Tmv 171) (RR (RR (RR (RR (RR (RR (RR (RR TFw (RR TEw (RR TUa (RR (RR (RR ZOl (RR Tjq (RR (RR (RR TZk Tfe 45) Tge 39) Tht 198) 47) 206) Zbd 38) Tyb 2) 140) 40) 18) Zyh 16) TRc 30) Trd 35) Tta 4) TCe 52) TOa 3) TMa 9) 11) Tta 4) TJc 28) ZKa 10) 12) ZJq 53) ZGq 33) 51) (RR (RR (RR (RR Trh (RR (RR (RR (RR (RR (RR Tpe Zuj 40) TIf 64) (RR Zmm (RR (RR (RR (RR (RR (RR (RR Tyc (RR TDf Tnf 61) 25) ZHm 190) ZVe 154) ZMe 207) Tbe 46) TRc 30) TJc 28) 208) 176) TIf 64) Tbe 46) ZKa 10) 12) (RR (RR (RR (RR (RR (RR (RR (RR (RR TuJ (RR (RR (RR TEf (RR Tpe TLi 176) 190) (RR Tpe (RR TGv (RR (RR (RR (RR (RR Zlm (RR Zom (RR (RR (RR (RR (RR Tjt TRe 22) TQe 38) TKe 53) (RR (RR (RR (RR Zsk (RR (RR ZVk (RR u21 Znp 21) 55) TVb 24) 19) Tbl 184) TEj 179) (RR (RR (RR Tjt ZQk 23) ZPk 39) (RR u21 (RR u37 ZCk 37) 21) 53) 55) 23) Tge 39) 212) 206) TQe 38) TRe 22) TAf 29) Tmf 49) 47) 176) 54) (RR (RR (RR Tne (RR Zlm (RR (RR TQd Zuq 171) ZNl 205) 206) 176) Tfe 47) TYd 46) 45) 61) TIf 64) Tbe 46) TRc 30) Tnh 33) (RR (RR (RR (RR (RR (RR TEw Tta 4) TJc 28) ZKa 10) Zwk 52) Trd 35) Zuj 40) 12) Zwk 52) Trd 35) Tuf 59) 51) Zuj 40) (RR (RR TJw (RR (RR (RR (RR TGv (RR TtI Zak 111) 47) Ted 95) TIf 64) Tbe 46) 51) Zab 80) 16) 56) 91) 14) 36
    have TdN:= RR (RR Tph (RR Tzh (RR Tii (RR (RR (RR Tph (RR (RR Zto u112 112) (RR Tzh (RR Tii (RR Txi (RR Tvi (RR (RR (RR (RR Tii (RR (RR Tvi (RR (RR (RR (RR (RR (RR (RR (RR (RR TAw (RR (RR Teh (RR Tgv (RR TGh (RR TuI Tsc 93) 79) 89) 72) (RR (RR (RR (RR TAw TRc 30) Zep 16) ZKa 10) TNa 11) 15) 11) (RR (RR (RR (RR (RR (RR (RR TkC Tta 4) (RR (RR (RR (RR Tyc ZKa 10) TRc 30) (RR TkC Thl 140) 154) (RR TFw (RR ZOl (RR (RR (RR (RR (RR (RR (RR Ztk Tet 19) Toc 29) Tpc 9) TEj 179) Txb 22) Tyb 2) Tof 49) 206) 18) 25) 140) Zgp 16) Tta 4) TCe 52) ZKa 10) TRc 30) 8) TJc 28) Ted 95) Toi 33) Twi 53) ZKa 10) Tuf 59) Trd 35) 51) TRc 30) 91) (RR (RR (RR Tjx (RR TGp (RR THf (RR (RR (RR (RR Tam (RR (RR (RR Zuk (RR TTd Tcj 171) 179) Tuf 59) ZFh 19) 83) Zaq 55) Trf 89) ZPa 11) 119) 125) 75) Ted 95) Zak 111) 47) Trd 35) Zwk 52) 51) 56) 91) 14) 36) 12) ThM 48) (RR (RR (RR (RR Teh (RR TGh (RR TgL Ted 95) 79) 72) Zep 15) Zgp 8) Zab 80) 16) 91) 14) 12) ThM 48
    have TmN:= RR (RR (RR (RR (RR Top (RR TTl (RR (RR (RR Top (RR ZXa TFo 142) 216) Tde 46) (RR (RR (RR Tak (RR Tne Tfj 176) 170) Tbe 46) (RR (RR (RR TAc (RR Tyk Tnf 61) 25) Twk 154) (RR (RR (RR (RR (RR (RR ZWa (RR (RR ZCa u5 5) (RR (RR (RR (RR (RR Txd Zjm 165) Ztj 38) Zsj 39) (RR Znq ZLl 203) 204) (RR u37 ZNp 37) 45) 134) 13) Tka 2) (RR u21 Zkp 21) 22) Zwj 8) Ztj 38) TFo 142) 18) 47) 6) 40) 216) TIa 10) TRc 30) Tbe 46) TIf 64
    have TnN:= RR TmN Tsh 53
    have TiO:= RR (RR (RR TdN (RR (RR (RR TCG (RR TnN (RR (RR TCG (RR (RR (RR ThE TJc 28) TRc 30) TIf 64) 56) Zga 36) 12) 56) Zga 36) (RR Zfo u27 27) 33) 100) (RR Tmh Zyh 12) 16) (RR (RR TdN (RR (RR (RR (RR TCG TnN 56) Zga 36) Tnh 33) (RR (RR TCG (RR (RR (RR (RR Tzk (RR TTl (RR (RR (RR (RR (RR (RR (RR (RR TDf Tde 46) TRc 30) (RR (RR (RR TEf Tbe 46) TRc 30) (RR TmN (RR (RR (RR (RR (RR (RR Tqi Zrk 51) (RR u1 (RR u37 ZKi 37) 1) 35) Zbq 55) Zcq 52) Tmf 49) Tkf 59) 33) 54) 61) (RR (RR TCf (RR u21 (RR u37 ZEk 37) 21) 61) TKe 54) 53) ZJm 190) Zum 179) TDj 214) (RR Tiq Tej 170) 208) 40) 170) Tbe 46) ZKa 10) TIf 64) 56) Zga 36) 12) 100) (RR (RR (RR (RR (RR TtI (RR (RR Thh (RR TYg Zzh 8) 14) (RR Tih (RR Tkd (RR (RR (RR (RR (RR TFf (RR TAl TZu 81) 125) Tro 119) Tic 87) Tkc 86) Tje 103) 88) 79) 72) 111) Ted 95) Zwh 15) Zyh 12) Zab 80) 16) 91
    have TeP:= RR (RR Tph (RR Txi (RR Tzh (RR Tvi (RR (RR (RR (RR (RR (RR (RR Tjm (RR (RR TYl (RR (RR (RR Zhf (RR (RR (RR (RR Tbw (RR (RR (RR Zsk TDb 19) ZQk 55) TBe 52) 23) TRk 154) Zum 179) Tof 49) 216) TDH 3) TNk 208) 25) Tde 46) 170) TJc 28) TRc 30) Toi 33) Twi 53) ZKa 10) Tuf 59) 51) 14) 56) 12) (RR (RR Zrf (RR (RR (RR Thh (RR Zrf (RR TBh (RR (RR (RR (RR (RR (RR (RR (RR Tne (RR Zmm TNk 208) 176) Tae 46) (RR (RR (RR (RR Zun (RR (RR TtI (RR (RR Zzq Tmb 78) Tnb 72) 80) Twp 95) 79) Zak 111) TKG 8) TgC 15) 47) THa 10) Tae 46) TJc 28) TIf 64) Tuf 59) 51) 56) 12) TiO 14) (RR (RR Thh (RR (RR Zzq (RR (RR (RR ThE (RR (RR (RR (RR Tjd (RR Tld (RR THi Tkc 86) 88) 95) Txt 117) TZu 81) Zhc 94) 30) TJc 28) TIf 64) 72) ZAh 8) 12) Zab 80) 16) 56) TiO 14) 48
    have TuR:= RR (RR Txi (RR (RR TAi (RR TCG (RR Tth (RR (RR (RR (RR Tmi (RR (RR (RR (RR TOd (RR TTd TYi 171) 170) Trd 35) Tuf 59) (RR Twf (RR Tgv Tqf 89) 122) 11) 91) TUd 108) THa 10) Zga 100) 12) 36) 51) Tae 46) 48) (RR (RR (RR Txf (RR (RR (RR ZDd u115 115) u84 84) (RR Twf Tsf 122) 114) 116) TUd 108) (RR (RR (RR Tph (RR Trh (RR (RR (RR (RR (RR (RR TeP (RR Tmh (RR (RR (RR TYg (RR (RR (RR (RR TOd (RR Tle Tfj 176) 170) (RR Tle (RR (RR (RR Zmm (RR Zlm (RR Zom (RR (RR (RR (RR (RR (RR TQd (RR (RR (RR (RR TWp (RR (RR TEf (RR TDf (RR (RR (RR (RR (RR (RR (RR ZRi (RR Txd (RR Zbm (RR Zcf ZLe 198) 197) 165) 162) TQe 38) TPe 50) TKe 53) Tmd 33) (RR (RR Tow (RR (RR Zrk Zzp 35) ZPk 55) 3) Tmf 49) 39) TQe 38) 61) 54) TnH 45) 34) Tae 46) TKi 190) (RR ZWk (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR TKk (RR (RR (RR TKk (RR (RR (RR (RR (RR (RR (RR (RR TZk (RR TEf TQe 54) 38) TnH 45) (RR (RR TZk TZd 45) Tce 38) 46) (RR (RR Tle Tge 47) Zsj 40) 39) ZJm 190) Zmm 176) TDj 214) TWp 208) 170) Tae 46) (RR Zhf (RR (RR (RR (RR (RR (RR (RR u20 ZLh 20) (RR (RR (RR Tit (RR (RR (RR (RR u20 Zsb 20) (RR ZVo (RR Zmq (RR Tsl TFs 17) 194) 132) 4) TVb 19) (RR (RR Tit (RR u20 Zop 20) 23) (RR u20 Zpp 20) 22) 8) 23) Tht 198) Tnh 33) 24) Tet 19) Tnh 33) (RR Zrq ZPe 215) 148) Zrp 18) TPc 29) 216) 30) 170) Tow 34) TQe 38) TRe 22) TIf 64) TBe 52) TDa 9) TJa 2) (RR (RR Tht TJa 2) TDa 9) 198) Tnh 33) Zqp 28) Ttd 3) 54) 30) 35) (RR (RR (RR (RR Tre TPe 54) Tzb 18) Tqe 49) Zvk 52) 50) Tbl 184) TEj 179) TJi 171) TIi 178) 212) 206) 208) TJa 2) TDa 9) 176) 10) (RR (RR (RR Tih (RR (RR (RR Tqk (RR (RR (RR Tjd (RR THf (RR TTm TZb 87) 119) 94) Thd 95) Tmb 80) 88) Txt 117) TZu 81) 79) Zak 111) The 15) 47) Zwj 40) 8) (RR TYg (RR Tth Thc 56) 8) 24) TpI 72) 91) 78) TIf 64) Tae 46) Tuf 59) Tsh 53) TBe 52) 51) 48) (RR TeP (RR (RR Tvi (RR (RR (RR (RR (RR (RR (RR Tii (RR (RR Teh (RR (RR (RR (RR (RR Tvi (RR (RR (RR TGh (RR (RR (RR (RR TtI Tmb 80) Tdd 95) (RR (RR (RR (RR Tjd Ttu 94) (RR (RR Tkd (RR TIc TXb 83) 88) Tcd 95) 87) TZu 81) (RR (RR TTv ZPa 11) Zak 47) 75) 111) TSu 80) 79) Zcp 14) Tuf 59) 51) Ted 95) (RR (RR (RR (RR (RR TTa Zfp 16) Tsa 4) (RR (RR TTv (RR (RR TSa (RR (RR u20 ZNh 20) Tul 148) 140) (RR (RR (RR u20 ZMh 20) (RR TTa Tul 140) 148) (RR ZRe (RR (RR (RR (RR (RR (RR (RR TgD THa 10) (RR (RR Tjt TZd 45) Tce 38) 46) (RR (RR Tyc Toc 25) TPc 30) 29) Tvj 154) TDb 23) Txb 22) (RR (RR TGh (RR u43 ZSp 43) 15) Tge 48) 39) 208) 19) 18) 47) Zfp 16) 140) TNa 11) ZZa 79) 15) Thc 24) Tsa 4) 8) TpI 72) 91) TBe 52) TJc 28) Tuf 59) (RR Tph THa 12) 10) Twi 53) Toi 33) 51) (RR TeP (RR Tzk (RR (RR (RR (RR (RR (RR (RR (RR ThE (RR (RR (RR (RR Tjd Twp 95) (RR (RR ZSm Tmb 79) Tob 72) 80) (RR (RR Tne The 47) Zbb 16) 15) Zhc 94) 30) TKG 8) THa 10) TJc 28) TIf 64) Tae 46) Zmm 176) Tej 208) 170) 78) 48) 78) 12) Zga 36) 100) 56
    have TgS:= RR TuR (RR (RR TCG (RR (RR (RR TuR (RR (RR (RR (RR TuR (RR (RR Tyi TmD 50) Tar 114) 120) (RR (RR (RR (RR (RR (RR Tem (RR (RR (RR (RR TSa THa 10) Tta 4) TJc 28) TMi 140) 171) (RR (RR (RR (RR (RR Zvf (RR ZBn (RR (RR (RR Tqk Txt 117) (RR (RR (RR (RR Tjd (RR Tld (RR TTi Tlc 86) 88) 95) Txt 117) (RR Ttu Tjc 87) 94) Tmb 80) 88) TZu 81) 78) 79) Tar 114) TNa 15) (RR (RR (RR (RR Tjm (RR TYl (RR (RR Zhf (RR (RR (RR (RR Ztk (RR Tbw TDb 23) 19) TRk 154) Zum 179) Tof 49) 216) TNk 208) 25) 170) Tde 46) TRc 30) THa 10) 14) TDH 3) 11) Trd 35) TCe 52) Tuf 59) (RR ZKo Tar 114) 53) 51) (RR (RR (RR (RR (RR (RR (RR Tzc (RR ZXe (RR (RR TPd Zgf 170) ZOe 213) 214) 154) Tod 34) Tzb 18) (RR TAj Tof 49) 25) Tod 34) Tzb 18) TEe 52) 50) (RR (RR TuR (RR (RR TCG (RR (RR TuR (RR (RR (RR Tji TmD 50) Tux 114) TUd 108) 120) Zga 100) 36) Zwg 56) 120) (RR (RR TuR (RR (RR Tqi (RR (RR (RR (RR Tvd Tta 4) Trd 35) TCe 52) (RR (RR (RR ZZe (RR (RR (RR (RR Taw (RR Tid TYw 88) 89) Ted 95) TZu 81) (RR ZFq (RR (RR (RR (RR (RR (RR Zni u58 58) (RR Tse Tof 49) 25) Tzb 18) TIi 178) Tvj 154) Zhc 30) 50) 94) 208) Tar 114) TCe 52) 164) 51) Tmd 34) 120) TJc 28) 91) 33) 120) TJc 28) THa 10) 36) Zwg 56) 120
    have TtS:= RR TuR (RR (RR TCG (RR (RR Tph (RR (RR (RR (RR TuR (RR Trh (RR (RR (RR (RR Zon u76 76) (RR (RR (RR (RR (RR TNd Tod 34) (RR Ztq (RR Zff (RR (RR (RR (RR Tse (RR Two (RR (RR Tvd (RR u20 Zjp 20) 4) Trd 35) 19) 18) Tnn 178) Tll 164) TEj 179) 212) 206) 170) Tqe 49) TCe 52) Tod 34) 50) Tux 114) TUd 108) 51) 120) Zga 100) Tae 46) TgS 12) 48) TgS 12) 36) Zwg 56) 120
    have TvS:= RR (RR (RR TYB Tnj 90) (RR (RR TYB (RR Twf Ttf 122) 90) (RR TUd THe 100) 108) 116) TtS 26
    have TxS:= RR (RR TYB Ttf 90) TtS 26
    have TyS:= RR (RR TYB Tqc 90) TtS 26
    have TAS:= RR (RR TYB TXn 90) TtS 26
    have TCS:= RR (RR TYB (RR (RR Tam (RR TXn Tqa 75) 83) Tqc 89) 90) TtS 26
    have TES:= RR (RR (RR TYB TEu 90) TZu 81) TtS 26
    have TZS:= RR Tdq TxS 122
    have TfT:= RR TgC TIf 64
    have TsT:= RR Tmh (RR (RR (RR TAS (RR (RR Tam (RR TUm (RR (RR TJn (RR TnI (RR (RR (RR (RR (RR (RR (RR TYB TEc 90) TtS 26) (RR (RR TAb Ttb 81) (RR (RR TYB (RR TEc (RR TDc TSb 94) 82) 90) TtS 26) 86) 82) TvS 114) (RR TPa TAa 73) 74) Tqm 66) Zsh 79) 111) 80) TNb 86) 87) 83) TCS 67) 75) TyS 89) TxS 122) 91
    have TKT:= RR TsT (RR (RR TZS (RR (RR TCG (RR Tji (RR (RR Tui (RR (RR TAS (RR (RR (RR Tam (RR Zvf (RR TUm (RR (RR TJn (RR TnI Zsh 111) 80) TNb 86) 87) 79) 83) TfT 15) TCS 67) 75) TyS 89) 48) (RR Tyi Tuf 51) 59) 91) 56) Zga 36) 100) TvS 114) 12
    have TWT:= RR TsT (RR TZS (RR (RR TCG (RR (RR (RR TKT (RR (RR (RR (RR (RR (RR Tpe (RR ZWk Tcl 184) 176) Thc 24) Zwj 40) ZAh 16) (RR (RR (RR Tyi TBe 51) (RR u20 Zzk 20) 50) TvS 114) 52) TPe 54) 50) Tae 46) TIf 64) 56) Zga 36) 100) 12
    exact Cert003456.empty f (RR (RR Tvi (RR Tii (RR (RR (RR (RR (RR Tam (RR TUm (RR (RR TWH (RR TnI (RR (RR (RR Tzh (RR (RR TKm Tde 46) (RR Tzh (RR Tph TFa 12) 14) 10) 14) Zak 47) (RR (RR TYB TVc 90) TtS 26) 78) 111) 94) TNb 86) 87) 83) (RR (RR Tph (RR (RR (RR TGh Tdj 79) TNa 15) ZPa 75) 12) TyS 89) 11) TCS 67) TyS 89) Tuf 59) 91) 51) (RR TsT (RR TKT (RR TZS (RR (RR TCG (RR (RR (RR (RR (RR TsT (RR (RR TZS (RR (RR TCG (RR (RR Tch (RR (RR TEh TES 79) TfT 15) 72) (RR Tki Tuf 51) 59) 56) Zga 36) 100) TWT 8) 12) (RR (RR (RR (RR Tam (RR Tfh (RR TUm (RR (RR (RR TWH (RR (RR TIh (RR (RR (RR Tkv The 47) TNa 11) Zhc 30) 15) TJw 16) 94) TES 79) TpI 78) 87) 72) 83) (RR (RR (RR (RR (RR (RR (RR TYB (RR (RR TDc (RR TEc (RR (RR (RR (RR (RR Tre Zvk 52) Tqe 49) (RR TEf (RR Zsm (RR ZIm ZMl 210) 209) 190) 178) Zob 18) Zhc 30) 82) 94) TPe 54) 90) TtS 26) (RR (RR Tiq (RR (RR TOd (RR (RR TCf Txk 190) (RR Zff (RR (RR Tre Tnn 178) Tmf 49) 212) 61) 170) (RR (RR (RR (RR (RR (RR TYB (RR TLk Ttf 122) 90) TtS 26) TYp 94) ZJm 190) Zob 82) TDj 214) 18) 170) ZIa 10) 74) Zvk 52) TxS 122) TyS 89) TPe 54) 51) TCS 67) TyS 89) 91) TWT 8) TIf 64) Tae 46) 56) Zga 36) 100) 50) 12) 48)
  · intro h12 h20 h27 h32 h42 h50 h63 h76 h96 h106 h114 h124 h127
    have u12:= posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
    have u20:= posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
    have u27:= negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
    have u32:= negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
    have u42:= posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
    have u50:= posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
    have u63:= negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
    have u76:= negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
    have u96:= posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
    have u106:= negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
    have u114:= negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
    have u124:= negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
    have u127:= negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
    have u1:= Zaa
    have u65:= Zba
    have u84:= (RR u20 Zda 20)
    have u21:= Zea
    have u85:= Zfa
    have u37:= Zha
    have u101:= Zia
    have u57:= Zja
    have u121:= Zka
    have u58:= (RR u42 (RR u50 (RR u57 Zfe 57) 50) 42)
    have u5:= Zla
    have u69:= Zma
    have u17:= (RR (RR ZMf u63 63) u127 127)
    have u81:= (RR (RR ZNf u63 63) u127 127)
    have u91:= (RR (RR (RR Zag u27 27) u63 63) u127 127)
    have u33:= (RR (RR Zgg u63 63) u127 127)
    have u97:= (RR (RR Zso u63 63) u127 127)
    have u53:= (RR (RR ZQo u63 63) u127 127)
    have u117:= (RR (RR Zrg u63 63) u127 127)
    have u60:= (RR (RR (RR ZKq u124 124) u63 63) u127 127)
    have u28:= (RR u60 (RR u12 (RR u20 ZLq 20) 12) 60)
    have u44:= (RR u12 (RR u60 (RR u42 ZMq 42) 60) 12)
    have u52:= (RR u20 (RR u60 (RR u50 ZNq 50) 60) 20)
    have Taa:= RR (RR (RR (RR u1 Zna 1) u5 5) u17 17) u33 33
    have Tba:= RR u65 Zxg 65
    have Tca:= RR u65 Zyg 65
    have Tda:= RR u65 Zqa 65
    have Tea:= RR (RR (RR (RR u65 Zva 65) u69 69) u81 81) u97 97
    have Tga:= RR u1 ZPq 1
    have Tma:= RR u65 Zxa 65
    have Tpa:= RR u1 ZWq 1
    have Tta:= RR u65 Zya 65
    have Tva:= RR u65 Zza 65
    have Tza:= RR u65 ZBa 65
    have TCa:= RR u20 (RR u12 ZGg 12) 20
    have TDa:= RR u20 (RR u12 ZIg 12) 20
    have TEa:= RR u20 (RR u12 ZJg 12) 20
    have TFa:= RR u12 ZKg 12
    have TGa:= RR u20 (RR u12 Zca 12) 20
    have TTa:= RR Zir u5 5
    have TXa:= RR Zkr u69 69
    have TZa:= RR Zmr u69 69
    have Tab:= RR ZEa u69 69
    have Tkb:= RR u1 Zrr 1
    have Tob:= RR u65 Zvr 65
    have Tpb:= RR u65 Zwr 65
    have Tsb:= RR u42 (RR u12 ZWg 12) 42
    have Ttb:= RR u12 ZKa 12
    have Tub:= RR u42 (RR u12 ZLa 12) 42
    have Tvb:= RR u42 (RR u12 ZMa 12) 42
    have Twb:= RR u42 (RR u12 ZNa 12) 42
    have Tzb:= RR (RR ZOa u76 76) u106 106
    have TBb:= RR (RR Zyr u76 76) u106 106
    have TEb:= RR u12 Zch 12
    have TFb:= RR u12 ZXo 12
    have TGb:= RR u12 Zdh 12
    have THb:= RR u12 ZYo 12
    have TIb:= RR u12 ZZo 12
    have TLb:= RR u91 ZQa 91
    have TNb:= RR u91 ZRa 91
    have TOb:= RR u91 Zhh 91
    have TQb:= RR u12 ZBr 12
    have TRb:= RR (RR (RR u12 Zkh 12) u28 28) u44 44
    have TSb:= RR (RR (RR u12 Zlh 12) u28 28) u44 44
    have TTb:= RR (RR (RR u12 Zmh 12) u28 28) u44 44
    have TUb:= RR (RR (RR u12 ZTa 12) u28 28) u44 44
    have TWb:= RR ZDr u5 5
    have Tec:= RR ZJr u69 69
    have TGc:= RR u12 Zfp 12
    have THc:= RR u12 Zbb 12
    have TIc:= RR u12 Zyh 12
    have TJc:= RR u12 ZAh 12
    have TLc:= RR u96 Zcb 96
    have TMc:= RR u96 Zds 96
    have TNc:= RR u96 Zeb 96
    have TOc:= RR u96 Zes 96
    have TPc:= RR u96 Zfs 96
    have TQc:= RR Zfb u76 76
    have TUc:= RR u50 (RR u20 Zpb 20) 50
    have TVc:= RR u50 (RR u20 Zgs 20) 50
    have TWc:= RR (RR (RR Zhs u81 81) u84 84) u114 114
    have TXc:= RR (RR (RR Zqb u81 81) u84 84) u114 114
    have Tbd:= RR (RR Zis u17 17) u27 27
    have Tdd:= RR u91 Zks 91
    have Ted:= RR u91 Zls 91
    have Tfd:= RR (RR Zrb u84 84) u81 81
    have Tgd:= RR u20 ZIh 20
    have Thd:= RR u20 Zms 20
    have Tid:= RR (RR (RR u20 ZLh 20) u28 28) u52 52
    have Tjd:= RR (RR (RR u20 Zsb 20) u28 28) u52 52
    have Tkd:= RR (RR (RR u20 ZMh 20) u28 28) u52 52
    have Tld:= RR (RR (RR u20 ZNh 20) u28 28) u52 52
    have Tmd:= RR u21 Zns 21
    have Tnd:= RR u21 Zos 21
    have Tod:= RR u21 Zps 21
    have Tpd:= RR (RR (RR (RR u21 ZOh 21) u17 17) u5 5) u53 53
    have Tqd:= RR u85 Ztb 85
    have Trd:= RR u85 Zub 85
    have Tsd:= RR u85 Zvb 85
    have Ttd:= RR (RR (RR (RR u85 Zxb 85) u81 81) u69 69) u117 117
    have Tud:= RR u21 Zqs 21
    have Tvd:= RR u21 Zrs 21
    have Txd:= RR u21 ZRh 21
    have Tzd:= RR u21 Zts 21
    have TAd:= RR u85 Zzb 85
    have TBd:= RR u85 ZTh 85
    have TDd:= RR u85 ZAb 85
    have TEd:= RR u85 ZCb 85
    have TFd:= RR u85 Zus 85
    have TId:= RR u21 Zmp 21
    have TJd:= RR u21 Zvs 21
    have TKd:= RR u21 Zws 21
    have TLd:= RR u85 ZEb 85
    have TMd:= RR u85 ZZh 85
    have TNd:= RR u85 ZFb 85
    have TOd:= RR u85 ZGb 85
    have TUd:= RR u20 Zop 20
    have TVd:= RR u20 Zdi 20
    have TWd:= RR u20 Zpp 20
    have TXd:= RR u20 Zei 20
    have TYd:= RR u20 Zfi 20
    have TZd:= RR Zys u32 32
    have Tae:= RR u96 Zgi 96
    have Tbe:= RR u96 ZJb 96
    have Tce:= RR u96 Zhi 96
    have Tde:= RR u96 ZKb 96
    have Tee:= RR u96 ZLb 96
    have Tge:= RR u57 Zji 57
    have The:= RR u57 Zki 57
    have Tje:= RR u121 (RR u91 ZMb 91) 121
    have Tke:= RR u121 ZNb 121
    have Tme:= RR u121 (RR u91 ZOb 91) 121
    have Tpe:= RR (RR ZSb u28 28) u58 58
    have Tqe:= RR (RR ZUb u28 28) u58 58
    have Tye:= RR u91 ZDs 91
    have Tze:= RR u91 ZEs 91
    have TDe:= RR u91 Zbc 91
    have TEe:= RR u91 Zcc 91
    have TFe:= RR u91 Zdc 91
    have THe:= RR u91 ZGs 91
    have TIe:= RR u96 (RR u91 ZHs 91) 96
    have TLe:= RR u21 ZJs 21
    have TQe:= RR u85 ZNs 85
    have TVe:= RR Zti u32 32
    have TXe:= RR Zui u32 32
    have TZe:= RR u96 Zjc 96
    have Tbf:= RR u96 Zlc 96
    have Tcf:= RR u96 Zmc 96
    have Tdf:= RR u96 Znc 96
    have Tef:= RR u96 Zoc 96
    have Tgf:= RR u96 Zqc 96
    have Thf:= RR u96 Zrc 96
    have Tlf:= RR (RR (RR ZTs u32 32) u27 27) u63 63
    have Tmf:= RR u91 (RR u96 Ztc 96) 91
    have Tof:= RR u91 (RR u96 Zvc 96) 91
    have Tpf:= RR u91 (RR u96 Zwc 96) 91
    have Tvf:= RR u96 ZXs 96
    have Twf:= RR u96 ZYs 96
    have Tyf:= RR u96 ZIi 96
    have Tzf:= RR u96 ZDc 96
    have TAf:= RR u96 ZEc 96
    have TBf:= RR u96 ZFc 96
    have TCf:= RR u96 ZGc 96
    have TDf:= RR u96 ZHc 96
    have TFf:= RR u50 (RR u42 ZLc 42) 50
    have TGf:= RR u50 (RR u42 Zxp 42) 50
    have THf:= RR u50 (RR u42 ZQi 42) 50
    have TPf:= RR Zet u33 33
    have TQf:= RR Zft u33 33
    have TXf:= RR ZPc u97 97
    have Tbg:= RR (RR ZSc u44 44) u52 52
    have Tlg:= RR u37 Zrt 37
    have Tmg:= RR u37 Zst 37
    have Tng:= RR u37 Ztt 37
    have Tog:= RR (RR (RR (RR u37 ZTc 37) u33 33) u53 53) u5 5
    have Tpg:= RR u101 Zaj 101
    have Tqg:= RR u101 Zcj 101
    have Trg:= RR u101 Zfj 101
    have Tsg:= RR (RR (RR (RR u101 ZUc 101) u97 97) u117 117) u69 69
    have Ttg:= RR u37 Zut 37
    have Tug:= RR u37 Zvt 37
    have Tvg:= RR u37 Zwt 37
    have Txg:= RR u37 Zyt 37
    have Tyg:= RR u37 Zzt 37
    have Tzg:= RR u37 ZAt 37
    have TEg:= RR u101 ZXc 101
    have TGg:= RR u101 ZEt 101
    have TJg:= RR u37 Zkj 37
    have TKg:= RR u37 Zlj 37
    have TLg:= RR u37 Zmj 37
    have TMg:= RR u37 ZCp 37
    have TNg:= RR u37 Znj 37
    have TPg:= RR u37 Zoj 37
    have TQg:= RR u37 ZIt 37
    have Tsh:= RR u57 (RR u42 ZSo 42) 57
    have Tth:= RR u57 (RR u42 Zdd 42) 57
    have Tvh:= RR u121 Zfd 121
    have Twh:= RR u121 ZAj 121
    have Tyh:= RR u42 ZDj 42
    have Tzh:= RR (RR (RR u42 Zgd 42) u44 44) u58 58
    have TAh:= RR (RR (RR u42 Zid 42) u44 44) u58 58
    have TBh:= RR (RR (RR u42 Zjd 42) u44 44) u58 58
    have TCh:= RR (RR (RR u42 Zld 42) u44 44) u58 58
    have TDh:= RR ZHp u44 44
    have TEh:= RR ZJp u44 44
    have TFh:= RR ZKp u44 44
    have TPh:= RR u37 Zdu 37
    have TSh:= RR u37 Zgu 37
    have TUh:= RR u101 Zod 101
    have TWh:= RR u101 Zju 101
    have TZh:= RR u42 ZRj 42
    have Tai:= RR u42 ZSj 42
    have Tbi:= RR u42 Zlu 42
    have Tci:= RR u42 ZTj 42
    have Tdi:= RR u42 Zqd 42
    have Tei:= RR u42 Zrd 42
    have Tgi:= RR u42 Zsd 42
    have Tpi:= RR ZZj u106 106
    have Twi:= RR Zvu u63 63
    have TCi:= RR Zhk u127 127
    have TMi:= RR ZTp u44 44
    have TNi:= RR Zlk u44 44
    have TPi:= RR Znk u44 44
    have TYi:= RR u57 (RR u50 Zxd 50) 57
    have TZi:= RR (RR (RR (RR Zok u114 114) u117 117) u97 97) u81 81
    have Tbj:= RR u50 ZSu 50
    have Tcj:= RR (RR (RR u50 Zyd 50) u52 52) u58 58
    have Tdj:= RR (RR (RR u50 Zpk 50) u52 52) u58 58
    have Tej:= RR (RR (RR u50 Zzd 50) u52 52) u58 58
    have Tfj:= RR (RR (RR u50 Zqk 50) u52 52) u58 58
    have Thj:= RR Zrk u52 52
    have Tqj:= RR (RR (RR Zav u114 114) u124 124) u84 84
    have Ttj:= RR u50 ZHk 50
    have Tuj:= RR u50 Zcv 50
    have Twj:= RR Zev u53 53
    have TAj:= RR (RR ZNk u117 117) u114 114
    have TBj:= RR (RR ZZp u117 117) u114 114
    have THj:= RR (RR Zjv u117 117) u127 127
    have TMj:= RR ZVk u52 52
    have TNj:= RR ZWk u52 52
    have TWj:= RR u57 ZYk 57
    have TXj:= RR u57 Zqv 57
    have TYj:= RR u57 ZZk 57
    have TZj:= RR u57 Zgq 57
    have Tak:= RR u57 ZTd 57
    have Tbk:= RR u57 ZUd 57
    have Tdk:= RR u57 ZVd 57
    have Tek:= RR u57 ZWd 57
    have Tfk:= RR u57 ZXd 57
    have Thk:= RR u121 Zrv 121
    have Tjk:= RR u121 Zsv 121
    have Tkk:= RR u121 Ztv 121
    have Tlk:= RR u121 ZZd 121
    have Tmk:= RR u121 Zuv 121
    have Tok:= RR u121 Zwv 121
    have Tpk:= RR u121 Zxv 121
    have Trk:= RR u121 Zbe 121
    have Tsk:= RR u121 Zyv 121
    have Ttk:= RR u121 Zcl 121
    have Tvk:= RR u121 Zke 121
    have Tyk:= RR u57 (RR u60 ZBv 60) 57
    have Tzk:= RR u57 (RR u60 ZCv 60) 57
    have TBk:= RR u121 ZDv 121
    have TCk:= RR u91 (RR u121 ZEv 121) 91
    have TDk:= RR u91 (RR u121 ZFv 121) 91
    have TEk:= RR (RR (RR (RR u60 ZGv 60) u58 58) u52 52) u44 44
    have TFk:= RR (RR (RR (RR (RR u60 ZHv 60) u58 58) u52 52) u44 44) u28 28
    have TGk:= RR (RR (RR (RR (RR u60 ZIv 60) u58 58) u52 52) u44 44) u28 28
    have THk:= RR u57 Zjl 57
    have TIk:= RR u57 Zkl 57
    have TJk:= RR u121 Zoe 121
    have TKk:= RR u121 Znl 121
    have TLk:= RR (RR Zol u127 127) u117 117
    have TOk:= RR Zpl u58 58
    have TQk:= RR Zrl u58 58
    have TSk:= RR Ztl u58 58
    have Tbl:= RR u60 ZLv 60
    have Tcl:= RR u60 ZMv 60
    have Tel:= RR u96 ZOv 96
    have Tfl:= RR u96 ZPv 96
    have Tgl:= RR u96 ZQv 96
    have Tzn:= RR (RR Zof u63 63) u127 127
    have TEn:= RR (RR Ztf u63 63) u127 127
    have TJn:= RR (RR Zwf u63 63) u127 127
    have TLn:= RR (RR ZSf u63 63) u127 127
    have TPn:= RR (RR Zzo u63 63) u127 127
    have TRn:= RR (RR ZGo u63 63) u127 127
    have TTn:= RR (RR Zlg u63 63) u127 127
    have TUn:= RR (RR Zpg u63 63) u127 127
    have TWn:= RR (RR Zsg u63 63) u127 127
    have TXn:= RR (RR Ztg u63 63) u127 127
    have TZn:= RR (RR u91 Zac 91) (RR (RR u91 Zec 91) Tok 123) 89
    have Tbo:= RR ZVb (RR ZZb Tlk 122) 89
    have Tdo:= RR TEh Tsh 41
    have Teo:= RR Zif ZMe 207
    have Tgo:= RR Zxe (RR Zwe (RR u121 ZYd 121) 125) 122
    have Tho:= RR Zuq ZNl 205
    have Tio:= RR ZHm ZMe 207
    have Tpo:= RR Zbu (RR ZJj (RR u121 Zvv 121) 123) 105
    have Tzo:= RR (RR Ttd (RR u96 ZAi 96) 87) (RR u96 Zzi 96) 93
    have TBo:= RR (RR (RR (RR u57 Zbl 57) u58 58) ZIw 185) ZNl 205
    have TEo:= RR (RR Tpd ZUl 149) ZIl 199
    have TFo:= RR Ttd TAd 86
    have TJo:= RR Zef ZMe 207
    have TLo:= RR Zpm ZOe 213
    have TQo:= RR (RR Tog Zhm 165) ZHl 195
    have TRo:= RR TFk Tzk 59
    have TWo:= RR (RR Zve Tef 94) Tvk 122
    have Tbp:= RR ZVe ZMe 207
    have Tgp:= RR ZYu TCk 123
    have Tjp:= RR Tgo ZGd 118
    have Tlp:= RR Ztm ZNl 205
    have Tnp:= RR Tsg Zpu 109
    have Top:= RR Tpd ZVl 149
    have Ttp:= RR (RR (RR ZXb ZSs 94) Tvk 122) Tje 89
    have Tvp:= RR Tid TUc 18
    have TCp:= RR Tog (RR Taa (RR Zcf (RR ZKe ZLe 197) 198) 129) 165
    have TDp:= RR Tzh TFf 34
    have TIp:= RR Tcj Tdk 49
    have TMp:= RR (RR (RR (RR Tzh TIp 41) Zif 178) Zef 170) ZMe 207
    have TOp:= RR Ttd Tme 93
    have TRp:= RR Tpe TUc 18
    have TSp:= RR Zgm ZOe 213
    have TTp:= RR ZSe ZPe 215
    have TWp:= RR Tpd ZTl 149
    have TYp:= RR (RR Taa ZKe 129) ZLe 197
    have TZp:= RR TPn TFf 36
    have Tfq:= RR (RR Tzf TLd 88) TNd 95
    have Tkq:= RR (RR (RR ZRc u44 44) u52 52) TFf 34
    have Tmq:= RR TRb ZPa 11
    have Tpq:= RR ZWb Tje 89
    have Tqq:= RR Zrq ZPe 215
    have Tsq:= RR ZYe ZPe 215
    have TAq:= RR Tcj Tak 49
    have TBq:= RR Tog Zcf 165
    have TIq:= RR ZDm ZNe 211
    have TJq:= RR Tpe Twb 10
    have TKq:= RR Zaf ZNe 211
    have TMq:= RR (RR Zxn Tub 14) Twb 26
    have TPq:= RR ZRe TJo 208
    have TRq:= RR (RR Taa Zkq 129) ZJe 193
    have TSq:= RR Zyo TFf 36
    have TWq:= RR ZSl ZNe 211
    have Tbr:= RR Zvp Tme 89
    have Tgr:= RR Twi (RR Tog (RR ZDw (RR Zhm ZHl 195) 196) 165) 175
    have Tir:= RR (RR Ttd TZe 93) Tcf 86
    have Tjr:= RR TBh TFf 34
    have Tzr:= RR Ttd Tof 87
    have TAr:= RR Tzr Tmf 93
    have TFr:= RR (RR (RR ZIj Twh 105) TLb 75) TDk 123
    have TIr:= RR (RR Ttd (RR u96 Zpc 96) 86) (RR u96 Zkc 96) 93
    have TOr:= RR TCf (RR TDf (RR TIr Tof 87) 94) 95
    have Tbs:= RR (RR ZPu Zxu 111) ZSt 104
    have Ths:= RR Zjf ZNe 211
    have Trs:= RR TAf (RR TDf (RR (RR (RR Ttd Tde 86) Tof 87) Tmf 93) 88) 95
    have THs:= RR TBj TEg 102
    have TIs:= RR Taa (RR ZKl ZLl 203) 129
    have TQs:= RR TWn (RR Tzn TYd 8) 56
    have TVs:= RR (RR (RR TEe Tje 89) (RR TFe TNd 83) 95) Tje 89
    have TXs:= RR (RR Tea TLb 73) TOb 67
    have Tbt:= RR (RR ZRg Tva 71) Tta 68
    have Tdt:= RR (RR Ttd Tbf 93) Tgf 86
    have Tft:= RR (RR Zsc Tsd 93) Tqd 86
    have Tht:= RR Zqq ZPe 215
    have Tmt:= RR TXn (RR u60 ZKv 60) 62
    have Tot:= RR (RR TXc (RR u85 ZVh 85) 86) (RR u65 ZCg 65) 66
    have Tst:= RR (RR (RR Tpo ZUi 99) Zxu 111) Zcu 108
    have TDt:= RR (RR (RR Zzs u27 27) u17 17) Znw 153
    have THt:= RR Tog Zjm 165
    have TJt:= RR Zhu ZAw 173
    have TKt:= RR Zew ZNl 205
    have TLt:= RR (RR ZXq ZVv 131) ZNl 205
    have TOt:= RR Zcw ZOe 213
    have TQt:= RR Zaw ZPe 215
    have TVt:= RR (RR Tpd Ziw 149) ZJe 193
    have TWt:= RR (RR Tog Zbf 165) ZJe 193
    have TXt:= RR ZFw ZHl 195
    have TYt:= RR (RR Taa ZSv 129) ZHl 195
    have TZt:= RR Zdm ZLe 197
    have Tcu:= RR Zyw ZJl 201
    have Tdu:= RR (RR Taa ZTv 129) ZJl 201
    have Tgu:= RR (RR (RR (RR Zue (RR (RR ZWb TAd 82) Trk 89) 125) TBd 118) Zwi 94) Tvk 122
    have Tiu:= RR (RR Tpe (RR Tdj Tek 49) 25) TUc 18
    have Twu:= RR TDf (RR TAf (RR (RR (RR Ttd Tmf 93) Tce 86) Tae 87) 95) 88
    have Txu:= RR TCf Tof 95
    have TGu:= RR (RR (RR (RR ZWb TXc 82) Tke 89) Trd 86) (RR (RR ZWb Tma 82) Tke 89) 66
    have TSu:= RR (RR TCp Tth 45) (RR u57 (RR u42 Zed 42) 57) 9
    have TVu:= RR TUb (RR TCh TPq 170) 140
    have TZu:= RR Tej Zob 18
    have Tyv:= RR (RR Ttd Tae 87) Tce 86
    have TBv:= RR (RR THt Ztj 38) Zsj 39
    have TJv:= RR (RR Zrh (RR (RR (RR (RR ZAs (RR (RR ZJv Trk 125) TAj 118) 89) Zfr 102) Zer 86) Tot 82) 70) Tvk 122
    have TOv:= RR TBf (RR Tyv (RR (RR (RR Zvp ZEr 77) Tke 89) TKk 125) 93) 88
    have TXv:= RR (RR (RR (RR (RR ZVg Zeh 75) Twh 105) (RR u121 Zli 121) 89) Znh 77) Zah 74
    have Taw:= RR (RR ZAr u27 27) (RR Zbw (RR (RR Taa Zlq 129) ZIl 199) 200) 139
    have Tnw:= RR (RR (RR TUb (RR TAh (RR (RR TSu TCa 3) TDa 2) 41) 4) Tub 10) Tei 46
    have Tow:= RR Tyf TIe 92
    have Tuw:= RR (RR (RR (RR (RR TEe Tpf 95) TNb 75) TIe 92) Tje 89) TDk 123
    have TBw:= RR (RR TUb (RR TTb (RR (RR (RR (RR TUb (RR TTb (RR Tkd (RR (RR (RR Taw Tpa 3) Tsb 9) Tvb 2) 19) 11) 10) TTp 140) Tqq 148) (RR (RR (RR TIs TGb 3) Tsb 9) Tvb 2) 15) 11) 10) TTp 140
    have Tkx:= RR TEn (RR Tzn (RR (RR TEn (RR TJn (RR Tzn TOv 72) 79) 78) TNc 80) 72) 78
    have Tux:= RR TPi (RR TNj (RR Tjp Zpd 110) 54) 46
    have Tvx:= RR TJn Tpf 79
    have Txx:= RR (RR (RR (RR TAf TIe 92) Zab 80) Tvx 95) THc 15
    have TNx:= RR (RR TNi Zck 47) TZh 46
    have TOx:= RR TRb TEb 11
    have TPx:= RR TOx Tsb 10
    have TQx:= RR TIs TPx 9
    have Tty:= RR (RR (RR (RR Tpq (RR ZXb (RR (RR (RR Tid (RR TRb (RR (RR TFe ZPa 75) ZFh 83) 11) 19) ZIa 10) Zob 18) 74) 82) TIe 92) Tje 89) TDk 123
    have Tuy:= RR Tsg ZUi 103
    have Tvy:= RR (RR (RR (RR TGk (RR ZKw (RR ZMw (RR (RR ZNw (RR (RR (RR ZOw (RR (RR (RR Tux (RR (RR (RR (RR Tux (RR (RR (RR (RR (RR (RR (RR (RR TBv (RR (RR (RR TNi (RR Tkx Zck 15) 47) TZh 46) Tnw 14) 45) Ztj 38) Zsj 39) (RR TBw (RR (RR (RR TIs (RR (RR TRb (RR Tkx TEb 15) 11) Tsb 10) 9) TCa 3) TDa 2) 4) 204) Zwj 8) Tnw 14) Ztj 38) Zsj 39) 40) TTp 140) Txx 16) (RR Tvx (RR (RR TBv (RR TBw (RR (RR TQx TCa 3) TDa 2) 4) 204) TNx 45) 15) 95) 40) Txx 16) TTp 140) 216) TJo 170) TLo 176) 214) TIq 184) 212) 208) 188) Tcl 64) (RR TRn (RR (RR (RR TGk (RR ZOw (RR (RR (RR (RR (RR (RR Tpq (RR ZXb (RR (RR (RR (RR Tpq (RR TDe (RR (RR Tid ZFh 19) Zob 18) 83) 82) Tje 89) TDk 123) (RR (RR (RR (RR Tid (RR TJn (RR (RR (RR TFe Tmq 75) THc 16) ZFh 83) 15) 19) Tpf 79) ZIa 10) Zob 18) 95) 74) 82) TIe 92) Tje 89) TDk 123) Tqq 148) TTp 140) 216) 188) Tvk 122) ZCl 64) 107) 128) Tef 94
    have Twy:= RR (RR Tbg TFf 34) TGa 4
    have Tyy:= RR (RR ZUg ZMg 68) ZOg 70
    have TAy:= RR TEe TIe 92
    have TBy:= RR TAy Tje 89
    have TCy:= RR TBy TDk 123
    have TEy:= RR (RR Tea (RR (RR (RR TFe Tbt 83) TOb 75) TDk 123) 67) Tot 70
    have TNy:= RR Tow Tpf 95
    have TOy:= RR (RR (RR Zun (RR ZSm (RR (RR (RR Tpq (RR (RR TEy (RR Ttp Zah 74) 73) (RR Ttp Zbh 74) 66) 82) TIe 92) Tje 89) 72) 78) Tvk 122) Tuw 79
    have TSy:= RR (RR (RR (RR TOy THc 15) TIc 14) Zab 80) Zci 88
    have TMz:= RR (RR TTb TGb 11) TCa 4
    have TpA:= RR (RR TRn (RR (RR Tvy (RR (RR (RR (RR TGk (RR ZNw (RR (RR ZOw (RR (RR (RR (RR (RR TPi (RR (RR (RR (RR Tpq (RR ZXb (RR (RR (RR TQs (RR TUb (RR ZUg ZFg 68) 4) 72) ZIa 10) Tot 70) 74) 82) TIe 92) Tje 89) ZZc 104) 40) (RR (RR (RR (RR (RR TEn (RR TQs (RR TJv (RR (RR (RR (RR (RR Tpq TEy 82) Zah 73) Zbh 66) TIe 92) Tje 89) 74) 72) 78) Tei 14) Zpd 110) Tvk 122) Zci 88) 46) Zwg 120) Zci 88) TTp 140) 216) TLo 176) 214) 188) Tcl 64) Tvk 122) (RR (RR (RR TGk (RR ZKw (RR (RR (RR ZNw (RR (RR (RR (RR TPi (RR (RR (RR (RR Tpq (RR ZXb (RR (RR (RR TAh (RR Tdj Tdk 49) 41) ZIa 10) Zob 18) 74) 82) TIe 92) Tje 89) Zlv 54) 40) (RR (RR TEn (RR TQs TNc 72) 78) Tei 14) 46) Zwg 120) TLo 176) 214) Teo 178) TJo 170) 208) 188) Tcl 64) Tvk 122) 80) 24) (RR (RR Tvy (RR (RR (RR (RR (RR (RR Tyf (RR ZKn Tpf 79) 95) THc 15) Zab 80) TIe 92) (RR TSy TYd 8) 107) Zci 88) 24) Tef 94) 16) 107) Tef 94
    have TsA:= RR (RR (RR Zun Tuw 79) THc 15) TIc 14
    have TtA:= RR TVe Zpw 158
    have TxA:= RR TSk (RR TOk (RR (RR TtA TVt 194) TLe 29) 61) 30
    have TJA:= RR (RR (RR (RR (RR Tdj (RR TOk Tak 61) 49) Tio 190) Teo 178) Tdi 46) Ttj 54
    have TFB:= RR (RR (RR Zsf (RR Tir (RR (RR TVs Tmq 75) Tub 10) 87) 14) Tdf 78) TIe 92
    have TYB:= RR ZOn Tuw 79
    have TmC:= RR (RR (RR TJA (RR (RR (RR TNj (RR TSk (RR TOk (RR (RR (RR (RR (RR TtA TWt 194) TLe 29) THk 45) Ztj 38) Zsj 39) 61) 30) 40) (RR u50 (RR u20 ZDh 20) 50) 22) Ttj 54) 18) Tio 190) Tdi 46
    have TtD:= RR (RR (RR (RR TGk (RR ZKw (RR ZNw (RR ZMw (RR (RR (RR (RR (RR (RR ZFo (RR (RR (RR (RR TOk (RR (RR TAh (RR TmC Tub 14) 10) Tbk 41) 61) Tdi 46) (RR (RR (RR (RR (RR (RR (RR (RR TSk (RR TOk (RR TPi (RR (RR (RR TBv (RR Tpd (RR ZWl ZLl 203) 149) 204) TLe 29) THk 45) 40) 61) 30) (RR TPi Zlv 40) 54) (RR TxA TIc 14) 16) Tdi 46) TXd 22) TVd 23) Zmi 26) Ttj 54) 24) Ttj 54) 62) (RR (RR TGk (RR ZMw (RR (RR (RR ZOw (RR (RR ZKw (RR ZNw (RR (RR (RR (RR (RR (RR TXn (RR (RR TPi (RR (RR (RR TmC Tnw 14) Ztj 38) Zsj 39) 40) Tdi 46) 62) (RR (RR TGk (RR ZMw (RR (RR ZKw (RR (RR (RR (RR TYB THc 15) TmC 62) TIc 14) Zmi 26) 208) TIq 184) 212) 188) Tcl 64) 16) Zmi 26) TTp 140) TJo 170) TLo 176) 214) 208) TpA 126) 216) (RR (RR (RR TGk (RR ZKw (RR ZNw (RR (RR (RR ZOw (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR TDf (RR (RR ZRv u127 127) u124 124) 128) (RR (RR (RR TGk (RR ZKw (RR (RR ZNw (RR (RR ZOw (RR (RR (RR (RR (RR (RR TTb (RR TRb (RR (RR (RR (RR (RR (RR TWp (RR (RR (RR Zcn (RR ZQw TYd 56) 8) (RR Zsf TNc 78) 72) (RR (RR (RR TPi (RR TOk Zlv 54) 40) TIk 61) Tdi 46) 62) 29) TYp 198) Tsb 9) Tub 14) TCa 3) TDa 2) 10) 4) Zwg 120) TVd 23) TXd 22) (RR TJn (RR TXn (RR (RR (RR TJA (RR TPi (RR (RR (RR TBv TQx 204) TNx 45) TVc 2) 40) 18) Tdi 46) TGb 3) 62) 15) 11) TTp 140) 216) TLo 176) 214) Tio 190) 208) 188) Tcl 64) Tuw 79) 80) TIe 92) ZBu 112) Zwg 120) (RR (RR (RR Tow Tvx 95) THc 15) Zab 80) 16) Zci 88) TpA 126) (RR (RR (RR (RR (RR TFB (RR (RR TPi (RR TSk Zlv 54) 40) Tdi 46) 62) TDk 123) Zhc 30) TsA 16) Tdf 78) 94) TTp 140) 216) Tio 190) TLo 176) 214) 208) 188) Tcl 64) TpA 126) 24) TIq 184) 212) 188) Tcl 64) 107) TIq 184) TLo 176) Tio 190) TJo 170) 212) 214) 208) 188) Tcl 64) Zmi 26) TpA 126
    have TLD:= RR TJn (RR (RR (RR TWn (RR Tzn (RR (RR (RR (RR TOv (RR Tea (RR Tzo (RR (RR (RR (RR (RR Zar ZVi 99) (RR Tbt Zer 70) 83) Zgh 75) ZPg 71) ZLg 68) 86) 67) 95) Tyy 66) ZGp 104) Tel 128) 72) 120) ZSs 94) TXv 73) 79
    have TQD:= RR (RR (RR (RR Tea (RR (RR ZTg ZPg 71) ZLg 68) 67) Tyy 66) TXv 73) ZGp 104
    have TlE:= RR TPi (RR TNi (RR (RR (RR Twj (RR ZEw (RR Zym (RR TWt (RR (RR (RR ZOt (RR TAh (RR Tzh (RR (RR (RR (RR (RR TTb (RR Tjd (RR TRq Tpa 3) 19) 11) Tbj 18) Tsb 9) Tvb 2) TEa 4) 34) 10) 8) Tth 41) Tcu 168) 45) 202) 194) 182) TKg 39) Tvg 38) 47) 40
    have TGE:= RR (RR TGk (RR ZNw (RR (RR ZKw (RR (RR ZOw (RR (RR (RR (RR (RR TlE (RR (RR (RR (RR (RR (RR Zsf (RR ZOn (RR Zcn (RR ZQw TQD 120) 72) 79) 78) (RR TsA (RR (RR (RR (RR TLD Zci 88) Zab 80) THc 15) TJc 8) 78) 126) TJc 8) THc 15) TIc 14) Zab 80) 16) Txd 22) Zci 88) TTp 140) Tqq 148) 216) TJo 170) 208) TLo 176) 214) 188) Zga 36
    have TKE:= RR TsA (RR (RR (RR TLD Zab 80) THc 15) TJc 8) 78
    have TgF:= RR (RR (RR TGk (RR ZNw (RR (RR ZOw (RR (RR (RR (RR (RR (RR ZOt (RR Zuw (RR TWt (RR (RR TOy (RR (RR ZSm TNc 72) Tuw 79) 80) TNx 15) 45) 194) 168) Zci 88) Zcp 14) ZSs 94) (RR (RR TUb (RR (RR Ttp TIe 92) ZIa 74) 10) TEa 4) 8) TTp 140) 216) TLo 176) 214) 188) TGf 38) TKg 39
    have ThF:= RR Zvw TQo 196
    have TmF:= RR (RR (RR (RR TTb (RR Tjd Tpa 19) 11) TCa 4) TTp 140) Tqq 148
    have TDF:= RR TEn Tub 14
    have TEF:= RR (RR ZKw (RR (RR ZOw (RR (RR TEn Tnw 14) TTp 140) 216) TJo 170) 208) TKg 39
    have TcG:= RR TZd (RR Twj (RR Zkw TXt 196) 182) 152
    have TeG:= RR (RR TcG Tvg 38) Txd 22
    have TkG:= RR (RR Twj ZEw 182) TWt 194
    have TmG:= RR (RR TkG Tvg 38) Txd 22
    have TkH:= RR TkG Txd 22
    have TmH:= RR TZd (RR Zjw TVt 194) 152
    have ToH:= RR Twj Txd 22
    have TqH:= RR (RR ZXb TIe 92) Tje 89
    have TsH:= RR Tgr (RR TCp TGb 3) 15
    have TyH:= RR (RR (RR (RR TsA (RR (RR Tow Tdf 94) Tvx 95) 78) Zab 80) THc 15) Zci 88
    have TAH:= RR (RR ZOt TDp 36) Tth 41
    have TNH:= RR (RR TSk Tvd 30) (RR u50 Zdv 50) 54
    have TiI:= RR (RR TMp TGf 34) Tuj 54
    have TGJ:= RR TGk (RR ZNw (RR (RR (RR TNi TyH 16) (RR (RR TGk (RR ZNw (RR (RR ZKw (RR (RR ZOw (RR (RR (RR (RR (RR (RR (RR TMp (RR TSq (RR TGk (RR ZNw (RR (RR TNi (RR TPi (RR ZKw (RR (RR (RR TMp (RR (RR TEF TGf 38) (RR TGk (RR ZNw (RR (RR TNi (RR TPi (RR ZKw (RR TMp (RR TgF TFf 36) 34) 208) 40) 47) TLo 176) 214) 188) 78) 34) (RR TPi (RR TNi (RR (RR TmG (RR (RR Tzh TZp 34) Tth 41) 45) TKg 39) 47) 40) 54) TJo 170) 208) 40) 47) TLo 176) 214) 188) 126) 34) (RR TPi (RR TNi (RR (RR (RR TmG (RR TlE (RR TDp Tth 41) 36) 45) Txd 22) TKg 39) 47) 40) 54) (RR (RR TYB (RR (RR TSy TJc 8) Tef 94) 126) THc 15) 16) (RR TXn (RR TGk (RR ZKw (RR (RR (RR TMp (RR (RR ZNw (RR (RR (RR (RR TPi (RR TNi (RR TEF (RR TGk (RR ZNw (RR (RR (RR (RR (RR TPi (RR TNi (RR ZKw (RR (RR TMp (RR TgF Zga 36) 34) TGE 54) 208) 47) 40) TKE 16) Zci 88) TtD 56) TLo 176) 214) 188) 78) 47) 40) TKE 16) Zci 88) TLo 176) 214) TGf 38) 34) TGE 54) TtD 56) 208) 188) 126) 100) TtD 56) TTp 140) Tqq 148) 216) TJo 170) 208) TLo 176) 214) 188) (RR (RR (RR (RR TGk (RR ZNw (RR (RR TPi (RR (RR ZKw (RR (RR (RR (RR ZOw (RR (RR ZMw (RR (RR (RR TGk (RR ZKw (RR (RR (RR ZNw (RR (RR TPi (RR (RR (RR (RR ZOw (RR (RR (RR (RR TGk (RR ZKw (RR (RR ZNw (RR (RR TPi (RR (RR (RR (RR (RR (RR TZd (RR TmH (RR Zjw (RR Zmw (RR (RR (RR (RR TOk (RR Twi (RR TAH Tuj 38) 45) 54) Tcu 168) (RR ZCw ZJe 193) 175) TIk 61) 202) 194) 29) 152) TKg 39) (RR (RR TGk (RR ZKw (RR (RR ZNw (RR (RR TPi (RR (RR (RR ZOw (RR (RR Tgr (RR (RR TQk (RR Tgr THk 45) 61) (RR (RR (RR TVe (RR Tzh (RR Zam (RR (RR ZOt (RR Zxw ZIl 199) 168) TFf 36) 200) 34) 158) Tth 41) Tnw 14) 30) 45) TTp 140) 216) Tio 190) TKg 39) 40) TLo 176) 214) TJo 170) 208) 188) Tod 29) 23) TJo 170) TNH 22) Tio 190) 40) TLo 176) 214) TiI 38) 208) 188) (RR (RR (RR (RR (RR (RR TZd (RR ZOt (RR (RR (RR (RR (RR (RR (RR Tzh (RR TQk Tbk 61) 41) ZHm 190) Zef 170) ZMe 207) TVe 30) TFf 34) Tod 29) 36) 23) Zuw 168) Zpw 158) Zjw 152) TWt 194) TNx 45) 15) Tnw 14) TTp 140) 216) TNH 22) Tio 190) TKg 39) 40) TLo 176) 214) TJo 170) TiI 38) 208) 188) (RR (RR (RR (RR TUb (RR TTb (RR (RR (RR (RR TsH (RR TxA (RR (RR (RR Tzh (RR (RR Taw TmF 3) Tbj 18) 34) TNx 15) Tth 41) 54) 45) Tsb 9) Tub 14) (RR (RR (RR (RR (RR (RR ZQq ZUv 130) ZNe 211) THf 34) Tvb 10) TDa 4) TVc 18) 2) 11) 10) TUd 23) Zor 6) TEa 4) 8) TiI 38) 212) TTp 140) 216) TJo 170) TNH 22) Tio 190) 208) TKg 39) 40) TLo 176) 214) 188) TyH 16) Zmi 26) TtD 56) 62) 47) TLo 176) 214) 188
    have THJ:= RR TJn Tuw 79
    have TJJ:= RR (RR TUb Tvb 10) TDa 4
    have TRJ:= RR TAh (RR TCh (RR TSu TGf 38) 34) 41
    have TlK:= RR TCp Tsb 9
    have ToK:= RR Tzh (RR TAh (RR TlK TGf 38) 10) 34
    have TXK:= RR (RR Tbo Tir 94) TIe 92
    have TQL:= RR (RR TUb Tga 10) TDa 4
    have TVL:= RR (RR (RR TUb (RR TTb (RR TIs Tkb 9) 11) 10) TVc 2) Thd 4
    have TWL:= RR (RR Zsf Tdf 78) Tef 126
    have TYL:= RR (RR TqH Tef 94) Tvk 122
    have TpM:= RR TFk TYj 59
    have TrN:= RR ZOw TTp 216
    have TtN:= RR TFk (RR TTb TrN 140) 188
    have TKN:= RR ToH Tvg 38
    have TQN:= RR TWn (RR TPn (RR TUn (RR (RR (RR ZXu TBk 123) Zht 99) ZZu 116) 115) 100) 120
    have TRN:= RR ZGw TYp 198
    have TQO:= RR TYt TEb 9
    have TRO:= RR TTb TQO 11
    have TuP:= RR TUb (RR TXK ZIa 74) 10
    have TwP:= RR (RR TuP Thd 4) Zob 82
    have TUP:= RR Zqm (RR (RR (RR Zmm (RR (RR (RR (RR (RR Zqm (RR (RR (RR Zmm (RR (RR (RR Tdj (RR (RR (RR (RR TZd (RR TTb (RR Zkw TQO 196) 11) 152) TVc 2) Thd 4) Tud 22) 18) (RR Zqm (RR (RR (RR Zmm (RR (RR (RR TZd (RR Zkw (RR (RR ToH (RR (RR Tej (RR (RR TRO TVc 2) Thd 4) 18) Tyg 34) 38) TXt 182) 196) 152) Txd 22) Teo 178) 208) TMz 3) TTp 140) 216) 54) Teo 178) 208) TMz 3) TTp 140) 216) (RR (RR (RR (RR (RR Zdp (RR (RR (RR (RR Tdj TwP 18) (RR Zmm (RR (RR Zqm (RR (RR ToH (RR (RR Tej TwP 18) Tyg 34) 38) TTp 140) 216) Teo 178) 208) 54) (RR ZEw (RR Zzm (RR TRq (RR (RR Tjd TDa 4) TVL 18) 2) 204) 194) 182) TEb 9) 11) TKd 7) TId 19) TJd 31) ZWh 87) 23) Tqq 148) Tht 143) Teo 178) 208) TMz 3) TTp 140) 216
    have TVP:= RR TRO TMz 3
    have TaQ:= RR (RR (RR Tpq Tef 94) Tvk 122) TIe 92
    have TbR:= RR TKN (RR ZEw (RR ZGw (RR (RR Tej (RR (RR (RR (RR TRq TPx 9) TQL 2) TMz 3) (RR ZOl (RR ZQl (RR (RR (RR Zdp (RR Tjd (RR (RR (RR TYp TDa 2) TGb 3) TEb 9) 4) 11) TWq 148) TKt 143) 212) 206) 140) 34) (RR ZGw (RR Zzm (RR (RR (RR TVL TMz 3) (RR ZOl (RR (RR Zdp (RR (RR TYp TGb 3) TEb 9) 11) TKt 143) 206) 140) TVc 2) 204) 198) 18) 198) 194) 182
    have TcR:= RR TXn TaQ 126
    have TBR:= RR TTa TMg 39
    have TbS:= RR (RR ZOt Tmg 38) Tng 39
    have TrT:= RR Tbd (RR Zhw Tdu 202) 147
    have TKT:= RR (RR TFe TIe 92) Tje 89
    have TlU:= RR TcR Zob 82
    have TQU:= RR (RR TGJ (RR (RR (RR THJ (RR (RR (RR (RR TFk (RR ZOw (RR ZKw (RR ZNw (RR (RR (RR (RR TMi (RR (RR (RR (RR (RR (RR (RR (RR TRb (RR (RR TUb (RR TAh (RR TCh (RR (RR (RR (RR Tdj ToH 54) Ttg 38) Tdk 49) Thd 18) 34) 41) 4) (RR TRN TEb 9) 182) 11) TMz 3) TJJ 2) (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR TMp (RR (RR (RR TZd (RR ZOt (RR (RR (RR (RR (RR ZYr TWb 13) Tlf 31) TMg 7) Tng 45) Tnd 29) 39) 22) TFf 36) Ttg 38) 34) TeG 54) (RR (RR (RR (RR ZYr (RR TWb (RR (RR TAH Tmg 38) Tng 39) 45) 13) TKd 7) TJd 31) Tod 29) 23) Zww 168) Zlw 152) Zdw 141) Zrw 159) TYp 198) Tub 14) Tsb 9) 10) Teo 178) TMz 3) TJJ 2) TJo 170) 40) TLo 176) Tht 143) TTp 140) 214) 208) 216) 188) THc 16) (RR (RR (RR (RR (RR (RR (RR TMi (RR (RR (RR (RR TMi (RR (RR (RR (RR Tdj (RR Tcj (RR (RR (RR (RR (RR (RR TZd (RR Zkw (RR TVP (RR ZRe (RR ZOl (RR (RR (RR TYt (RR (RR (RR TAh Zef 170) ZMe 207) Tsb 10) 9) (RR (RR (RR TZd (RR Zjw (RR TmH (RR TWt (RR TJt ZCr 13) 45) 29) 194) 152) (RR (RR TLt TMg 7) TJg 35) 39) TGb 11) 3) TTp 216) 206) 208) 140) 196) 152) Ttg 38) TVc 2) Tgd 19) Thd 4) Tud 22) 34) 18) TeG 54) THc 16) (RR (RR (RR (RR (RR (RR Tdj (RR (RR (RR TuP (RR ZRe (RR (RR TXK (RR TAh ZIa 10) 74) TJo 170) 208) 140) Thd 4) Zob 82) 18) TbR 54) TKd 7) TId 19) TJd 31) ZWh 87) 23) 40) TUP 176) THc 16) (RR Zlf (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR TTb (RR TRb (RR (RR (RR (RR (RR (RR TZd (RR (RR (RR Zdp TBR 7) Tlf 31) Tnd 29) 22) Zlw 152) ZYv 135) Zrw 159) (RR TYp (RR (RR ZXr (RR ZWr (RR (RR TTa (RR (RR (RR (RR (RR TZd (RR Tlf Tnd 29) 22) Zsw 159) Zjw 152) (RR ZZv ZIl 199) 200) (RR ZXv ZJe 193) 194) 135) TMg 39) 7) 31) (RR u1 Zsr 1) 13) 9) 198) TDa 2) 10) 4) TMz 3) (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR TZd (RR (RR (RR (RR (RR Tjd (RR (RR (RR (RR (RR (RR (RR ZYr TBR 7) TWb 13) TbS 45) ZXa 14) TQb 10) TGa 36) Tlf 31) 4) Tvd 30) (RR u21 Zss 21) 6) Tnd 29) Tbd 19) 22) Zhw 147) Zww 168) Zlw 152) Zdw 141) ZYv 135) Zrw 159) Tdu 202) TYp 198) TEb 9) TJJ 2) 11) TMz 3) (RR (RR (RR (RR (RR (RR Tjd (RR Zdp (RR ZYr (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR TWb (RR ZXa (RR (RR ZCa u5 5) (RR u37 Zxt 37) 38) 6) 14) TbS 45) (RR ZQs u32 32) 30) Zww 168) ZZl 158) Zdw 141) ZWv 134) TYp 198) TEb 9) TQb 10) TDa 2) TGa 36) 13) 11) 4) TKd 7) TId 19) TJd 31) Tmd 22) Tod 29) 23) (RR (RR (RR (RR (RR TuP (RR (RR (RR TZd Zkw 152) ZWh 23) TVP 196) 87) TVc 2) Thd 4) Tud 22) Zob 82) 18) Zmi 26) TMz 3) (RR ZTe ZPe 215) 142) Tht 143) Tqq 148) TTp 140) 216) 178) 40) TUP 176) THc 16) Tyk 51) TYj 41) TXj 49) TWj 61) 59) (RR (RR (RR (RR (RR (RR TMi (RR (RR (RR (RR (RR TTb (RR (RR TcR (RR (RR TKT (RR (RR Tjd (RR ZUe (RR (RR (RR (RR (RR TFk (RR (RR (RR (RR Tdj (RR TmG (RR TbR (RR TJt ZSr 13) 31) 45) 54) TYj 41) TXj 49) TWj 61) 59) ZMw 188) Teo 178) Tqq 216) TWq 212) 208) 148) ZFh 19) 83) Zob 18) 82) ZPa 75) 11) TDk 123) (RR ZRe (RR (RR (RR (RR (RR TFk (RR (RR (RR (RR (RR Tdj (RR TKN (RR TmG (RR ZEw (RR TJt (RR TVt ZCr 29) 13) 194) 45) 182) 54) TlU 18) TYj 41) TXj 49) TWj 61) 59) ZNw 188) Teo 178) TTp 216) TOt 214) 208) 140) ZMt 39) Znr 7) 40) (RR Zqm (RR Zmm (RR Znm (RR (RR (RR (RR (RR (RR TTb (RR TFk (RR (RR (RR (RR TcR (RR (RR Tej (RR Tjd (RR TrT TQL 2) 19) 34) Zob 18) 82) Tyk 51) TXj 49) TEb 9) 59) 11) TMz 3) (RR ZLw ZMl 209) 188) Teo 178) Tqq 148) TTp 140) 210) 208) 216) 176) THc 16) TEa 4) TWd 22) TUd 23) 8) 15) (RR TGJ (RR (RR (RR (RR (RR (RR (RR TGJ (RR (RR (RR THJ (RR (RR (RR (RR (RR TFk (RR ZOw (RR (RR (RR ZKw (RR (RR (RR (RR TRJ (RR (RR (RR THt (RR (RR ZOw (RR (RR ZKw (RR (RR (RR (RR (RR TCh (RR Tzh (RR (RR (RR Tbo TZu 82) Tdk 49) ZIa 74) 41) 10) Teo 178) TJo 170) (RR TFB Tef 126) 94) TIe 92) 208) TTp 140) 216) TGf 34) 38) TIs 204) Tsb 9) 10) TDk 123) TJJ 2) TJo 170) 208) TMz 3) TTp 140) 216) 188) (RR (RR (RR (RR (RR Tzh (RR TAh (RR (RR (RR (RR (RR (RR THt (RR (RR (RR (RR TIs (RR (RR TZd (RR (RR (RR TMz (RR (RR (RR ZOl TLt 206) TId 19) TPf 35) 140) Zhr 7) TCa 4) 23) Zcm 163) 3) Zmw 152) TsH 11) TQo 196) 204) (RR (RR Tog Zim 165) ZJl 201) 202) Tsb 9) THf 2) TGf 38) TFf 36) 10) 34) (RR Zhf (RR Zff (RR (RR (RR (RR (RR (RR TUb (RR TRb (RR (RR (RR Tdj (RR Tej (RR TsH Tyg 38) 34) 54) TEb 9) Thd 18) 11) 4) (RR (RR (RR (RR (RR (RR THt (RR TZd (RR (RR (RR Tej (RR TXK Zob 82) 18) ZWh 87) TGf 34) 23) 38) Zkw 152) TIs 204) TYt 196) Tsb 9) ZIa 74) 10) TMz 3) TJJ 2) Ths 178) TTp 140) 212) 216) 170) Tyk 51) TYj 41) TXj 49) 59) (RR (RR (RR (RR (RR (RR TFk (RR (RR (RR Tdj (RR Zlf (RR Zkf (RR (RR (RR (RR ToK TJJ 2) (RR Zgf ZOe 213) 170) TmF 3) TTp 140) 214) 216) 178) TYj 41) TXj 49) 59) (RR ZKw (RR (RR ZOw (RR ZKw (RR (RR (RR (RR ToK TMz 3) TJJ 2) TJo 170) TTp 140) 208) 216) (RR (RR (RR Tdj (RR Tej (RR (RR (RR Tpd (RR Tog (RR ZVl (RR Zim ZJl 201) 202) 165) 149) Tyg 38) Txd 22) 34) 54) Tdk 49) Teo 178) 41) 208) 188) Tud 18) Txd 54) Tmd 23) Tnd 29) 22) Zek 39) Zck 45) 15) ZFu 16) Tbl 62) 64) TtD 56) (RR THJ (RR (RR (RR THJ (RR (RR (RR (RR (RR (RR (RR (RR TTb (RR TUb (RR (RR (RR (RR (RR (RR (RR (RR TsH (RR (RR TWp (RR (RR (RR (RR (RR (RR Tzh TpM 41) ZOw 188) Zhf 170) (RR (RR (RR Zpr (RR (RR (RR (RR TFk (RR (RR (RR (RR ZMs Zow 157) ZPe 215) TWj 61) TZj 25) 59) ZKw 188) TMp 208) (RR u37 ZVc 37) 54) 6) TQt 136) TGf 34) 216) (RR ZRs u32 32) 30) TGf 34) 29) ZZl 158) 38) TYp 198) Tub 14) ZTr 13) TEb 9) ZUr 7) ZVr 31) TJJ 2) 10) 11) TMz 3) TEa 4) (RR ZRe (RR ZOl (RR ZQl (RR (RR (RR (RR (RR (RR (RR TFk (RR (RR (RR (RR Tzh (RR TAh (RR (RR (RR (RR (RR TBq (RR (RR Tdj (RR (RR TYp (RR (RR (RR TLt ZWo 7) TPf 35) Tgd 19) 3) TZt 163) 18) TsH 11) 198) TkG 54) Tsb 9) THf 2) TGf 38) 10) 34) Tyk 51) TYj 41) TXj 49) 59) Twy 36) ZNw 188) TKq 164) Teo 178) TJo 170) TOt 214) 212) 206) 208) 140) TEa 4) TWd 22) TUd 23) Zmi 26) 15) Zek 39) Zck 45) 15) 8) ZEu 40) ZFu 16) TtD 56) Tbl 62) 64) 47) Tbl 62) 64) TtD 56
    have TSU:= RR (RR Tfj Tzg 54) Txg 34
    have TUU:= RR TcG Txd 22
    have TlV:= RR THJ Zek 15
    have TyV:= RR (RR (RR (RR TGk (RR ZOw (RR (RR (RR TTb (RR TUb (RR (RR (RR (RR TsH TlV 39) TPh 45) TVc 2) Tkb 9) 10) 11) Thd 4) TTp 140) 216) 188) ZCu 64) ZDu 16) Tci 38
    have TQV:= RR THt (RR (RR TIs TOx 9) TlK 10) 204
    have TUV:= RR (RR (RR (RR Tgr TQV 15) TPh 45) TlV 39) TDa 2
    have TxW:= RR (RR Tbo TWL 94) TIe 92
    have TzW:= RR (RR Zdp TKd 7) TJd 31
    have TiX:= RR TYB TYL 126
    have TjY:= RR (RR (RR TAy Tvx 95) TDk 123) Tje 89
    have THZ:= RR TWn (RR TPn (RR TUn (RR Tzn (RR (RR (RR Zot ZGp 104) Zht 99) ZZu 116) 72) 115) 100) 120
    have TMZ:= RR TQU (RR (RR (RR TQU (RR (RR (RR (RR (RR (RR (RR TTb (RR TRb (RR (RR TTb (RR TRb (RR (RR (RR (RR TlK Tci 38) TZh 45) TCa 3) TDa 2) 10) 4) (RR (RR (RR (RR (RR (RR (RR TiX (RR (RR (RR TFk (RR (RR Tej (RR Zlf (RR (RR (RR (RR (RR (RR (RR (RR (RR TZd (RR (RR (RR ZXr TWb 13) Tlf 31) Tnd 29) 22) Zlw 152) Zdw 141) Zrw 159) TYp 198) Tsb 9) Tei 14) TzW 23) Tht 143) 216) 178) TXj 49) 59) (RR ZOw (RR ZKw (RR (RR (RR (RR Tfj TUU 54) TzW 23) Teo 178) Tht 143) 208) 216) 188) Tyh 34) 15) Tng 45) Tlg 38) ZIa 74) TEa 8) TCa 3) TDa 2) 39) 10) 4) (RR ZRe (RR ZOl (RR ZQl (RR (RR (RR (RR (RR (RR (RR TFk (RR (RR (RR Tdj (RR THJ (RR (RR ToH (RR (RR ZEw (RR (RR Zdp (RR ZWr (RR (RR (RR Tlf Zsw 159) TEo 200) (RR u21 ZKs 21) 29) 13) 31) (RR TUU (RR (RR (RR (RR Tjd Tbd 19) ZWo 3) TEa 4) (RR Zfw ZJe 193) 147) 8) 7) 194) TzW 23) 182) Txd 22) 15) 54) Tyk 51) TXj 49) 59) TSU 38) ZNw 188) TWq 148) TKt 143) Teo 178) TOt 214) 212) 206) 208) 140) (RR (RR TcR (RR (RR TKT (RR (RR TjY (RR (RR (RR (RR TjY (RR (RR (RR (RR TKT (RR (RR (RR (RR (RR (RR TjY (RR (RR (RR (RR Tjd (RR TUb (RR ZUe (RR (RR (RR (RR (RR (RR TiX (RR (RR TFk (RR (RR (RR Tej (RR (RR TCp TZh 45) TQL 2) 34) TXj 49) TMz 3) 59) TSU 38) 15) ZMw 188) Teo 178) Tkb 9) ZIa 74) TWq 212) 208) 10) 148) (RR (RR (RR (RR THt Tci 38) TZh 45) TIs 204) TDa 2) 4) TEb 9) TMz 3) 15) ZPa 75) (RR (RR (RR (RR (RR Tjd (RR (RR (RR (RR TWn (RR TPn (RR Tzn (RR ZGa ZGp 104) 72) 100) 120) TEa 8) TGa 36) ZFg 68) 4) (RR ZUe (RR (RR (RR (RR TFk (RR (RR Tej (RR Tdj (RR (RR ToH TRN 182) TQL 2) 54) 34) TXj 49) 59) ZMw 188) Teo 178) TWq 212) 208) 148) (RR (RR Tab TOd 87) Tva 67) 71) Tlg 38) ZGt 103) 39) TMz 3) Zci 88) ZFh 19) 83) TDk 123) ZZa 79) TEb 9) 15) ZPa 75) (RR (RR ZRe (RR ZQl (RR (RR (RR (RR (RR (RR Tjd (RR TFk (RR (RR (RR (RR Tdj (RR ToH ZGw 182) 54) TYp 198) TXj 49) TDa 2) 59) 4) TSU 38) ZNw 188) TWq 148) Teo 178) TOt 214) 212) 208) TGb 3) 140) TEb 9) 15) ZFh 19) 83) Tot 70) 82) ZPa 75) 11) TDk 123) TlU 18) (RR (RR TGk (RR ZKw (RR (RR ZOw (RR (RR (RR (RR (RR (RR (RR (RR (RR TGk (RR ZKw (RR (RR (RR (RR ZOw (RR (RR (RR (RR (RR (RR (RR (RR TTb (RR TUb (RR (RR (RR (RR (RR TsH (RR (RR Tfj Tga 34) TVc 18) 2) (RR TkH Tzg 38) 54) TPh 45) Tkb 9) (RR (RR (RR Tfj (RR (RR (RR (RR (RR ToH (RR TkH (RR TUU (RR Zzm (RR (RR (RR Zpr (RR (RR Zdr u5 5) ZLr 14) 6) (RR Znq ZLl 203) 134) TQg 7) 204) 8) 39) 182) Tzg 38) TPh 45) (RR TUU (RR Zpr (RR u1 ZOq 1) 6) 8) 2) Txd 22) 54) Tyh 34) TQg 7) 39) 10) 11) TSU 38) TUV 4) Zik 40) TTp 140) TQt 136) TmF 3) ZDu 16) 216) TSU 38) TyV 18) Teo 178) 208) 188) ZCu 64) (RR (RR Tjd TUV 4) TId 19) 23) TSU 38) TmF 3) TyV 18) ZDu 16) TTp 140) Tqq 148) 216) Teo 178) 208) 188) ZCu 64) 47) TyH 16) 46) TtD 56) Tdi 62) 46
    have TPZ:= RR (RR TAh (RR u1 Ztr 1) 41) Tsb 10
    have Teab:= RR ZQw (RR Zsf (RR Zyo (RR Zcn (RR (RR (RR (RR Tyf (RR ZUg (RR (RR (RR Ttd Zer 86) Tmf 93) Tof 87) 70) 95) Tee 88) ZGp 104) TNc 80) 72) 100) 78) 120
    have Tvab:= RR (RR (RR (RR (RR (RR Teab (RR (RR TYL (RR TaQ (RR Tty (RR (RR TXc (RR (RR (RR (RR Tgo (RR TGk ZCl 64) 128) ZMw 188) TDd 118) TWq 212) 86) Tma 66) 148) 82) 74) Tvk 122) 126) TIe 92) TEa 8) TGa 36) ZFg 68) TWL 94
    have TCab:= RR Tld (RR ZUe (RR (RR (RR (RR Tej (RR TFk TXj 59) 49) ZMw 188) Teo 178) TWq 212) 208) 148
    have Trcb:= RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR TUb (RR (RR (RR TxW (RR TCab Zob 18) 82) Tyh 34) ZIa 74) 10) Tvab 4) Zpd 110) (RR ZRe (RR ZQl (RR (RR (RR (RR (RR (RR TGk (RR TFk (RR (RR (RR (RR (RR (RR (RR (RR Tld (RR Tkd (RR (RR (RR TQN (RR (RR ZWb Tsk 89) Tjk 122) 113) ZFh 83) Zob 82) 19) 18) (RR (RR (RR (RR (RR Teab (RR (RR (RR Tzh (RR TBh (RR (RR (RR Zve (RR ZXb Trk 89) 125) ZIa 74) Zpd 110) 10) 46) Tvk 122) (RR THZ ZOi 98) 34) 126) TEa 8) ZFg 68) TWL 94) TIe 92) 4) TIe 92) Twy 36) Tyk 51) TYj 41) ZGu 40) ZCl 128) 59) 64) ZNw 188) TKq 164) TWq 148) TJo 170) TOt 214) 212) 208) 140) TWL 94) TtD 56) TMZ 24) Tdi 62) Tei 14) (RR (RR (RR TGk (RR ZNw (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR Zyo (RR ZHq (RR ZWm (RR ZJn (RR (RR (RR Tgo (RR (RR TBf Tzo 95) ZId 86) 118) Tee 88) Tel 128) 79) 72) 120) 126) (RR (RR (RR ZQw (RR Zcn (RR (RR (RR (RR (RR (RR Zsf (RR ZOn (RR Zcn TQD 72) 79) 78) TJc 8) THc 15) TIc 14) Zab 80) Tee 88) 72) 120) TJc 8) (RR TsA (RR TWn (RR (RR (RR (RR ZBq (RR TJv TNc 80) 72) (RR (RR Tgo (RR (RR (RR Zve Tvk 122) ZSs 94) (RR (RR (RR (RR ZAs (RR Zve Trk 125) 89) Tef 94) Tvk 122) (RR (RR (RR (RR (RR TXc (RR ZRr (RR Zrh (RR (RR (RR ZKr u69 69) TLc 79) Tca 73) 80) 77) 66) Tot 70) TJk 109) TKk 93) ZId 86) 82) 125) 118) Tel 128) 120) (RR (RR (RR Tgo (RR (RR TaQ TXc 82) ZId 86) 118) Tel 128) Zbh 66) 74) TWL 94) 120) 78) 126) 100) TWL 94) TIc 14) TJc 8) THc 15) Zab 80) Twy 36) Tdi 62) TSp 164) 214) 188) ZIu 64) ZHu 40) 16) Zpd 110) TtD 56
    have Tzcb:= RR (RR (RR TRJ (RR ZOt (RR (RR Zww TYp 198) Tsb 9) 168) 10) TEa 8) TCa 3
    have TBcb:= RR (RR TMp Tvg 54) Ttg 34
    have TScb:= RR (RR (RR (RR TTb (RR Tld (RR Tkd (RR (RR (RR (RR (RR TBq (RR Tzh (RR (RR TOk Tbj 54) TSh 61) 34) 45) TSu 41) TYp 198) Tpa 3) TPZ 9) 19) 18) 11) Tzcb 4) TJJ 2) TKg 39
    have TEeb:= RR (RR (RR TqH TWL 94) Tub 14) ZIa 74
    have Tlfb:= RR (RR (RR TVu (RR (RR TGk (RR (RR Tbg (RR TPi (RR Znm (RR Zfm ZMl 209) 210) 176) 164) (RR ZOw (RR ZKw (RR (RR (RR (RR (RR (RR TTb (RR Tkd (RR Tzh (RR TSu Tpa 3) 41) 19) 11) TJo 170) Tqq 148) TTp 140) Zad 39) TBcb 38) 208) 216) 40) 188) Tvb 2) 10) TFf 34) TGa 4
    have Tyfb:= RR THJ THc 15
    have TDfb:= RR TXn (RR TaQ (RR TYL (RR (RR (RR TUb (RR Tld (RR ZQl TWq 212) 148) 140) Zob 18) ZIa 10) 74) 82) 126
    have TSgb:= RR (RR ZVu Tdd 83) Zhv 119
    have TTgb:= RR TRn (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR TGk (RR ZOw (RR ZKw (RR ZNw (RR (RR (RR (RR (RR (RR (RR TPi (RR TNi (RR (RR (RR (RR (RR Tld (RR TUb (RR (RR (RR TxW Tub 14) ZIa 74) Zob 82) 10) 18) Tzcb 4) TScb 62) TKg 39) TBcb 38) 47) 40) TJJ 2) TLo 176) Tio 190) TJo 170) Tqq 148) TTp 140) 214) 208) 216) 188) (RR (RR (RR (RR (RR TUb TEeb 10) (RR (RR (RR TFk (RR (RR (RR Tvab (RR (RR (RR TRb (RR TAh (RR (RR Zhf (RR (RR (RR Tty Tir 94) Tqq 148) TVs 87) 216) ZPa 75) 170) 11) TIe 92) Tub 10) 14) TYj 41) ZAv 123) 59) (RR (RR (RR (RR (RR ZKw (RR ZJw (RR ZNw (RR (RR (RR (RR Tvab (RR TMi (RR (RR TAh (RR TRJ (RR TCh (RR (RR (RR (RR (RR (RR THZ Thj 51) ZOi 98) TJg 35) TLg 55) Tdk 49) TYj 59) 34) 39) 41) Tub 10) 40) 14) TLo 176) Tlp 179) TJo 170) 214) 206) 208) TJJ 2) ZFg 68) TCa 3) TEa 8) 188) (RR (RR (RR (RR TFk (RR (RR (RR Tvab (RR THJ (RR (RR (RR (RR (RR TAh (RR (RR THt (RR Zff (RR (RR TcR (RR TZu Ths 178) 82) TGf 34) 212) 38) TIs 204) 170) Zek 39) Zck 45) TPx 9) Tub 10) 15) 14) TYj 41) TXj 49) 59) (RR (RR (RR ZKw (RR (RR Tvab (RR (RR TRb (RR TRJ (RR (RR Taw Zek 15) TPZ 9) 39) 11) Tub 10) 14) TJo 170) 208) TJJ 2) TCa 3) 188) TJJ 2) TCa 3) 47) 4) (RR ZRe (RR (RR (RR (RR TFk (RR (RR TAh TEeb 10) TYj 41) 59) ZNw 188) TJo 170) TOt 214) 208) 140) (RR TXn Tvk 126) 122) Tbl 62) 64) TtD 56) TMZ 24) Trcb 46) (RR (RR (RR TVu (RR (RR TCab (RR (RR (RR Tlfb (RR TxW Tbl 62) 64) Zob 82) ZIa 74) 18) (RR (RR TVu Tub 10) Tei 46) 14) 10) TFf 34) TGa 4) 36) TMZ 24) Trcb 46) Tyfb 16) (RR (RR (RR (RR (RR (RR (RR (RR TGk (RR (RR ZOw (RR ZKw (RR ZNw (RR (RR (RR (RR (RR (RR TPi (RR TNi (RR (RR (RR (RR (RR THJ (RR TDfb (RR (RR (RR (RR (RR ZOt Zww 168) TYp 198) TEa 8) TPx 9) TMz 3) 4) 15) TJJ 2) TScb 62) TKg 39) TBcb 38) 47) 40) TLo 176) Tio 190) TJo 170) Tqq 148) TTp 140) 214) 208) 216) Tlfb 36) 188) TtD 56) TMZ 24) Trcb 46) (RR (RR (RR (RR (RR TDfb (RR (RR (RR (RR TXn (RR (RR (RR TaQ (RR TYL (RR (RR (RR (RR TXc (RR (RR (RR (RR (RR (RR Tpq (RR TDf TFo 88) 82) Tir 94) (RR Zue (RR (RR TPn (RR TWn (RR Tzn (RR (RR Tzb (RR (RR Tpi (RR (RR ZGa (RR Tab Tpg 103) 71) Tda 67) 102) ZGp 104) 73) TJk 109) 72) 120) 100) ZYa 78) 125) 80) TDd 118) Tgu 88) Tqd 87) 86) Tma 66) Tot 70) (RR (RR ZXb TGu 74) Tke 89) 93) 74) 82) Tef 94) Tvk 122) 126) TEa 8) TGa 36) ZFg 68) 4) Tuw 79) TIe 92) Tbl 62) ZCl 128) 64) ZBu 112) TtD 56) TMZ 24) 110) Tyfb 16) 107
    have Tfhb:= RR (RR Ttd Tbe 87) Tde 86
    have Tlhb:= RR Zqt (RR Znt (RR u65 ZTq 65) 98) 68
    have Tyhb:= RR (RR Trs (RR (RR Tdt (RR Txu Tfhb 88) 87) Tbf 93) 94) Tel 128
    have TEhb:= RR (RR TIs TIb 3) TFb 9
    have TFhb:= RR Zfq ZUt 104
    have TNhb:= RR (RR TAh (RR u37 Zfu 37) 41) TPh 46
    have TPhb:= RR (RR ZLu Zcu 108) ZUt 104
    have TRhb:= RR (RR ZOu ZWt 104) ZNv 128
    have TYhb:= RR ZGj (RR ZHj (RR u65 ZZq 65) 75) 99
    have Tcib:= RR ZHj Tvh 105
    have Tdib:= RR THe TDk 123
    have Tlib:= RR (RR (RR (RR Zku TJk 125) Zwu 111) Tvh 105) Znu 110
    have Toib:= RR TRb (RR TFk TrN 188) 140
    have Tyib:= RR Zrh (RR (RR TAj TFd 86) TGg 102) 70
    have TCib:= RR Tfhb Tme 93
    have TEib:= RR (RR (RR TDf (RR TCf (RR (RR Tzr Tcf 86) TZe 93) 95) 94) (RR Trs (RR Tir Tbe 87) 94) 88) TIe 92
    have TFib:= RR (RR Tgo (RR Zve (RR (RR ZWb (RR ZXb (RR (RR TXc TDd 86) Tma 66) 74) 82) Trk 89) 125) 118) Tvk 122
    have TGib:= RR (RR (RR Twu (RR Tdt (RR Txu Tae 88) 87) 94) TPc 80) Tfl 128
    have TIib:= RR (RR (RR Zbr u76 76) u84 84) (RR (RR (RR Zcr u76 76) u84 84) Tba 66) 67
    have TKib:= RR (RR (RR Zxr u76 76) u106 106) (RR (RR (RR Zzr u76 76) u106 106) Tca 66) 73
    have TLib:= RR TiI (RR u42 ZWj 42) 46
    have TTib:= RR (RR Tdo (RR u57 Ziq 57) 59) (RR TDh (RR (RR TCp Zdt 39) TFb 9) 35) 11
    have TVib:= RR (RR Tdo Tzk 59) (RR TRo (RR ZJw Tho 206) 188) 171
    have TWib:= RR Tiu Teo 178
    have Tbjb:= RR (RR TFk (RR ZOw (RR ZKw (RR TWib Tsq 154) 208) 216) 188) Twb 10
    have Tijb:= RR (RR (RR ZHj TLb 75) TDk 123) Twh 105
    have Tnjb:= RR TUn Tyk 51
    have Tpjb:= RR (RR TBf TBd 88) TEd 94
    have Ttjb:= RR ZOw (RR ZKw (RR (RR (RR Tpe (RR TAh Tfk 41) 25) TJo 170) Tsq 154) 208) 216
    have Twjb:= RR TWib Tbp 154
    have TBjb:= RR TDe (RR TEe (RR Tfd (RR u65 ZAa 65) 67) 75) 83
    have TCjb:= RR Ttjb Twb 10
    have TQjb:= RR (RR Tej THf 34) TVc 18
    have TSjb:= RR (RR (RR (RR (RR Ztk u52 52) TYi 49) Tyk 59) ZAp 35) (RR u20 ZHh 20) 19
    have TVjb:= RR (RR TBh THf 34) Tvb 10
    have TXjb:= RR (RR (RR Tgo Thf 94) Zsu 110) Tfl 128
    have Tokb:= RR (RR Tzh (RR Tcj Tzg 54) 46) TGf 34
    have Tvkb:= RR (RR (RR (RR (RR TBq (RR TTib (RR (RR Thj TPg 55) Zdt 35) 47) 39) TYp 198) Tsh 41) Tho 171) Tlp 179
    have Talb:= RR ZOn (RR (RR (RR TNy (RR (RR TZn (RR (RR Tkd ZFh 19) Zci 24) 83) Tpf 95) 88) TWL 94) TIe 92) 79
    have Tdlb:= RR (RR (RR TFib TIe 92) Tfl 128) TWL 94
    have Tvlb:= RR Zot Tqj 116
    have TYmb:= RR (RR (RR TUn (RR TBy TCk 123) 115) Tvx 95) ZPa 75
    have Tbnb:= RR (RR TVib (RR TYmb THb 15) 11) (RR TVib (RR (RR (RR (RR (RR TRo (RR ZKw (RR (RR (RR ZOw (RR (RR ZJw (RR (RR (RR (RR (RR (RR (RR (RR Tvkb (RR (RR (RR TRo (RR ZKw (RR (RR (RR ZJw (RR (RR (RR TDh (RR (RR (RR TVib (RR (RR (RR (RR ZOw (RR (RR (RR (RR TAh (RR TBh (RR (RR (RR (RR (RR (RR (RR TBo (RR TDt (RR (RR (RR TUb (RR (RR Talb (RR (RR Zqf (RR ZDq (RR (RR TYL (RR TaQ (RR TNy (RR (RR TXc TAd 86) Zbh 66) 88) 82) 74) ZSs 94) 79) 78) Tdlb 112) 126) Zab 80) 16) (RR (RR (RR (RR Zkg (RR (RR Zcn (RR ZOn (RR TSq (RR (RR TNy (RR (RR Tvlb Tee 120) ZVt 104) 88) TWL 94) 100) 79) 72) (RR Zkg (RR ZOn TMc 79) 112) 80) 112) (RR (RR Zqf (RR ZDq (RR ZAq (RR (RR (RR TNy Zcs 80) ZSs 94) Tyv 88) 72) 79) 78) Tdlb 112) 126) TEa 8) ZFg 68) 4) ZIs 93) 29) 25) ZOi 98) Tai 62) Tbi 14) (RR u37 Zeu 37) 61) TZh 48) Zpd 110) 34) 46) Zmi 26) TTp 140) Tqq 148) 216) ZPa 75) TFb 9) THb 15) 11) ZMc 99) ZTu 115) 35) Tzk 59) Tho 171) 206) TYi 49) TJo 170) 208) 188) Tsh 41) (RR (RR (RR (RR (RR ZOn (RR Zsf (RR Talb TLc 80) 78) 79) (RR (RR (RR TBo (RR (RR TDt (RR (RR (RR Zhu Zzw 173) ZNl 205) (RR u21 ZLs 21) 13) 29) (RR u57 Zal 57) 61) 25) THk 61) Tai 46) 62) (RR TYL ZIa 74) 126) TQb 4) Tub 14) 10) 45) Tdu 202) Tokb 38) TQjb 2) TYi 49) Tzk 59) Tsh 41) Zmi 26) 206) Tqq 148) 216) TJo 170) Teo 178) 208) 188) ZPa 75) TFb 9) TIb 3) THb 15) 11) 51
    have Tinb:= RR TYL (RR TaQ (RR Tzb Tma 66) 82) 74
    have Tmnb:= RR Tvlb Tgl 120
    have Tnqb:= RR Tbnb (RR (RR (RR TRo (RR (RR TRo (RR ZKw (RR (RR (RR TBh (RR (RR (RR TAh (RR (RR (RR ZJw (RR (RR ZOw (RR (RR (RR (RR THt (RR TBq (RR (RR (RR TFh (RR TSb (RR TQf (RR u1 ZVq 1) 3) 4) 35) TZt 163) TEhb 11) 198) 204) (RR (RR (RR TFh TYmb 11) ZSp 15) TNg 35) 39) Tzk 59) TTp 140) 216) Tho 171) 206) TNhb 45) Txg 38) 46) TFf 36) THf 2) 34) Tsh 41) TJo 170) 208) 188) (RR (RR (RR (RR (RR ZJw (RR (RR ZOw (RR (RR (RR (RR (RR (RR TFh (RR (RR (RR Tjd (RR Tld (RR Tbd TId 23) 24) 19) TQb 4) Zgw 147) 11) TYt 196) (RR (RR (RR (RR (RR (RR TQf Ztw 163) TIs 204) (RR (RR (RR ZNw (RR (RR ZKw (RR (RR (RR Twy (RR TDp (RR (RR (RR TlK TPh 45) (RR TBcb Tug 46) 38) Zct 3) 46) 40) Tsh 41) TJo 170) 208) TSp 164) 214) Tvb 2) TNg 39) 36) TNg 39) Tvb 2) Tsb 9) 35) (RR (RR (RR TFh (RR Tjd (RR u1 ZDg 1) 19) 35) TCa 4) TIb 11) 3) Tsh 41) Tqq 148) 216) Tho 171) 206) Tvb 2) Tsb 9) (RR (RR (RR (RR Tbo (RR TEn Tdf 78) 94) TIe 92) Zob 82) ZIa 74) 18) Tub 14) 10) 188) Tzk 59) (RR Tbnb (RR TRo (RR ZJw (RR (RR (RR ZKw (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR TRo (RR ZKw (RR (RR (RR (RR (RR (RR ZNw (RR (RR (RR ZJw (RR (RR (RR (RR Tbnb (RR (RR (RR ZOw (RR (RR (RR TAh (RR TBh (RR (RR (RR (RR Tvkb (RR (RR (RR (RR (RR TSb Tsb 10) TFb 11) (RR TFh (RR Toib (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR TTn (RR (RR (RR TEn (RR (RR TZp (RR Tzn (RR Twu (RR Tmnb ZVt 104) 128) 72) 100) Tdf 94) 78) ZOi 98) TIe 92) 112) Zab 80) ZDu 48) (RR (RR Zyo (RR Zcn (RR Zkg (RR (RR ZOu Tmnb 128) ZVt 104) 112) 72) 100) (RR TAh Tgi 46) 62) 14) (RR (RR Zmu (RR Tinb Zcp 78) 14) Zqe 62) 126) ZBw 174) TWt 194) ZDu 48) Zab 80) TNg 39) ZMc 99) TEa 8) ZFg 68) 16) 35) 4) TFb 11) Zqr 73) 9) ZOi 98) Zpd 110) TNhb 45) 34) 46) Tzk 59) TTp 140) 216) Tho 171) Zak 111) 47) ZTu 115) TSjb 3) Tlp 179) 206) (RR (RR Tkq Zyp 35) TGa 4) 36) TSp 164) 214) TQjb 2) Tokb 38) TYi 49) Teo 178) TJo 170) 208) 188) Tsh 41) (RR (RR (RR (RR Tvkb (RR (RR (RR (RR (RR (RR (RR (RR TBo (RR (RR TDt (RR (RR (RR (RR (RR ZJw (RR (RR ZKw (RR (RR (RR (RR TZn (RR TDe (RR TEn (RR (RR (RR (RR ZXb (RR u91 ZFs 91) 92) Thk 122) Tok 89) Tdf 94) 78) 123) 75) TIe 92) (RR (RR (RR (RR Zsk u52 52) TYi 49) (RR (RR (RR Zfv u53 53) u63 63) (RR TXn (RR TQk (RR (RR Zse u58 58) Zkv 54) 64) 62) 56) 55) ZFh 19) 83) Tio 190) 208) Tlp 179) 206) Tvx 95) TYL 126) Tod 23) (RR u21 Zqi 21) 30) 29) Zii 89) 25) ZHw 183) TSh 61) TPh 46) (RR (RR TEh Zuu 47) THb 11) 15) Tng 39) Tdu 202) TYt 196) 45) Tsb 9) Tub 14) ZIa 74) 10) Tokb 38) TQjb 2) TSjb 3) TYi 49) Tzk 59) Tsh 41) Zmi 26) TJo 170) Teo 178) 208) Tho 171) Tlp 179) 206) 188) 47) 51) 47
    have Tqqb:= RR Tqe Zre 30
    have Tuqb:= RR (RR TXn Tgo 126) ZCl 128
    have Tirb:= RR TLn (RR Tbjb (RR Tqqb TUc 18) 54) 26
    have Tsrb:= RR TLn Twb 26
    have TBsb:= RR (RR (RR (RR (RR TRo (RR ZKw (RR (RR (RR (RR (RR TRo (RR (RR (RR ZKw (RR (RR ZOw (RR (RR TAh (RR (RR TRo (RR ZKw (RR (RR (RR TAh (RR TBh (RR (RR (RR TVib (RR (RR ZJw (RR (RR (RR (RR (RR (RR (RR (RR ZMw (RR (RR ZOw (RR (RR (RR TLn (RR Tbjb (RR (RR TJq (RR Tqe (RR (RR (RR (RR (RR Twj (RR TXe (RR Top (RR (RR (RR (RR (RR (RR Tdo (RR TDh (RR (RR (RR (RR (RR (RR TQf (RR TMj (RR u37 ZHt 37) 55) 39) (RR TQf TJg 39) 40) Zcm 163) TYt 196) TIb 3) TFb 9) 35) 11) Tsh 41) Tuqb 64) TTib 51) TVd 24) Tbi 45) 23) 14) 56) Zhc 94) Tge 29) Tzd 22) ZGd 118) 30) 25) TUc 18) 54) 26) TFf 36) Tsq 154) 216) TIq 184) 212) Zzm 182) TEhb 204) Zqw 158) Tdu 202) TFb 9) Tzk 59) Tho 171) 206) TIb 3) 11) Zpd 110) Txg 38) 34) 46) Tsh 41) TJo 170) 208) 188) Tirb 62) 46) Tsq 154) 216) TJo 170) 208) Tzk 59) Tsh 41) 188) Tsrb 10) TVjb 2) Tsh 41) TJo 170) 208) 188) Tnqb 90) (RR (RR TRo (RR ZKw (RR (RR ZOw (RR (RR (RR (RR TAh (RR (RR (RR TRo (RR ZOw (RR (RR ZKw (RR (RR (RR TAh (RR TBh (RR (RR (RR (RR (RR ZMw (RR (RR (RR (RR TLn (RR Tbjb (RR (RR (RR (RR TJq (RR Tqe (RR (RR (RR (RR (RR (RR (RR Top (RR (RR THt (RR Twj (RR (RR (RR (RR TMj TKg 40) TPg 55) Tuqb 64) TVd 24) 56) 39) Zzm 182) 23) Tdu 202) (RR (RR TIs (RR TSb TCa 4) 3) TEhb 11) 204) (RR (RR Tdj Tzd 54) (RR u21 ZSh 21) 18) 22) Zhc 94) Tge 29) The 9) 30) 25) (RR u50 ZRu 50) 49) ZGd 118) TUc 18) 54) 26) Tsq 154) Teo 178) TIq 184) 212) (RR (RR TSb TIb 11) TCa 4) 3) TNhb 45) Zpd 110) Txg 38) 34) 46) Tsh 41) TJo 170) 208) TTp 140) 216) 188) Tzk 59) Tirb 62) 46) Tzk 59) Tsh 41) Tsq 154) 216) TJo 170) 208) 188) Tnqb 90) 47) (RR Tsrb Tnqb 90) 10) (RR TRo (RR ZKw (RR (RR TVjb Tsh 41) TJo 170) 208) 188) 2
    have TMsb:= RR (RR (RR TOr (RR (RR (RR Ttd (RR (RR TAf Tmf 95) TIr 94) 93) Tbe 87) Tde 86) 88) Tgl 128) TOc 80
    have TOsb:= RR (RR ZZi Zat 98) ZTt 104
    have TQsb:= RR TNj (RR (RR ZUk u52 52) TLg 55) 40
    have Tntb:= RR (RR (RR ZUu Zgt 99) Zgv 119) ZZu 116
    have Tutb:= RR (RR Zve Tjk 122) Tpk 125
    have Txtb:= RR (RR (RR (RR Tqe (RR Tiu (RR Tjp Zhc 94) 54) 30) Teo 178) Tbp 154) TUc 18
    have TEtb:= RR (RR (RR TFib Tfl 128) Tef 94) TIe 92
    have THtb:= RR (RR (RR Zeq Zgv 119) ZEp 104) ZZu 116
    have TItb:= RR TAj Tpjb 86
    have TLtb:= RR Tbr Tmf 95
    have TPtb:= RR (RR (RR (RR Tpe (RR ZWe (RR Tej Ths 178) 212) 154) (RR (RR Tej (RR TBh (RR Zjf (RR Zff ZNe 212) 211) 170) 178) Tfk 41) 25) TFf 34) TUc 18
    have TYtb:= RR (RR (RR (RR Tec ZNr 78) TQe 93) Tob 73) ZZr 79
    have Ttub:= RR TRn TBsb 43
    have TCub:= RR (RR (RR (RR Ttub (RR (RR Tlib (RR ZLu (RR (RR ZNu (RR (RR ZHj (RR (RR Zte (RR (RR Zte (RR TAj (RR Zve TEd 94) 86) 118) (RR u101 ZBp 101) 102) 118) Thk 122) 123) (RR (RR (RR (RR Zve (RR Tgo (RR (RR ZGj (RR (RR TAj (RR (RR (RR Tea (RR (RR (RR (RR ZUq (RR (RR Tec (RR u65 Zur 65) 73) ZMr 78) 74) TDd 82) TFd 70) Trd 93) 66) Zmt 68) Zkt 98) 86) TYhb 67) 99) Thk 123) 118) 122) TYtb 94) ZZr 79) Tob 73) 75) 80) ZUt 120) 104) 77) Tvh 105) 107) Tqg 102) TJk 125) Znu 110
    have TGvb:= RR (RR ZNu (RR ZLu (RR (RR (RR (RR (RR ZXt TPc 72) (RR (RR (RR (RR ZLu (RR (RR ZNu (RR (RR (RR (RR (RR (RR (RR (RR ZXm (RR ZPw (RR (RR (RR Tbg (RR TUb (RR ZQl TKq 212) 140) 164) TFf 34) TFa 4) 36) 8) (RR (RR ZNu (RR (RR (RR ZLu (RR (RR (RR (RR Tlib (RR (RR (RR Zve (RR (RR (RR ZGj TXf 99) TYhb 67) Thk 123) 122) (RR (RR (RR Tec (RR Tpo (RR TXf Tda 67) 99) 73) TYtb 75) TQe 93) 94) (RR (RR Tcib (RR (RR (RR Tec (RR (RR Tgo (RR (RR (RR (RR (RR Tzf (RR ZVu Tze 83) 92) Znv 119) Zov 116) Zpv 88) Tmf 95) 118) Tutb 113) 93) TYtb 94) Tob 73) 75) TBk 123) 115) 77) Tvh 105) Trg 103) TJk 125) 104) (RR (RR ZNu TMc 80) Znu 110) 79) TOc 78) 80) Znu 110) 107) TMq 10) TOc 78) TWo 90) ZWt 72) TJk 125) Zab 16) 80) ZZc 40) 104) Znu 110) TBsb 43) TCub 100) 120) TCub 100) Trg 103) Tqg 102) 104) 80) Znu 110
    have TZvb:= RR (RR (RR (RR Tec (RR (RR (RR (RR (RR (RR (RR (RR Tea (RR (RR THe (RR Znd Tza 99) 83) TOb 75) 67) ZUq 66) TWc 82) (RR (RR (RR Zbt u97 97) u106 106) u114 114) 98) (RR Zgr u69 69) 70) (RR u85 ZPs 85) 89) (RR u85 ZOs 85) 95) Trd 86) 93) Tqg 102) TDk 123) Tvh 105
    have Tbwb:= RR (RR Ttd (RR THe Tdd 83) 87) TAr 95
    have Tdxb:= RR (RR (RR (RR (RR (RR (RR (RR ZXt (RR (RR TZvb (RR (RR (RR (RR (RR Znd (RR TXf (RR Tbwb (RR (RR Tgo Tgf 94) ZId 118) 86) 115) 99) Tpb 89) ZIr 93) Tob 75) Tda 67) 73) TIib 68) 120) Trg 103) Tqg 102) TDk 123) Tvh 105) TKib 74) TWo 90) TJk 125
    have Twxb:= RR Tec (RR (RR Tgo TItb 118) TQe 94) 93
    have Tezb:= RR (RR TRn (RR (RR (RR (RR (RR ZOu (RR TGvb (RR (RR Tlib (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR ZOu (RR TGvb (RR (RR (RR (RR Tlib (RR (RR Tdxb (RR TGib (RR (RR (RR Znd (RR (RR Twxb Tye 95) TLb 73) 75) (RR (RR (RR (RR Tlib (RR TGvb (RR (RR ZOu (RR Tdxb (RR (RR TGib (RR (RR (RR (RR (RR (RR (RR Twxb (RR (RR (RR (RR (RR TXf Tbwb 115) Tpb 89) ZIr 93) Tda 67) Trg 103) 73) TAr 95) (RR (RR (RR (RR (RR (RR Tec (RR (RR TBf (RR (RR (RR (RR TXf (RR ZWu (RR (RR ZVu (RR ZWu (RR (RR Zjt u97 97) TBk 107) 99) 123) (RR u101 ZJt 101) 103) 99) 115) (RR (RR (RR Zbv u114 114) u124 124) u84 84) 116) (RR u91 ZCs 91) 83) Tda 67) 95) Tutb 113) 73) (RR (RR Ziv u117 117) u127 127) 119) Tce 88) Tgf 94) Trd 93) Tqd 87) 86) ZZt 75) Trg 103) Tqg 102) TDk 123) 92) TRhb 120) 72) 104) Zcu 100) 108) 77) Tfl 128) Znu 110) Zwu 111) 99) TRhb 120) 92) 72) Tqg 102) 77) TDk 123) Tvh 105) Zcu 100) 108) 104) Znu 110) Zwu 111) Tfl 128) (RR (RR (RR TXjb (RR (RR (RR ZXt (RR Tyib (RR TItb (RR TAj (RR (RR (RR TBb (RR (RR (RR (RR ZRg Tab 71) Tba 67) Tof 87) (RR u65 ZSq 65) 68) 66) Tyv 88) Zer 70) 86) 95) 74) 72) (RR (RR (RR TBf TAr 95) ZId 86) Tfhb 88) 120) ZGr 93) 118) Thf 94) (RR (RR Zku ZFr 77) (RR u121 ZYt 121) 105) 73) 78) (RR (RR (RR (RR (RR (RR (RR (RR Zuh (RR Znd (RR (RR TXf (RR (RR ZXt (RR (RR (RR Tdib (RR (RR (RR Zte Tlk 122) Trk 125) (RR (RR (RR ZVu Tsk 113) Tok 123) Zov 116) 118) 89) (RR (RR TZa (RR u85 Zxs 85) 87) (RR u101 ZKt 101) 103) 119) (RR (RR TZa TOd 87) Tva 67) 83) 120) (RR (RR (RR TBf Tdt 94) Tyv 88) ZQg 87) 72) 115) (RR u65 ZEg 65) 67) 99) 71) TNb 75) Tpf 95) ZHr 93) Trg 103) Tqg 102) TDk 123) Tvh 105) 79) Trg 103) Tqg 102) TWo 90) TJk 125) 77) Zcu 100) 108) 104) Tfl 128) Znu 110) Zwu 111) (RR (RR (RR TGvb (RR (RR (RR (RR (RR Tlib (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR TZvb (RR (RR (RR (RR (RR Znd (RR TXf (RR Tbwb (RR (RR Tgo (RR (RR (RR (RR TPn (RR (RR TUb (RR ZQl (RR TWn (RR Tzn (RR (RR (RR (RR (RR ZWi u44 44) u52 52) Zvj 40) TFa 4) TKq 164) 8) 56) 212) 140) TGa 4) 36) TMq 10) ZId 120) ZMc 35) 118) Tgf 94) 86) 115) 99) Tpb 89) ZIr 93) Tob 75) Tda 67) 73) TIib 68) TKib 74) TOc 78) TPc 72) TMc 79) Zab 16) Trg 103) TWo 90) Znu 110) 77) TDk 123) TJk 125) Tvh 105) Zcu 100) 108) Zwu 111) Tfl 128) 80) 107) TBsb 43
    have Tkzb:= RR (RR ZLu ZQt 104) Zxu 111
    have TRzb:= RR (RR (RR Tsg (RR (RR (RR Ttub (RR (RR (RR (RR (RR TCh (RR Zhf (RR (RR (RR (RR TFk (RR (RR TLn TRp 26) TZj 25) 59) ZKw 188) Tsq 154) TJo 208) 216) 170) TMq 10) TZp 34) (RR Ttub (RR (RR (RR Tinb Tijb 73) (RR (RR (RR (RR (RR (RR (RR (RR TAf (RR TDf (RR ZXb (RR ZZb (RR (RR TFo TMd 87) Tke 93) 82) 89) 88) 95) Tef 94) (RR TDf (RR TAf (RR (RR (RR Ttd TGu 93) TMd 87) Tgu 86) 95) 88) 74) Tvk 122) Tef 94) (RR TFib ZKu 110) 80) Tef 94) Tfl 128) 108) TIe 92) 107) 90) Zxu 111) 107) Zpd 46) Zsu 78) 103) Zqu 102) Tezb 109
    have TcAb:= RR TFk (RR (RR TLn (RR TPn TPtb 36) 26) TXj 49) 59
    have TgAb:= RR (RR (RR (RR TcAb (RR (RR (RR (RR (RR (RR ZKw (RR (RR TLn TYL 90) Txtb 26) 208) TKib 74) TMq 10) TEtb 90) TRzb 110) Tfl 128) 188) TMq 10) TEtb 90) TRzb 110
    have TDAb:= RR Ttub (RR (RR (RR (RR TgAb (RR (RR TXjb (RR (RR (RR TgAb (RR TXjb (RR (RR (RR (RR (RR (RR TcAb ZKw 188) (RR (RR (RR (RR (RR TBh TIp 41) (RR ZYn TFf 36) 34) Txtb 26) Teo 178) TJo 170) 208) Tfl 128) TEtb 90) TRzb 110) ZGd 54) 118) 78) (RR (RR Zrh (RR (RR Tgo Tyib 118) (RR (RR Tsg (RR (RR (RR ZOu ZSt 104) ZNv 128) Zxu 111) 103) TGg 102) 120) 70) ZIa 74) 10) TOc 80) 118) Thf 94) 78) TRzb 110) Tfl 128) Tezb 109) 107
    have TIAb:= RR ZUe (RR (RR (RR (RR TAh TpM 41) ZMw 188) TJo 170) TWq 212) 208
    have TuBb:= RR Ttub (RR TDAb (RR (RR (RR (RR (RR (RR Tsg (RR (RR (RR ZPu ZQt 104) Zxu 111) Zcu 108) 103) (RR (RR ZQu ZTt 104) Zqu 110) 102) (RR Ttub (RR TDAb (RR (RR (RR (RR (RR (RR (RR (RR (RR Tsg (RR (RR Tkzb (RR Tst (RR (RR (RR (RR ZGj ZUi 99) Zcu 108) Zxu 111) (RR (RR (RR (RR TAh (RR TRb TPq 140) 170) Zzj 41) ZPa 11) Zpd 46) 105) 75) 110) Zcu 108) 103) (RR (RR (RR Tzn (RR (RR TUb (RR ZRe (RR TLn Txtb 26) 208) 140) TEa 4) 8) TEtb 90) Zqu 110) 102) (RR (RR TMq TYL 90) ZIa 74) 10) TOc 78) TPc 72) Zab 16) Tfl 128) Tezb 109) TDk 123) 100) 107) 80) Tfl 128) Tezb 109) Zcu 108) 100) 107
    have THBb:= RR (RR ZPu Zyu 111) TMc 80
    have TNBb:= RR Tcib Zwu 111
    have TOBb:= RR (RR Zfq ZFp 104) ZYp 118
    have TSBb:= RR (RR (RR THe Tme 89) Tmf 95) TDk 123
    have TrCb:= RR (RR (RR (RR (RR TPtb (RR Tjr Tdk 41) 49) Twb 10) (RR TPtb (RR Zhf (RR (RR TJq Tsq 154) Tek 25) 216) 49) 170) TUc 18) Twb 10
    have TvCb:= RR (RR (RR (RR TYp TJJ 2) TPx 9) TMz 3) TGc 16
    have TwCb:= RR (RR TBf Tfhb 88) Tel 128
    have TxCb:= RR TLn TTgb 90
    have TJCb:= RR (RR Zsc (RR TBjb (RR u85 Ztp 85) 89) 93) Tft 87
    have TKCb:= RR (RR TDe (RR TBjb Tfq 87) 83) (RR Tzf TCib 88) 89
    have TrDb:= RR (RR Tlhb Zht 99) ZZu 116
    have TuDb:= RR (RR (RR Zeq THj 119) (RR (RR (RR (RR (RR (RR (RR Tea Tlhb 66) Tijb 73) ZUi 99) (RR (RR Tpo TOb 75) ZVi 99) 67) ZQt 104) Zcu 108) Zxu 111) 103) ZUt 104
    have TxDb:= RR (RR (RR (RR Tkzb Zcu 108) (RR Ztu u106 106) 110) Trg 109) Tpg 102
    have TyDb:= RR THj TxDb 103
    have TADb:= RR (RR ZLt Zxu 111) ZUi 99
    have ToEb:= RR (RR (RR (RR TAr (RR (RR (RR (RR ZPd TyDb 119) TEd 118) (RR u96 ZDi 96) 88) Tof 87) 86) TuBb 126) Tgl 128) ZUt 104
    have TVEb:= RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR TKCb (RR (RR (RR (RR (RR (RR (RR (RR TCf (RR (RR (RR (RR ZPd (RR (RR (RR (RR (RR (RR TFhb (RR ZPd (RR (RR (RR TBjb (RR (RR TDe (RR u85 ZHb 85) 83) (RR u85 ZIb 85) 95) 87) (RR TJCb Tje 90) 89) ZZu 115) 119) 116) Tvf 88) TuBb 126) Tgl 128) ZUt 104) (RR TyDb Tqd 87) 86) 119) TuBb 126) ZUt 104) TDk 123) 80) Tgl 128) (RR (RR (RR TBjb (RR TCf TCib 88) 89) Tvf 80) Tbe 87) 88) ToEb 95) Tgl 128) TDk 123) TMsb 78) (RR (RR (RR (RR (RR TPhb (RR (RR (RR (RR (RR (RR (RR (RR TZn (RR (RR (RR TEe TAr 95) TOp 89) (RR Tfq Tft 94) 87) 83) TCy 90) TDk 123) TAr 95) (RR (RR (RR (RR (RR (RR (RR (RR (RR Tsg (RR Tlhb (RR TOsb (RR (RR (RR (RR TKCb (RR TJCb (RR (RR TEib Tgl 128) (RR TtN Zab 16) 80) 90) 94) Tnjb 59) ZFg 4) ZZu 115) 68) 116) 102) Zau 99) Zwu 109) Zxu 103) ZUt 104) TDk 123) Zcu 108) TAr 95) ZPa 11) 75) TMsb 78) Tgl 128) TuBb 126) 111) THs 110) TEd 86) Tgl 128) TuBb 126) 118) 94) TDk 123) TrDb 115) ZUt 104) Zcu 108) Tgl 128) (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR Trs (RR TKCb (RR (RR (RR (RR TAr (RR (RR (RR (RR TuDb (RR (RR ZPd (RR (RR (RR (RR (RR Tsg (RR TNBb (RR (RR (RR ZGj Zwu 111) Tvh 105) (RR (RR (RR (RR ZUq (RR Toib ZIa 10) 74) ZYi 68) Zlt 98) ZPa 11) 99) 75) 109) TADb 103) TDd 82) (RR (RR TBj TGg 102) TFd 86) 70) ZYp 102) 118) TyDb 119) 116) TXa 71) Tnjb 59) Tof 87) 86) (RR u96 ZWs 96) 88) TPc 72) Zab 16) 95) 80) Tba 67) TDk 123) THBb 79) Tgl 128) TMsb 78) TuBb 126) TrDb 115) ZUt 104) Zcu 108) ToEb 94) 95) TMsb 78) TrDb 115) Zcu 108) ZUt 104
    have TkFb:= RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR ZQu (RR (RR Tsg (RR ZPd TEg 118) 102) THj 119) 110) TNBb 109) Tst 103) (RR u96 ZVs 96) 80) (RR u96 ZUs 96) 88) Tof 87) Tye 75) Tgl 128) TDk 123) TrDb 115) Zcu 108) ZUt 104
    have TlFb:= RR (RR u121 Zce 121) (RR (RR (RR Zzv u124 124) u114 114) u106 106) 122
    have TqGb:= RR (RR (RR (RR (RR ZQu (RR Tsg Zru 102) 110) Tbs 103) (RR (RR ZNu Zou 110) Zwu 111) 109) TOc 80) Tgl 128
    have TiIb:= RR TOBb Tde 88
    have ToIb:= RR TWn (RR Ttub (RR (RR (RR (RR (RR (RR (RR TVEb (RR (RR TLn (RR (RR (RR (RR (RR TVEb (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR TuDb (RR (RR ZPd (RR TyDb (RR THj (RR Tbs TOc 80) 103) 78) 119) (RR (RR (RR (RR (RR (RR (RR TVEb (RR (RR (RR (RR (RR (RR TPhb (RR (RR ZQu (RR (RR (RR Tsg (RR (RR Ttd (RR TSBb (RR (RR (RR TOsb (RR TtN ZFg 4) 68) Zau 99) ZPa 11) 75) 93) ZYp 86) 102) Zab 16) Zwu 109) 80) (RR (RR (RR (RR ZLu (RR ZMu (RR u96 ZZs 96) 80) 128) ZQt 104) Zxu 111) Zcu 108) 103) 111) (RR (RR (RR (RR (RR (RR (RR THs (RR (RR (RR Tpjb (RR (RR (RR (RR (RR Tsg (RR (RR TNBb (RR TlFb (RR u91 ZBs 91) 89) 75) Tvh 105) 109) TADb 103) TXa 71) TPc 72) (RR TLk (RR u101 Ziu 101) 109) 125) 80) Trd 93) TEg 102) 86) TuBb 126) Tba 67) TDk 123) THBb 79) Zcu 108) TIe 90) 110) Zmv 119) Tgl 128) Tnjb 59) TkFb 95) 92) Tfd 83) Tba 67) TZi 113) TrDb 115) Zcu 108) ZUt 104) 118) 116) TuBb 126) Tgl 128) TrDb 115) Zcu 108) ZUt 104) (RR (RR (RR (RR (RR TBf (RR (RR TLn (RR (RR TPhb (RR (RR Tsg (RR (RR (RR (RR (RR TFk (RR ZJw (RR (RR ZKw (RR (RR (RR (RR (RR (RR (RR ZPd (RR ZFt (RR (RR (RR (RR (RR ZZi (RR Zpt (RR Tqj ZUt 120) 116) 104) Zcu 108) (RR TUn (RR (RR Thj TYi 49) ZMc 35) 51) 99) (RR u65 ZRq 65) 68) Zaq 55) 70) 119) Tnjb 59) Zat 98) TrDb 115) Zcu 108) ZUt 104) (RR (RR TEn (RR Twjb Ttb 10) 14) ZGd 54) 118) 208) Tlp 179) 206) 188) Tnjb 59) TrDb 115) Zcu 108) ZUt 104) 102) Zwu 109) 111) (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR Tsg (RR TNBb (RR (RR (RR Toib TMq 10) Tnjb 59) ZPa 11) 75) 109) (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR TFhb (RR ZUq (RR (RR (RR Tpo (RR TtN ZPa 11) 75) ZYi 99) ZFg 4) 68) 116) TKib 74) TWc 82) (RR u101 ZDt 101) 70) TEg 118) Zat 98) Tnjb 59) TrDb 115) Zcu 108) ZUt 104) 102) ZJu 111) Tgl 128) TDk 123) TqGb 78) TrDb 115) Zcu 108) ZUt 104) Zab 16) 110) 26) Tqd 86) 80) Tft 94) TqGb 78) Zcu 108) ZUt 104) 87) TuBb 126) TIe 90) Tgl 128) TkFb 95) 92) (RR (RR Tfhb (RR (RR ZPu (RR TSBb (RR (RR (RR (RR Tsg (RR TOsb (RR (RR TFk (RR ZOw (RR (RR TSb Twb 10) TTp 140) 216) 188) ZFg 4) 68) 102) Zau 99) ZPa 11) Zwu 109) 75) 111) (RR Tfd TLd 87) 83) 93) Twf 80) 88) Tnjb 59) Tba 67) TrDb 115) 26) TIe 90) 92) TxDb 103) TqGb 78) Zcu 108) ZUt 104) Tgl 128) TuBb 126) 107) 120
    have TYIb:= RR (RR TAr (RR (RR (RR (RR ZPd THj 119) ZYp 118) Tfhb 88) Tof 87) 86) Tmf 93
    have TdJb:= RR TYIb Tpg 103
    have TRJb:= RR TPn (RR TWn (RR (RR (RR (RR Ttub (RR (RR Tea (RR (RR (RR (RR TFr (RR Tuy TNBb 109) 99) TLb 75) Zcu 108) TDk 123) 73) (RR (RR (RR (RR (RR Tsg Tst 103) (RR (RR TYhb Zwu 111) Tvh 105) 109) TOb 75) Zcu 108) TDk 123) 67) 107) ToIb 66) (RR Ttub (RR (RR (RR (RR (RR (RR (RR (RR (RR TUn (RR (RR (RR (RR ZIj Zht 99) TBk 123) (RR (RR (RR Zqt Zht 99) ZZu 116) (RR (RR (RR Tea (RR Tdib Tta 83) 67) Ttk 89) TFr 73) 68) 105) Zht 99) 115) TAr 95) TiIb 86) (RR TUn ZZu 115) 116) Tgl 128) ZUt 104) Zcu 108) TXs 75) (RR (RR (RR (RR Tea (RR (RR (RR (RR (RR (RR (RR (RR Tdib (RR (RR (RR Tfd (RR (RR (RR TlFb TZi 113) TLk 125) Tsd 93) 87) TuBb 126) Tqg 109) 83) TCy 90) TdJb 95) Twh 105) ZUt 104) Tgl 128) TLb 75) (RR u121 (RR u91 ZPb 91) 121) 89) 73) (RR (RR (RR (RR (RR (RR (RR (RR (RR ZIj TOb 75) ZVi 99) TDk 123) (RR (RR (RR (RR (RR (RR (RR Tdib (RR TEe (RR (RR (RR (RR ZZi Tta 68) Tza 99) (RR (RR (RR (RR ZQu (RR ZPd Twf 88) 80) (RR u101 ZCt 101) 118) (RR u101 ZBt 101) 110) THj 119) 98) (RR u91 Zjs 91) 87) 92) 83) Tgl 128) ZUt 104) Tpg 103) TDk 123) TOb 75) Ttk 89) 105) Zcu 108) TYIb 95) Tgl 128) ZUt 104) Tpg 103) 67) ZTu 115) TDk 123) 51) 107) 102) ToIb 66) 120) 100
    have TUJb:= RR TLn (RR (RR TTn (RR TTgb TBsb 43) 48) TRJb 112) 90
    have TXJb:= RR (RR TOBb (RR TdJb ZZu 115) 116) ZFp 104
    have ToLb:= RR (RR (RR TWn (RR (RR TAr (RR (RR Tgo (RR TPn (RR (RR (RR (RR TUJb (RR (RR (RR (RR (RR TAr (RR (RR Tgo (RR (RR (RR (RR (RR (RR Zue (RR (RR (RR (RR (RR (RR Zue (RR Tgo (RR Tpi TJk 109) 110) 125) (RR (RR (RR Tyhb (RR (RR (RR ZDb (RR (RR (RR (RR Zip u81 81) u84 84) u114 114) (RR (RR Tsg (RR (RR (RR (RR TFe (RR (RR TFk (RR ZOw (RR (RR Tvx (RR Tzn (RR (RR TTb TGc 16) TEa 4) 8) 15) TTp 140) 216) 188) ZPa 11) 75) Tfd 83) Tnjb 59) THtb 115) 103) Tba 67) 66) 82) ZPr 70) (RR TOr TNc 80) 72) 80) (RR (RR Ttub (RR Znd Tuy 99) 107) Tye 75) 92) (RR TCi (RR (RR ZPd (RR u101 ZYc 101) 119) ZEp 104) 103) 111) 78) TJk 109) Trk 89) (RR u121 Zae 121) 105) Tmk 123) 125) Tpf 79) Tof 87) TXJb 102) Tfhb 88) Tmf 93) 110) ZId 118) 86) Tel 128) (RR (RR (RR (RR (RR TUJb (RR (RR TFk (RR (RR Ttjb TUc 18) Twb 10) 188) Zpd 46) 26) (RR (RR Tnjb (RR (RR TRn Tzk 43) (RR TQN (RR (RR (RR (RR ZUu Zht 99) TBk 123) (RR (RR (RR (RR Tsg Zgv 103) (RR Znd TUh 111) 109) (RR u91 Zsp 91) 75) Zht 99) 119) ZZu 116) 83) 107) 115) Tyk 51) 59) Tkk 105) Tjk 113) Thk 123) 122) TRJb 112) Zmi 90) 26) TXJb 102) Tfhb 88) Tmf 93) 100) 110) ZId 118) 86) Tel 128) 120) Tdt 94) Tof 87
    have TpLb:= RR TCjb Zpd 46
    have TpOb:= RR TUJb (RR TWn (RR (RR (RR TWn (RR (RR TUJb (RR TPn (RR (RR TWn (RR TPn (RR (RR (RR TUJb (RR (RR (RR TWn (RR (RR (RR TUJb (RR TUn (RR TFk (RR (RR (RR (RR (RR TFk (RR Tdj (RR ZMw Ths 212) 178) 188) TYi 49) Tyk 59) (RR (RR Tgo TpLb 110) ZGd 118) 54) TUc 18) 188) 51) 26) Tnjb 59) Tel 128) 120) (RR (RR (RR (RR (RR (RR (RR (RR TwCb (RR Ttd (RR (RR (RR (RR Tgo (RR Zue (RR Zfq (RR (RR (RR (RR (RR (RR Tpi (RR (RR TQc (RR (RR Zvh (RR TRn TNb 107) 75) TWh 77) 79) (RR Tpi TUh 109) 111) 109) Tnp 78) TZa 71) (RR (RR (RR ZXu Ted 83) Zit 99) TCk 123) 67) ZGp 72) Tjk 113) 104) 122) 110) TiIb 102) ZId 118) THtb 103) 86) 80) Tfhb 88) (RR (RR TLtb (RR (RR (RR Tgo (RR (RR (RR (RR (RR (RR TFk (RR (RR (RR TRp (RR ZWe (RR Tdj Ths 178) 212) 154) TXj 49) TZj 25) 59) ZKw 188) Twjb 208) TUc 18) Twb 10) ZGd 54) 118) Tel 128) (RR TRn (RR (RR (RR (RR (RR (RR (RR Tyhb (RR Tzf (RR (RR (RR Tfhb (RR (RR TZn (RR (RR (RR TEe TOp 89) Tdd 87) TCk 123) 83) (RR (RR TLtb (RR (RR (RR (RR TQc (RR (RR Zjh u76 76) (RR (RR (RR Tgo (RR (RR ZUu ZMd 119) Tutb 113) 118) Zht 99) ZOr 110) 107) 78) ZZr 79) (RR (RR TDe TCk 123) Ted 83) 67) Tob 73) 77) Tme 89) 75) 93) Tde 86) Tee 72) 88) 80) Tel 128) ZZu 116) TCk 123) (RR (RR (RR (RR (RR (RR (RR Zue (RR (RR (RR (RR ZXu (RR (RR (RR Znd (RR TCi (RR (RR (RR TBf (RR (RR (RR Tvp TIAb 148) TMq 10) Zci 24) 88) Zas 80) (RR (RR TwCb (RR (RR Tbr TKk 125) ZEr 77) 93) TLc 80) 78) 79) 111) Tze 75) ZFh 19) 83) Tntb 103) Tkk 105) Tjk 113) 122) (RR (RR (RR (RR (RR (RR (RR Tpi (RR (RR TBf (RR (RR Tgp (RR (RR (RR (RR Tvp Zci 24) TIAb 148) Twb 10) ZFh 19) 83) ZMd 119) 88) ZOr 80) 78) Tel 128) ZZu 116) Zpd 46) TWh 109) Zht 99) ZHd 102) 118) Zht 99) Zmi 90) Tel 128) ZZu 116) TCk 123) 92) Zpd 46) TWh 109) 107) 110) 77) TBsb 43) 93) TBsb 43) Tel 128) ZZu 116) (RR (RR (RR (RR (RR Ttd TSgb 87) TKk 93) Tpk 113) Tmk 123) (RR (RR (RR (RR (RR Tsg Tntb 103) TJk 109) Tmk 123) Tpk 113) TiIb 102) 86) 125) ZZu 116) 115) TRJb 112) 26) ToLb 95) Tel 128) 100) 120) (RR (RR (RR TwCb (RR (RR (RR TFk (RR (RR ZKw (RR (RR Txtb TpLb 110) TUc 18) 208) Twb 10) 188) Tnjb 59) (RR (RR (RR (RR TSgb TCk 123) (RR (RR (RR (RR (RR Zbi (RR Zeq (RR THe (RR (RR (RR (RR Zlr u69 69) ZGp 72) (RR u65 ZUo 65) 67) Zbs 79) 75) 104) 71) Tsk 89) THtb 103) Tdd 83) Zhv 119) 113) TCk 123) ZZu 116) 115) 80) Tbe 88) Tsd 93) 87) 100) 26) Tel 128) 120) ToLb 95) (RR TPn (RR Tdt (RR (RR (RR (RR TFk (RR ZOw (RR (RR (RR Tqe Twb 10) TUc 18) Tsq 154) 216) 188) Tnjb 59) Zhc 30) (RR (RR (RR (RR Tgp (RR Ttub Zht 107) 99) Tdd 83) Zhv 119) ZZu 116) 115) 87) 100) 94) 120) 26
    have TqOb:= RR TPn TrCb 36
    have TMOb:= RR Tbg (RR Tkq TJg 35) 40
    have TlPb:= RR TTn (RR (RR TTn (RR TXn Tbl 62) 48) (RR (RR (RR TxCb (RR TpOb TrCb 36) 26) Tcl 56) TBsb 43) 126) 48
    have TmPb:= RR TlPb TuBb 112
    have TAPb:= RR (RR TlPb (RR (RR (RR (RR (RR (RR TWn Tmt 56) TmPb 126) (RR TLn TEib 90) 120) ZCl 128) TqOb 26) (RR (RR (RR (RR TPn (RR (RR (RR (RR TFk (RR TUb TrN 140) 188) TGa 4) (RR TUb (RR (RR ZRe (RR (RR TBh TZp 34) TJo 170) 208) TYj 41) 140) 59) TGa 4) 36) TDF 10) TOc 78) Zab 16) 80) 112) (RR (RR TlPb (RR (RR TRJb Tmt 56) TmPb 126) 112) Zga 36) 100
    have TEPb:= RR (RR (RR (RR (RR (RR TQV TMz 3) TNx 45) TJJ 2) (RR (RR (RR Zmk u44 44) Zek 47) Zsj 40) 39) (RR (RR TPi Ztj 40) Tci 46) 38) THc 16
    have TKPb:= RR TXn (RR TTn TuBb 112) 126
    have TsRb:= RR (RR TGk (RR (RR TXn (RR TKPb (RR Ttub (RR (RR (RR Ttub (RR TXn (RR (RR (RR (RR TKPb (RR TpOb (RR TGk (RR ZOw (RR ZKw (RR ZNw (RR (RR (RR (RR (RR (RR (RR (RR TJn (RR (RR (RR TRp (RR Tqe (RR (RR (RR (RR (RR TXe Zam 158) TEo 200) (RR (RR (RR (RR THe Tpf 95) TNb 75) TDk 123) (RR (RR Tvp ZFh 19) TVd 24) 83) 23) Tge 29) Zii 89) 30) 25) (RR (RR (RR (RR (RR (RR TUb (RR TRJ TCa 3) 4) TJJ 2) (RR TPi (RR TNi TKg 47) 40) 39) Tei 46) TIc 16) Tub 10) 14) TUc 18) 79) TEPb 15) Twb 10) TLo 176) TJo 170) Tsq 154) Tqq 148) TTp 140) 214) 208) 216) 188) 56) 48) TAPb 64) TrCb 36) (RR (RR TpOb (RR (RR (RR (RR (RR TGk (RR ZOw (RR (RR (RR Tld (RR Tid (RR (RR (RR TrT TCa 3) TDa 2) (RR TJq The 25) 9) 19) 4) Tsq 154) Tqq 148) 216) 188) TXd 24) TAPb 64) Tmd 23) (RR u20 ZCh 20) 18) 56) TrCb 36) 22) 126) 107) (RR (RR (RR TEk (RR ZNw (RR (RR ZOw (RR (RR TqOb (RR TpOb (RR (RR (RR (RR (RR TJn (RR (RR TEn (RR Tzn (RR (RR (RR (RR (RR (RR (RR (RR Tsg (RR (RR Zrh (RR (RR ZQr (RR (RR (RR TBb Zmi 90) Znh 73) Tyy 66) 77) (RR (RR (RR Tyv (RR (RR ZQr ZEr 77) TIr 94) 93) Tae 87) TNc 80) 88) 74) Zfr 70) 102) (RR Tnp ZXj 102) 110) (RR (RR Zuh Zjr 71) ZAu 111) 103) (RR (RR Tsg Zxj 102) ZRt 103) 104) Thf 94) (RR (RR (RR (RR (RR Zku Zpu 110) Zoh 77) Tvh 105) Zzu 111) TJk 125) 109) TLc 80) TNb 75) 72) 78) Tvx 95) 79) (RR (RR TUb TEa 4) TJc 16) 8) (RR (RR TxCb (RR (RR (RR (RR (RR TFk (RR (RR (RR TAh (RR Zgf (RR (RR TRp ZXe 154) ZOe 214) 213) 170) TYj 41) TZj 25) 59) Ttjb 188) Tei 46) Ttb 10) TUc 18) 26) TBsb 43) 14) TEPb 15) Twb 10) 56) 100) TTp 140) 216) TLo 176) 214) 188) TAPb 64) Tyk 59) 51) TrCb 36) 107) 48) 126) (RR (RR ZKw (RR (RR Twjb (RR ZOw (RR (RR (RR TCjb Tqqb 46) Twb 10) Tsq 154) 216) 54) TUc 18) 208) Twb 10) 62) 188) TAPb 64
    have TuRb:= RR (RR TLn TIe 90) TsRb 26
    have TvRb:= RR TxCb TsRb 26
    have TxRb:= RR (RR TLn Tuw 90) TsRb 26
    exact Cert003456.empty f (RR (RR (RR (RR TGk (RR TRn (RR (RR (RR TTn TvRb 48) (RR ZOw (RR ZKw (RR ZNw (RR (RR TKPb (RR (RR (RR (RR (RR TJn (RR (RR TPn (RR (RR (RR (RR (RR (RR (RR (RR (RR Tbg (RR ZPt ThF 168) 40) TMOb 39) TFf 34) (RR TBq TvCb 198) 8) TMOb 39) (RR (RR (RR Tzh Tth 41) Tai 46) TFf 34) 45) (RR (RR TLn (RR (RR (RR (RR (RR (RR (RR (RR (RR Zql u58 58) TAq 61) Tio 190) Teo 178) TFf 34) Ttj 54) (RR (RR (RR (RR (RR (RR Tjr TIp 41) Ttj 54) TFf 34) TJo 170) Teo 178) (RR (RR Tfj Ttj 54) (RR (RR (RR Tbo Zob 82) ZIa 74) Zhc 94) 18) 10) 30) Teo 178) TFf 34) 90) TsRb 26) 56) TGa 4) TZp 34) 36) (RR (RR (RR TJn (RR (RR TGk (RR ZMw (RR (RR (RR TKPb (RR ZKw (RR (RR (RR (RR ZOw (RR (RR (RR (RR (RR TUJb TsRb 26) (RR (RR (RR (RR TEn (RR (RR (RR (RR TEk (RR ZKw (RR (RR (RR TAh (RR TOk Tbk 61) 41) Tio 190) TJo 170) 208) 188) (RR (RR (RR TOk (RR TAh (RR ZIm (RR Zkm ZMl 209) 210) 170) 190) TYj 41) TWj 61) 59) Tgi 46) TDF 10) 14) TAPb 64) (RR (RR (RR (RR (RR Tzn (RR (RR (RR (RR TNj (RR (RR ZNt ThF 168) (RR (RR (RR (RR TOk TAq 61) Ttg 34) Tuj 54) Tug 46) 38) 40) TQsb 39) Ttj 54) (RR (RR (RR Tyf (RR (RR TAr (RR (RR (RR (RR (RR (RR ZSg Zer 70) (RR Tab (RR ZUg (RR ZSg (RR u65 ZYq 65) 71) 68) 67) 71) Zer 70) Tst 103) TXs 75) Tof 87) 86) Tyy 66) 95) Zci 88) ZVt 104) 24) 72) (RR (RR (RR TBq TQsb 39) TvCb 198) TYd 24) 8) (RR (RR TLn Tdf 90) TsRb 26) 94) TOc 80) (RR (RR TOk Tai 46) THk 61) 45) 78) Ttj 54) 56) Zga 36) TuRb 92) TTp 140) 216) Teo 178) Tio 190) TLib 38) 208) 62) TvRb 48) TIq 184) 212) 188) TAPb 64) 15) TxRb 79) TBsb 43) 100) 15) TSp 164) TLib 38) TJo 170) TTp 140) 62) TxRb 79) 214) 208) 216) 112) TvRb 48) 107) 188) TBsb 43) TAPb 64) TuRb 92)
  · intro h27 h43 h63 h76 h96 h100 h106 h112 h114 h115 h122 h124
    have u27:= negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
    have u43:= posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
    have u63:= negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
    have u76:= negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
    have u96:= posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
    have u100:= negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
    have u106:= negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
    have u112:= negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
    have u114:= negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
    have u115:= negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
    have u122:= negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
    have u124:= posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
    have u1:= Zaa
    have u65:= Zba
    have u21:= Zea
    have u85:= Zfa
    have u37:= Zha
    have u101:= Zia
    have u107:= (RR u43 ZRo 43)
    have u108:= (RR (RR (RR (RR (RR ZLp u107 107) u106 106) u112 112) u100 100) u76 76)
    have u57:= Zja
    have u121:= Zka
    have u5:= Zla
    have u69:= Zma
    have Taa:= RR (RR u1 Zna 1) u5 5
    have Tba:= RR u65 Zoa 65
    have Tfa:= RR u65 Zta 65
    have Tha:= RR (RR u65 Zva 65) u69 69
    have Toa:= RR u65 ZAa 65
    have TJa:= RR (RR ZOa u76 76) u106 106
    have TLa:= RR u43 ZXo 43
    have TMa:= RR u43 ZYo 43
    have TNa:= RR u43 ZZo 43
    have TPa:= RR (RR Zjh u76 76) u107 107
    have Tgb:= RR u96 Zcb 96
    have Thb:= RR u96 Zdb 96
    have Tjb:= RR u65 (RR u85 Zkb 85) 65
    have Tkb:= RR u65 (RR u85 Zlb 85) 65
    have Tlb:= RR u65 (RR u85 Zmb 85) 65
    have TAb:= RR (RR u21 ZOh 21) u5 5
    have TDb:= RR (RR u85 Zxb 85) u69 69
    have TGb:= RR u21 Znp 21
    have TIb:= RR u85 Zai 85
    have TKb:= RR u85 ZHb 85
    have TOb:= RR u96 Zex 96
    have TPb:= RR u96 Zgi 96
    have TQb:= RR u96 ZJb 96
    have TRb:= RR u96 Zfx 96
    have TSb:= RR u96 Zhi 96
    have TTb:= RR u96 ZKb 96
    have TUb:= RR u96 Zgx 96
    have TYb:= RR u121 ZMb 121
    have TZb:= RR u121 ZOb 121
    have Tjc:= RR ZWb u122 122
    have Tkc:= RR ZXb u122 122
    have Tlc:= RR ZYb u122 122
    have Ttc:= RR u96 ZHs 96
    have Tvc:= RR u96 Zmx 96
    have Twc:= RR u124 (RR u96 Znx 96) 124
    have Txc:= RR u96 Zox 96
    have Tyc:= RR u124 (RR u96 Zpx 96) 124
    have Tzc:= RR u124 (RR u96 Zqx 96) 124
    have TIc:= RR u96 Zlc 96
    have TLc:= RR u96 Znc 96
    have TNc:= RR u96 Zpc 96
    have TOc:= RR u96 Zqc 96
    have TPc:= RR u96 Zrc 96
    have TSc:= RR u96 Ztc 96
    have TVc:= RR u96 Zvc 96
    have TWc:= RR u96 Zwc 96
    have TXc:= RR u96 Zxc 96
    have TZc:= RR u96 Zyc 96
    have Tad:= RR u96 Zzc 96
    have Tjd:= RR u96 ZDc 96
    have Tkd:= RR u96 ZEc 96
    have Tld:= RR u96 ZGc 96
    have Tmd:= RR u96 ZHc 96
    have Tnd:= RR u1 (RR u37 ZJi 37) 1
    have Tod:= RR u1 (RR u37 ZKi 37) 1
    have Tyd:= RR u43 Zyp 43
    have TFd:= RR (RR u37 ZTc 37) u5 5
    have TGd:= RR (RR u101 ZUc 101) u69 69
    have TKd:= RR u101 ZYc 101
    have TUd:= RR u57 (RR u43 ZSo 43) 57
    have TVd:= RR u57 (RR u43 Zyx 43) 57
    have TWd:= RR u57 (RR u43 Zzx 43) 57
    have Tae:= RR u43 ZHp 43
    have Tce:= RR u43 ZJp 43
    have Tde:= RR u43 ZKp 43
    have Tfe:= RR u43 ZBx 43
    have Tge:= RR u43 ZCx 43
    have The:= RR u43 ZDx 43
    have Tie:= RR u43 ZEx 43
    have Tje:= RR u43 ZFx 43
    have Tke:= RR u43 ZGx 43
    have Tpe:= RR u101 Zod 101
    have TBe:= RR u43 ZPp 43
    have TCe:= RR u43 ZQp 43
    have TDe:= RR u43 ZRp 43
    have TNe:= RR u57 Zxd 57
    have Thf:= RR u124 ZJx 124
    have Tjf:= RR u21 (RR u37 ZBk 37) 21
    have Tkf:= RR u21 (RR u37 ZCk 37) 21
    have Tlf:= RR u85 (RR u101 ZEd 101) 85
    have Tmf:= RR u85 (RR u101 ZFd 101) 85
    have TEf:= RR u57 ZSd 57
    have TFf:= RR u57 ZYk 57
    have THf:= RR u57 ZTd 57
    have TIf:= RR u57 ZUd 57
    have TJf:= RR u57 Zal 57
    have TKf:= RR u57 ZVd 57
    have TLf:= RR u57 ZWd 57
    have TMf:= RR u57 ZXd 57
    have TQf:= RR u121 Zbe 121
    have TSf:= RR u57 Zdl 57
    have TTf:= RR u57 Zde 57
    have TUf:= RR u57 Zee 57
    have TVf:= RR u57 Zfe 57
    have TWf:= RR u57 Zge 57
    have TXf:= RR u57 Zhe 57
    have TYf:= RR u43 (RR u57 Ziq 57) 43
    have TZf:= RR u121 (RR u124 ZKx 124) 121
    have Tag:= RR u121 (RR u124 ZLx 124) 121
    have Tbg:= RR u121 ZMx 121
    have Tcg:= RR (RR (RR u124 Zfl 124) u122 122) u108 108
    have Tdg:= RR (RR u124 Zle 124) u122 122
    have Teg:= RR (RR (RR u124 Zme 124) u122 122) u108 108
    have Tfg:= RR (RR (RR u124 Zgl 124) u122 122) u108 108
    have Tgg:= RR (RR (RR u124 ZNx 124) u122 122) u108 108
    have Tig:= RR u57 Zjl 57
    have Tjg:= RR u57 Zkl 57
    have Tkg:= RR u121 Zne 121
    have Tsg:= RR Zue u122 122
    have Ttg:= RR Zve u122 122
    have TAg:= RR u124 ZCe 124
    have TBg:= RR u124 ZEe 124
    have TCg:= RR u96 (RR u124 ZFe 124) 96
    have TEg:= RR u96 (RR u124 ZHe 124) 96
    have TFg:= RR u96 (RR u124 ZIe 124) 96
    have Tii:= RR ZWm u100 100
    have Tni:= RR Zdn u76 76
    have Tqi:= RR (RR Zin u76 76) u27 27
    have Tri:= RR Zjn u76 76
    have Tsi:= RR (RR Zln u76 76) u100 100
    have Tti:= RR (RR ZWx u76 76) u106 106
    have Tui:= RR (RR Znn u76 76) u112 112
    have Tvi:= RR (RR Zon u76 76) u114 114
    have Twi:= RR (RR Zpn u76 76) u115 115
    have Txi:= RR ZCq u76 76
    have Tyi:= RR Zsn u76 76
    have Tzi:= RR (RR Ztn u76 76) u63 63
    have TDi:= RR Zpf u27 27
    have TFi:= RR ZXx u106 106
    have TGi:= RR Zqf u112 112
    have THi:= RR ZBn u114 114
    have TLi:= RR Ztf u63 63
    have TNi:= RR Zuf u27 27
    have TPi:= RR ZJn u100 100
    have TRi:= RR Zvf u114 114
    have TUi:= RR Zwf u63 63
    have TYi:= RR ZZx u106 106
    have Taj:= RR ZNf u63 63
    have Tbj:= RR Zay u27 27
    have Tdj:= RR ZOf u27 27
    have Tej:= RR ZYn u100 100
    have Tfj:= RR Zao u112 112
    have Tgj:= RR Zbo u114 114
    have Thj:= RR Zco u115 115
    have Tkj:= RR ZSf u63 63
    have Tlj:= RR Zfo u27 27
    have Tnj:= RR (RR Zgo u27 27) u100 100
    have Toj:= RR (RR Zcy u27 27) u106 106
    have Tpj:= RR (RR ZUf u27 27) u112 112
    have Tqj:= RR (RR ZVf u27 27) u114 114
    have Trj:= RR (RR ZWf u27 27) u115 115
    have Tsj:= RR Zio u27 27
    have Tuj:= RR ZYf u27 27
    have Tvj:= RR ZZf u27 27
    have Twj:= RR (RR Zag u27 27) u63 63
    have Txj:= RR Zjo u100 100
    have Tzj:= RR Zno u112 112
    have TAj:= RR ZFq u114 114
    have TEj:= RR Zgg u63 63
    have TGj:= RR (RR Zey u100 100) u106 106
    have THj:= RR (RR Zto u100 100) u112 112
    have TIj:= RR (RR Zuo u100 100) u114 114
    have TKj:= RR ZHq u100 100
    have TLj:= RR Zyo u100 100
    have TMj:= RR (RR Zzo u100 100) u63 63
    have TNj:= RR (RR Zfy u106 106) u112 112
    have TOj:= RR (RR Zgy u106 106) u115 115
    have TRj:= RR (RR Zjy u106 106) u63 63
    have TSj:= RR (RR Zhg u112 112) u114 114
    have TTj:= RR (RR Zig u112 112) u115 115
    have TUj:= RR ZHo u112 112
    have TVj:= RR Zjg u112 112
    have TWj:= RR Zkg u112 112
    have TXj:= RR (RR Zlg u112 112) u63 63
    have TYj:= RR (RR ZJo u114 114) u115 115
    have Tak:= RR Zmg u114 114
    have Tbk:= RR Zng u114 114
    have Tck:= RR (RR Zog u114 114) u63 63
    have Tek:= RR ZIq u115 115
    have Tfk:= RR ZOo u115 115
    have Tgk:= RR (RR Zpg u115 115) u63 63
    have Tkk:= RR Zsg u63 63
    have Tlk:= RR Ztg u63 63
    have Tpk:= RR Zac (RR Zec (RR u121 Zwv 121) 123) 89
    have Tsk:= RR Zcc TYb 89
    have THk:= RR Zif ZMe 207
    have TJk:= RR (RR u43 ZAx 43) (RR (RR u43 ZIp 43) (RR u57 ZZk 57) 41) 59
    have TMk:= RR Zuq ZNl 205
    have TNk:= RR Zem TMk 206
    have TOk:= RR ZHm ZMe 207
    have TPk:= RR Zmm TOk 208
    have TQk:= RR ZOl TMk 206
    have TSk:= RR (RR Zid Tge 44) TUd 41
    have TVk:= RR (RR TDb (RR u96 ZAi 96) 87) (RR u96 Zzi 96) 93
    have TZk:= RR (RR Ttg TAg 128) Tkg 125
    have Tbl:= RR Zuq (RR Ztq ZNl 206) 205
    have Til:= RR Zyq (RR Zwq ZNe 212) 211
    have Tjl:= RR Zef ZMe 207
    have Tkl:= RR Zuq (RR Zlm ZNl 206) 205
    have Tsl:= RR ZUb (RR ZQb TEf 25) 58
    have Tzl:= RR ZVe ZMe 207
    have TBl:= RR Zgf (RR ZXe ZOe 214) 213
    have TFl:= RR Zjf (RR Zff ZNe 212) 211
    have TJl:= RR Zgf ZOe 213
    have TMl:= RR (RR Tdg Tag 123) Tvc 92
    have TNl:= RR Ztm ZNl 205
    have TTl:= RR Tqi Twc 91
    have TVl:= RR (RR TGj Tie 36) Tfe 42
    have TZl:= RR Znm (RR Zfm ZMl 209) 210
    have Tam:= RR ZWi TZl 164
    have Tbm:= RR Zmk Tam 176
    have Tkm:= RR Zrl TPk 190
    have Tlm:= RR Znk Tkm 176
    have TFm:= RR Tqj (RR Tuj ZHk 56) 50
    have THm:= RR Zlk Tkm 176
    have TKm:= RR Zgm ZOe 213
    have TLm:= RR ZSe ZPe 215
    have TPm:= RR (RR Tmd (RR Tld (RR TVk TNc 86) 95) 94) Tgb 80
    have TSm:= RR ZIm (RR Zkm ZMl 209) 210
    have TUm:= RR (RR Taa ZKe 129) ZLe 197
    have Tfn:= RR Tjc TYb 89
    have Tjn:= RR ZYe ZPe 215
    have Tqn:= RR TFd Zcf 165
    have Tun:= RR ZDm ZNe 211
    have TEn:= RR ZZe THk 208
    have TJn:= RR Zaf ZNe 211
    have TLn:= RR (RR Zxn ZLa 14) ZNa 26
    have TOn:= RR Tfn Ttc 92
    have TUn:= RR (RR TDb (RR u121 Zpe 121) 93) Tmf 117
    have TYn:= RR Zze Tkg 125
    have Tno:= RR TNj (RR THj ZNj 36) 42
    have Too:= RR Tui Tno 12
    have Tzo:= RR Twj TZf 127
    have TAo:= RR Zrk TKf 49
    have TCo:= RR Zid Zsd 46
    have TMo:= RR (RR TDb TNc 86) (RR u96 Zkc 96) 93
    have TZo:= RR ZWi (RR ZSa (RR ZQl TJn 212) 140) 164
    have Tkp:= RR Zyd TFl 178
    have Tlp:= RR Tzo Tag 91
    have Twp:= RR Zjf ZNe 211
    have Tzp:= RR (RR Zbc TXc 95) Tbg 123
    have TAp:= RR TKj Tyd 36
    have TJp:= RR Taa (RR ZKl ZLl 203) 129
    have TZp:= RR (RR TDb TIc 93) TOc 86
    have Tiq:= RR ZPx (RR ZBe (RR u121 Zuv 121) 123) 125
    have Tjq:= RR (RR ZLd u115 115) Tlf 117
    have Tkq:= RR (RR Tsk Ttc 92) Tag 123
    have Tpq:= RR (RR (RR (RR Ztk TNe 49) Tyd 35) TYf 59) ZBd 52
    have Tqq:= RR (RR (RR Tae Tie 44) Tyd 35) TYf 59
    have Tvq:= RR (RR Zuk (RR Tde Til 171) 179) TYf 59
    have TDq:= RR TFd Zjm 165
    have TLq:= RR (RR Taa ZTv 129) ZJl 201
    have Tmr:= RR Tej (RR Thj Tyd 51) 36
    have TBr:= RR ZAe Tkg 125
    have TFr:= RR (RR TDq Ztj 38) Zsj 39
    have TTr:= RR (RR Tsg Tkg 125) TAg 128
    have TZr:= RR Znk Tam 176
    have Tts:= RR Teg TEg 128
    have Tys:= RR (RR (RR Zyd Zcv 54) Ztx 34) TSf 58
    have TEs:= RR Tpk ZPa 75
    have TIs:= RR (RR Teg TZf 123) TCg 128
    have TJs:= RR (RR Zby u63 63) TIs 127
    have TNs:= RR Zlk (RR Tce Tkl 171) 176
    have TUs:= RR Ztl (RR Znk TPk 176) 190
    have TVs:= RR (RR Zgd ZLc 34) TVf 58
    have Tet:= RR Tts TZf 123
    have TEt:= RR (RR (RR Znk Zuj 40) ZOj 44) ZGl 64
    have TTt:= RR (RR (RR (RR u57 Zbl 57) ZVx 185) ZMe 207) Zix 25
    have TYt:= RR (RR (RR (RR (RR (RR Tha (RR Zdy u106 106) 97) TYi 81) (RR TGd (RR u65 Zua 65) 97) 73) (RR TGd (RR u65 Zpa 65) 97) 66) (RR TGd (RR u65 Zsa 65) 97) 67) (RR Zhy u106 106) 117
    have Tfu:= RR Zrk (RR Ztk (RR (RR (RR Zbx u27 27) (RR u1 (RR u21 Zib 21) 1) 17) TGb 23) 19) 55
    have Tsu:= RR (RR (RR ZMf u63 63) TIs 127) (RR (RR Zzf u27 27) Twc 91) 92
    have Tyu:= RR (RR ZAe TCg 128) TZf 123
    have TCu:= RR (RR (RR (RR Tde TAo 41) TNl 179) TMk 171) TYf 59
    have TEu:= RR (RR (RR TTr (RR Ttg (RR u101 ZXc 101) 110) 118) Tkg 125) TAg 128
    have Tav:= RR (RR (RR (RR (RR Tde TLa 11) TWd 41) Tke 44) Tyd 35) TYf 59
    have Tkv:= RR (RR Tde Tyd 35) TYf 59
    have Tvv:= RR TJp Tsu 17
    have Twv:= RR TUm Tsu 17
    have Tzv:= RR (RR TAb (RR TFd (RR ZVl (RR Zim ZJl 201) 202) 165) 149) Tsu 17
    have TMv:= RR (RR Zze TZf 123) TCg 128
    have Taw:= RR (RR Zrg u63 63) (RR (RR (RR TMv (RR (RR ZXf u27 27) TXc 91) 95) Tmf 125) Tlf 119) 127
    have Tuw:= RR (RR Zcc (RR Zdc (RR (RR (RR TDb Tkb 81) TVc 87) TSc 93) 83) 95) Taw 117
    have TEw:= RR (RR ZAe TXc 95) Tbg 123
    have THw:= RR (RR (RR TDb TZc 87) (RR u96 Zuc 96) 93) Taw 117
    have TIw:= RR TDb Taw 117
    have TKw:= RR TPm Taw 117
    have TLw:= RR (RR (RR TDb Zrx 93) Zsx 86) Taw 117
    have TNw:= RR TMo Taw 117
    have TQw:= RR (RR (RR TDb ZAc 93) ZBc 87) Taw 117
    have TRw:= RR TZp Taw 117
    have TSw:= RR (RR Tmd (RR Tkd (RR (RR (RR TDb TSc 93) TSb 86) TPb 87) 95) 88) Taw 117
    have TTw:= RR (RR (RR TDb TPb 87) TSb 86) Taw 117
    have Tfx:= RR Tfu (RR (RR Ztk (RR u1 ZSw 1) 35) (RR u1 ZWq 1) 19) 3
    have Tnx:= RR (RR TIw ZBi 93) ZCi 87
    have Ttx:= RR (RR Tfn Zlx 92) Zax 82
    have Txx:= RR (RR TIw TSc 93) TVc 87
    have TOx:= RR (RR (RR (RR TDb (RR u96 Zjc 96) 93) (RR u96 Zmc 96) 86) Taw 117) (RR (RR Zbc Zcx 83) TVc 95) 87
    have TRx:= RR (RR (RR Tkc TOx 94) Tag 123) TYb 89
    have TXx:= RR Tkj (RR (RR (RR (RR (RR Tmd (RR Tkd (RR (RR (RR (RR TDb TRb 86) TOb 87) Taw 117) TSc 93) 95) 88) (RR (RR (RR Tld (RR Tmd (RR TMo TVc 87) 94) 95) Taw 117) (RR TNw TOb 87) 88) 94) (RR (RR Tfj (RR Tej (RR (RR Tfg (RR ZRf (RR (RR (RR ZQf (RR (RR Tgj (RR (RR (RR (RR (RR Znk (RR ZQc TZl 164) 176) Zyk 52) ZLc 34) Zuj 40) ZLj 44) 50) Tmr 35) 56) Zqd 46) Thf 120) 62) 116) Tet 126) 36) 48) Zab 16) 80) Tag 123) TCg 128) 127
    have TRy:= RR TOx TYb 89
    have Tvz:= RR (RR THj Tfe 48) Tge 36
    have TBz:= RR (RR (RR (RR (RR (RR Zxn (RR Tkj (RR (RR Thj (RR Tej (RR (RR (RR (RR (RR (RR (RR TSk (RR Tde Tbl 171) 170) Tge 44) Tyd 35) TYf 59) TUd 41) (RR Tfj Zrd 48) 46) (RR (RR Tgj (RR (RR (RR (RR Zjd Tge 44) (RR Tej (RR Tgj ZLc 50) 36) 34) TUd 41) (RR Tpq (RR Zef (RR Zum ZMe 208) 207) 179) 170) 50) (RR TEs ZFh 83) 19) 11) 36) 51) TXc 95) 127) 14) (RR TXx Zyf 81) 78) (RR (RR (RR (RR (RR Zdc (RR (RR (RR Tuw Ttx 86) TRy 94) Tkb 81) 83) (RR (RR (RR TRx (RR (RR (RR TJa (RR (RR (RR TOn (RR Tkc (RR u65 Zxa 65) 74) 82) TYb 89) Ttc 92) 66) TRy 94) (RR u65 ZHa 65) 73) 74) Tag 123) (RR (RR (RR (RR (RR Tlc TJa 74) Tjb 82) Tba 66) Tlb 89) Tfa 73) 81) 75) Tag 123) (RR (RR (RR (RR (RR Tkc TLc 94) TYb 89) (RR (RR (RR Tkq (RR (RR (RR TOn (RR Txx Zax 86) 82) TLw 94) (RR (RR Tsk (RR Zdc (RR u85 ZFb 85) 83) 95) TYb 89) 87) 95) (RR (RR (RR (RR (RR (RR TOn (RR (RR (RR (RR TPa (RR (RR (RR (RR Tkq (RR Zbc Toa 83) 75) Tag 123) TYb 89) Ttc 92) 67) Txx 95) (RR (RR (RR (RR (RR Tha (RR Zso u63 63) 97) Taj 81) (RR (RR (RR Zbc (RR (RR (RR u121 Zce 121) u122 122) (RR TUn Zcx 87) 125) 83) (RR Tha (RR u65 (RR u101 ZNi 101) 65) 97) 105) (RR (RR Tha (RR u65 (RR u101 ZKc 101) 65) 97) (RR u65 (RR u85 Znb 85) 65) 81) 113) 127) Tnx 95) Zfh 67) 79) Zax 86) 82) (RR (RR (RR (RR (RR TLw (RR (RR Zbc (RR (RR (RR TPa (RR Zdx (RR u65 ZTo 65) 68) 67) (RR u85 ZZh 85) 88) (RR (RR Tnx (RR Ttx TLw 94) 86) ZCi 87) 79) 95) Zcx 83) 87) TYb 89) Tag 123) Zjx 82) Zah 73) 94) TYb 89) Tag 123) Zah 73) Zbh 66) 75) (RR Zwn (RR (RR (RR Tjc Tjb 82) Tlb 89) TLc 94) 78) 81) 74) Tag 123) Zcp 14) 78) TYb 89) 90) (RR (RR (RR (RR (RR (RR Tni (RR (RR Zhn u76 76) ZYg 26) 14) TLn 12) TXx 78) (RR TRx ZIa 74) 90) (RR (RR Zyf (RR (RR Tlc TYb 89) Ttc 92) 90) Tjb 82) 81) ZIa 74) 10) (RR (RR (RR (RR Tbk Tts 126) Tag 123) TTf 62) TVf 50) 58) Tvc 92
    have TDz:= RR (RR TVs (RR Tkv Tbl 171) 170) TUd 41
    have TWz:= RR Twj Tet 127
    have TfA:= RR Zgd Tkp 170
    have TnA:= RR Tyu Tad 95
    have TrA:= RR (RR Tdj TBz 91) (RR (RR (RR (RR (RR (RR (RR (RR Tfg (RR (RR Tqj (RR (RR Tvj (RR Tnj (RR (RR Tpj (RR (RR Tuj (RR Trj (RR (RR (RR (RR Zyd (RR ZQc TEn 164) 178) TNe 49) Tyd 35) Zuj 40) 51) 56) TFm 54) 48) (RR Tqj (RR Tnj ZLc 36) 50) 34) 36) 62) TVf 58) 50) Thf 120) 116) TBz 91) Tzo 123) TBz 91) (RR TWz TBz 91) 126) (RR Tqi The 12) 44) TBz 91) Txc 92) 90
    have TtA:= RR (RR (RR Teg ZCl 128) Tag 123) Txc 92
    have TEA:= RR TrA (RR (RR TrA (RR Tpj TtA 91) 64) (RR (RR (RR (RR Tvj TWz 126) (RR (RR (RR (RR (RR Tdg Tzo 123) TMl 91) (RR Tuj Thf 120) 116) ZGl 56) ZCl 128) 62) TtA 91) Txc 92) 48) 64
    have THA:= RR Tgg Thf 116
    have TTA:= RR (RR (RR (RR TrA (RR ZRf (RR Tkj (RR (RR Tfj (RR (RR ZQf (RR (RR Tdg TBg 128) Thf 116) 120) ZGl 56) 48) TZf 123) 127) 62) 64) TEA 90) (RR Tdj Tvc 91) 92) TEA 90
    have TpB:= RR (RR TTA (RR (RR ZQf (RR (RR Tgj (RR Thj (RR Tfj (RR (RR Tkj (RR (RR (RR Tej (RR (RR (RR Tqq (RR (RR (RR ZQc Zyk 52) ZLc 34) TNk 164) 171) Zuj 40) Tmr 35) 36) (RR (RR (RR ZHn TnA 79) TDe 15) Zak 111) 47) Tkg 125) 127) Tfe 44) 48) 51) 50) TUd 41) 56) (RR (RR TTA (RR Tdj (RR (RR TMl Thf 116) (RR u124 ZGe 124) 128) 91) 126) TEA 90) 120) 126) TEA 90
    have TAB:= RR (RR Tqq (RR TVs Tbl 170) 171) TUd 41
    have TEB:= RR (RR (RR (RR (RR Zjd (RR ZQc (RR Zef (RR ZZe ZMe 208) 207) 164) 170) Tyd 35) Zuj 40) ZLc 34) TUd 41
    have TnC:= RR (RR (RR TXj TCg 127) (RR TpB (RR (RR (RR (RR (RR Tzi TCg 127) (RR (RR (RR Tlk TEg 126) TCg 127) (RR (RR (RR (RR (RR Zid (RR (RR (RR (RR (RR (RR Tkk (RR TUi (RR (RR (RR Zof u63 63) (RR (RR (RR (RR (RR (RR u96 ZIi 96) (RR (RR Ztl (RR Tck ZHk 50) 54) Zhc 30) 94) (RR (RR Twj (RR TNi Tad 79) 127) (RR (RR TUi TXc 127) TWc 79) 91) 95) Tzc 92) Thb 80) TUb 88) 72) (RR (RR Znk Zwj 40) ZAh 16) 8) 79) 56) (RR (RR Zlk TDe 47) Zbb 16) 15) ZJm 190) Zmm 176) TJl 214) Tjl 208) 170) Zqd 46) TUd 41) TXf 58) ZNa 10) 62) 12) TFg 120) TCg 127) ZCl 64) 26) 48) Tvz 44
    have TxC:= RR (RR Tkv (RR Zvq (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR Tkv (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR Tde (RR Zzd (RR Zuq (RR Zrm ZNl 206) 205) 178) 171) ZLc 34) Tyd 35) TNe 49) TYf 59) ZBd 52) TUd 41) Tge 44) TVf 58) (RR Zvq (RR (RR Zjd TTt 10) Tjl 170) 208) 18) 171) TUd 41) TXf 58) Tge 44) ZLc 34) TNe 49) (RR TDz (RR Zyd ZOx 54) 46) 61) ZLc 34) TNe 49) TXf 58) THk 178) 208) 171) TUd 41
    have TeD:= RR Tsi (RR Tui (RR (RR (RR (RR (RR (RR (RR Tgg (RR Tek Thf 120) 116) (RR (RR (RR TVs (RR Zff (RR (RR Ztq (RR (RR TpB (RR (RR (RR (RR (RR TxC (RR TAB (RR (RR (RR Tfx (RR (RR Tqn (RR ZQx ZLe 197) 198) Tys 38) 147) TBe 45) TCe 39) 47) 11) Tyd 35) TNe 49) TYf 59) Zda 20) 26) TNl 179) 206) Twp 178) 212) 170) TUd 41) Zqd 46) 51) (RR (RR (RR (RR (RR (RR Zgd (RR TfA (RR (RR (RR (RR Zpl ZHk 54) ZJm 190) THf 61) TJl 214) 49) 170) TTf 58) ZHk 54) ZLc 34) ZGl 64) Zqd 46) 56) TUd 41) TnC 128) Tzc 92) Tri 33) 48) 36
    have TlE:= RR (RR (RR (RR Twj (RR (RR Teg Tvc 92) Tag 123) 91) Tet 127) Tzc 92) (RR (RR (RR (RR TpB (RR (RR (RR (RR Tyi (RR (RR TLj (RR TWj (RR Tgg (RR (RR ZQw (RR Tfk (RR Tbk TEB 50) 51) 56) Thf 120) 116) 48) 36) ZNa 10) 12) (RR (RR (RR Tck TIs 127) Tzc 92) (RR (RR TpB (RR TeD (RR (RR THj (RR TpB (RR TeD (RR (RR (RR TTj (RR (RR (RR (RR (RR Zjd (RR Ztq (RR (RR (RR (RR TxC (RR Tpq (RR (RR (RR Zjd Tkp 170) TVf 58) (RR (RR (RR (RR (RR TFm (RR ZEq (RR (RR Tpk Tvc 92) TWc 95) 79) 91) ZHk 56) ZFh 83) TMa 15) ZPa 75) 54) 19) 11) TNe 49) TYf 59) TNl 179) 206) 170) ZLc 34) TUd 41) TXf 58) ZNa 10) 51) (RR THA Tzc 92) 120) TnC 128) 12) 26) 36) (RR (RR (RR (RR (RR Tkk (RR TMj (RR Tgk TEB 51) 36) 56) TXf 58) ZNa 10) TIs 127) Tzc 92) 48) 12) 26) (RR (RR THA TnC 128) Tzc 92) 120) 50) 62) Tzc 92) TXf 58) 26) TnC 128) Tvz 44) TEg 126) 128
    have ToE:= RR Tzi (RR TIs TTl 92) 127
    have TrE:= RR (RR Zze (RR TBr TKd 111) 119) Tkg 125
    have TsE:= RR (RR TJs Zkx 92) Zfc 20
    have TtE:= RR Teg Twc 92
    have TNF:= RR (RR (RR (RR (RR ToE (RR (RR (RR (RR (RR (RR (RR Tkj (RR (RR Tdj (RR (RR Tkj (RR Tdj (RR (RR TBr TXc 95) Tbg 123) 91) 127) (RR (RR TZk (RR (RR (RR (RR (RR (RR (RR Tkd (RR TZp (RR (RR Tld TZc 95) (RR (RR (RR TZp (RR TYn TIb 119) 87) (RR u96 ZGi 96) 128) (RR u96 ZDi 96) 95) 88) 87) 94) Tbg 123) TXc 95) TAg 128) Taw 117) (RR (RR (RR (RR TBr (RR TYn (RR (RR (RR Zgk u112 112) u107 107) TKd 103) 119) 111) (RR (RR (RR ZZj u112 112) u106 106) Tgb 78) 79) Tpe 109) TXc 95) 80) Twc 92) 110) TEu 102) 111) 91) Zyf 81) 127) TEg 128) (RR Teg Tyc 92) 90) TEg 128) (RR (RR (RR (RR Zxn (RR Tkj (RR (RR Tdj (RR Tgj (RR (RR TRw (RR (RR (RR (RR (RR TYn TXc 95) Tbg 123) (RR (RR (RR (RR Zxn (RR (RR (RR Zid (RR Zkh (RR ZRe Tjl 208) 140) 170) Zrd 46) TLn 10) 14) TEs 11) TKb 83) TVf 58) 119) Twc 92) TQw 95) 87) Zyh 16) 50) 91) Zyf 81) 127) 14) (RR u96 Zoc 96) 90) TPc 78) TOc 86) 94) TUd 41) TEg 128) 12) (RR (RR (RR (RR Tbj TtE 91) (RR (RR ToE (RR (RR (RR (RR (RR (RR (RR Twj (RR Tqj (RR (RR (RR (RR (RR Zte u122 122) (RR Tsg (RR (RR (RR Zid (RR Tsl TBl 154) 170) Zhc 30) Zpd 46) 94) 110) (RR (RR (RR (RR Zid (RR (RR TZk (RR TDi TPc 78) 94) Zpd 110) 46) (RR (RR (RR Zid ZYg 10) Zrd 46) TXf 58) 14) (RR Zhf (RR Zff (RR (RR (RR (RR (RR ZSb (RR Zpk TLf 49) 25) Zpb 18) TWf 58) Twp 178) Tjn 154) 212) 216) 170) ZGd 54) 118) Zpb 18) Tkg 125) 50) 127) TXf 58) TtE 91) TUd 41) TEg 128) ZNa 10) TsE 28) 12) TlE 84) 20) TlE 84) TEg 128) 26) (RR Teg Zkx 92) 28) TEg 128) Tlp 123
    have TUF:= RR (RR (RR (RR (RR Teg (RR Tpj Twc 91) 92) TEg 128) TNF 48) (RR TXj TZf 127) 123) TNF 48
    have TkG:= RR (RR (RR Tzv ZLk 22) ZKk 38) Tjf 53
    have TlG:= RR (RR (RR Tzv ZQk 23) ZPk 39) Tkf 53
    have TnG:= RR (RR Zzd (RR Zjd TFl 170) 178) TVf 58
    have ToG:= RR (RR (RR Tqq (RR Zkk Tkl 176) 171) Zuj 40) Tie 44
    have TtG:= RR (RR (RR (RR Zrk Tyd 35) TNe 49) TYf 59) ZBd 52
    have TvG:= RR (RR (RR (RR TUs ZHk 54) Zuj 40) ZGl 64) TSf 58
    have TwG:= RR (RR Zjd TVf 58) ZLc 34
    have TzG:= RR (RR (RR (RR TUF (RR (RR TUF (RR Tsj (RR Tts Twc 92) 91) 53) (RR Tsj Tag 91) 123) 53) (RR (RR Tcg TEg 128) ZAd 116) 52) Tlp 123) (RR (RR (RR (RR Tzi Tet 127) The 12) TTl 92) The 12) 44
    have TCG:= RR TRj TzG 42
    have TQG:= RR (RR (RR (RR (RR TYn TAg 128) (RR TZp ZKd 87) 119) Taw 117) THw 95) TOc 86
    have TZG:= RR Zbc (RR Zcc (RR (RR (RR (RR Tpq (RR TJk Til 171) 179) Tyd 35) ZPa 11) ZFh 19) 75) 83
    have TaH:= RR ZTa (RR ZQl (RR ZWi TJn 164) 212) 140
    have TtH:= RR (RR (RR (RR (RR TRj (RR (RR (RR Tcg TAg 128) TZf 123) (RR (RR (RR ZDd u115 115) u114 114) u100 100) 116) 127) (RR (RR (RR TRj (RR (RR (RR (RR (RR (RR (RR TBr TZf 123) TAg 128) (RR (RR TZk (RR (RR TYt Tpe 109) TEu 102) 110) TrE 103) 111) TQG 94) (RR (RR (RR THw (RR TTr ZId 118) 86) TQG 94) TZf 123) 95) TZf 123) TYi 81) 127) ZCl 128) TzG 42) 120) TzG 42) (RR TRj (RR Tet Tzc 92) 127) 84) TzG 42
    have TIH:= RR (RR TtG (RR Tpq (RR (RR (RR (RR (RR Zfv u63 63) Tkf 53) ZHw 183) TGb 23) (RR (RR TFd Zhm 165) ZHl 195) 196) 19) 55) (RR (RR (RR ZMo u115 115) TtG 51) Tkf 55) 53
    have TWH:= RR (RR (RR (RR (RR Tfu (RR Zhw (RR TLq Tsu 17) 202) 147) Tav 9) Tyd 35) TNl 179) TMk 171
    have TjI:= RR TIs Twc 92
    have ToI:= RR (RR (RR (RR (RR (RR ZSb (RR Zzd (RR Zlf Tjn 216) 178) 154) TWf 58) (RR TnG TMf 41) 25) ZLc 34) ZCd 52) Zpb 18
    have TzI:= RR TRj TjI 127
    have TGI:= RR (RR (RR (RR TJk (RR Zmk Tkl 176) 171) Tie 44) Zuj 40) Tyd 35
    have TLI:= RR (RR (RR (RR (RR (RR Tha (RR ZTf u27 27) 97) (RR ZAf u27 27) 81) (RR (RR (RR (RR Taj Tzp 127) Tlb 89) Tkb 83) Twc 92) 91) Tba 66) (RR u65 Zra 65) 67) Tfa 73
    have TeJ:= RR (RR (RR (RR TfA ZLc 34) (RR u57 ZQd 57) 58) THf 49) TIf 41
    have TyJ:= RR TIs (RR (RR Tdj Twc 91) Tyc 90) 92
    have TIJ:= RR (RR Twv ZTw 3) ZUw 2
    have TSJ:= RR (RR (RR (RR (RR TEw (RR Zcc TQf 89) 125) Twc 92) TXc 95) TZf 123) TCg 128
    have TTJ:= RR (RR (RR Zyd TNe 49) ZLc 34) TVf 58
    have TxK:= RR (RR (RR (RR (RR (RR (RR (RR (RR (RR ToI (RR TwG TKf 41) 49) ZNa 10) ZNj 44) Zfc 28) (RR ToI (RR Zhf (RR (RR (RR (RR ZSb ZNa 10) TXf 58) Tjn 154) TLf 25) 216) 49) 170) Zpb 18) ZNa 10) ZNj 44) TsE 28) Zda 84
    have TNK:= RR (RR (RR Zlk (RR Tae Tkl 171) 176) TVd 41) TBe 47
    have TOK:= RR Zlm (RR (RR (RR (RR TWH TYf 59) ZTw 3) ZUw 2) Zca 20) 206
    have TPK:= RR (RR Znk Zyh 16) ZVj 46
    have TWK:= RR TKj (RR Tnj (RR (RR TtE Tag 123) TFg 128) 91) 120
    have TsL:= RR (RR Tlk (RR Tvj TjI 91) 127) TzG 126
    have TEL:= RR TJs (RR Tbj Twc 91) 92
    have TKL:= RR (RR (RR Zsc (RR u85 Zvb 85) 93) (RR u85 Ztb 85) 86) Zmi 90
    have TOL:= RR Toj TzI 91
    have TqM:= RR TTJ ZBd 52
    have TtM:= RR (RR ZBq (RR (RR TKj Zcd 36) Zwj 56) 8) (RR (RR Tii Zwj 8) Zuj 36) 56
    have TBM:= RR TsL (RR (RR (RR (RR (RR (RR TNs Zbb 16) TDe 47) Tje 44) TMa 11) TUd 41) Zqd 46) 62
    have TGM:= RR (RR (RR ZSb Zhp 18) ZYw 10) Zfc 28
    have TnN:= RR TEL TOb 84
    have ToN:= RR TEL TUb 84
    have TqN:= RR TEL Tvc 84
    have TrN:= RR TEL Tzc 84
    have TSN:= RR (RR (RR Tae Tyd 35) TYf 59) (RR (RR (RR (RR (RR (RR Tqn (RR TDq (RR (RR Tce (RR TJk (RR (RR TUm (RR u43 Zct 43) 3) TWd 9) 35) 41) (RR (RR TJp TNa 3) TLa 9) 11) 204) 198) Tsu 17) Tke 44) TGM 2) TVd 45) TMf 25) 41
    have TbO:= RR (RR (RR Tgg TrN 92) (RR TEL Thf 84) 116) TFg 128
    have TlO:= RR TKw TLI 81
    have TtO:= RR (RR (RR Tyu (RR Tiq (RR Tld (RR Tkd (RR (RR TUn TIb 87) (RR u85 Zlp 85) 86) 94) 88) 119) 125) TCg 128) TLI 81
    have TUP:= RR TlO (RR (RR TlO (RR (RR (RR Tkd (RR (RR TVk Taw 117) TLI 81) 95) (RR TEL TRb 84) 86) Tgb 80) 88) (RR (RR TNw TLI 81) TnN 87) 94) 88
    have TcQ:= RR (RR Zkk (RR ToG (RR Zmm (RR (RR (RR Zrl ZHm 190) ZMe 207) TIf 61) 208) 41) 176) Zuj 40
    have TfQ:= RR (RR (RR Tlm ZVj 46) Zic 30) TUf 58
    have TsQ:= RR TLi (RR Tzi (RR Tgk (RR (RR Tkk (RR TMj (RR Tlk (RR (RR (RR (RR Tck (RR (RR (RR (RR (RR TEt (RR TvG (RR Zmm (RR Zom (RR (RR (RR (RR (RR (RR (RR (RR ZTk TlG 55) (RR (RR (RR Zpl Tig 61) ZHx 46) TSf 58) 45) Tys 38) Tun 184) TOk 190) THk 178) Zsi 22) Zri 29) 212) 208) 30) 176) ZOj 44) Zuj 40) TNe 49) ZHk 54) 50) ZVj 46) Zwk 52) (RR Tlk ZGl 62) 64) 62) 36) 56) TEj 33) 51) 12) 14
    have TZQ:= RR TXj (RR TLi (RR (RR TsQ (RR TXj (RR (RR (RR (RR TLi (RR Tzi (RR Tgk (RR Tkk (RR TMj (RR (RR (RR (RR (RR (RR Twj (RR (RR (RR TUi (RR TGI TMa 11) 15) (RR TUi TDe 15) 47) (RR (RR (RR (RR (RR (RR Tkd (RR Tld (RR (RR TRw TLI 81) TnN 87) 88) 94) (RR (RR TaH Zfc 28) (RR (RR Tsi (RR (RR ZRm u76 76) ZVw 8) 36) (RR (RR Tii ZJg 8) Zca 36) 12) 4) 20) (RR (RR (RR (RR TSw (RR Tld (RR TTw TIc 93) 88) 94) Thb 80) TWc 95) TLI 81) 72) TWc 95) Twc 92) TEg 128) 79) 91) Zwk 52) Zuj 40) Tyd 35) Zyh 16) ZKa 10) 36) 56) 51) 12) 14) TVl 44) (RR (RR (RR TXj TsQ 48) TCG 126) Zab 16) 80) TtH 64) 48) 126) (RR Tzi Zyh 12) 16) 14) 48
    have TDR:= RR (RR TNj TzG 42) (RR (RR TGj (RR (RR TFi TzG 42) (RR (RR TZQ (RR (RR (RR (RR Tuj (RR (RR (RR (RR Tqi (RR Trj (RR (RR (RR (RR TGI (RR Zmk (RR Tbm (RR (RR (RR (RR Zqm (RR Zlm (RR (RR (RR (RR (RR (RR TJk (RR Tae (RR Tfx TKf 49) 41) 11) TMk 171) TNl 179) TYf 59) (RR (RR Zgw (RR Zhw (RR (RR (RR (RR Taa ZSv 129) ZHl 195) Tsu 17) (RR (RR ZTa ZUw 4) (RR (RR (RR TLq ZWw 9) ZJa 2) Tsu 17) 10) 2) 202) 196) TLm 140) 147) ZZw 28) 206) 216) TNa 3) TLa 9) (RR (RR (RR Tbm Zca 4) ZOj 44) Zyh 16) 20) 4) 176) 11) Zwk 52) Tyd 35) (RR (RR (RR Twj (RR TNi TnA 79) 127) TDe 15) Zak 111) 47) 51) 12) Tkg 125) Tlj 33) Zuj 40) 56) TtH 64) TVl 44) TjI 91) 127) (RR (RR Tqi (RR (RR Tts Tag 123) Twc 92) 91) Zyh 12) 16) 14) 36) TzG 42) 48
    have TMR:= RR (RR (RR (RR (RR (RR (RR (RR TPK (RR (RR (RR (RR (RR Tlm Zyh 16) ZVj 46) Zic 30) TUf 58) (RR (RR TZr Zuj 40) (RR TOK THf 49) 4) 61) 176) Zyh 16) Tie 44) Zuj 40) Tyd 35) Zwk 52) ZVj 46) ZGl 64
    have TeS:= RR (RR (RR TSJ (RR TtO (RR ZOn (RR (RR (RR TZo (RR Zcn ZKg 8) 4) Thb 72) ZPa 11) 79) 80) 75) TDe 15) Zak 111
    have TGS:= RR TZG (RR (RR TEw (RR TMv (RR (RR (RR (RR (RR TJk (RR Zrk Til 179) 171) TYf 59) (RR (RR (RR Zcc Tbg 123) (RR Tpk (RR (RR Zze (RR Tjq TKb 87) 119) TQf 125) 83) 89) ZPa 75) 11) TKd 103) Zaq 55) 119) 111) TQf 125) 89
    have TfW:= RR (RR TSw TLI 81) (RR TtO (RR Tld (RR (RR (RR (RR Tld Thb 80) TTw 88) TLI 81) (RR (RR (RR (RR (RR (RR (RR (RR Zze TQw 95) Tbg 123) TLI 81) Tjq 119) (RR u85 Zup 85) 125) TSb 86) Zwd 103) TKL 87) 93) 88) 111) 94
    have TrX:= RR (RR TZQ (RR (RR TLj (RR (RR Zzn u100 100) (RR Tnj (RR TKj (RR (RR (RR (RR (RR (RR (RR Tsi (RR (RR (RR (RR (RR (RR Zlk Zyh 16) ZVj 46) (RR (RR (RR (RR (RR (RR THm Zic 30) ZVj 46) Zyh 16) TUf 58) (RR (RR (RR THm (RR TNs TIf 41) 61) (RR THm TFf 61) 59) (RR (RR Zlk (RR ZWa (RR Zmm (RR Zpq ZMe 207) 208) 142) 176) (RR Zqm (RR (RR (RR (RR (RR (RR (RR Zbp u5 5) (RR (RR (RR Zoq (RR ZTb (RR ZXa (RR (RR (RR (RR Taa Zlq 129) ZIl 199) Tsu 17) (RR u1 Zwa 1) 2) 6) 18) 200) (RR ZTe ZPe 215) 142) Tjn 154) 141) TMa 15) TNa 3) TLa 9) Tjg 29) TJf 25) 216) 13) 11) 61) (RR (RR THm ZHx 46) Tig 61) 45) 176) (RR (RR TKj (RR (RR (RR (RR TPi (RR (RR (RR TnA (RR TtO (RR (RR (RR TfQ TtM 40) Thb 72) Zhl 61) 80) 125) Twc 92) ZCc 95) 79) TDe 15) Zak 111) ZGl 64) 56) Zyh 16) 47) Zyh 16) ZKa 10) 12) TVl 44) Txj 33) TUf 58) Zic 30) ZVj 46) ZGl 64) 56) 91) 14) 62) (RR (RR TZQ (RR (RR Tni (RR Zsf (RR Zrf (RR TDi (RR (RR THi (RR TFi (RR (RR TEt (RR Zmm (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR Zgd (RR Zyd TKf 49) 41) Zif 178) Zef 170) ZMe 207) ZHk 54) Zqd 46) TVf 58) ZLc 34) Zyk 52) ZLj 44) 208) 176) Zqd 46) 42) 50) (RR (RR (RR (RR (RR (RR (RR Zun (RR Zzq TfW 72) 79) Twc 92) TXc 95) TCg 128) ZAh 8) Zbb 15) Zab 80) 16) 91) 56) 62) 12) (RR (RR (RR (RR (RR (RR Tuj (RR Trj (RR Tvj (RR Tqi TMR 12) 62) 51) 56) Tlj 33) TDR 126) (RR TZQ (RR (RR (RR Tek (RR (RR (RR ZQw (RR (RR Txi (RR (RR (RR (RR (RR (RR (RR (RR Txi (RR (RR (RR (RR Txi (RR Tek (RR (RR (RR (RR (RR Tdg (RR (RR (RR (RR (RR (RR Tek (RR (RR (RR (RR Tak (RR (RR (RR (RR (RR (RR TZr (RR TPK TOK 176) 4) Tie 44) ZVj 46) Zyh 16) (RR TtM (RR (RR (RR (RR TIH (RR Tld (RR Zwm (RR (RR (RR ZEq (RR (RR (RR TJk Tje 44) TDe 47) TMa 11) 15) (RR ZTx ZOe 213) 171) Thb 79) 214) 80) 179) ToN 88) Zad 39) Zbd 38) 72) 40) TNe 49) 50) ZGq 33) TNK 45) TYf 59) 51) ZVj 46) Zyh 16) Tie 44) TCg 128) ZAd 52) 116) TXc 95) TCg 128) TZf 123) TAp 35) 51) 12) TqN 92) (RR (RR (RR (RR (RR (RR ZTa ZRe 140) (RR (RR (RR (RR (RR (RR (RR ZRb (RR Zrl TJf 61) 25) ZHm 190) ZVe 154) ZMe 207) TUf 58) ZVj 46) Zic 30) 208) Zca 4) Zfc 28) ZKa 10) Zyh 16) 20) Tie 44) 12) (RR (RR (RR Tdg (RR (RR (RR (RR (RR (RR Tek (RR (RR (RR Tak (RR (RR (RR (RR Tek (RR (RR (RR (RR TZG (RR ZTp (RR (RR Zlm (RR TMv (RR (RR TtG Zaq 55) TNl 179) 119) 206) TQf 125) 176) 89) (RR (RR (RR (RR (RR (RR TtO (RR TSJ (RR ZEq (RR (RR (RR TZo (RR ZBq ZKg 8) 4) Thb 72) ZPa 11) 79) 75) 80) TDe 15) Zak 111) Tie 44) TXc 95) Twc 92) 47) TZf 123) Tie 44) 51) TXc 95) Twc 92) (RR (RR TtM (RR TZG (RR (RR (RR Tjd (RR TMv (RR TEw (RR (RR Tjq TKd 103) TKL 87) 111) 119) 94) TQf 125) ToN 88) 89) 72) ZEu 47) 40) 50) TZf 123) Tie 44) 51) ZCl 128) TXc 95) Twc 92) (RR (RR (RR (RR Zlh (RR ZRe (RR ZOl (RR (RR (RR ZRb (RR Tkv TMf 41) 25) TMk 171) Tzl 154) 206) 208) 140) (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR ZTa (RR Tsl (RR ZVe (RR ZRe ZMe 208) 207) 154) 140) (RR TaH (RR ZTa (RR (RR (RR ZRe (RR ZOl (RR ZQl (RR (RR (RR (RR (RR (RR (RR TSN (RR (RR (RR ZWi Zad 40) (RR u43 Zvx 43) 35) Tie 44) 39) Zca 4) (RR (RR Tqn TBe 45) TCe 39) 47) TJn 164) TMk 171) Tzl 154) Twv 198) 212) 206) 208) Zbd 38) Zhp 2) 140) 40) 18) Zyh 16) Zic 30) Tyd 35) Zca 4) ZUp 52) TUf 58) TNa 3) TLa 9) 11) Zca 4) Zfc 28) 20) ZAd 52) 116) Twc 92) ZCl 128) 64) Zyh 16) ZKa 10) ZVj 46) Zic 30) TUf 58) TYf 59) 12) TAp 35) 62) ZJq 53) ZGq 33) 51) (RR (RR (RR (RR (RR (RR Tfk (RR (RR (RR TYj TvG 50) ZVj 46) Zic 30) 62) (RR (RR (RR (RR (RR (RR Tyi (RR (RR (RR (RR (RR TfQ (RR (RR TUs (RR Znk (RR TcQ (RR (RR (RR (RR (RR Zlm (RR Zom (RR (RR TkG (RR (RR (RR (RR Zsk (RR (RR ZVk TGb 55) (RR u21 Zmp 21) 24) 19) Tun 184) TNl 179) TlG 55) 23) TCe 39) 212) 206) ZKk 38) ZLk 22) Tjg 29) THf 49) 47) 176) 54) (RR TNK ZHx 46) 45) 61) ZGl 64) ZVj 46) Zic 30) TUf 58) 62) Tri 33) (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR Tbk (RR (RR (RR (RR (RR (RR Tbm (RR Zmk (RR (RR (RR Zlm TWH 206) ZUw 2) ZTw 3) 176) 4) Tie 44) TYf 59) Tyd 35) TeS 47) TNe 49) 50) Zro 33) Tie 44) Tyd 35) TXc 95) Twc 92) (RR (RR TMR (RR (RR (RR TAj (RR (RR ZQc (RR (RR (RR (RR TAj (RR Zro (RR Zyd ZHk 54) 62) 50) (RR u1 (RR u37 ZLi 37) 1) 49) Tnd 34) TEn 178) 164) Zyk 52) 50) Tod 35) Tnd 34) 33) TUf 58) 62) Tie 44) Zuj 40) Zwk 52) ZKa 10) (RR (RR Tbk (RR (RR TGS (RR (RR (RR TeS Tie 44) TXc 95) Twc 92) 47) TNe 49) 50) ZGl 62) 64) Twc 92) TXc 95) TCg 128) TZf 123) (RR (RR TaH Zca 4) Zfc 28) 20) ZKa 10) Zwk 52) Tyd 35) Zuj 40) Tie 44) 12) Zwk 52) Tyd 35) TYf 59) 51) Tie 44) Zuj 40) (RR (RR (RR (RR (RR ZCn u115 115) (RR Twi Zyh 12) 14) (RR Tyi (RR (RR (RR (RR (RR (RR (RR TcQ (RR TtO Zak 111) 47) TXc 95) ZGl 64) ZVj 46) Zic 30) TUf 58) Twc 92) 62) 51) Zyh 12) Zab 80) 16) Tie 44) 56) TZf 123) 127) 91) Tie 44) TDR 126) 14) 127) TDR 126) 36) 127) TDR 126
    have TCZ:= RR TZQ (RR (RR (RR Tui (RR TGi (RR Tpj (RR (RR (RR TZQ (RR Tui (RR THj (RR TGi (RR (RR TWj (RR Tpj (RR TVj (RR TTj (RR (RR (RR (RR (RR (RR (RR (RR (RR Tpj (RR TVj (RR TTj (RR (RR (RR TSj (RR (RR (RR (RR (RR (RR TGS TNe 49) TZf 123) Tyd 35) TCg 128) TXc 95) Twc 92) 50) Too 44) Zwk 52) 51) 56) 91) (RR (RR (RR (RR TZQ (RR Tui (RR THj (RR TGi (RR (RR TWj (RR Tpj (RR TVj (RR TTj (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR TSJ (RR TEw (RR Tiq (RR (RR (RR (RR (RR (RR Tzp (RR (RR (RR (RR (RR (RR Tvq (RR (RR (RR Zuk Tyd 35) (RR ZSa (RR (RR (RR (RR (RR (RR (RR Tqn (RR (RR (RR ZWi (RR ZQc (RR (RR Zux Tnd 33) (RR u1 ZRw 1) 2) 34) 4) Zwx 40) ZRx 162) 39) Tvv 204) TIJ 198) ZTw 3) ZUw 2) (RR (RR Zwm (RR (RR (RR (RR (RR (RR ZQc Tyd 35) Zwk 52) (RR ZTk (RR u37 Zzt 37) 54) 34) ZAm 184) TKm 164) TNl 206) 214) Zxx 40) 38) TWd 9) 4) 179) (RR (RR (RR (RR (RR Zsk (RR Zql (RR Ztm (RR ZGm ZNl 206) 205) 190) 179) ZHk 54) TNe 49) TSf 58) Zvk 52) 50) 41) Zem 164) ZOl 140) ZFh 19) TCu 206) (RR TsL (RR (RR (RR (RR (RR TSk (RR Zrl TSm 190) 170) Zsd 46) ZYg 10) Zic 30) TUf 58) 62) 42) 83) (RR (RR (RR (RR Zrl (RR u37 Zdu 37) 46) Tig 61) (RR Tkv (RR ZGm TMk 206) 171) 190) TVd 41) 45) Zaq 55) Zhl 61) TQf 89) ZPa 11) 119) 125) 75) Twc 92) TXc 95) TCg 128) ZKa 10) TYf 59) Tyd 35) Zwk 52) TUf 58) Zic 30) Zak 111) Tzj 33) Too 44) TUj 53) 51) 56) 91) 62) TDR 126) 14) 36) 12) 127) TrX 48) (RR (RR (RR (RR TSJ (RR TEw (RR Tiq (RR (RR (RR (RR Tzp (RR (RR (RR (RR Tjq (RR (RR (RR Tvq (RR (RR ZSa (RR (RR (RR (RR (RR Tqn (RR TSj Tys 50) 38) TIJ 198) TWd 9) TVd 45) TKf 49) 4) ZGt 39) 41) Zrm 178) ZOl 140) 103) ZFh 19) TCu 206) (RR (RR Zbc TKb 83) (RR u85 ZIb 85) 95) 87) 83) Zaq 55) TQf 89) ZPa 11) 119) 125) 75) Twc 92) TXc 95) ZCl 128) 64) Zak 111) 47) TZf 123) Tzj 33) Too 44) TUj 53) ZKa 10) Tyd 35) Zwk 52) 51) 56) 91) 62) TDR 126) 14) 36) 12) 127) TrX 48) (RR (RR (RR (RR (RR ZAq u112 112) (RR (RR ZDq u112 112) (RR (RR (RR TfW Twc 92) TXc 95) TCg 128) 79) 72) Zep 15) Zgp 8) Zab 80) 16) 91) 14) 12) TrX 48) TDR 126) 127
    have TJZ:= RR (RR TCZ (RR (RR Ziy u106 106) (RR TCG (RR (RR (RR (RR Ttg TPc 94) Tkg 125) TAg 128) (RR (RR (RR TYt ZXj 102) Zpu 109) (RR Toj (RR (RR (RR TrE TXc 95) Tbg 123) TAg 128) 91) 103) 110) 127) 126) 78) TsL 42
    have Tgbb:= RR TJZ (RR TCZ (RR TYj (RR (RR Tqj (RR (RR TzI (RR Tck (RR TSj (RR (RR (RR (RR TRi TUP 79) TBM 15) TCg 128) ZGl 64) 48) 127) 42) TqN 92) 91) TYf 59) 51) 78) 62
    have Tjbb:= RR TTj (RR TOj (RR (RR (RR Zvo u100 100) u115 115) (RR (RR (RR (RR (RR (RR (RR (RR (RR Zpl (RR TVs TSm 170) 190) TTf 58) TeJ 61) Zyk 52) ZHk 54) Zqd 46) ZGl 64) TUd 41) Tge 44) 36) 42) 48
    have TJbb:= RR (RR TNj (RR THj (RR TSj TxK 50) 36) 42) (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR ZWi ZAk 52) Zuj 40) Zca 4) ZOj 44) (RR (RR ZSx (RR ZZe (RR Zem (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR Zkk Zuj 40) (RR TSN ZUj 38) 46) (RR (RR Txj (RR (RR (RR Tqq (RR (RR (RR (RR (RR Txj ZQc 36) Tnd 34) Tod 35) TNk 164) Zwk 52) 171) Tie 44) Zuj 40) 36) (RR u1 (RR u37 ZIc 37) 1) 41) 33) (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR Zlk (RR Zmk (RR TFr ZHx 45) 40) 46) (RR (RR (RR TDq (RR (RR Znk ZUj 46) TFr 40) 38) TBe 45) TCe 39) 47) Tje 44) ZGl 64) (RR (RR (RR Zkh (RR ZTa (RR (RR (RR Tvv TNa 3) TLa 9) ZIg 2) 4) 11) (RR (RR (RR Tvv ZXw 9) ZYw 2) (RR (RR Zmh ZGg 4) TNa 11) 3) 10) Zfc 28) 204) (RR (RR (RR (RR (RR TAb ZTl 149) Tsu 17) (RR (RR Zpl (RR (RR (RR (RR Tde TIf 41) TFf 59) (RR (RR Twv TNa 3) TGM 2) 11) (RR (RR Zpl TJf 61) TEf 58) 25) 61) TkG 54) 198) (RR (RR Zrl Tjg 61) Zri 30) 29) ZDu 46) 16) TUf 58) ZGl 64) Tje 44) TBe 45) (RR Tlj (RR TEj (RR ZYx (RR (RR (RR TtO Tgb 80) TWc 95) Twc 92) 79) 127) 91) 33) Zak 111) 47) (RR (RR (RR ZWk Zei 24) ZAk 52) ZLk 54) 22) (RR ZJq (RR (RR (RR (RR ZJq ZTk 56) Tkf 55) Tjf 54) Zuj 40) 56) 53) Tav 9) Zom 176) ZUx 184) (RR (RR (RR (RR (RR (RR (RR Tae TAo 41) TNl 179) TMk 171) (RR u43 Zdt 43) 35) ZPk 55) TCe 47) TYf 59) 39) TMk 171) TOk 190) Tjn 154) TLm 140) TJn 212) TKm 214) 206) 208) 216) (RR (RR (RR (RR ZVk ZQk 55) Zdi 24) Zxk 52) (RR (RR (RR ZMh (RR ZCm (RR ZRl ZMl 209) 210) 148) ZGh 19) Zdi 24) 184) 23) 164) (RR (RR (RR (RR (RR Zmk (RR (RR (RR Zmh Zca 4) ZOj 44) (RR ZPl (RR Znm ZMl 210) 209) 140) 176) ZOj 44) TDe 47) Zbb 16) TMa 11) 15) Zca 4) Zuj 40) Tyd 35) TUf 58) Zfc 28) ZGl 64) Tje 44) (RR (RR TKj (RR TIj Zzk 50) 56) (RR (RR Tak ZCd 50) ZAk 56) 36) 52) TYf 59) 48
    have Tgcb:= RR (RR Tuj (RR Tkk TjI 127) 91) (RR TJZ (RR TCZ (RR (RR Tui (RR Tsi (RR Tti (RR Twi (RR (RR (RR (RR Tzi (RR ToG (RR (RR (RR (RR (RR Zen u76 76) (RR (RR (RR (RR TPm (RR (RR (RR Tkd (RR Tiq (RR TMo TIb 87) 119) 94) Tad 95) Tgb 80) 88) Taw 117) TLI 81) TCg 128) 79) TTl 92) TDe 15) Zak 111) 47) 127) Zqd 46) TUd 41) ZGl 64) 51) 42) 36) 48) (RR (RR TJZ (RR (RR Tui (RR Tsi (RR Tti (RR Tvi (RR (RR Tvi (RR (RR (RR (RR (RR (RR Tsi (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR Zqk (RR Zsm (RR Zjf (RR (RR (RR (RR (RR Zpl (RR Zgd TIf 41) 61) Zff 170) ZIm 190) ZNe 212) ZMl 210) 211) 209) 178) Zyk 52) ZLc 34) ZHk 54) TSf 58) Zqd 46) ZGl 64) ZLj 44) (RR (RR TVs (RR Tkp (RR (RR (RR (RR (RR Zgd (RR Zpl TSm 190) 170) ZIx 34) TKf 41) THf 61) TTf 58) 49) 170) ZLc 34) 18) TUd 41) 36) (RR Tti (RR Tsi ZLj 36) 42) 44) Zqd 46) ZGl 64) ZHk 54) TSf 58) 50) Zyk 52) 50) 42) 36) 48) (RR TJZ (RR TCZ (RR Tgbb (RR Tjbb (RR (RR (RR THj (RR TGj (RR (RR (RR (RR TMj (RR TPi (RR TUP TCg 128) 79) 127) TrN 92) TBM 15) ZGl 64) 42) 48) (RR TJZ (RR Tgbb (RR Tjbb (RR (RR (RR TOL (RR (RR (RR TqM (RR TwG TFl 170) 178) ZNa 10) TUd 41) 42) Tke 44) ZHk 54) 51) 50) 62) 36) TYf 59) 51) 50) 78) 62) 12) 62) (RR TJZ (RR TCZ (RR (RR TYj (RR TIj TJbb 36) 51) (RR Tjbb (RR (RR TRj (RR TMj (RR Tck TxK 50) 36) 42) (RR (RR Tnj TjI 91) TJbb 36) 127) 51) 50) 78) 62) 20) 12) 78) 62) 56
    have Thcb:= RR Tgcb TbO 120
    have Tlcb:= RR Tgcb (RR (RR TWK (RR Thcb (RR Toj (RR Tqj TxK 50) 42) 20) 36) Zwg 56) 120
    have Tcdb:= RR (RR Tgcb (RR (RR TWK (RR (RR Tlcb TzI 91) (RR (RR (RR Tlcb (RR Thcb (RR (RR Tgcb (RR (RR (RR (RR Thcb (RR TYj (RR TOj TxK 42) 50) 20) (RR (RR (RR (RR (RR (RR (RR (RR Tkv (RR (RR (RR (RR (RR Zlh ZNa 10) Zca 4) Zfc 28) ZNj 44) TQk 140) 171) TUd 41) Tke 44) (RR (RR (RR (RR (RR (RR TRi (RR THi (RR (RR TKw (RR (RR (RR (RR Tkd (RR Tmd (RR TVk TTb 86) 88) 95) Taw 117) (RR TNw TQb 87) 94) Tgb 80) 88) TLI 81) 78) 79) Twc 92) TFg 128) TMa 15) (RR TsL (RR (RR (RR (RR (RR (RR (RR TsL (RR (RR (RR (RR TCo TTf 58) ZLa 10) TUd 41) The 44) 62) (RR (RR (RR (RR (RR (RR (RR TCo ZYg 10) TXf 58) (RR ZRb TBl 154) 170) ZYg 10) TTf 58) Zic 30) (RR (RR Zhf (RR (RR (RR (RR Ztk (RR (RR (RR (RR Tsl (RR ZRb (RR (RR (RR (RR TAb (RR Taa (RR ZTl (RR ZKe ZLe 197) 198) 129) 149) (RR u57 Zji 57) 29) (RR u57 Zki 57) 9) Zhp 2) 25) 18) Tsu 17) (RR (RR Tsl Zwp 30) ZCh 18) 22) ZGh 23) 19) Tjn 154) Zum 179) TLf 49) 216) (RR (RR (RR (RR Zid (RR ZRb TMf 25) 41) Tjl 170) Tzl 154) TXf 58) 208) 25) 170) Zsd 46) Zic 30) TXf 58) ZNa 10) TUd 41) 62) 14) (RR (RR (RR (RR (RR (RR Zlh TNa 11) ZGg 4) (RR Tde TQk 171) 140) (RR u43 ZAp 43) 35) TNa 11) TYf 59) 3) 11) Tyd 35) ZUp 52) TYf 59) (RR ZKo u114 114) 53) 51) (RR (RR (RR (RR ToI (RR (RR (RR (RR Zjd (RR ZSb TBl 154) 170) TXf 58) (RR TnG TLf 49) 25) TKf 41) 49) Zpb 18) ZCd 52) ZLc 34) 50) (RR Tlcb (RR (RR Thcb (RR (RR Tgcb (RR (RR (RR Zoo u115 115) (RR TEj (RR (RR (RR (RR (RR ZRc Zca 4) Tyd 35) Tke 44) ZUp 52) (RR (RR (RR (RR ZZe (RR (RR (RR (RR Tjd (RR (RR (RR TEL (RR u96 Zhx 96) 84) (RR (RR (RR (RR TDb TQb 87) TTb 86) Taw 117) (RR (RR (RR (RR (RR Zbc TZb 89) TQw 95) Tbg 123) (RR (RR (RR Tuw (RR TIw TZb 93) 89) (RR (RR Zdc Tkb 83) Tlb 89) 81) (RR (RR (RR (RR Zrb u115 115) Zda 84) Tkb 81) Toa 67) 75) 83) TTb 86) 93) 20) (RR (RR (RR Tjd TQb 88) TBg 128) TZc 95) 87) 88) TXc 95) TLI 81) (RR TAj (RR (RR (RR (RR (RR (RR Zni (RR Zzd TLf 49) 25) Zpb 18) THk 178) Tzl 154) TWf 58) Zhc 30) 50) 94) 208) Twc 92) TFg 128) ZUp 52) 164) 127) 51) Tnd 34) 120) Zfc 28) 20) Tag 123) 91) 33) 120) Zfc 28) 20) 91) TUd 41) ZNa 10) 42) 36) Zwg 56) 120) (RR Tno Tje 48) 44
    have TIdb:= RR (RR (RR Tgcb (RR (RR TWK (RR (RR Tui (RR (RR Tti Tcdb 12) (RR (RR Tgcb (RR (RR TsL (RR (RR (RR (RR Twi (RR Tvi (RR (RR (RR TVs (RR (RR TAB Tfe 44) (RR Ztq (RR Zff (RR (RR (RR (RR (RR TIH (RR (RR (RR ZQc Zbd 40) ZPi 34) ZLj 44) 38) TJn 164) TNl 179) TCe 39) TBe 45) 212) 206) 47) 170) ZBd 52) Tyd 35) 50) 51) Tri 33) TUd 41) Zqd 46) 62) Zwg 56) 120) Tcdb 12) 42) 48) Tcdb 12) 36) Zwg 56) 120) (RR Tgcb (RR (RR TWK (RR Tui Tie 48) 36) Zwg 56) 120) 44) Tcdb 12
    have TJdb:= RR TyJ TIdb 26
    exact Cert003456.empty f (RR (RR Tck (RR Tgk (RR Tzi (RR TOL (RR (RR (RR TXj (RR TMj (RR TRj (RR Tck (RR Tgk (RR (RR Tkk (RR TsL (RR (RR (RR (RR (RR (RR (RR (RR Zpl TeJ 61) TVf 58) (RR TTJ (RR Zsm (RR ZIm ZMl 210) 209) 178) 190) ZHk 54) Zwk 52) ZLj 44) Zqd 46) ZGl 64) 62) 56) TbO 120) 51) 50) 42) 36) 48) TJdb 127) (RR (RR (RR Twj (RR TMj (RR (RR (RR (RR (RR (RR (RR TsL (RR (RR (RR (RR (RR Tkv (RR Zvq (RR (RR (RR Zzd TNe 49) (RR (RR (RR (RR Tkv (RR Zjd Tbl 170) 171) TUd 41) Tge 44) (RR Zwq (RR (RR (RR (RR TEL (RR TpB (RR (RR (RR (RR TDz Tge 44) (RR TqM (RR TTt ZOx 61) 54) 46) TYf 59) TNe 49) 26) 84) (RR (RR Tpq (RR (RR ZRc Zjp 4) Tyd 35) 19) ZBd 52) 20) TJn 164) (RR Zyq ZNe 211) 179) 212) 10) 18) THk 178) 208) 171) Tge 44) TUd 41) ZBd 52) TTf 58) 62) ZLc 34) (RR (RR (RR (RR (RR Ztk (RR (RR (RR ZRc ZCd 52) Zca 4) (RR Zgm (RR Zwm ZOe 214) 213) 164) 179) ZUp 52) TNe 49) (RR (RR Zdc ZPa 75) ZFh 83) 19) Tyd 35) 11) Twc 92) Tag 123) (RR (RR (RR Tkj TyJ 127) TYb 90) TIdb 26) 89) (RR TMj (RR Tck ZLc 50) 36) 34) 36) 91) TYf 59) The 44) 20) 42) 12) 51) 50) TJdb 127)
  · intro h12 h27 h42 h63 h92 h96 h100 h112 h114 h115 h124 h127
    have u12:= posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
    have u27:= negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
    have u42:= posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
    have u63:= negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
    have u92:= negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
    have u96:= posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
    have u100:= posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
    have u112:= negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
    have u114:= negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
    have u115:= negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
    have u124:= posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
    have u127:= negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
    have u1:= Zaa
    have u65:= Zba
    have u76:= (RR u12 Zky 12)
    have u21:= Zea
    have u85:= Zfa
    have u37:= Zha
    have u101:= Zia
    have u106:= (RR u42 Zvg 42)
    have u57:= Zja
    have u121:= Zka
    have u5:= Zla
    have u69:= Zma
    have u81:= (RR (RR ZNf u63 63) u127 127)
    have u91:= (RR (RR (RR Zag u27 27) u63 63) u127 127)
    have u33:= (RR (RR Zgg u63 63) u127 127)
    have u97:= (RR (RR Zso u63 63) u127 127)
    have u48:= (RR (RR (RR Zlg u112 112) u63 63) u127 127)
    have u50:= (RR (RR (RR Zog u114 114) u63 63) u127 127)
    have u51:= (RR (RR (RR Zpg u115 115) u63 63) u127 127)
    have u53:= (RR (RR ZQo u63 63) u127 127)
    have u117:= (RR (RR Zrg u63 63) u127 127)
    have u44:= (RR u12 (RR u48 (RR u42 ZMj 42) 48) 12)
    have u49:= (RR u57 (RR u51 (RR u50 Zxd 50) 51) 57)
    have u58:= (RR u42 (RR u50 (RR u57 Zfe 57) 50) 42)
    have u123:= (RR u91 (RR u121 (RR u124 ZLx 124) 121) 91)
    have Tca:= RR (RR (RR (RR u65 Zva 65) u69 69) u81 81) u97 97
    have Tga:= RR u65 Zxa 65
    have Tia:= RR u65 ZAa 65
    have Tpa:= RR u65 ZHa 65
    have Tra:= RR u12 ZKa 12
    have Tsa:= RR u42 (RR u12 ZNa 12) 42
    have Tva:= RR (RR ZOa u76 76) u106 106
    have Txa:= RR u12 ZYo 12
    have Tya:= RR u91 ZQa 91
    have Tza:= RR u91 Zfh 91
    have TCa:= RR Zjh u76 76
    have TEa:= RR (RR u12 Zkh 12) u44 44
    have TLa:= RR u48 (RR u12 Zbb 12) 48
    have TNa:= RR u48 (RR u12 Zyh 12) 48
    have TOa:= RR u48 (RR u12 ZAh 12) 48
    have TPa:= RR u96 Zcb 96
    have TQa:= RR u96 Zdb 96
    have TRa:= RR u96 Zeb 96
    have TTa:= RR u50 Zpb 50
    have TVa:= RR (RR Zqb u81 81) u114 114
    have TYa:= RR u91 Zcx 91
    have TZa:= RR (RR Zrb u81 81) u115 115
    have Tcb:= RR Zpy u92 92
    have Tdb:= RR Zqy u92 92
    have Teb:= RR Zry u92 92
    have Tfb:= RR u85 Ztb 85
    have Thb:= RR (RR (RR (RR u85 Zxb 85) u81 81) u69 69) u117 117
    have Tjb:= RR u85 Zzb 85
    have Tmb:= RR u85 ZAb 85
    have Tnb:= RR u85 ZCb 85
    have Tpb:= RR u85 ZZh 85
    have Tqb:= RR u85 ZFb 85
    have Ttb:= RR u85 ZIb 85
    have Tub:= RR u96 Zgi 96
    have Tvb:= RR u96 ZJb 96
    have Txb:= RR u96 Zhi 96
    have Tyb:= RR u96 ZKb 96
    have Tzb:= RR u96 Zgx 96
    have TAb:= RR u96 Zhx 96
    have TCb:= RR u121 (RR u91 ZMb 91) 121
    have TDb:= RR u121 ZNb 121
    have TEb:= RR u121 (RR u91 ZOb 91) 121
    have TFb:= RR u121 (RR u91 ZPb 91) 121
    have THb:= RR ZRb u58 58
    have TKb:= RR ZUb u58 58
    have TMb:= RR ZWb u92 92
    have TNb:= RR ZXb u92 92
    have TQb:= RR (RR (RR u91 Zbc 91) u92 92) u123 123
    have TRb:= RR (RR (RR u91 Zcc 91) u92 92) u123 123
    have TSb:= RR (RR (RR u91 Zdc 91) u92 92) u123 123
    have TTb:= RR u12 Zfc 12
    have TUb:= RR u85 Zgc 85
    have TXb:= RR u96 Zjc 96
    have Tbc:= RR u96 Zmc 96
    have Tdc:= RR u96 Zoc 96
    have Tec:= RR u96 Zpc 96
    have Tjc:= RR u91 (RR u96 Ztc 96) 91
    have Tlc:= RR u91 (RR u96 Zvc 96) 91
    have Tmc:= RR u91 (RR u96 Zwc 96) 91
    have Tnc:= RR u96 ZAi 96
    have Tsc:= RR (RR u96 ZIi 96) u92 92
    have Tuc:= RR (RR u96 ZEc 96) u92 92
    have Twc:= RR (RR u96 ZGc 96) u92 92
    have Txc:= RR (RR u96 ZHc 96) u92 92
    have Tzc:= RR u100 ZVi 100
    have TAc:= RR u100 Zsy 100
    have TCc:= RR u101 Zaj 101
    have THc:= RR u48 Ztj 48
    have TIc:= RR u48 Zwj 48
    have TMc:= RR u57 (RR u42 ZSo 42) 57
    have TPc:= RR (RR (RR u42 Zid 42) u44 44) u58 58
    have TRc:= RR ZJp u44 44
    have TVc:= RR u124 (RR u100 ZPj 100) 124
    have TYc:= RR u42 (RR u48 Zqd 48) 42
    have TZc:= RR u42 (RR u48 Zrd 48) 42
    have Tad:= RR u48 ZVj 48
    have Tdd:= RR u48 ZRp 48
    have Tfd:= RR (RR u48 Zlk 48) u44 44
    have Tgd:= RR (RR u48 Znk 48) u44 44
    have Thd:= RR (RR (RR u50 Zpk 50) u49 49) u58 58
    have Tld:= RR u50 (RR u51 Zvk 51) 50
    have Tnd:= RR u100 (RR u124 ZXp 124) 100
    have Tod:= RR u124 ZJx 124
    have Tpd:= RR u100 (RR u124 Zuy 124) 100
    have Trd:= RR u50 ZHk 50
    have Tsd:= RR (RR ZZp u117 117) u114 114
    have Tud:= RR (RR (RR Zjv u117 117) u115 115) u127 127
    have TDd:= RR u57 ZUd 57
    have TEd:= RR u57 Zal 57
    have TFd:= RR u57 ZXd 57
    have TId:= RR u121 ZZd 121
    have TJd:= RR u121 Zbe 121
    have TKd:= RR u124 (RR u121 Zie 121) 124
    have TLd:= RR u124 (RR u121 Zje 121) 124
    have TMd:= RR u121 Zke 121
    have TNd:= RR u51 (RR u57 Ziq 57) 51
    have TOd:= RR (RR (RR u124 Zle 124) u123 123) u92 92
    have TPd:= RR (RR (RR u124 Zme 124) u123 123) u92 92
    have TQd:= RR (RR (RR u124 Zgl 124) u123 123) u92 92
    have TRd:= RR (RR (RR u124 Zjq 124) u123 123) u92 92
    have TSd:= RR Zpl u58 58
    have TTd:= RR Zrl u58 58
    have TUd:= RR Ztl u58 58
    have Tbe:= RR u48 ZGl 48
    have Tde:= RR u96 (RR u124 ZHe 124) 96
    have Tee:= RR u96 (RR u124 ZIe 124) 96
    have TVe:= RR (RR Zof u63 63) u127 127
    have TYe:= RR (RR Ztf u63 63) u127 127
    have TZe:= RR (RR Zwf u63 63) u127 127
    have Taf:= RR (RR Zby u63 63) u127 127
    have Tbf:= RR (RR ZSf u63 63) u127 127
    have Tcf:= RR (RR ZGo u63 63) u127 127
    have Tdf:= RR (RR Zsg u63 63) u127 127
    have Tef:= RR (RR Ztg u63 63) u127 127
    have Thf:= RR TRb TCb 89
    have Tmf:= RR Zuq ZNl 205
    have Tof:= RR Zmm (RR ZHm ZMe 207) 208
    have Twf:= RR (RR Thb Tnc 87) (RR u96 Zzi 96) 93
    have Txf:= RR Tef Tde 126
    have Tzf:= RR (RR TPd Tde 128) TKd 122
    have TCf:= RR TRd Tpd 116
    have TDf:= RR Zef ZMe 207
    have TEf:= RR Zmm TDf 208
    have TVf:= RR Zgf ZOe 213
    have TXf:= RR Ztm ZNl 205
    have Tjg:= RR (RR TPc Tra 10) TZc 46
    have Tlg:= RR (RR (RR Teb (RR Zdq Tmb 118) 82) Tod 116) (RR u96 Zfx 96) 88
    have Tmg:= RR ZSe ZPe 215
    have Trg:= RR TTd (RR TPc TDd 41) 61
    have Txg:= RR ZYl (RR ZXe (RR (RR (RR (RR Trg Zgf 170) ZIm 190) ZOe 213) ZMl 210) 214) 209
    have TOg:= RR TMb TCb 89
    have TPg:= RR ZYe ZPe 215
    have TSg:= RR TPc (RR ZIm (RR Zkm ZMl 209) 210) 170
    have Tch:= RR (RR Thb Zrx 93) Zsx 86
    have Thh:= RR (RR TOd (RR u124 ZGe 124) 128) TKd 122
    have Tth:= RR (RR Thb TXb 93) Tbc 86
    have Tzh:= RR Thb Tlc 87
    have TAh:= RR Tzh Tjc 93
    have TGh:= RR TZa Zda 84
    have Tpi:= RR TOg TLd 122
    have Tui:= RR (RR (RR TOg (RR TNb Tga 74) 82) TCb 89) TLd 122
    have TXi:= RR (RR TRb Tmc 95) (RR u91 ZRa 91) 75
    have TYi:= RR TZe Tmc 79
    have Tnj:= RR Tfd (RR TPc TEf 170) 176
    have Ttj:= RR TRd Tee 128
    have Tuj:= RR Ttj Tnd 116
    have TEj:= RR Tzf TVc 108
    have TTj:= RR (RR TPc TMc 41) TYc 46
    have TUj:= RR (RR Tfd Tdd 47) TLa 16
    have TYj:= RR Zdq (RR Zfq (RR Tud (RR u101 Zty 101) 103) 104) 119
    have TCk:= RR Tbf TCb 90
    have TKk:= RR Tth (RR (RR (RR TQb TCb 89) TYa 83) Tlc 95) 87
    have TFl:= RR Tbf (RR (RR (RR (RR (RR (RR TRb TAh 95) (RR Tpi Zax 82) 86) TKk 94) (RR (RR (RR (RR TNb (RR Tth (RR (RR TQb TYa 83) Tlc 95) 87) 94) TLd 122) TCb 89) (RR (RR (RR Tva Tui 66) TKk 94) Tpa 73) 74) 75) (RR (RR (RR (RR TNb (RR u96 Znc 96) 94) TLd 122) TCb 89) (RR (RR Thf (RR (RR (RR Tpi (RR TAh Zax 86) 82) Tch 94) (RR (RR Thf (RR TSb Tqb 83) 95) TCb 89) 87) 95) (RR (RR (RR (RR (RR Tpi (RR (RR (RR (RR TCa (RR (RR Thf (RR TQb Tia 83) 75) TCb 89) 67) TAh 95) (RR Tca Tza 67) 79) Zax 86) 82) (RR (RR (RR (RR (RR Tch (RR (RR TQb (RR (RR (RR TCa (RR (RR Zdx u92 92) (RR u65 ZTo 65) 68) 67) Tpb 88) (RR (RR Twf (RR (RR TOg Zax 82) Tch 94) 86) Tnc 87) 79) 95) TYa 83) 87) TCb 89) TLd 122) Zjx 82) Zah 73) 94) ZRo 107) Zah 73) Zbh 66) 75) 74) 78) TCb 89) 90
    have TLl:= RR (RR Tgd TIc 40) TOa 16
    have Tcm:= RR (RR (RR (RR TPc (RR (RR (RR (RR (RR (RR Tdf (RR TZe (RR (RR TVe (RR (RR (RR (RR Tsc (RR (RR TUd Trd 54) Zhc 30) 94) TYi 95) TQa 80) Tzb 88) 72) TLl 8) 79) 56) TUj 15) ZJm 190) Zmm 176) TVf 214) TDf 208) 170) TYc 46) TMc 41) Tsa 10
    have TSm:= RR (RR (RR TOd Tpd 116) TKd 122) (RR (RR Tef (RR TFl (RR (RR Tdf (RR Tcm Tbe 64) 56) (RR TFl (RR (RR (RR (RR TRd (RR TOd (RR (RR (RR (RR Zeq (RR (RR Zdq (RR Zeq (RR Tsd (RR u101 ZBp 101) 102) 104) 118) (RR Tlg TAc 68) 86) 104) (RR (RR (RR TPc (RR Ztq (RR (RR (RR (RR (RR (RR Tud (RR (RR (RR u51 Zsk 51) u49 49) (RR (RR (RR (RR Zfq (RR Tcb (RR Tsd Tmb 86) 82) 118) ZFh 83) (RR u100 ZEp 100) 104) TCc 102) 19) 103) TAb 88) Zaq 55) (RR (RR TQb (RR u85 ZHb 85) 83) Ttb 95) 87) TNd 59) TXf 179) 206) 170) Tsa 10) TMc 41) 119) TAb 88) TId 89) 122) 108) Tod 116) (RR TFl (RR (RR (RR Txf Tcm 62) Tee 120) ZCl 64) 26) 128) TYc 46) 26) 120) 26) 62) Tde 126) 128
    have TVm:= RR (RR (RR (RR u12 ZTa 12) u44 44) (RR u12 ZJg 12) 4) TOa 16
    have TWm:= RR Taf TTb 20
    have Tao:= RR (RR (RR (RR Tbf (RR (RR (RR (RR (RR (RR (RR TNb TCb 89) TMd 122) Tdc 94) (RR (RR (RR (RR (RR (RR Tuc (RR Txc (RR TNb (RR (RR ZZb u92 92) (RR (RR (RR Thb Tjb 86) Tpb 87) TDb 93) 82) 89) 88) 95) Tdc 94) (RR Txc (RR Tuc (RR (RR (RR Thb (RR (RR (RR (RR TMb TVa 82) TDb 89) (RR u85 Zub 85) 86) (RR (RR TMb Tga 82) TDb 89) 66) 93) Tpb 87) (RR (RR (RR (RR Zue (RR (RR TMb Tjb 82) TJd 89) 125) (RR u85 ZTh 85) 118) Zwi 94) TMd 122) 86) 95) 88) 74) Tdc 94) TKd 122) (RR (RR (RR TOg (RR TVa Tui 66) 82) TLd 122) (RR (RR (RR (RR (RR Zxe (RR Zwe (RR u121 ZYd 121) 125) 122) (RR Zve (RR (RR TMb (RR TNb (RR (RR TVa Tmb 86) Tga 66) 74) 82) TJd 89) 125) 118) TMd 122) (RR (RR (RR (RR Tva (RR (RR TSb Tpa 75) TZa 83) 73) Tfb 87) (RR (RR (RR Tva ZYa 78) (RR u65 Zqa 65) 73) (RR u65 Zxg 65) 66) 67) ZYa 78) 110) Tui 66) 86) 80) 74) TCb 89) Tdc 94) Tde 128) 90) TSm 84) (RR (RR Taf (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR Zte (RR Zue (RR (RR (RR TPc (RR TKb (RR Zgf (RR ZXe ZOe 214) 213) 154) 170) Zhc 30) Zpd 46) 94) 110) (RR (RR Thd (RR Zlf (RR Zkf (RR (RR (RR TKb (RR TPc (RR (RR Zve Zhc 94) Zpd 110) 46) 30) TVf 170) TPg 154) 214) 216) 178) ZGd 54) 118) TTa 18) (RR (RR (RR (RR (RR (RR (RR (RR TZe (RR TQb (RR TRb (RR (RR TQb (RR TRb (RR TZa Tia 67) 75) 83) (RR (RR (RR TYe (RR (RR (RR TPc (RR TEa (RR ZRe TDf 208) 140) 170) TNa 16) TZc 46) 14) (RR (RR (RR (RR (RR u96 ZFc 96) (RR u85 ZEb 85) 88) Tqb 95) TPa 80) (RR u96 Zrc 96) 94) 78) ZPa 11) 87) 75) 83) 79) TYi 95) (RR (RR (RR (RR TEa (RR ZOl (RR (RR TRc TMc 41) Tmf 171) 206) 140) TLa 16) Txa 11) Tdd 47) 15) TNd 59) TJd 89) TMc 41) Tsa 10) TWm 28) 125) TMc 41) TKd 122) Tde 128) Tsa 10) TWm 28) TSm 84) 20) TSm 84) 26) (RR (RR (RR TOd Tde 128) TKd 122) ZAd 116) 52
    have Tro:= RR (RR Teb TAb 88) Tod 116
    have Txo:= RR Tef TYc 62
    have Tyo:= RR Txo Tao 126
    have Tzo:= RR Tef Tao 126
    have TJo:= RR (RR Tfd (RR TSd Tof 190) 176) (RR Tnj TDd 41) 61
    have TUo:= RR (RR (RR Zfq (RR Zeq (RR (RR Thb Ttb 87) Tnb 86) 119) 118) TUb 93) (RR u96 ZDi 96) 88
    have Top:= RR (RR (RR (RR TCf (RR Twc (RR Txc (RR (RR TUo (RR (RR (RR (RR Tdb TAb 88) Tod 116) (RR Tro (RR (RR Thb (RR u85 ZUh 85) 86) Tqb 87) 82) 83) TAc 68) 104) TUb 93) 94) 95) 108) TAb 88) Tee 128) Tnd 116
    have Tfq:= RR (RR Tbf (RR Tdf (RR (RR (RR Txc (RR Twc (RR (RR Tzh Tbc 86) TXb 93) 95) 94) (RR (RR Tuc (RR Txc (RR (RR (RR Thb Tyb 86) Tlc 87) Tjc 93) 88) 95) (RR Tth Tvb 87) 94) 88) Tee 128) 120) 90) (RR Tdf (RR Tuj (RR (RR (RR (RR (RR (RR Tuj (RR (RR (RR (RR (RR (RR Twc (RR Txc (RR (RR TUo (RR (RR (RR TAh (RR (RR (RR Tef (RR (RR (RR (RR (RR ZAn (RR (RR (RR (RR u48 ZTp 48) u44 44) (RR Zmm (RR (RR Zqm (RR (RR (RR Tjg (RR THb TFd 25) 41) Tra 10) TPg 154) 216) TDf 170) 208) 176) TYc 46) 14) (RR TYi (RR (RR (RR TEa (RR ZRe (RR ZOl (RR (RR (RR THb (RR (RR TRc TFd 41) (RR u57 Zgq 57) 59) 25) Tmf 171) (RR ZVe ZMe 207) 154) 206) 208) 140) Txa 11) Tsa 10) 15) 43) (RR TZe (RR Tcf Tdd 43) 15) 47) (RR (RR ZSm (RR Zun (RR u12 Zgp 12) 14) 8) (RR (RR Zzq (RR u12 Zfp 12) 8) (RR u12 Zep 12) 14) 15) 16) Tmc 79) 62) (RR u96 Zqc 96) 126) Tec 78) 86) (RR u100 ZGp 100) 72) ZZc 40) 104) Zhc 30) 94) 95) Tnd 116) TWm 28) Top 84) Tee 128) TVc 107) 108) (RR (RR (RR Thb Tvb 87) Tyb 86) (RR (RR Tuc (RR (RR Tef (RR (RR Tcf (RR (RR TVe (RR Tdf (RR u96 ZLb 96) 120) 72) (RR Taf (RR TTj (RR Zhf (RR TVm Tmg 140) 216) 170) 20) 8) 43) Tsa 10) 62) (RR u96 Zlc 96) 126) 94) Tjc 95) 93) 88) TWm 28) Top 84) Tee 128) TVc 107) 108) 120) 26
    have Ter:= RR (RR Tbf (RR (RR (RR TOd TLd 122) Tnd 116) Tee 128) 90) (RR Tfq (RR (RR (RR Tfq (RR (RR (RR (RR Ttj (RR TOd (RR (RR (RR Tef (RR (RR Tcf (RR (RR (RR (RR (RR TEa (RR ZRe (RR (RR TPc TYc 46) TDf 170) 208) 140) (RR (RR (RR TRb TYi 95) ZPa 75) Txa 15) 11) TMc 41) Zab 16) Tsa 10) 43) TWm 28) 62) TId 89) TVc 107) 122) 108) Tee 128) Tnd 116) (RR Thh Tnd 116) 126) 80) (RR (RR (RR (RR (RR Tef (RR TCf (RR (RR (RR Tcf (RR (RR TTj (RR Zhf (RR (RR (RR TYj (RR (RR Zeq (RR Tud (RR (RR Tsd (RR (RR (RR (RR (RR u96 ZDc 96) u92 92) (RR Tro (RR TYi (RR (RR (RR (RR u12 ZSa 12) u44 44) Txa 11) ZFg 4) 15) 68) 95) (RR (RR (RR TYj Tmb 118) Tjb 88) Tfb 87) 82) Tnb 94) 86) TCc 102) 103) 119) (RR (RR (RR (RR Tsd Tlg 86) Znv 119) TAc 68) (RR u100 ZFp 100) 102) 104) 118) (RR (RR (RR (RR Tcb (RR (RR Zoy u81 81) u114 114) 82) (RR Tdb (RR Tcb (RR u65 Zly 65) 82) 68) 66) TYa 83) Tfb 86) 87) Tmg 140) 216) 170) Tsa 10) 43) Zmi 90) TAb 88) 108) 62) (RR Thh Tod 116) 126) Tnd 116) (RR TCf TVc 108) 107) Tee 128) 84) Zab 16) 80) 26
    have Tfr:= RR Tdf Ter 120
    have Thr:= RR Tef Tbe 62
    have Txr:= RR Tzo (RR TTj Tsa 10) 62
    have TAr:= RR Taf Tzb 84
    have TBr:= RR Taf Tpd 84
    have TFr:= RR Taf Tdb 84
    have TZr:= RR Txo TEj 126
    have TPs:= RR Tcf (RR (RR (RR Tdf (RR (RR (RR (RR (RR (RR (RR Taf (RR TQd Tpd 116) 84) (RR (RR (RR Taf TCf 84) TVc 108) (RR (RR Tef (RR (RR (RR (RR (RR (RR (RR (RR (RR TPc (RR TSd TDd 61) 41) ZGm 190) Ztq 170) (RR TZe (RR (RR (RR TJo (RR (RR (RR (RR ZGj u123 123) (RR u121 Ztv 121) 105) (RR (RR (RR (RR Tca Tzc 67) (RR (RR (RR u51 Ztk 51) u49 49) (RR (RR (RR (RR TQb TId 89) (RR TFr (RR u96 ZFi 96) 88) 95) ZFh 83) (RR Taf (RR u100 Zmy 100) 84) 68) 19) 66) ZMc 35) (RR (RR (RR ZHj u123 123) Tya 75) (RR u121 ZAj 121) 105) 73) 99) Zak 111) 47) TLa 16) TXf 179) 15) 206) (RR (RR (RR TSd TSg 190) (RR u57 ZZk 57) 41) (RR u57 ZYk 57) 61) 59) TXi 79) Trd 54) Tld 52) Tsa 10) 62) TId 89) 128) 122) TVc 108) TBr 116) Thr 64) TEj 126) TZr 46) 56) (RR (RR Tfr (RR (RR (RR (RR (RR Tef Tzf 126) TVc 108) (RR (RR (RR (RR (RR TPc (RR (RR (RR (RR ZSb u58 58) TTa 18) (RR ZWe (RR (RR Thd Zjf 178) ZNe 211) 212) 154) TFd 25) 41) (RR Zff (RR (RR Thd TTa 18) (RR Zjf ZNe 211) 178) 212) 170) TTa 18) Trd 54) Tsa 10) 62) TTb 28) (RR u51 Zxk 51) 52) 56) TZr 46) 20) (RR Ter Zwg 56) 120) 107
    have TQs:= RR TPs Tzo 43
    have Tit:= RR TYe (RR (RR TQs (RR TPs (RR Tfr (RR (RR (RR (RR (RR (RR (RR (RR Tjg (RR Tgd TEf 176) 170) TZc 46) TMc 41) (RR (RR (RR (RR (RR (RR Trg ZKm 190) Zhf 170) (RR ZXa (RR ZTe ZPe 215) 142) 216) Tad 46) (RR (RR (RR (RR ZTb u58 58) (RR (RR (RR TTd TSg 190) TFd 41) TEd 61) 25) Txg 154) (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR u37 ZTc 37) u33 33) u53 53) u5 5) Zjm 165) THc 38) (RR u48 Zsj 48) 39) (RR (RR (RR (RR ZCa u5 5) (RR Znq ZLl 203) 134) (RR u21 Zkp 21) 22) (RR u1 Zwa 1) 2) 204) THc 38) TIc 8) 18) 6) (RR (RR (RR Tnj (RR u42 (RR u48 ZRj 48) 42) 46) (RR u48 ZPp 48) 47) (RR u57 Zyx 57) 41) 45) 40) Tra 10) Zic 30) Tad 46) Tbe 64) 56) 43) 62) TNa 16) 14
    have TZt:= RR Tfr (RR TPs (RR TQs (RR Tit (RR (RR (RR TPs (RR TQs (RR (RR Tit (RR (RR Txr (RR (RR (RR (RR (RR (RR (RR (RR TVe (RR (RR (RR (RR (RR Tsc TRa 80) TAr 88) (RR TFr (RR (RR (RR Thb Tec 86) (RR u96 Zkc 96) 93) (RR Taf TYa 84) 87) 83) 94) (RR Taf (RR u100 Zny 100) 84) 68) TAr 88) 72) TYi 95) TBr 116) TLl 8) Zmm 176) TDf 208) (RR Tzo (RR (RR (RR (RR (RR (RR Tfd (RR TRc (RR Zuq (RR Zlm ZNl 206) 205) 171) 176) TLa 16) Tdd 47) Txa 11) TMc 41) TYc 46) 62) 15) TYc 46) 170) TNd 59) 78) Tbe 64) 62) 43) (RR (RR (RR Txr (RR (RR (RR (RR (RR (RR (RR TTd (RR THb (RR ZIm (RR (RR (RR TPc Zkm 170) ZMl 209) TFd 41) 210) 25) 190) Txg 154) (RR (RR THb Txg 154) TEd 25) 61) TYc 46) Tsa 10) (RR (RR (RR (RR (RR (RR (RR (RR Tsc (RR TZe (RR TVe (RR (RR (RR Tsc (RR (RR Thb Tub 87) Txb 86) 88) TQa 80) (RR (RR (RR (RR (RR (RR TRb (RR Thb TEb 93) 89) Twf 95) (RR TQb (RR TGh Tza 67) 83) 75) TEb 89) Txb 86) Tub 87) 93) 72) 79) 88) TYi 95) (RR (RR ZSm TPa 79) TRa 72) 80) TUj 15) Zmm 176) Zhc 94) (RR TVm (RR TLl (RR ZPl (RR Znm ZMl 210) 209) 176) 140) 8) TDf 208) 30) TYc 46) 170) Tsa 10) TTb 28) 20) Tbe 64) 78) 62) 43) 56
    have Tbu:= RR (RR Tbf TLd 90) TZt 26
    have Tcu:= RR TCk TZt 26
    have Tiu:= RR (RR Tbf (RR (RR TNb (RR (RR ZYb u92 92) (RR (RR (RR (RR Thd Tld 52) (RR TUd (RR Zsm (RR ZIm ZMl 210) 209) 190) 178) Zob 18) Zhc 30) 82) 94) Trd 54) 90) TZt 26
    have Txu:= RR (RR (RR (RR (RR (RR Tiu (RR (RR (RR (RR Tef TTj 62) Tao 126) (RR (RR Thd (RR TPc (RR Zjf (RR Zff ZNe 212) 211) 170) 178) (RR (RR (RR (RR (RR (RR Tbf Tpi 90) TZt 26) (RR TUd Zhc 30) 94) ZJm 190) Zob 82) TVf 214) 18) 170) ZIa 10) 74) Tld 52) Tbu 122) Tcu 89) TMc 41) Trd 54
    exact Cert003456.empty f (RR Tfr (RR (RR (RR (RR (RR Tfr (RR Tcf (RR (RR Tcf Tzo 43) (RR (RR Txu Tbe 64) Tyo 46) 62) 43) 56) (RR (RR (RR (RR Tbf (RR TQd TLd 122) 90) TBr 116) TZt 26) TVc 108) 107) (RR Tfr (RR Tcf (RR (RR (RR (RR (RR Tbf (RR (RR TPd TLd 122) TVc 108) 90) TZt 26) (RR (RR TZe (RR (RR Txf (RR (RR (RR (RR Tiu (RR (RR (RR TJo (RR (RR (RR (RR Tca (RR (RR (RR (RR (RR TSb Tya 75) TFb 89) (RR TRb (RR TGh Tqb 87) 95) 83) Tya 75) TFb 89) 73) (RR (RR (RR Tbf Tui 90) TZt 26) (RR (RR (RR (RR (RR (RR Tbf Tth 90) TZt 26) (RR (RR (RR (RR TUd (RR Tgd Tof 176) 190) (RR (RR (RR (RR TQb TAh 95) TCk 89) TZt 26) (RR (RR (RR (RR TVe ZSg 72) TIc 8) ZZc 104) (RR u85 ZGb 85) 71) 83) 40) (RR u96 ZHi 96) 80) (RR u96 ZGi 96) 88) 87) (RR (RR Tbf Tbc 90) TZt 26) 86) Zhc 30) (RR u65 ZBg 65) 70) 94) 66) (RR (RR (RR ZJj u123 123) (RR u91 Zhh 91) 75) Tzc 99) 67) Zak 111) 47) TVc 108) ZIa 10) 74) Trd 54) TLa 16) Txo 46) 62) ZCl 64) 15) TEj 126) 128) TXi 79) Tcu 89) 107) 56) 20) Tbu 122) (RR (RR Tzo (RR (RR Txu Tyo 46) Thr 64) 62) Tao 126) 43) 56)
  · intro h12 h20 h43 h63 h92 h106 h107 h112 h114 h122 h124
    have u12:= posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
    have u20:= posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
    have u43:= negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
    have u63:= negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
    have u92:= negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
    have u106:= negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
    have u107:= negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
    have u112:= posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
    have u114:= negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
    have u122:= negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
    have u124:= posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
    have u1:= Zaa
    have u65:= Zba
    have u76:= (RR u12 Zky 12)
    have u84:= (RR u20 Zda 20)
    have u21:= Zea
    have u85:= Zfa
    have u37:= Zha
    have u101:= Zia
    have u48:= (RR u112 ZBu 112)
    have u57:= Zja
    have u121:= Zka
    have u5:= Zla
    have u69:= Zma
    have u17:= (RR (RR ZRn u43 43) u107 107)
    have u81:= (RR (RR ZSn u43 43) u107 107)
    have u33:= (RR (RR Zlo u43 43) u107 107)
    have u97:= (RR (RR Zmo u43 43) u107 107)
    have u42:= (RR (RR (RR Zvy u106 106) u43 43) u107 107)
    have u50:= (RR (RR (RR ZBo u43 43) u107 107) u114 114)
    have u53:= (RR (RR ZDo u43 43) u107 107)
    have u117:= (RR (RR ZEo u43 43) u107 107)
    have u127:= (RR (RR (RR ZGo u43 43) u107 107) u63 63)
    have u58:= (RR u42 (RR u50 (RR u57 Zfe 57) 50) 42)
    have u123:= (RR u127 (RR u121 (RR u124 ZKx 124) 121) 127)
    have u128:= (RR u112 (RR u124 (RR u127 Zwy 127) 124) 112)
    have u116:= (RR (RR (RR (RR (RR u124 Zle 124) u123 123) u122 122) u128 128) u92 92)
    have u108:= (RR (RR (RR (RR (RR u124 Zme 124) u123 123) u122 122) u128 128) u92 92)
    have u44:= (RR u108 ZKj 108)
    have u100:= (RR u124 (RR u112 (RR u108 Zxy 108) 112) 124)
    have u52:= (RR u116 ZAd 116)
    have u36:= (RR (RR (RR ZPw u100 100) u43 43) u107 107)
    have u4:= (RR u36 (RR u20 (RR u12 Zca 12) 20) 36)
    have u34:= (RR u50 (RR u42 (RR u36 ZLc 36) 42) 50)
    have Taa:= RR (RR (RR (RR u1 Zna 1) u5 5) u17 17) u33 33
    have Tga:= RR u65 Zxa 65
    have Tha:= RR u1 ZWq 1
    have Tia:= RR u1 ZSw 1
    have Tja:= RR u1 ZDg 1
    have Tka:= RR u65 ZAa 65
    have Toa:= RR u65 ZHa 65
    have Tqa:= RR u42 (RR u12 ZWg 12) 42
    have Tra:= RR u42 (RR u12 ZLa 12) 42
    have Tsa:= RR u42 (RR u12 ZMa 12) 42
    have Tta:= RR u42 (RR u12 ZNa 12) 42
    have Tza:= RR u12 ZBy 12
    have TBa:= RR (RR Zjh u76 76) u107 107
    have TFa:= RR (RR (RR u12 Zlh 12) u4 4) u44 44
    have TGa:= RR (RR (RR u12 Zmh 12) u4 4) u44 44
    have THa:= RR (RR (RR u12 ZTa 12) u4 4) u44 44
    have TIa:= RR ZDy u5 5
    have TMa:= RR u12 Zep 12
    have TNa:= RR u12 ZEy 12
    have TPa:= RR u12 ZFy 12
    have TQa:= RR u12 ZGy 12
    have TUa:= RR u112 Zes 112
    have TWa:= RR u50 (RR u20 ZDh 20) 50
    have TXa:= RR u50 (RR u20 Zpb 20) 50
    have TYa:= RR u50 (RR u20 Zgs 20) 50
    have TZa:= RR (RR (RR Zqb u81 81) u84 84) u114 114
    have Tcb:= RR u20 ZIy 20
    have Tdb:= RR u20 ZJy 20
    have Tfb:= RR (RR (RR u20 ZKy 20) u4 4) u52 52
    have Thb:= RR (RR (RR u20 ZMh 20) u4 4) u52 52
    have Tib:= RR (RR (RR u20 ZNh 20) u4 4) u52 52
    have Tjb:= RR (RR (RR (RR u21 ZOh 21) u17 17) u5 5) u53 53
    have Tlb:= RR (RR (RR (RR u85 Zxb 85) u81 81) u69 69) u117 117
    have Tob:= RR u85 Zzb 85
    have Tqb:= RR u85 ZUh 85
    have Tsb:= RR u85 ZAb 85
    have Ttb:= RR u85 ZEb 85
    have Twb:= RR u85 ZHb 85
    have TBb:= RR u20 ZNy 20
    have TCb:= RR u20 ZOy 20
    have TDb:= RR u20 ZPy 20
    have TKb:= RR u57 ZRy 57
    have TLb:= RR u121 ZMb 121
    have TMb:= RR u121 ZNb 121
    have TOb:= RR ZSb u58 58
    have TPb:= RR (RR ZWb u92 92) u122 122
    have TQb:= RR (RR ZXb u92 92) u122 122
    have TRb:= RR (RR ZYb u92 92) u122 122
    have TSb:= RR (RR ZZb u92 92) u122 122
    have TZb:= RR (RR Zbc u92 92) u123 123
    have Tdc:= RR u12 (RR u20 ZYy 20) 12
    have Tec:= RR u12 (RR u20 Zfc 20) 12
    have Tfc:= RR u12 (RR u20 ZZy 20) 12
    have TFc:= RR u127 ZBc 127
    have TIc:= RR (RR ZDc u92 92) u128 128
    have TJc:= RR (RR ZEc u92 92) u128 128
    have TKc:= RR (RR ZGc u92 92) u128 128
    have TLc:= RR (RR ZHc u92 92) u128 128
    have TMc:= RR u36 ZNc 36
    have TNc:= RR u36 ZOc 36
    have TOc:= RR (RR Zfz u33 33) u43 43
    have TQc:= RR (RR (RR (RR (RR u36 ZRc 36) u34 34) u44 44) u52 52) u4 4
    have TRc:= RR (RR (RR (RR (RR u36 ZSc 36) u34 34) u44 44) u52 52) u4 4
    have TSc:= RR u37 Zst 37
    have TTc:= RR u37 Ztt 37
    have TUc:= RR (RR (RR (RR u37 ZTc 37) u33 33) u53 53) u5 5
    have TWc:= RR u37 ZAt 37
    have TYc:= RR u37 Zkj 37
    have Tfd:= RR ZPt u48 48
    have Tgd:= RR u57 (RR u42 Zdd 42) 57
    have Thd:= RR u57 (RR u42 Zed 42) 57
    have Tid:= RR (RR (RR (RR u42 Zgd 42) u44 44) u34 34) u58 58
    have Tjd:= RR (RR (RR (RR u42 Zjd 42) u44 44) u34 34) u58 58
    have Tkd:= RR (RR (RR (RR u42 Zld 42) u44 44) u34 34) u58 58
    have Tmd:= RR u42 ZSj 42
    have Tod:= RR u42 ZWj 42
    have Tqd:= RR u42 Zsd 42
    have Ttd:= RR u108 (RR u112 ZKu 112) 108
    have Tud:= RR u57 (RR u50 Zxd 50) 57
    have Tvd:= RR (RR (RR (RR u50 Zyd 50) u52 52) u58 58) u34 34
    have Twd:= RR (RR (RR (RR u50 Zzd 50) u52 52) u58 58) u34 34
    have TBd:= RR Ztk u52 52
    have TCd:= RR u124 (RR u116 Zjz 116) 124
    have TDd:= RR (RR (RR (RR u116 ZDd 116) u114 114) u100 100) u84 84
    have TFd:= RR u50 ZHk 50
    have TGd:= RR u50 Zcv 50
    have TRd:= RR u57 ZZk 57
    have TTd:= RR u57 ZVd 57
    have TUd:= RR u57 ZWd 57
    have TWd:= RR u121 Zbe 121
    have TXd:= RR u57 Zkz 57
    have Tae:= RR u121 (RR u127 Zne 127) 121
    have Tde:= RR (RR Zue u128 128) u122 122
    have Tee:= RR (RR Zve u128 128) u122 122
    have Tge:= RR (RR (RR u127 Zze 127) u128 128) u123 123
    have Ttf:= RR (RR ZXm u43 43) u107 107
    have Tuf:= RR (RR ZAn u43 43) u107 107
    have Tvf:= RR (RR ZKn u43 43) u107 107
    have Twf:= RR (RR ZZn u43 43) u107 107
    have Txf:= RR (RR Zho u43 43) u107 107
    have Tyf:= RR (RR Zsz u43 43) u107 107
    have Tzf:= RR (RR ZCo u43 43) u107 107
    have TAf:= RR (RR Ztz u43 43) u107 107
    have TBf:= RR (RR ZFo u43 43) u107 107
    have TCf:= RR (RR (RR Zcc u92 92) u123 123) TLb 89
    have TEf:= RR (RR Tlb (RR u127 Zyc 127) 87) (RR u127 Zuc 127) 93
    have TFf:= RR Zif ZMe 207
    have THf:= RR (RR Tlb ZAi 87) Zzi 93
    have TLf:= RR Zef ZMe 207
    have TOf:= RR (RR TUc Zhm 165) ZHl 195
    have TXf:= RR Zgf ZOe 213
    have TYf:= RR Ztm ZNl 205
    have TZf:= RR Tjb ZVl 149
    have Tag:= RR (RR Tee ZSs 94) (RR u112 Zsu 112) 110
    have Tgg:= RR TUc (RR Taa (RR Zcf (RR ZKe ZLe 197) 198) 129) 165
    have Thg:= RR TRb TLb 89
    have Tlg:= RR Tvd TTd 49
    have Tsg:= RR ZSe ZPe 215
    have Tvg:= RR (RR Taa ZKe 129) ZLe 197
    have Tzg:= RR THa (RR ZRe (RR (RR Tkd Zef 170) ZMe 207) 208) 140
    have TAg:= RR TPb TLb 89
    have TBg:= RR Zrq ZPe 215
    have TCg:= RR Zpz ZPe 215
    have TGg:= RR ZYe ZPe 215
    have TLg:= RR (RR Tlb Zrx 93) Zsx 86
    have TPg:= RR Zaf ZNe 211
    have TQg:= RR ZSl ZNe 211
    have TRg:= RR ZQl TQg 212
    have TWg:= RR ZWy (RR ZSy (RR u57 Zgq 57) 25) 59
    have TXg:= RR (RR Tlb Zjc 93) Zmc 86
    have Tfh:= RR (RR (RR TQb (RR TPb (RR TLc (RR (RR TZa Tob 86) Zbh 66) 88) 82) 74) Znc 94) TUa 80
    have TZi:= RR Zjf ZNe 211
    have Tgj:= RR TJc (RR TLc (RR THf Zhi 86) 88) 95
    have Tzj:= RR Twd Tud 49
    have TDj:= RR Taa (RR ZKl ZLl 203) 129
    have TMj:= RR (RR (RR (RR Tlb (RR (RR (RR Tge (RR TZb Twb 83) 119) TFc 95) Tae 125) 87) Zvi 93) Zwi 86) TLb 89
    have TNj:= RR TRb (RR TQb Tqb 94) 82
    have Tdk:= RR (RR Twf (RR (RR (RR Txf Tdc 27) (RR (RR (RR Txf (RR (RR (RR Txf (RR (RR Twf Tec 26) (RR (RR (RR (RR Zdc u92 92) u123 123) (RR TZb (RR Tyf (RR (RR (RR (RR TQb (RR TAg (RR (RR (RR (RR (RR ZOa u76 76) u106 106) Tfh 78) Toa 73) Tga 66) 82) 74) TXg 94) TLb 89) Zvc 87) 96) 95) 75) TLb 89) 90) 91) Tdc 27) (RR (RR Twf (RR Tyf (RR (RR (RR (RR TCf (RR (RR (RR (RR Tlb (RR TAg (RR TQb (RR (RR (RR (RR (RR (RR Tfb (RR TLc (RR Tuf (RR ZSl (RR (RR (RR (RR (RR TBf (RR Tkd Tqd 46) 62) Zff 170) (RR (RR Zxe u128 128) u122 122) 126) ZNe 212) Ttd 110) 211) 14) 80) 148) Tfh 78) ZIa 10) Tob 88) Zob 18) Tsb 118) 74) 82) 86) TXg 94) Ztc 93) (RR u85 ZFb 85) 87) 95) (RR (RR (RR (RR (RR (RR (RR Tvf (RR TBa (RR (RR (RR (RR TRb (RR (RR (RR Zap u76 76) u107 107) (RR u121 Zli 121) 73) 89) Thg 91) (RR TQb (RR (RR (RR Tfb (RR Tuf (RR ZSl (RR (RR (RR (RR (RR (RR (RR u12 ZSa 12) u4 4) u44 44) ZQl 140) ZNe 212) Tra 10) TMa 16) 211) 14) 148) Znc 78) Zob 18) 94) 82) Toa 74) 73) 15) ZPa 11) (RR (RR TKc (RR TJc (RR TXg Ttb 87) 94) 88) (RR u112 Zds 112) 80) 79) Zsp 95) Tka 67) ZFh 19) TLb 89) 75) ZFh 19) TLb 89) 96) 90) Tec 26) 83) 91) Tdc 27) (RR (RR Tyf (RR (RR (RR (RR TIc TXg 94) (RR (RR TZb (RR (RR (RR TKc (RR (RR (RR (RR u127 ZBe 127) u128 128) u123 123) (RR u108 (RR u112 Zhz 112) 108) 111) 80) Ttb 88) Twb 119) 83) Zvc 95) 87) (RR u127 Zxc 127) 95) TLb 89) 96) Zci 88) 24) 91) Tfc 32) 90) Tec 26
    have Tfk:= RR (RR TLc ZKb 88) Zmc 94
    have Tpk:= RR TUc Zjm 165
    have TAk:= RR (RR Tgg Tgd 45) Thd 9
    have TCk:= RR (RR TQb (RR (RR (RR (RR TPb TZa 82) TMb 89) (RR u85 Zub 85) 86) (RR (RR TPb Tga 82) TMb 89) 66) 74) TMb 89
    have TGk:= RR (RR (RR Zsk u52 52) Tud 49) Tdb 19
    have TPk:= RR Twd TYa 18
    have TSk:= RR Tvd Tud 49
    have TUk:= RR Tib TYa 18
    have Tdl:= RR (RR (RR (RR u20 Zsb 20) u4 4) u52 52) (RR ZUe TFf 208) 148
    have Tgl:= RR (RR (RR Twd Tdl 178) Tdb 19) Tud 49
    have Twl:= RR (RR Tlb ZJb 87) ZKb 86
    have TMl:= RR Tvd TGd 54
    have Tfm:= RR Tag Tae 125
    have TBm:= RR Thb Tfc 28
    have TCm:= RR (RR Tid Tgd 41) Tmd 46
    have TDm:= RR (RR Tib TBb 24) TWa 18
    have TVm:= RR (RR TDj Tsa 2) Tqa 9
    have Tan:= RR (RR TZf Zcz 23) Zbz 29
    have Tin:= RR (RR (RR Tjb ZTl 149) (RR Tvg Tcb 3) 198) (RR u20 ZHy 20) 23
    have Ton:= RR (RR (RR (RR (RR TOb (RR ZWe (RR Twd TZi 178) 212) 154) (RR (RR Twd (RR Tjd (RR Zjf (RR Zff ZNe 212) 211) 170) 178) (RR u57 ZXd 57) 41) 25) TXa 18) (RR Tjd TTd 41) 49) Tta 10
    have Trn:= RR (RR (RR (RR Taa ZTv 129) ZJl 201) Tsa 2) Tqa 9
    have Ttn:= RR (RR TQc (RR TBd (RR Zgm (RR Zwm ZOe 214) 213) 179) 164) Tud 49
    have TDn:= RR (RR (RR (RR Tjd Tlg 41) TFd 54) TLf 170) TFf 178
    have TTn:= RR (RR (RR (RR Ton Tec 28) (RR Zhf (RR Zff (RR (RR (RR TOb (RR (RR Twd TXa 18) TUd 49) 25) TZi 178) TGg 154) 212) 216) 170) TXa 18) Tta 10
    have TXn:= RR (RR (RR Tyf (RR (RR (RR TJc TEf 95) Tfk 86) (RR (RR TXg (RR (RR TKc TEf 95) ZJb 88) 87) Tfk 86) 94) 96) TPa 32) Zab 80
    have Tso:= RR Thb (RR TRc (RR (RR (RR ZPd u128 128) Zci 88) ZZc 104) 40) 24
    have TTo:= RR (RR Zrm (RR Zkf (RR (RR (RR (RR TRc (RR Tkd (RR Tjd (RR (RR (RR (RR TAk (RR TQc TNc 35) 3) (RR (RR (RR (RR (RR (RR u36 ZQc 36) u34 34) u44 44) u52 52) TMc 35) (RR (RR (RR Zrk u52 52) TYc 35) (RR u37 Zmj 37) 55) 40) 39) TRd 59) (RR u37 Zvt 37) 38) 41) 46) 40) TXf 170) (RR Zgm ZOe 213) 164) TYf 179) 214) 206) Tud 49
    have TWo:= RR Tkd (RR Tjd (RR TAk TWc 38) 41) 46
    have TSq:= RR (RR (RR (RR (RR (RR (RR (RR (RR (RR ZWk u52 52) (RR TBm (RR (RR ZUk u52 52) (RR TFa (RR (RR TQc (RR (RR (RR (RR (RR (RR TOc (RR Tjd (RR Zcm (RR (RR TOf (RR (RR (RR (RR Zpl u58 58) Tmd 46) (RR u57 Zjl 57) 61) ZJm 190) 45) TXf 214) 196) 170) 163) TAk 41) Ziz 51) Tha 3) (RR u36 Zwx 36) 39) (RR u36 Zxx 36) 38) 35) TUk 2) 11) 55) 19) 40) ZBm 184) ZZe 164) ZUe 148) ZRe 140) TDb 24) Zlz 64) TFd 54) TDn 208
    have Tds:= RR (RR (RR Twf (RR (RR TBf Tfm 126) (RR (RR (RR Twf (RR (RR Tyf (RR (RR (RR (RR TLc (RR (RR (RR Ttf (RR TAf (RR (RR (RR TRc (RR u36 Zvj 36) 40) ZZe 164) TDn 208) 56) 8) Twl 120) (RR (RR TLc (RR (RR Tlb Zgi 87) Zhi 86) 88) Zeb 80) 72) 88) TCk 93) Znc 94) TUa 80) 96) (RR (RR (RR TAf (RR (RR Tzf (RR (RR (RR (RR (RR TAf (RR (RR Tzf (RR (RR TRc (RR TQc (RR (RR (RR TQc (RR TRc (RR (RR Tzj (RR (RR (RR TDd (RR (RR Twf (RR (RR (RR Txf (RR Thg (RR TAg (RR (RR (RR TBf (RR (RR Tuf (RR TLg (RR (RR (RR (RR (RR (RR (RR (RR u65 Zva 65) u69 69) u81 81) u97 97) (RR (RR TCf (RR TZb Tka 83) 75) TLb 89) 67) TFc 95) Zah 73) Zbh 66) 87) 78) (RR (RR Tzg TXn 16) Tqd 46) 14) 62) ZIa 10) (RR (RR (RR (RR (RR TAg (RR TZa (RR (RR TAg (RR TQb Tga 74) 82) TLb 89) 66) 82) TMj 94) (RR Tde (RR TAg Tsb 82) 118) 86) TMj 94) Tae 125) 126) 94) 74) 91) (RR (RR (RR TDd (RR (RR Twf (RR (RR (RR (RR (RR (RR (RR (RR (RR Ttn (RR Twf (RR Tgl (RR (RR (RR (RR (RR (RR Tgl (RR (RR (RR (RR TRb (RR Tge (RR (RR ZTy Zxi 31) Zii 25) 95) 89) (RR TRb TWd 89) 125) (RR Znz (RR Zoz (RR (RR (RR (RR (RR TSk (RR Tso ZGd 118) 54) TQg 148) TPg 164) Tdb 19) TFf 178) 212) 208) 155) Zob 82) 18) Tdb 19) TXd 59) (RR (RR (RR (RR TSk (RR (RR TWo (RR Zhf (RR Zff (RR (RR Tso TPg 164) TBg 148) 212) 216) 170) ZGd 118) 54) TTo 178) ZIa 10) TYa 2) 74) TMc 39) TNc 3) 18) 90) 35) (RR (RR (RR Ton (RR Zhf (RR (RR (RR (RR TOb (RR u57 ZQy 57) 25) (RR u20 ZXy 20) 28) Tta 10) TGg 154) 216) 170) TXa 18) Tdc 28) 26) Tdb 19) TXd 59) (RR (RR Ttn (RR (RR (RR Tuf (RR (RR (RR TGk TXd 59) (RR (RR Zum (RR TSb (RR (RR (RR (RR TSk TWo 54) ZIa 10) TFf 178) TLf 170) 74) 208) TLg 94) 179) TNc 3) 78) (RR u127 ZKd 127) 87) Zaq 55) 35) (RR (RR (RR (RR (RR Ttn (RR (RR (RR Tgl (RR (RR (RR (RR (RR THa (RR Tzg (RR ZRe (RR (RR (RR (RR (RR (RR Twd (RR TSk (RR (RR (RR (RR (RR Zev u53 53) ZEw 182) (RR (RR TUc Zbf 165) ZJe 193) 194) (RR u21 ZLy 21) 22) (RR (RR (RR (RR Tid (RR Tvd TWc 54) 46) Tud 49) TLf 170) TFf 178) 38) 54) 18) TFf 178) TAk 41) (RR u42 Zlu 42) 45) (RR u42 Zgz 42) 38) Tqd 62) 208) 46) 140) TXn 16) TYa 2) TMc 39) TNc 3) 18) Tra 10) Tdc 28) 35) Zwg 56) Tud 49) Tdb 19) TXd 59) 14) 119) TXd 59) Tdb 19) Zob 82) TYa 2) 90) TXa 26) 120) ZTu 115) Tdk 28) 27) Zob 82) 90) TXa 26) 120) ZTu 115) Tdk 28) 18) TYc 39) 40) 35) (RR Zlf (RR Zkf (RR TTo (RR (RR (RR Tkd (RR (RR (RR (RR (RR (RR ZQq u4 4) u34 34) Zmz 130) ZPe 215) (RR (RR Tpk (RR (RR TUk (RR (RR (RR (RR Zyy u5 5) (RR Znq ZLl 203) 134) (RR u21 Zss 21) 22) (RR (RR (RR THa (RR Tib TRg 148) 140) TQa 16) TCb 24) 8) 24) TBg 148) 204) Tod 38) 6) TCm 45) 46) TYa 18) TXf 170) 2) 214) 216) 178) TYc 39) 35) 40) Zcp 14) 51) TCd 115) 120) TSq 56) Tdk 28) (RR ZSx (RR ZZe (RR Zem (RR (RR (RR (RR (RR (RR THa (RR TFa (RR Tjd (RR (RR (RR (RR (RR (RR (RR (RR ZAr u43 43) (RR Zbw (RR (RR Taa Zlq 129) ZIl 199) 200) 139) (RR TAk (RR (RR (RR (RR TGk (RR TBd (RR u37 ZHt 37) 35) 55) Tud 49) TXd 59) Tdb 19) 39) 27) (RR (RR TBd Tia 35) Tha 19) 3) Thd 9) TRd 59) TNa 15) TPk 2) 41) 11) 16) TYf 179) (RR (RR (RR (RR (RR (RR Tid Tlg 41) Zif 178) Zef 170) ZMe 207) TGd 54) Tod 46) 38) TFf 178) TLf 170) Tsg 140) 206) 208) 216) 164) Tud 49) 51) TCd 115) 120) TSq 56) Tdk 28) 32) 90) TTn 26) Tdk 28) 62) 90) TTn 26) Tdk 28
    have Tvs:= RR TBf (RR (RR (RR Twf (RR (RR (RR Tuf (RR Tyf (RR (RR THa (RR Tzg (RR (RR ZRe (RR (RR (RR (RR Zte u128 128) u122 122) (RR (RR (RR Tjd (RR Tlg ZGd 54) 41) TFf 178) TLf 170) 118) Zpd 110) 208) Tae 125) 46) 140) TPa 16) 32) 14) (RR (RR (RR (RR Tde (RR Tee (RR (RR (RR (RR (RR ZNk u117 117) u114 114) (RR TLc (RR u85 ZTh 85) 88) 86) Ttd 80) (RR u101 ZXc 101) 102) 110) 118) (RR (RR (RR (RR TIc Twl 88) TCk 93) (RR TEf (RR (RR (RR Tde Tae 125) ZId 118) Zwi 94) 86) 95) Zoc 94) 120) Tae 125) Zoc 94) 96) Tds 78) 90) TTn 26) Tdk 28) 126
    have Tws:= RR Tuf Tds 78
    have TRs:= RR (RR (RR Twf (RR Tvs (RR (RR Tyf (RR (RR Tuf (RR (RR Tzg (RR (RR (RR Tvf (RR Ttf (RR (RR (RR Tgj Zdb 80) (RR (RR (RR Tgj (RR (RR TXg (RR (RR (RR (RR Zbi ZQg 71) Zgi 88) THf 95) (RR (RR TXg (RR (RR TKc Ttb 88) THf 95) 87) Zmc 86) 83) 87) Zmc 86) 94) Zdb 80) (RR (RR TKc (RR TJc (RR TXg Zgi 87) 94) 88) (RR TXg (RR u85 ZIb 85) 87) 95) 119) 94) Zdb 80) 72) 79) TMa 15) (RR u12 Zgp 12) 8) 16) Tqd 46) 14) Tds 78) 96) (RR Tvs (RR (RR Tkd (RR Tws Tqd 14) 46) (RR (RR Zhf (RR (RR THa (RR Tws TPa 14) 16) Tsg 140) 216) Tdk 28) 170) 62) 32) 62) 90) TTn 26) Tdk 28
    have TXs:= RR Tyf (RR (RR Tuf (RR (RR Twf (RR (RR (RR TSb (RR (RR (RR Zqh (RR TSb (RR TLc (RR TJc (RR (RR (RR Tlb Tob 86) (RR u85 ZZh 85) 87) (RR u85 ZOs 85) 93) 95) 88) 82) 77) TUa 80) (RR (RR TZa (RR u85 ZVh 85) 86) (RR u65 ZCg 65) 66) 70) 82) Znc 94) ZIa 74) 90) Tta 26) 78) Tra 14) 96
    have Tmt:= RR (RR Thg (RR (RR (RR TCf (RR (RR (RR Tlb (RR u127 ZAc 127) 93) TFc 87) TNj 86) 95) TLb 89) (RR TQb (RR (RR TRb (RR TQb (RR TZa Tqb 86) 94) 82) (RR (RR (RR TLg (RR (RR (RR TBa (RR u65 Zxg 65) 67) (RR u65 Zyg 65) 73) (RR (RR (RR TZb (RR Tzf (RR (RR Tzj Tdl 178) ZFh 19) 51) 83) (RR (RR TZb Zks 83) ZCi 95) 115) (RR (RR Tlb ZBi 93) ZCi 87) 95) 79) 87) Zob 18) TNj 86) 66) 94) 75) 82) TLb 89
    have Tot:= RR (RR TBm Tin 19) (RR (RR TZf TBb 22) (RR u20 ZMy 20) 23) 24
    have Tpt:= RR (RR Tid (RR TRc (RR Zef (RR ZZe ZMe 208) 207) 164) 170) Tfd 40
    have Tzu:= RR Txf Tmt 91
    have Tpv:= RR (RR (RR Twf (RR (RR TBf (RR TRs (RR (RR Tuf Tfm 78) Tra 14) 10) 126) (RR TRs (RR (RR (RR (RR (RR (RR Twf (RR (RR (RR Tuf (RR (RR (RR Tuf (RR (RR (RR (RR (RR (RR (RR (RR Twf (RR (RR (RR (RR Tuf (RR (RR (RR (RR Twf (RR Tzu (RR (RR (RR (RR (RR (RR (RR (RR (RR Tot (RR (RR (RR (RR (RR ZMs Zow 157) ZPe 215) (RR (RR TBm (RR Zez (RR (RR (RR Tzf (RR TAf TCd 120) 115) Zlz 56) Tdb 51) 64) 19) (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR TGa (RR (RR (RR TIa (RR u1 Zzy 1) 9) (RR (RR (RR (RR Tpt Tgd 41) Tmd 46) TSc 38) TTc 39) 45) (RR u12 ZAy 12) 15) 11) (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR (RR ZUy (RR TWg (RR (RR (RR Tin (RR TDm (RR (RR ZUe (RR (RR Twd Zif 178) ZMe 207) 208) TWa 18) 148) 22) TKb 29) TUd 49) 19) 25) (RR TIa (RR (RR (RR (RR Tpt Tmd 46) TSc 38) TTc 39) TRd 41) 45) 59) TNa 15) (RR u12 ZCy 12) 11) Tfc 28) Tra 14) Zrz 168) TVm 204) Zdw 141) Tvg 198) Tqa 9) Tsa 2) TDb 56) TCb 8) 16) TCb 8) TDb 56) TCg 155) Tsg 140) Tra 14) Zrz 168) TVm 204) Zdw 141) Tvg 198) Tqa 9) Tsa 2) Tan 31) TDm 22) TBg 148) Tfc 28) Trn 202) 24) 13) TKb 25) (RR u57 Zkl 57) 61) 29) Tan 31) (RR Zqz ZPe 215) 160) TDm 22) TBg 148) Tfc 28) Tqa 9) Tsa 2) Trn 202) 27) 90) TTn 26) Tfc 28) ZIa 74) 78) Tra 14) (RR (RR Tzu Tot 27) Zaz 29) 30) Trn 202) 90) TTn 26) TDm 22) TBg 148) Tfc 28) ZIa 74) Tqa 9) Tsa 2) 78) Tra 14) (RR (RR Txf (RR (RR (RR (RR TGa Tza 11) Tdc 28) (RR (RR TWg (RR Thb Zdz 24) 31) Tcb 19) 16) Tza 11) 27) Tmt 91) 3) 78) Tra 14) ZIa 74) 90) TTn 26) Tfc 28) TCg 155) Tsg 140) TBg 148) 10) 62) 90) TTn 26) Tfc 28
    have Twv:= RR TBf (RR TRs (RR (RR (RR (RR Twf (RR Tuf (RR Tag (RR (RR TQb ZSs 94) TWd 89) 125) 78) 90) Tra 14) Tta 26) ZIa 74) 10) 126
    have TLv:= RR Twv (RR (RR (RR TXs (RR (RR (RR (RR (RR TRc (RR TQc (RR (RR (RR (RR (RR (RR Tpk (RR Tid Tmd 46) 45) TDj 204) (RR Tid Tod 46) 38) (RR (RR (RR TAk TPk 2) TMl 38) TTd 49) 41) Tia 3) TYc 39) 35) 40) Zlf 178) Zhf 170) ZSx 164) Tpv 216) 32) Tsa 2) Tqa 9) 62
    have TOv:= RR (RR (RR (RR (RR Tgg Tqa 9) Tsa 2) TMl 38) TNc 3) Tud 49
    have TPv:= RR (RR TOc Ztw 163) TVm 204
    exact Cert003456.empty f (RR Twv (RR TRs (RR TXs (RR (RR (RR (RR (RR (RR (RR TRc (RR TQc (RR (RR (RR (RR TPv (RR (RR (RR (RR (RR (RR Tvd (RR (RR Tfd (RR (RR (RR Thb (RR TGa TRg 140) 148) TCb 24) TQa 16) 8) TFd 56) 54) (RR TRs (RR TXs (RR (RR (RR TQc (RR TRc (RR (RR Twv (RR (RR (RR (RR (RR TPv (RR (RR Tzf (RR (RR (RR Tuf (RR (RR (RR (RR Twf (RR (RR (RR (RR Txf (RR ZVy (RR (RR Zoz (RR (RR TAf (RR Thb TDb 24) 56) TQg 148) 212) TCd 120) 155) 27) Tmt 91) (RR u57 Zqv 57) 59) TUd 25) 90) (RR TTn Tec 28) 26) ZIa 74) TLv 11) 78) Tra 14) Tfc 28) 115) Tja 19) 3) TOv 51) TCm 45) Zhf 170) Zlf 178) 62) TYc 39) 40) 35) ZSx 164) Tpv 216) 32) 10) 49) Zvw 168) TOf 196) (RR TMl (RR (RR Tid TTd 41) Tod 46) 49) 38) Tja 19) 3) TOv 51) TYc 39) TCm 45) 35) 40) Zlf 178) Zhf 170) ZSx 164) Tpv 216) Tfc 28) TLv 11) 32) 10) 62)
