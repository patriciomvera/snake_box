import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Zaa:= m.pinC 0 1 (by decide)
  have Zba:= m.pinC 5 0 (by decide)
  have Zca:= m.pinC 5 1 (by decide)
  have Zda:= m.pinC 6 0 (by decide)
  have Zea:= m.pinC 6 1 (by decide)
  have Zfa:= m.sepC 31 (by decide)
  have Zga:= m.sepC 47 (by decide)
  have Zha:= m.pinC 56 0 (by decide)
  have Zia:= m.pinC 56 1 (by decide)
  have Zja:= m.upC 56 0 [57,60] (by decide)
  have Zka:= m.upC 56 0 [57,40] (by decide)
  have Zla:= m.sepC 57 (by decide)
  have Zma:= m.upC 63 1 [62,47,31] (by decide)
  have Zna:= m.unitC 4 0 (by decide)
  have Zoa:= m.unitC 4 1 (by decide)
  have Zpa:= m.upC 48 1 [49,50,56] (by decide)
  have Zqa:= m.upC 0 1 [2,8] (by decide)
  have Zra:= m.upC 0 1 [2,16] (by decide)
  have Zsa:= m.upC 0 1 [2,32] (by decide)
  have Zta:= m.lowC 0 1 [1,2,4,8,16,32] (by decide)
  have Zua:= m.upC 1 1 [0,3,5] (by decide)
  have Zva:= m.upC 1 1 [0,5,17] (by decide)
  have Zwa:= m.upC 1 1 [0,5,33] (by decide)
  have Zxa:= m.upC 2 1 [3,0,6] (by decide)
  have Zya:= m.upC 2 1 [0,6,18] (by decide)
  have Zza:= m.upC 3 0 [11,19,35] (by decide)
  have ZAa:= m.lowC 3 1 [2,1,7,19,35] (by decide)
  have ZBa:= m.lowC 5 1 [4,7,1,13,21,37] (by decide)
  have ZCa:= m.lowC 6 0 [7,4,2,14,22,38] (by decide)
  have ZDa:= m.lowC 6 1 [7,4,2,14,22,38] (by decide)
  have ZEa:= m.upC 7 0 [6,5,15] (by decide)
  have ZFa:= m.upC 7 1 [6,5,3] (by decide)
  have ZGa:= m.upC 7 1 [6,5,23] (by decide)
  have ZHa:= m.upC 9 1 [11,25,41] (by decide)
  have ZIa:= m.upC 10 0 [11,14,42] (by decide)
  have ZJa:= m.upC 10 0 [11,26,42] (by decide)
  have ZKa:= m.lowC 11 0 [10,9,3,27,43] (by decide)
  have ZLa:= m.lowC 11 0 [10,15,3,27,43] (by decide)
  have ZMa:= m.lowC 11 1 [9,15,3,27,43] (by decide)
  have ZNa:= m.upC 13 0 [15,9,5] (by decide)
  have ZOa:= m.upC 14 0 [15,10,6] (by decide)
  have ZPa:= m.upC 14 0 [15,6,30] (by decide)
  have ZQa:= m.lowC 15 0 [14,13,7,31,47] (by decide)
  have ZRa:= m.upC 15 1 [14,31,47] (by decide)
  have ZSa:= m.upC 15 1 [11,31,47] (by decide)
  have ZTa:= m.sepC 18 (by decide)
  have ZUa:= m.upC 18 0 [19,22,26] (by decide)
  have ZVa:= m.upC 18 1 [22,26,50] (by decide)
  have ZWa:= m.upC 20 0 [22,28,52] (by decide)
  have ZXa:= m.upC 21 1 [23,17,5] (by decide)
  have ZYa:= m.upC 22 0 [18,30,6] (by decide)
  have ZZa:= m.lowC 22 0 [23,20,18,30,54] (by decide)
  have Zab:= m.upC 22 1 [23,18,6] (by decide)
  have Zbb:= m.upC 23 0 [22,19,55] (by decide)
  have Zcb:= m.lowC 23 1 [22,21,19,7,55] (by decide)
  have Zdb:= m.upC 24 1 [25,26,56] (by decide)
  have Zeb:= m.lowC 25 1 [24,27,29,17,57] (by decide)
  have Zfb:= m.lowC 26 0 [27,24,30,10,58] (by decide)
  have Zgb:= m.lowC 26 0 [27,24,18,10,58] (by decide)
  have Zhb:= m.lowC 26 1 [27,24,30,18,58] (by decide)
  have Zib:= m.upC 27 0 [26,19,11] (by decide)
  have Zjb:= m.upC 27 1 [26,25,31] (by decide)
  have Zkb:= m.upC 27 1 [25,31,11] (by decide)
  have Zlb:= m.upC 29 1 [31,25,21] (by decide)
  have Zmb:= m.upC 29 1 [31,21,61] (by decide)
  have Znb:= m.upC 29 1 [31,13,61] (by decide)
  have Zob:= m.upC 30 0 [28,26,22] (by decide)
  have Zpb:= m.upC 30 1 [31,26,62] (by decide)
  have Zqb:= m.lowC 31 1 [30,29,27,23,63] (by decide)
  have Zrb:= m.lowC 31 1 [30,27,23,15,63] (by decide)
  have Zsb:= m.sepC 34 (by decide)
  have Ztb:= m.upC 34 0 [35,38,42] (by decide)
  have Zub:= m.upC 38 0 [34,46,6] (by decide)
  have Zvb:= m.lowC 38 0 [39,36,34,46,54] (by decide)
  have Zwb:= m.upC 39 0 [38,35,55] (by decide)
  have Zxb:= m.lowC 42 0 [43,40,46,58,10] (by decide)
  have Zyb:= m.lowC 42 0 [43,40,34,58,10] (by decide)
  have Zzb:= m.upC 43 0 [42,35,11] (by decide)
  have ZAb:= m.upC 43 1 [41,47,59] (by decide)
  have ZBb:= m.upC 43 1 [41,47,11] (by decide)
  have ZCb:= m.upC 45 1 [47,41,61] (by decide)
  have ZDb:= m.upC 45 1 [47,37,61] (by decide)
  have ZEb:= m.upC 45 1 [47,61,13] (by decide)
  have ZFb:= m.upC 46 0 [44,42,38] (by decide)
  have ZGb:= m.upC 46 0 [44,42,14] (by decide)
  have ZHb:= m.upC 46 1 [47,38,62] (by decide)
  have ZIb:= m.lowC 49 1 [48,51,57,33,17] (by decide)
  have ZJb:= m.lowC 50 1 [48,54,58,34,18] (by decide)
  have ZKb:= m.upC 51 1 [50,49,59] (by decide)
  have ZLb:= m.lowC 52 0 [53,54,48,60,36] (by decide)
  have ZMb:= m.upC 53 1 [49,61,37] (by decide)
  have ZNb:= m.upC 53 1 [49,61,21] (by decide)
  have ZOb:= m.sepC 54 (by decide)
  have ZPb:= m.upC 54 0 [55,52,38] (by decide)
  have ZQb:= m.upC 54 0 [55,52,22] (by decide)
  have ZRb:= m.upC 54 1 [50,62,38] (by decide)
  have ZSb:= m.upC 57 0 [56,61,25] (by decide)
  have ZTb:= m.lowC 59 1 [58,57,63,51,43] (by decide)
  have ZUb:= m.upC 60 1 [61,62,56] (by decide)
  have ZVb:= m.lowC 61 1 [60,63,57,53,45] (by decide)
  have ZWb:= m.lowC 61 1 [60,63,57,53,29] (by decide)
  have ZXb:= m.lowC 61 1 [60,63,57,45,29] (by decide)
  have ZYb:= m.lowC 62 1 [63,58,54,46,30] (by decide)
  have ZZb:= m.conC 0 (by decide)
  have Zac:= m.conC 3 (by decide)
  have Zbc:= m.conC 8 (by decide)
  have Zcc:= m.conC 10 (by decide)
  have Zdc:= m.conC 6 (by decide)
  have Zec:= m.bitC 6 0 (by decide)
  have Zfc:= m.bitC 6 3 (by decide)
  have Zgc:= m.bitC 11 0 (by decide)
  have Zhc:= m.bitC 15 0 (by decide)
  have Zic:= m.bitC 15 3 (by decide)
  have Zjc:= m.bitC 22 2 (by decide)
  have Zkc:= m.bitC 26 0 (by decide)
  have Zlc:= m.bitC 26 2 (by decide)
  have Zmc:= m.bitC 26 4 (by decide)
  have Znc:= m.bitC 38 2 (by decide)
  have Zoc:= m.bitC 42 0 (by decide)
  have Zpc:= m.bitC 42 2 (by decide)
  have Zqc:= m.bitC 42 4 (by decide)
  have Zrc:= m.bitC 52 0 (by decide)
  have Zsc:= m.pairC 1 1 59 0 (by decide)
  have Ztc:= m.pairC 2 0 59 0 (by decide)
  have Zuc:= m.pairC 7 0 59 0 (by decide)
  have Zvc:= m.pairC 7 1 59 0 (by decide)
  have Zwc:= m.pairC 11 0 59 0 (by decide)
  have Zxc:= m.pairC 25 0 59 0 (by decide)
  have Zyc:= m.pairC 26 0 59 0 (by decide)
  have Zzc:= m.pairC 35 0 59 0 (by decide)
  have ZAc:= m.pairC 59 0 61 0 (by decide)
  have ZBc:= m.upC 33 1 [37,41,49] (by decide)
  have ZCc:= m.upC 45 1 [47,41,37] (by decide)
  have ZDc:= m.upC 56 1 [57,40] (by decide)
  have ZEc:= m.upC 56 1 [48,40] (by decide)
  have ZFc:= m.upC 56 1 [40,24] (by decide)
  have ZGc:= m.lowC 49 1 [48,53,57,33,17] (by decide)
  have ZHc:= m.sepC 9 (by decide)
  have ZIc:= m.lowC 16 1 [17,18,20,24,48] (by decide)
  have ZJc:= m.sepC 20 (by decide)
  have ZKc:= m.lowC 25 1 [24,27,17,9,57] (by decide)
  have ZLc:= m.lowC 27 1 [26,31,19,11,59] (by decide)
  have ZMc:= m.lowC 41 1 [43,45,33,57,9] (by decide)
  have ZNc:= m.lowC 52 0 [53,48,60,36,20] (by decide)
  have ZOc:= m.conC 7 (by decide)
  have ZPc:= m.bitC 11 1 (by decide)
  have ZQc:= m.bitC 52 1 (by decide)
  have ZRc:= m.pinC 0 0 (by decide)
  have ZSc:= m.sepC 26 (by decide)
  have ZTc:= m.sepC 41 (by decide)
  have ZUc:= m.sepC 44 (by decide)
  have ZVc:= m.upC 45 0 [44,41,61] (by decide)
  have ZWc:= m.upC 46 1 [47,42,62] (by decide)
  have ZXc:= m.upC 58 1 [56,62,50] (by decide)
  have ZYc:= m.upC 60 0 [61,56,52] (by decide)
  have ZZc:= m.sepC 61 (by decide)
  have Zad:= m.upC 40 0 [41,44,56] (by decide)
  have Zbd:= m.lowC 56 1 [57,58,60,48,40,24] (by decide)
  have Zcd:= m.upC 60 1 [62,56,28] (by decide)
  have Zdd:= m.lowC 0 0 [1,2,4,8,16,32] (by decide)
  have Zed:= m.upC 0 1 [1,8] (by decide)
  have Zfd:= m.upC 0 1 [1,16] (by decide)
  have Zgd:= m.upC 0 1 [1,32] (by decide)
  have Zhd:= m.upC 0 1 [8,16] (by decide)
  have Zid:= m.upC 2 1 [0,6,10] (by decide)
  have Zjd:= m.upC 2 1 [0,6,34] (by decide)
  have Zkd:= m.lowC 5 0 [4,7,1,13,21,37] (by decide)
  have Zld:= m.upC 5 1 [1,13] (by decide)
  have Zmd:= m.upC 5 1 [1,37] (by decide)
  have Znd:= m.upC 7 1 [6,5,15] (by decide)
  have Zod:= m.upC 7 1 [6,5,39] (by decide)
  have Zpd:= m.upC 9 0 [8,11,41] (by decide)
  have Zqd:= m.upC 9 0 [11,13,41] (by decide)
  have Zrd:= m.upC 9 0 [11,25,41] (by decide)
  have Zsd:= m.lowC 10 1 [11,8,14,2,26] (by decide)
  have Ztd:= m.upC 13 1 [9,5,29] (by decide)
  have Zud:= m.sepC 14 (by decide)
  have Zvd:= m.sepC 17 (by decide)
  have Zwd:= m.upC 17 1 [19,25,49] (by decide)
  have Zxd:= m.lowC 18 1 [19,16,22,26,2] (by decide)
  have Zyd:= m.lowC 19 0 [17,23,27,3,51] (by decide)
  have Zzd:= m.upC 20 0 [21,28,52] (by decide)
  have ZAd:= m.sepC 21 (by decide)
  have ZBd:= m.upC 21 1 [29,5,53] (by decide)
  have ZCd:= m.upC 23 0 [21,19,55] (by decide)
  have ZDd:= m.upC 24 0 [25,26,56] (by decide)
  have ZEd:= m.lowC 25 0 [24,27,29,9,57] (by decide)
  have ZFd:= m.lowC 25 1 [24,29,17,9,57] (by decide)
  have ZGd:= m.upC 27 0 [26,25,11] (by decide)
  have ZHd:= m.upC 27 1 [25,31,19] (by decide)
  have ZId:= m.upC 27 1 [31,11,59] (by decide)
  have ZJd:= m.upC 28 0 [29,20,12] (by decide)
  have ZKd:= m.sepC 29 (by decide)
  have ZLd:= m.upC 29 0 [28,25,61] (by decide)
  have ZMd:= m.upC 29 0 [28,21,61] (by decide)
  have ZNd:= m.upC 29 0 [28,13,61] (by decide)
  have ZOd:= m.upC 29 1 [31,25,13] (by decide)
  have ZPd:= m.upC 30 1 [31,22,62] (by decide)
  have ZQd:= m.upC 30 1 [31,14,62] (by decide)
  have ZRd:= m.upC 31 1 [30,27,15] (by decide)
  have ZSd:= m.lowC 31 1 [30,29,23,15,63] (by decide)
  have ZTd:= m.sepC 33 (by decide)
  have ZUd:= m.upC 33 0 [32,35,41] (by decide)
  have ZVd:= m.upC 33 0 [35,37,41] (by decide)
  have ZWd:= m.upC 33 0 [35,41,49] (by decide)
  have ZXd:= m.upC 34 1 [35,42,50] (by decide)
  have ZYd:= m.upC 34 1 [38,42,50] (by decide)
  have ZZd:= m.upC 36 0 [37,44,52] (by decide)
  have Zae:= m.upC 36 0 [38,44,52] (by decide)
  have Zbe:= m.upC 37 1 [39,45,5] (by decide)
  have Zce:= m.upC 37 1 [39,53,5] (by decide)
  have Zde:= m.upC 37 1 [33,53,5] (by decide)
  have Zee:= m.upC 37 1 [45,53,5] (by decide)
  have Zfe:= m.upC 38 1 [39,34,6] (by decide)
  have Zge:= m.lowC 39 1 [38,37,35,55,7] (by decide)
  have Zhe:= m.lowC 41 0 [40,43,45,33,57] (by decide)
  have Zie:= m.lowC 41 0 [40,43,45,57,9] (by decide)
  have Zje:= m.lowC 42 1 [43,40,46,34,58] (by decide)
  have Zke:= m.lowC 42 1 [40,46,34,58,10] (by decide)
  have Zle:= m.sepC 43 (by decide)
  have Zme:= m.upC 43 0 [41,35,11] (by decide)
  have Zne:= m.upC 43 1 [42,47,35] (by decide)
  have Zoe:= m.upC 43 1 [42,47,59] (by decide)
  have Zpe:= m.upC 43 1 [42,47,11] (by decide)
  have Zqe:= m.upC 43 1 [42,35,59] (by decide)
  have Zre:= m.upC 43 1 [42,35,11] (by decide)
  have Zse:= m.upC 43 1 [42,59,11] (by decide)
  have Zte:= m.lowC 44 0 [45,40,36,60,12] (by decide)
  have Zue:= m.lowC 45 1 [44,41,37,61,13] (by decide)
  have Zve:= m.upC 47 1 [45,43,39] (by decide)
  have Zwe:= m.lowC 47 1 [46,45,43,63,15] (by decide)
  have Zxe:= m.lowC 47 1 [46,45,39,63,15] (by decide)
  have Zye:= m.lowC 47 1 [46,43,39,63,15] (by decide)
  have Zze:= m.upC 48 0 [49,52,56] (by decide)
  have ZAe:= m.upC 48 0 [52,56,16] (by decide)
  have ZBe:= m.lowC 49 0 [48,51,53,57,33] (by decide)
  have ZCe:= m.lowC 49 1 [48,51,53,57,17] (by decide)
  have ZDe:= m.upC 50 1 [51,54,34] (by decide)
  have ZEe:= m.lowC 50 1 [51,48,54,58,34] (by decide)
  have ZFe:= m.upC 51 0 [49,55,35] (by decide)
  have ZGe:= m.upC 51 0 [55,35,19] (by decide)
  have ZHe:= m.upC 51 1 [50,49,35] (by decide)
  have ZIe:= m.upC 51 1 [50,49,19] (by decide)
  have ZJe:= m.upC 51 1 [50,59,35] (by decide)
  have ZKe:= m.lowC 52 0 [53,54,48,60,20] (by decide)
  have ZLe:= m.lowC 52 0 [53,54,60,36,20] (by decide)
  have ZMe:= m.upC 53 0 [52,55,49] (by decide)
  have ZNe:= m.upC 53 0 [52,55,61] (by decide)
  have ZOe:= m.lowC 53 1 [52,55,61,37,21] (by decide)
  have ZPe:= m.upC 54 1 [50,62,22] (by decide)
  have ZQe:= m.lowC 59 1 [58,57,63,43,27] (by decide)
  have ZRe:= m.lowC 61 0 [60,57,53,45,29] (by decide)
  have ZSe:= m.bitC 0 0 (by decide)
  have ZTe:= m.conC 1 (by decide)
  have ZUe:= m.conC 9 (by decide)
  have ZVe:= m.bitC 5 0 (by decide)
  have ZWe:= m.bitC 5 1 (by decide)
  have ZXe:= m.bitC 6 1 (by decide)
  have ZYe:= m.bitC 19 2 (by decide)
  have ZZe:= m.bitC 25 2 (by decide)
  have Zaf:= m.bitC 41 2 (by decide)
  have Zbf:= m.bitC 41 3 (by decide)
  have Zcf:= m.bitC 44 2 (by decide)
  have Zdf:= m.bitC 49 3 (by decide)
  have Zef:= m.bitC 52 2 (by decide)
  have Zff:= m.bitC 52 3 (by decide)
  have Zgf:= m.bitC 61 2 (by decide)
  have Zhf:= m.bitC 61 3 (by decide)
  have Zif:= m.pairC 1 1 2 1 (by decide)
  have Zjf:= m.pairC 1 1 7 1 (by decide)
  have Zkf:= m.pairC 2 1 59 0 (by decide)
  have Zlf:= m.pairC 11 0 28 0 (by decide)
  have Zmf:= m.pairC 19 0 59 0 (by decide)
  have Znf:= m.pairC 28 0 35 0 (by decide)
  have Zof:= m.pairC 28 0 49 0 (by decide)
  have Zpf:= m.pairC 28 0 55 0 (by decide)
  have Zqf:= m.pairC 28 0 59 0 (by decide)
  have Zrf:= m.pairC 49 0 59 0 (by decide)
  have Zsf:= m.pairC 55 0 59 0 (by decide)
  have Ztf:= m.sepC 45 (by decide)
  have Zuf:= m.upC 45 0 [44,47,61] (by decide)
  have Zvf:= m.upC 45 0 [44,37,61] (by decide)
  have Zwf:= m.upC 45 0 [44,61,13] (by decide)
  have Zxf:= m.sepC 50 (by decide)
  have Zyf:= m.upC 60 0 [61,56,44] (by decide)
  have Zzf:= m.upC 0 1 [8,32] (by decide)
  have ZAf:= m.upC 0 1 [16,32] (by decide)
  have ZBf:= m.upC 1 0 [0,5,9] (by decide)
  have ZCf:= m.upC 1 0 [0,5,17] (by decide)
  have ZDf:= m.upC 1 1 [0,5,9] (by decide)
  have ZEf:= m.upC 2 0 [0,6,18] (by decide)
  have ZFf:= m.lowC 3 1 [2,1,7,11,35] (by decide)
  have ZGf:= m.upC 5 1 [13,21] (by decide)
  have ZHf:= m.upC 5 1 [13,37] (by decide)
  have ZIf:= m.upC 5 1 [21,37] (by decide)
  have ZJf:= m.upC 6 1 [2,14] (by decide)
  have ZKf:= m.upC 6 1 [2,22] (by decide)
  have ZLf:= m.upC 6 1 [2,38] (by decide)
  have ZMf:= m.upC 6 1 [14,22] (by decide)
  have ZNf:= m.upC 6 1 [14,38] (by decide)
  have ZOf:= m.upC 6 1 [22,38] (by decide)
  have ZPf:= m.lowC 8 0 [9,10,12,24,40] (by decide)
  have ZQf:= m.upC 8 1 [9,10,0] (by decide)
  have ZRf:= m.upC 9 0 [8,11,25] (by decide)
  have ZSf:= m.upC 9 1 [8,11,41] (by decide)
  have ZTf:= m.upC 9 1 [8,25,41] (by decide)
  have ZUf:= m.upC 9 1 [13,25,41] (by decide)
  have ZVf:= m.lowC 9 1 [8,11,13,1,41] (by decide)
  have ZWf:= m.upC 10 0 [11,8,42] (by decide)
  have ZXf:= m.upC 10 1 [11,14,26] (by decide)
  have ZYf:= m.lowC 10 1 [11,8,14,2,42] (by decide)
  have ZZf:= m.lowC 10 1 [8,14,2,26,42] (by decide)
  have Zag:= m.lowC 11 1 [10,9,15,27,43] (by decide)
  have Zbg:= m.lowC 11 1 [10,15,3,27,43] (by decide)
  have Zcg:= m.upC 12 0 [14,28,44] (by decide)
  have Zdg:= m.upC 12 0 [8,28,44] (by decide)
  have Zeg:= m.lowC 14 0 [15,12,10,30,46] (by decide)
  have Zfg:= m.upC 14 1 [15,10,6] (by decide)
  have Zgg:= m.upC 14 1 [15,6,30] (by decide)
  have Zhg:= m.upC 14 1 [10,6,30] (by decide)
  have Zig:= m.upC 14 1 [6,30,46] (by decide)
  have Zjg:= m.sepC 15 (by decide)
  have Zkg:= m.upC 15 0 [14,11,31] (by decide)
  have Zlg:= m.upC 15 1 [14,11,47] (by decide)
  have Zmg:= m.lowC 15 1 [14,13,11,7,31] (by decide)
  have Zng:= m.upC 16 0 [17,18,0] (by decide)
  have Zog:= m.upC 16 1 [17,18,0] (by decide)
  have Zpg:= m.upC 17 0 [16,19,25] (by decide)
  have Zqg:= m.upC 17 0 [16,25,49] (by decide)
  have Zrg:= m.upC 17 0 [19,21,25] (by decide)
  have Zsg:= m.upC 17 0 [19,21,49] (by decide)
  have Ztg:= m.upC 17 0 [19,25,49] (by decide)
  have Zug:= m.upC 17 0 [21,25,49] (by decide)
  have Zvg:= m.lowC 17 0 [16,21,25,1,49] (by decide)
  have Zwg:= m.upC 17 1 [16,19,25] (by decide)
  have Zxg:= m.upC 17 1 [19,21,25] (by decide)
  have Zyg:= m.upC 17 1 [19,21,49] (by decide)
  have Zzg:= m.lowC 17 1 [16,19,21,25,1] (by decide)
  have ZAg:= m.lowC 17 1 [16,19,21,1,49] (by decide)
  have ZBg:= m.lowC 18 0 [16,22,26,2,50] (by decide)
  have ZCg:= m.upC 18 1 [19,16,50] (by decide)
  have ZDg:= m.upC 18 1 [19,26,50] (by decide)
  have ZEg:= m.upC 18 1 [16,22,50] (by decide)
  have ZFg:= m.upC 18 1 [16,26,50] (by decide)
  have ZGg:= m.sepC 19 (by decide)
  have ZHg:= m.lowC 19 0 [18,17,27,3,51] (by decide)
  have ZIg:= m.lowC 19 0 [18,23,27,3,51] (by decide)
  have ZJg:= m.upC 19 1 [18,17,51] (by decide)
  have ZKg:= m.lowC 19 1 [18,17,23,3,51] (by decide)
  have ZLg:= m.lowC 19 1 [17,23,27,3,51] (by decide)
  have ZMg:= m.upC 20 0 [16,28,52] (by decide)
  have ZNg:= m.upC 21 0 [23,17,5] (by decide)
  have ZOg:= m.lowC 21 0 [20,23,17,29,53] (by decide)
  have ZPg:= m.upC 21 1 [23,29,5] (by decide)
  have ZQg:= m.upC 21 1 [23,5,53] (by decide)
  have ZRg:= m.upC 21 1 [17,29,5] (by decide)
  have ZSg:= m.upC 21 1 [17,5,53] (by decide)
  have ZTg:= m.sepC 22 (by decide)
  have ZUg:= m.upC 22 1 [23,30,6] (by decide)
  have ZVg:= m.upC 22 1 [23,6,54] (by decide)
  have ZWg:= m.upC 22 1 [18,30,6] (by decide)
  have ZXg:= m.upC 22 1 [18,6,54] (by decide)
  have ZYg:= m.upC 22 1 [30,6,54] (by decide)
  have ZZg:= m.sepC 23 (by decide)
  have Zah:= m.upC 23 0 [22,31,55] (by decide)
  have Zbh:= m.upC 23 0 [21,19,31] (by decide)
  have Zch:= m.upC 23 0 [19,31,55] (by decide)
  have Zdh:= m.upC 23 1 [22,19,31] (by decide)
  have Zeh:= m.upC 23 1 [21,19,31] (by decide)
  have Zfh:= m.upC 24 0 [25,28,56] (by decide)
  have Zgh:= m.upC 24 0 [25,8,56] (by decide)
  have Zhh:= m.upC 24 0 [26,28,56] (by decide)
  have Zih:= m.upC 24 1 [25,16,56] (by decide)
  have Zjh:= m.upC 24 1 [25,8,56] (by decide)
  have Zkh:= m.sepC 25 (by decide)
  have Zlh:= m.lowC 25 0 [24,27,29,17,57] (by decide)
  have Zmh:= m.lowC 25 0 [24,29,17,9,57] (by decide)
  have Znh:= m.lowC 25 0 [27,29,17,9,57] (by decide)
  have Zoh:= m.upC 25 1 [24,29,9] (by decide)
  have Zph:= m.upC 25 1 [24,17,9] (by decide)
  have Zqh:= m.lowC 25 1 [24,27,29,17,9] (by decide)
  have Zrh:= m.lowC 25 1 [24,27,29,9,57] (by decide)
  have Zsh:= m.lowC 25 1 [27,29,17,9,57] (by decide)
  have Zth:= m.upC 26 1 [27,30,18] (by decide)
  have Zuh:= m.lowC 26 1 [27,24,30,10,58] (by decide)
  have Zvh:= m.lowC 26 1 [27,24,18,10,58] (by decide)
  have Zwh:= m.lowC 26 1 [27,30,18,10,58] (by decide)
  have Zxh:= m.lowC 26 1 [24,30,18,10,58] (by decide)
  have Zyh:= m.sepC 27 (by decide)
  have Zzh:= m.upC 27 0 [26,25,31] (by decide)
  have ZAh:= m.upC 27 0 [26,25,19] (by decide)
  have ZBh:= m.upC 27 0 [26,31,19] (by decide)
  have ZCh:= m.upC 27 0 [26,31,11] (by decide)
  have ZDh:= m.upC 27 0 [25,31,19] (by decide)
  have ZEh:= m.upC 27 0 [25,31,11] (by decide)
  have ZFh:= m.upC 27 0 [25,19,11] (by decide)
  have ZGh:= m.upC 27 0 [31,19,11] (by decide)
  have ZHh:= m.upC 27 1 [26,25,19] (by decide)
  have ZIh:= m.upC 27 1 [26,25,11] (by decide)
  have ZJh:= m.upC 27 1 [26,25,59] (by decide)
  have ZKh:= m.upC 27 1 [26,31,19] (by decide)
  have ZLh:= m.upC 27 1 [26,31,11] (by decide)
  have ZMh:= m.upC 27 1 [26,31,59] (by decide)
  have ZNh:= m.upC 27 1 [26,19,11] (by decide)
  have ZOh:= m.upC 27 1 [26,19,59] (by decide)
  have ZPh:= m.upC 27 1 [26,11,59] (by decide)
  have ZQh:= m.upC 27 1 [25,31,59] (by decide)
  have ZRh:= m.upC 27 1 [25,19,11] (by decide)
  have ZSh:= m.upC 27 1 [25,19,59] (by decide)
  have ZTh:= m.upC 27 1 [25,11,59] (by decide)
  have ZUh:= m.upC 27 1 [31,19,59] (by decide)
  have ZVh:= m.upC 27 1 [19,11,59] (by decide)
  have ZWh:= m.lowC 27 1 [26,25,31,19,11] (by decide)
  have ZXh:= m.upC 28 0 [29,30,20] (by decide)
  have ZYh:= m.lowC 28 0 [29,30,24,12,60] (by decide)
  have ZZh:= m.upC 29 0 [28,31,25] (by decide)
  have Zai:= m.upC 29 0 [28,31,21] (by decide)
  have Zbi:= m.upC 29 0 [28,31,61] (by decide)
  have Zci:= m.upC 29 0 [28,25,21] (by decide)
  have Zdi:= m.lowC 29 1 [28,31,21,13,61] (by decide)
  have Zei:= m.sepC 30 (by decide)
  have Zfi:= m.upC 30 0 [31,28,26] (by decide)
  have Zgi:= m.upC 30 0 [31,28,22] (by decide)
  have Zhi:= m.upC 30 0 [31,28,14] (by decide)
  have Zii:= m.upC 30 0 [28,26,14] (by decide)
  have Zji:= m.upC 30 1 [31,26,14] (by decide)
  have Zki:= m.upC 30 1 [26,22,62] (by decide)
  have Zli:= m.upC 30 1 [26,14,62] (by decide)
  have Zmi:= m.lowC 30 1 [31,28,26,22,14] (by decide)
  have Zni:= m.lowC 31 0 [30,29,27,23,63] (by decide)
  have Zoi:= m.lowC 31 1 [30,29,27,15,63] (by decide)
  have Zpi:= m.lowC 31 1 [29,27,23,15,63] (by decide)
  have Zqi:= m.lowC 32 0 [33,34,36,40,48] (by decide)
  have Zri:= m.upC 32 1 [33,34,0] (by decide)
  have Zsi:= m.upC 32 1 [33,40,0] (by decide)
  have Zti:= m.upC 33 0 [32,35,49] (by decide)
  have Zui:= m.upC 33 1 [32,41,49] (by decide)
  have Zvi:= m.lowC 33 1 [32,35,37,41,1] (by decide)
  have Zwi:= m.lowC 33 1 [32,35,37,49,1] (by decide)
  have Zxi:= m.upC 34 0 [35,32,42] (by decide)
  have Zyi:= m.lowC 34 1 [35,32,38,42,2] (by decide)
  have Zzi:= m.upC 36 0 [32,44,52] (by decide)
  have ZAi:= m.upC 37 1 [39,33,5] (by decide)
  have ZBi:= m.upC 38 1 [39,54,6] (by decide)
  have ZCi:= m.upC 38 1 [34,46,6] (by decide)
  have ZDi:= m.upC 38 1 [34,54,6] (by decide)
  have ZEi:= m.upC 38 1 [46,54,6] (by decide)
  have ZFi:= m.upC 40 0 [42,44,56] (by decide)
  have ZGi:= m.upC 40 1 [41,32,56] (by decide)
  have ZHi:= m.upC 40 1 [41,56,8] (by decide)
  have ZIi:= m.lowC 41 1 [40,43,45,33,57] (by decide)
  have ZJi:= m.lowC 41 1 [40,43,45,33,9] (by decide)
  have ZKi:= m.lowC 41 1 [40,43,45,57,9] (by decide)
  have ZLi:= m.lowC 41 1 [40,45,33,57,9] (by decide)
  have ZMi:= m.upC 43 1 [41,59,11] (by decide)
  have ZNi:= m.upC 43 1 [47,59,11] (by decide)
  have ZOi:= m.sepC 46 (by decide)
  have ZPi:= m.upC 46 1 [47,62,14] (by decide)
  have ZQi:= m.lowC 47 1 [46,45,43,39,63] (by decide)
  have ZRi:= m.lowC 47 1 [46,45,43,39,15] (by decide)
  have ZSi:= m.lowC 47 1 [45,43,39,63,15] (by decide)
  have ZTi:= m.sepC 48 (by decide)
  have ZUi:= m.upC 48 0 [52,56,32] (by decide)
  have ZVi:= m.upC 48 1 [50,56,16] (by decide)
  have ZWi:= m.sepC 49 (by decide)
  have ZXi:= m.lowC 49 0 [48,51,53,57,17] (by decide)
  have ZYi:= m.lowC 49 0 [51,53,57,33,17] (by decide)
  have ZZi:= m.lowC 49 1 [48,51,53,57,33] (by decide)
  have Zaj:= m.upC 50 1 [51,54,18] (by decide)
  have Zbj:= m.lowC 50 1 [51,48,54,58,18] (by decide)
  have Zcj:= m.lowC 50 1 [51,48,58,34,18] (by decide)
  have Zdj:= m.upC 51 1 [50,59,19] (by decide)
  have Zej:= m.lowC 53 1 [52,55,49,61,37] (by decide)
  have Zfj:= m.lowC 53 1 [52,55,49,61,21] (by decide)
  have Zgj:= m.lowC 53 1 [52,55,49,37,21] (by decide)
  have Zhj:= m.lowC 55 0 [54,53,51,63,23] (by decide)
  have Zij:= m.upC 56 0 [58,48] (by decide)
  have Zjj:= m.upC 56 0 [58,24] (by decide)
  have Zkj:= m.upC 56 0 [48,24] (by decide)
  have Zlj:= m.lowC 56 0 [57,58,60,48,40,24] (by decide)
  have Zmj:= m.upC 56 1 [57,60] (by decide)
  have Znj:= m.upC 56 1 [57,48] (by decide)
  have Zoj:= m.upC 56 1 [57,24] (by decide)
  have Zpj:= m.upC 56 1 [60,48] (by decide)
  have Zqj:= m.upC 56 1 [60,40] (by decide)
  have Zrj:= m.upC 56 1 [60,24] (by decide)
  have Zsj:= m.upC 56 1 [48,24] (by decide)
  have Ztj:= m.upC 57 1 [56,59,49] (by decide)
  have Zuj:= m.upC 57 1 [56,59,41] (by decide)
  have Zvj:= m.upC 57 1 [56,59,25] (by decide)
  have Zwj:= m.upC 57 1 [56,49,41] (by decide)
  have Zxj:= m.upC 57 1 [56,49,25] (by decide)
  have Zyj:= m.upC 57 1 [56,41,25] (by decide)
  have Zzj:= m.upC 58 0 [56,42,26] (by decide)
  have ZAj:= m.upC 59 1 [57,51,43] (by decide)
  have ZBj:= m.upC 59 1 [63,43,27] (by decide)
  have ZCj:= m.upC 59 1 [51,43,27] (by decide)
  have ZDj:= m.lowC 59 1 [58,57,63,51,27] (by decide)
  have ZEj:= m.lowC 59 1 [58,57,51,43,27] (by decide)
  have ZFj:= m.lowC 59 1 [58,63,51,43,27] (by decide)
  have ZGj:= m.lowC 61 0 [60,63,57,53,29] (by decide)
  have ZHj:= m.upC 62 1 [60,54,46] (by decide)
  have ZIj:= m.lowC 62 1 [63,60,58,54,46] (by decide)
  have ZJj:= m.lowC 62 1 [63,60,58,54,30] (by decide)
  have ZKj:= m.lowC 62 1 [63,60,58,46,30] (by decide)
  have ZLj:= m.upC 63 1 [62,59,47] (by decide)
  have ZMj:= m.upC 63 1 [62,59,31] (by decide)
  have ZNj:= m.bitC 0 2 (by decide)
  have ZOj:= m.conC 2 (by decide)
  have ZPj:= m.conC 4 (by decide)
  have ZQj:= m.conC 11 (by decide)
  have ZRj:= m.bitC 5 2 (by decide)
  have ZSj:= m.bitC 5 4 (by decide)
  have ZTj:= m.bitC 8 4 (by decide)
  have ZUj:= m.bitC 11 2 (by decide)
  have ZVj:= m.bitC 11 4 (by decide)
  have ZWj:= m.bitC 14 5 (by decide)
  have ZXj:= m.bitC 17 4 (by decide)
  have ZYj:= m.bitC 18 0 (by decide)
  have ZZj:= m.bitC 19 0 (by decide)
  have Zak:= m.bitC 21 3 (by decide)
  have Zbk:= m.bitC 25 0 (by decide)
  have Zck:= m.bitC 25 1 (by decide)
  have Zdk:= m.bitC 25 3 (by decide)
  have Zek:= m.bitC 25 4 (by decide)
  have Zfk:= m.bitC 25 5 (by decide)
  have Zgk:= m.bitC 26 1 (by decide)
  have Zhk:= m.bitC 26 5 (by decide)
  have Zik:= m.bitC 28 0 (by decide)
  have Zjk:= m.bitC 28 5 (by decide)
  have Zkk:= m.bitC 31 1 (by decide)
  have Zlk:= m.bitC 31 3 (by decide)
  have Zmk:= m.bitC 31 5 (by decide)
  have Znk:= m.bitC 32 2 (by decide)
  have Zok:= m.bitC 42 1 (by decide)
  have Zpk:= m.bitC 49 0 (by decide)
  have Zqk:= m.bitC 49 2 (by decide)
  have Zrk:= m.bitC 49 5 (by decide)
  have Zsk:= m.bitC 55 1 (by decide)
  have Ztk:= m.bitC 55 3 (by decide)
  have Zuk:= m.bitC 56 0 (by decide)
  have Zvk:= m.bitC 56 1 (by decide)
  have Zwk:= m.bitC 56 2 (by decide)
  have Zxk:= m.bitC 56 3 (by decide)
  have Zyk:= m.bitC 56 5 (by decide)
  have Zzk:= m.bitC 61 0 (by decide)
  have ZAk:= m.bitC 61 1 (by decide)
  have ZBk:= m.bitC 61 5 (by decide)
  have ZCk:= m.pairC 1 1 11 0 (by decide)
  have ZDk:= m.pairC 1 0 19 0 (by decide)
  have ZEk:= m.pairC 1 1 19 0 (by decide)
  have ZFk:= m.pairC 1 1 25 0 (by decide)
  have ZGk:= m.pairC 1 0 26 0 (by decide)
  have ZHk:= m.pairC 1 1 26 0 (by decide)
  have ZIk:= m.pairC 1 1 31 0 (by decide)
  have ZJk:= m.pairC 1 1 35 0 (by decide)
  have ZKk:= m.pairC 1 1 41 0 (by decide)
  have ZLk:= m.pairC 1 1 42 0 (by decide)
  have ZMk:= m.pairC 1 0 49 0 (by decide)
  have ZNk:= m.pairC 1 1 49 0 (by decide)
  have ZOk:= m.pairC 1 1 52 0 (by decide)
  have ZPk:= m.pairC 1 0 59 0 (by decide)
  have ZQk:= m.pairC 2 1 11 0 (by decide)
  have ZRk:= m.pairC 2 0 19 0 (by decide)
  have ZSk:= m.pairC 2 1 19 0 (by decide)
  have ZTk:= m.pairC 2 1 25 0 (by decide)
  have ZUk:= m.pairC 2 1 26 0 (by decide)
  have ZVk:= m.pairC 2 1 31 0 (by decide)
  have ZWk:= m.pairC 2 1 35 0 (by decide)
  have ZXk:= m.pairC 2 1 41 0 (by decide)
  have ZYk:= m.pairC 2 1 42 0 (by decide)
  have ZZk:= m.pairC 2 0 49 0 (by decide)
  have Zal:= m.pairC 2 1 49 0 (by decide)
  have Zbl:= m.pairC 2 1 52 0 (by decide)
  have Zcl:= m.pairC 7 1 11 0 (by decide)
  have Zdl:= m.pairC 7 0 19 0 (by decide)
  have Zel:= m.pairC 7 1 25 0 (by decide)
  have Zfl:= m.pairC 7 0 26 0 (by decide)
  have Zgl:= m.pairC 7 1 26 0 (by decide)
  have Zhl:= m.pairC 7 1 41 0 (by decide)
  have Zil:= m.pairC 7 0 49 0 (by decide)
  have Zjl:= m.pairC 11 0 19 0 (by decide)
  have Zkl:= m.pairC 11 0 25 0 (by decide)
  have Zll:= m.pairC 11 0 26 0 (by decide)
  have Zml:= m.pairC 11 0 31 0 (by decide)
  have Znl:= m.pairC 11 0 41 0 (by decide)
  have Zol:= m.pairC 11 0 49 0 (by decide)
  have Zpl:= m.pairC 11 0 52 0 (by decide)
  have Zql:= m.pairC 19 0 25 0 (by decide)
  have Zrl:= m.pairC 19 0 26 0 (by decide)
  have Zsl:= m.pairC 19 0 31 0 (by decide)
  have Ztl:= m.pairC 19 0 35 0 (by decide)
  have Zul:= m.pairC 19 0 41 0 (by decide)
  have Zvl:= m.pairC 19 0 42 0 (by decide)
  have Zwl:= m.pairC 19 0 49 0 (by decide)
  have Zxl:= m.pairC 19 0 52 0 (by decide)
  have Zyl:= m.pairC 25 0 26 0 (by decide)
  have Zzl:= m.pairC 25 0 31 0 (by decide)
  have ZAl:= m.pairC 25 0 41 0 (by decide)
  have ZBl:= m.pairC 25 0 42 0 (by decide)
  have ZCl:= m.pairC 25 0 49 0 (by decide)
  have ZDl:= m.pairC 25 0 52 0 (by decide)
  have ZEl:= m.pairC 26 0 31 0 (by decide)
  have ZFl:= m.pairC 26 0 35 0 (by decide)
  have ZGl:= m.pairC 26 0 41 0 (by decide)
  have ZHl:= m.pairC 26 0 49 0 (by decide)
  have ZIl:= m.pairC 26 0 52 0 (by decide)
  have ZJl:= m.pairC 31 0 35 0 (by decide)
  have ZKl:= m.pairC 31 0 41 0 (by decide)
  have ZLl:= m.pairC 31 0 42 0 (by decide)
  have ZMl:= m.pairC 31 0 49 0 (by decide)
  have ZNl:= m.pairC 31 0 52 0 (by decide)
  have ZOl:= m.pairC 31 0 59 0 (by decide)
  have ZPl:= m.pairC 35 0 49 0 (by decide)
  have ZQl:= m.pairC 35 0 52 0 (by decide)
  have ZRl:= m.pairC 41 0 42 0 (by decide)
  have ZSl:= m.pairC 41 0 49 0 (by decide)
  have ZTl:= m.pairC 41 0 52 0 (by decide)
  have ZUl:= m.pairC 41 0 59 0 (by decide)
  have ZVl:= m.pairC 42 0 49 0 (by decide)
  have ZWl:= m.pairC 42 0 52 0 (by decide)
  have ZXl:= m.pairC 42 0 59 0 (by decide)
  have ZYl:= m.pairC 49 0 52 0 (by decide)
  have ZZl:= m.pairC 52 0 59 0 (by decide)
  have Zam:= m.sepC 28 (by decide)
  have Zbm:= m.sepC 52 (by decide)
  have Zcm:= m.upC 54 0 [55,52,50] (by decide)
  have Zdm:= m.upC 54 0 [55,52,62] (by decide)
  have Zem:= m.sepC 55 (by decide)
  have Zfm:= m.upC 55 0 [54,51,63] (by decide)
  have Zgm:= m.sepC 63 (by decide)
  have Zhm:= m.upC 63 0 [61,55,47] (by decide)
  have Zim:= m.upC 63 0 [61,55,31] (by decide)
  have Zjm:= m.upC 2 0 [0,6,10] (by decide)
  have Zkm:= m.upC 2 0 [0,6,34] (by decide)
  have Zlm:= m.upC 3 1 [11,19,35] (by decide)
  have Zmm:= m.upC 5 1 [7,13] (by decide)
  have Znm:= m.upC 5 1 [7,37] (by decide)
  have Zom:= m.upC 6 1 [7,14] (by decide)
  have Zpm:= m.upC 6 1 [7,38] (by decide)
  have Zqm:= m.upC 9 1 [8,11,25] (by decide)
  have Zrm:= m.upC 9 1 [11,13,25] (by decide)
  have Zsm:= m.lowC 9 1 [8,11,13,1,25] (by decide)
  have Ztm:= m.lowC 9 1 [8,13,1,25,41] (by decide)
  have Zum:= m.upC 10 0 [8,26,42] (by decide)
  have Zvm:= m.upC 10 0 [14,26,42] (by decide)
  have Zwm:= m.upC 10 1 [11,8,14] (by decide)
  have Zxm:= m.upC 10 1 [11,8,42] (by decide)
  have Zym:= m.upC 10 1 [11,14,42] (by decide)
  have Zzm:= m.sepC 11 (by decide)
  have ZAm:= m.lowC 11 0 [10,9,15,3,43] (by decide)
  have ZBm:= m.upC 11 1 [10,9,15] (by decide)
  have ZCm:= m.upC 11 1 [10,15,27] (by decide)
  have ZDm:= m.upC 11 1 [10,15,43] (by decide)
  have ZEm:= m.lowC 11 1 [10,9,15,3,27] (by decide)
  have ZFm:= m.lowC 11 1 [10,9,3,27,43] (by decide)
  have ZGm:= m.upC 12 0 [13,28,44] (by decide)
  have ZHm:= m.upC 13 1 [15,5,29] (by decide)
  have ZIm:= m.upC 13 1 [15,5,45] (by decide)
  have ZJm:= m.upC 13 1 [9,5,45] (by decide)
  have ZKm:= m.upC 14 1 [15,6,46] (by decide)
  have ZLm:= m.upC 14 1 [10,6,46] (by decide)
  have ZMm:= m.upC 15 1 [14,11,31] (by decide)
  have ZNm:= m.upC 15 1 [13,11,31] (by decide)
  have ZOm:= m.upC 17 0 [16,19,49] (by decide)
  have ZPm:= m.upC 18 1 [19,16,22] (by decide)
  have ZQm:= m.upC 18 1 [19,22,50] (by decide)
  have ZRm:= m.lowC 18 1 [16,22,26,2,50] (by decide)
  have ZSm:= m.upC 19 1 [18,17,23] (by decide)
  have ZTm:= m.lowC 19 1 [18,17,23,27,3] (by decide)
  have ZUm:= m.lowC 19 1 [18,17,27,3,51] (by decide)
  have ZVm:= m.lowC 19 1 [18,23,27,3,51] (by decide)
  have ZWm:= m.upC 21 0 [17,29,5] (by decide)
  have ZXm:= m.lowC 21 1 [20,23,17,29,53] (by decide)
  have ZYm:= m.upC 22 1 [20,30,6] (by decide)
  have ZZm:= m.upC 25 1 [29,17,9] (by decide)
  have Zan:= m.upC 27 1 [31,19,11] (by decide)
  have Zbn:= m.lowC 28 0 [29,30,24,20,60] (by decide)
  have Zcn:= m.lowC 30 1 [28,26,22,14,62] (by decide)
  have Zdn:= m.upC 31 1 [30,29,27] (by decide)
  have Zen:= m.upC 31 1 [30,29,15] (by decide)
  have Zfn:= m.upC 31 1 [30,23,15] (by decide)
  have Zgn:= m.upC 31 1 [29,23,15] (by decide)
  have Zhn:= m.lowC 31 1 [30,29,27,23,15] (by decide)
  have Zin:= m.upC 32 1 [33,36,0] (by decide)
  have Zjn:= m.upC 32 1 [33,48,0] (by decide)
  have Zkn:= m.lowC 32 1 [33,34,36,40,48] (by decide)
  have Zln:= m.upC 33 0 [32,41,49] (by decide)
  have Zmn:= m.upC 33 0 [35,37,49] (by decide)
  have Znn:= m.upC 33 0 [37,41,49] (by decide)
  have Zon:= m.upC 33 1 [32,35,37] (by decide)
  have Zpn:= m.upC 33 1 [35,37,41] (by decide)
  have Zqn:= m.lowC 33 1 [32,35,41,49,1] (by decide)
  have Zrn:= m.lowC 33 1 [32,37,41,49,1] (by decide)
  have Zsn:= m.lowC 33 1 [35,37,41,49,1] (by decide)
  have Ztn:= m.lowC 34 0 [35,32,38,50,2] (by decide)
  have Zun:= m.upC 34 1 [35,32,42] (by decide)
  have Zvn:= m.upC 34 1 [35,32,50] (by decide)
  have Zwn:= m.upC 34 1 [35,38,42] (by decide)
  have Zxn:= m.upC 34 1 [35,38,50] (by decide)
  have Zyn:= m.lowC 34 1 [35,32,38,50,2] (by decide)
  have Zzn:= m.lowC 34 1 [32,38,42,50,2] (by decide)
  have ZAn:= m.upC 35 0 [34,33,3] (by decide)
  have ZBn:= m.upC 35 1 [34,33,51] (by decide)
  have ZCn:= m.upC 35 1 [34,39,51] (by decide)
  have ZDn:= m.upC 35 1 [33,39,51] (by decide)
  have ZEn:= m.lowC 35 1 [34,33,39,43,3] (by decide)
  have ZFn:= m.lowC 35 1 [34,33,39,51,3] (by decide)
  have ZGn:= m.lowC 35 1 [34,33,43,51,3] (by decide)
  have ZHn:= m.lowC 35 1 [34,39,43,51,3] (by decide)
  have ZIn:= m.lowC 36 1 [37,38,44,52,4] (by decide)
  have ZJn:= m.upC 37 1 [36,39,5] (by decide)
  have ZKn:= m.upC 37 1 [36,33,5] (by decide)
  have ZLn:= m.upC 37 1 [33,45,5] (by decide)
  have ZMn:= m.upC 38 1 [39,36,6] (by decide)
  have ZNn:= m.upC 38 1 [39,46,6] (by decide)
  have ZOn:= m.lowC 38 1 [39,36,34,46,54] (by decide)
  have ZPn:= m.upC 39 1 [38,37,35] (by decide)
  have ZQn:= m.upC 39 1 [38,37,47] (by decide)
  have ZRn:= m.upC 39 1 [37,35,47] (by decide)
  have ZSn:= m.lowC 39 1 [38,37,47,55,7] (by decide)
  have ZTn:= m.sepC 40 (by decide)
  have ZUn:= m.upC 40 0 [41,42,56] (by decide)
  have ZVn:= m.upC 40 0 [44,32,56] (by decide)
  have ZWn:= m.upC 40 0 [44,56,8] (by decide)
  have ZXn:= m.upC 40 1 [41,42,56] (by decide)
  have ZYn:= m.upC 40 1 [42,32,56] (by decide)
  have ZZn:= m.upC 40 1 [42,56,8] (by decide)
  have Zao:= m.lowC 41 0 [40,43,33,57,9] (by decide)
  have Zbo:= m.lowC 41 0 [40,45,33,57,9] (by decide)
  have Zco:= m.lowC 41 1 [40,43,33,57,9] (by decide)
  have Zdo:= m.upC 42 1 [43,40,46] (by decide)
  have Zeo:= m.upC 42 1 [43,40,34] (by decide)
  have Zfo:= m.upC 42 1 [43,46,34] (by decide)
  have Zgo:= m.upC 42 1 [43,58,10] (by decide)
  have Zho:= m.upC 42 1 [40,34,10] (by decide)
  have Zio:= m.upC 42 1 [46,34,10] (by decide)
  have Zjo:= m.upC 42 1 [34,58,10] (by decide)
  have Zko:= m.lowC 42 1 [43,40,46,34,10] (by decide)
  have Zlo:= m.lowC 42 1 [43,40,46,58,10] (by decide)
  have Zmo:= m.lowC 42 1 [43,40,34,58,10] (by decide)
  have Zno:= m.lowC 42 1 [43,46,34,58,10] (by decide)
  have Zoo:= m.upC 43 0 [42,41,11] (by decide)
  have Zpo:= m.upC 43 1 [42,41,47] (by decide)
  have Zqo:= m.upC 43 1 [42,41,35] (by decide)
  have Zro:= m.upC 43 1 [42,41,59] (by decide)
  have Zso:= m.upC 43 1 [42,41,11] (by decide)
  have Zto:= m.upC 43 1 [41,47,35] (by decide)
  have Zuo:= m.upC 43 1 [41,35,11] (by decide)
  have Zvo:= m.upC 43 1 [47,35,59] (by decide)
  have Zwo:= m.upC 43 1 [47,35,11] (by decide)
  have Zxo:= m.upC 43 1 [35,59,11] (by decide)
  have Zyo:= m.lowC 44 0 [45,46,40,60,12] (by decide)
  have Zzo:= m.upC 45 1 [47,41,13] (by decide)
  have ZAo:= m.lowC 45 1 [44,47,41,37,61] (by decide)
  have ZBo:= m.lowC 45 1 [44,47,41,61,13] (by decide)
  have ZCo:= m.lowC 45 1 [44,47,37,61,13] (by decide)
  have ZDo:= m.upC 46 1 [47,42,38] (by decide)
  have ZEo:= m.upC 46 1 [47,42,14] (by decide)
  have ZFo:= m.upC 46 1 [42,38,62] (by decide)
  have ZGo:= m.upC 46 1 [42,62,14] (by decide)
  have ZHo:= m.lowC 46 1 [47,44,42,38,14] (by decide)
  have ZIo:= m.lowC 46 1 [47,44,38,62,14] (by decide)
  have ZJo:= m.lowC 46 1 [44,42,38,62,14] (by decide)
  have ZKo:= m.lowC 49 0 [48,51,53,33,17] (by decide)
  have ZLo:= m.upC 50 1 [51,48,34] (by decide)
  have ZMo:= m.upC 50 1 [58,34,18] (by decide)
  have ZNo:= m.upC 51 1 [50,35,19] (by decide)
  have ZOo:= m.upC 51 1 [59,35,19] (by decide)
  have ZPo:= m.lowC 51 1 [50,49,55,35,19] (by decide)
  have ZQo:= m.upC 56 1 [58,60] (by decide)
  have ZRo:= m.upC 56 1 [58,48] (by decide)
  have ZSo:= m.upC 56 1 [58,40] (by decide)
  have ZTo:= m.upC 58 1 [59,56,62] (by decide)
  have ZUo:= m.upC 58 1 [59,56,50] (by decide)
  have ZVo:= m.upC 58 1 [59,56,42] (by decide)
  have ZWo:= m.upC 58 1 [56,62,42] (by decide)
  have ZXo:= m.upC 58 1 [56,50,42] (by decide)
  have ZYo:= m.lowC 58 1 [59,62,50,42,26] (by decide)
  have ZZo:= m.lowC 59 1 [57,63,51,43,27] (by decide)
  have Zap:= m.lowC 60 1 [61,62,52,44,28] (by decide)
  have Zbp:= m.lowC 62 1 [63,60,54,46,30] (by decide)
  have Zcp:= m.bitC 0 1 (by decide)
  have Zdp:= m.conC 5 (by decide)
  have Zep:= m.bitC 6 5 (by decide)
  have Zfp:= m.bitC 34 5 (by decide)
  have Zgp:= m.bitC 41 0 (by decide)
  have Zhp:= m.bitC 41 4 (by decide)
  have Zip:= m.bitC 44 4 (by decide)
  have Zjp:= m.bitC 49 1 (by decide)
  have Zkp:= m.bitC 49 4 (by decide)
  have Zlp:= m.bitC 56 4 (by decide)
  have Zmp:= m.pairC 1 1 47 0 (by decide)
  have Znp:= m.pairC 1 1 62 0 (by decide)
  have Zop:= m.pairC 2 0 25 0 (by decide)
  have Zpp:= m.pairC 2 0 47 0 (by decide)
  have Zqp:= m.pairC 2 1 47 0 (by decide)
  have Zrp:= m.pairC 2 1 50 0 (by decide)
  have Zsp:= m.pairC 2 0 62 0 (by decide)
  have Ztp:= m.pairC 2 1 62 0 (by decide)
  have Zup:= m.pairC 7 1 19 0 (by decide)
  have Zvp:= m.pairC 7 0 25 0 (by decide)
  have Zwp:= m.pairC 7 1 31 0 (by decide)
  have Zxp:= m.pairC 7 0 35 0 (by decide)
  have Zyp:= m.pairC 7 1 35 0 (by decide)
  have Zzp:= m.pairC 7 1 42 0 (by decide)
  have ZAp:= m.pairC 7 0 47 0 (by decide)
  have ZBp:= m.pairC 7 1 47 0 (by decide)
  have ZCp:= m.pairC 7 1 50 0 (by decide)
  have ZDp:= m.pairC 7 0 62 0 (by decide)
  have ZEp:= m.pairC 7 1 62 0 (by decide)
  have ZFp:= m.pairC 11 0 35 0 (by decide)
  have ZGp:= m.pairC 11 0 42 0 (by decide)
  have ZHp:= m.pairC 11 0 47 0 (by decide)
  have ZIp:= m.pairC 11 0 62 0 (by decide)
  have ZJp:= m.pairC 19 0 47 0 (by decide)
  have ZKp:= m.pairC 19 0 50 0 (by decide)
  have ZLp:= m.pairC 19 0 62 0 (by decide)
  have ZMp:= m.pairC 25 0 35 0 (by decide)
  have ZNp:= m.pairC 25 0 47 0 (by decide)
  have ZOp:= m.pairC 25 0 50 0 (by decide)
  have ZPp:= m.pairC 25 0 62 0 (by decide)
  have ZQp:= m.pairC 31 0 47 0 (by decide)
  have ZRp:= m.pairC 31 0 50 0 (by decide)
  have ZSp:= m.pairC 31 0 62 0 (by decide)
  have ZTp:= m.pairC 35 0 41 0 (by decide)
  have ZUp:= m.pairC 35 0 42 0 (by decide)
  have ZVp:= m.pairC 35 0 47 0 (by decide)
  have ZWp:= m.pairC 35 0 50 0 (by decide)
  have ZXp:= m.pairC 35 0 62 0 (by decide)
  have ZYp:= m.pairC 41 0 47 0 (by decide)
  have ZZp:= m.pairC 41 0 50 0 (by decide)
  have Zaq:= m.pairC 41 0 62 0 (by decide)
  have Zbq:= m.pairC 42 0 47 0 (by decide)
  have Zcq:= m.pairC 42 0 50 0 (by decide)
  have Zdq:= m.pairC 42 0 62 0 (by decide)
  have Zeq:= m.pairC 47 0 50 0 (by decide)
  have Zfq:= m.pairC 47 0 59 0 (by decide)
  have Zgq:= m.pairC 47 0 62 0 (by decide)
  have Zhq:= m.pairC 50 0 59 0 (by decide)
  have Ziq:= m.pairC 50 0 62 0 (by decide)
  have Zjq:= m.pairC 59 0 62 0 (by decide)
  have Zkq:= m.sepC 42 (by decide)
  have Zlq:= m.conC 7 (by decide)
  have Zmq:= m.conC 6 (by decide)
  have Znq:= m.bitC 62 1 (by decide)
  have Zoq:= m.bitC 19 1 (by decide)
  have Zpq:= m.bitC 44 0 (by decide)
  have Zqq:= m.lowC 55 0 [54,53,51,63,39] (by decide)
  have Zrq:= m.upC 7 0 [6,5,23] (by decide)
  have Zsq:= m.sepC 39 (by decide)
  have Ztq:= m.upC 39 0 [37,35,55] (by decide)
  have Zuq:= m.upC 39 0 [35,47,55] (by decide)
  have Zvq:= m.upC 0 0 [1,8] (by decide)
  have Zwq:= m.upC 0 0 [1,16] (by decide)
  have Zxq:= m.upC 1 0 [0,3,5] (by decide)
  have Zyq:= m.upC 1 0 [0,5,33] (by decide)
  have Zzq:= m.upC 5 0 [1,13] (by decide)
  have ZAq:= m.upC 6 1 [7,22] (by decide)
  have ZBq:= m.upC 8 0 [9,10,0] (by decide)
  have ZCq:= m.upC 8 0 [9,12,0] (by decide)
  have ZDq:= m.upC 8 1 [10,0,40] (by decide)
  have ZEq:= m.upC 9 0 [8,25,41] (by decide)
  have ZFq:= m.upC 9 0 [11,13,25] (by decide)
  have ZGq:= m.upC 9 0 [13,25,41] (by decide)
  have ZHq:= m.upC 9 1 [11,13,41] (by decide)
  have ZIq:= m.sepC 10 (by decide)
  have ZJq:= m.upC 11 0 [10,15,27] (by decide)
  have ZKq:= m.upC 11 0 [10,15,43] (by decide)
  have ZLq:= m.lowC 11 0 [9,15,3,27,43] (by decide)
  have ZMq:= m.upC 11 1 [10,3,43] (by decide)
  have ZNq:= m.upC 11 1 [9,15,43] (by decide)
  have ZOq:= m.upC 11 1 [9,3,43] (by decide)
  have ZPq:= m.lowC 11 1 [10,9,15,3,43] (by decide)
  have ZQq:= m.lowC 12 0 [13,14,8,4,28] (by decide)
  have ZRq:= m.upC 13 1 [15,9,5] (by decide)
  have ZSq:= m.upC 13 1 [5,29,45] (by decide)
  have ZTq:= m.upC 14 0 [12,10,6] (by decide)
  have ZUq:= m.upC 15 1 [13,31,47] (by decide)
  have ZVq:= m.lowC 15 1 [14,13,11,7,47] (by decide)
  have ZWq:= m.upC 16 0 [20,0,48] (by decide)
  have ZXq:= m.lowC 17 0 [16,19,21,1,49] (by decide)
  have ZYq:= m.upC 17 1 [16,19,21] (by decide)
  have ZZq:= m.upC 17 1 [16,19,49] (by decide)
  have Zar:= m.upC 17 1 [16,21,49] (by decide)
  have Zbr:= m.upC 17 1 [16,25,49] (by decide)
  have Zcr:= m.upC 17 1 [21,25,49] (by decide)
  have Zdr:= m.lowC 18 0 [19,16,22,2,50] (by decide)
  have Zer:= m.upC 18 1 [19,22,26] (by decide)
  have Zfr:= m.upC 19 1 [18,17,27] (by decide)
  have Zgr:= m.lowC 20 1 [21,22,28,4,52] (by decide)
  have Zhr:= m.upC 21 0 [20,17,5] (by decide)
  have Zir:= m.upC 21 1 [20,29,5] (by decide)
  have Zjr:= m.upC 22 0 [23,18,6] (by decide)
  have Zkr:= m.upC 22 0 [20,18,6] (by decide)
  have Zlr:= m.upC 22 1 [20,6,54] (by decide)
  have Zmr:= m.upC 23 0 [21,31,55] (by decide)
  have Znr:= m.sepC 24 (by decide)
  have Zor:= m.upC 24 1 [26,16,56] (by decide)
  have Zpr:= m.upC 24 1 [26,8,56] (by decide)
  have Zqr:= m.lowC 25 0 [24,27,17,9,57] (by decide)
  have Zrr:= m.upC 25 1 [24,27,29] (by decide)
  have Zsr:= m.upC 25 1 [27,29,17] (by decide)
  have Ztr:= m.lowC 26 0 [27,24,30,18,58] (by decide)
  have Zur:= m.lowC 26 0 [27,30,18,10,58] (by decide)
  have Zvr:= m.lowC 26 1 [27,24,30,18,10] (by decide)
  have Zwr:= m.lowC 27 1 [25,31,19,11,59] (by decide)
  have Zxr:= m.lowC 28 0 [29,24,20,12,60] (by decide)
  have Zyr:= m.upC 29 0 [28,25,13] (by decide)
  have Zzr:= m.upC 29 0 [31,25,61] (by decide)
  have ZAr:= m.upC 29 0 [25,13,61] (by decide)
  have ZBr:= m.upC 29 1 [31,25,61] (by decide)
  have ZCr:= m.upC 29 1 [25,21,61] (by decide)
  have ZDr:= m.upC 29 1 [25,13,61] (by decide)
  have ZEr:= m.lowC 29 1 [28,31,25,21,13] (by decide)
  have ZFr:= m.upC 30 0 [31,28,62] (by decide)
  have ZGr:= m.upC 30 0 [31,26,22] (by decide)
  have ZHr:= m.upC 30 0 [31,26,14] (by decide)
  have ZIr:= m.upC 30 0 [31,26,62] (by decide)
  have ZJr:= m.upC 30 0 [28,26,62] (by decide)
  have ZKr:= m.upC 30 0 [28,22,62] (by decide)
  have ZLr:= m.upC 30 1 [31,26,22] (by decide)
  have ZMr:= m.upC 33 1 [32,37,49] (by decide)
  have ZNr:= m.upC 34 1 [32,38,50] (by decide)
  have ZOr:= m.upC 37 1 [36,53,5] (by decide)
  have ZPr:= m.lowC 40 1 [41,42,44,32,8] (by decide)
  have ZQr:= m.lowC 41 0 [40,43,45,33,9] (by decide)
  have ZRr:= m.upC 41 1 [40,45,9] (by decide)
  have ZSr:= m.upC 41 1 [43,45,33] (by decide)
  have ZTr:= m.upC 41 1 [43,33,9] (by decide)
  have ZUr:= m.upC 41 1 [45,33,9] (by decide)
  have ZVr:= m.lowC 42 0 [40,46,34,58,10] (by decide)
  have ZWr:= m.upC 43 0 [42,41,35] (by decide)
  have ZXr:= m.lowC 43 1 [42,41,47,35,11] (by decide)
  have ZYr:= m.lowC 43 1 [42,41,35,59,11] (by decide)
  have ZZr:= m.upC 44 0 [46,36,12] (by decide)
  have Zas:= m.lowC 44 0 [45,46,40,36,60] (by decide)
  have Zbs:= m.upC 45 1 [41,37,61] (by decide)
  have Zcs:= m.upC 45 1 [41,61,13] (by decide)
  have Zds:= m.upC 46 0 [44,42,62] (by decide)
  have Zes:= m.upC 47 1 [46,45,43] (by decide)
  have Zfs:= m.upC 47 1 [46,45,63] (by decide)
  have Zgs:= m.upC 47 1 [45,43,63] (by decide)
  have Zhs:= m.upC 47 1 [45,43,15] (by decide)
  have Zis:= m.upC 49 1 [51,53,33] (by decide)
  have Zjs:= m.upC 49 1 [51,53,17] (by decide)
  have Zks:= m.upC 49 1 [53,33,17] (by decide)
  have Zls:= m.upC 52 0 [48,36,20] (by decide)
  have Zms:= m.lowC 52 0 [53,54,48,36,20] (by decide)
  have Zns:= m.lowC 54 1 [55,52,62,38,22] (by decide)
  have Zos:= m.upC 56 0 [60,48] (by decide)
  have Zps:= m.upC 56 0 [60,24] (by decide)
  have Zqs:= m.upC 56 1 [57,58] (by decide)
  have Zrs:= m.upC 56 1 [58,24] (by decide)
  have Zss:= m.upC 57 1 [56,59,61] (by decide)
  have Zts:= m.upC 57 1 [56,61,49] (by decide)
  have Zus:= m.upC 57 1 [56,61,41] (by decide)
  have Zvs:= m.upC 57 1 [56,61,25] (by decide)
  have Zws:= m.upC 58 0 [56,62,42] (by decide)
  have Zxs:= m.upC 58 0 [56,62,26] (by decide)
  have Zys:= m.upC 58 1 [59,56,26] (by decide)
  have Zzs:= m.upC 58 1 [56,62,26] (by decide)
  have ZAs:= m.upC 58 1 [56,50,26] (by decide)
  have ZBs:= m.upC 59 1 [63,51,43] (by decide)
  have ZCs:= m.upC 59 1 [63,51,27] (by decide)
  have ZDs:= m.sepC 60 (by decide)
  have ZEs:= m.upC 60 0 [61,62,56] (by decide)
  have ZFs:= m.upC 60 0 [61,56,28] (by decide)
  have ZGs:= m.upC 60 0 [62,56,52] (by decide)
  have ZHs:= m.upC 60 0 [62,56,44] (by decide)
  have ZIs:= m.upC 60 0 [62,56,28] (by decide)
  have ZJs:= m.upC 60 0 [56,52,44] (by decide)
  have ZKs:= m.upC 60 0 [56,52,28] (by decide)
  have ZLs:= m.upC 60 0 [56,44,28] (by decide)
  have ZMs:= m.upC 61 1 [63,53,29] (by decide)
  have ZNs:= m.lowC 61 1 [60,63,53,45,29] (by decide)
  have ZOs:= m.lowC 61 1 [60,57,53,45,29] (by decide)
  have ZPs:= m.lowC 61 1 [63,57,53,45,29] (by decide)
  have ZQs:= m.sepC 62 (by decide)
  have ZRs:= m.lowC 62 0 [63,60,58,54,46] (by decide)
  have ZSs:= m.lowC 62 0 [63,60,58,54,30] (by decide)
  have ZTs:= m.lowC 62 0 [63,60,58,46,30] (by decide)
  have ZUs:= m.upC 62 1 [63,54,30] (by decide)
  have ZVs:= m.upC 63 1 [62,61,59] (by decide)
  have ZWs:= m.upC 63 1 [62,61,47] (by decide)
  have ZXs:= m.upC 63 1 [62,61,31] (by decide)
  have ZYs:= m.upC 63 1 [61,59,47] (by decide)
  have ZZs:= m.upC 63 1 [61,59,31] (by decide)
  have Zat:= m.upC 63 1 [61,47,31] (by decide)
  have Zbt:= m.upC 63 1 [59,47,31] (by decide)
  have Zct:= m.bitC 0 4 (by decide)
  have Zdt:= m.bitC 6 2 (by decide)
  have Zet:= m.bitC 12 0 (by decide)
  have Zft:= m.bitC 17 0 (by decide)
  have Zgt:= m.bitC 18 1 (by decide)
  have Zht:= m.bitC 18 2 (by decide)
  have Zit:= m.bitC 18 4 (by decide)
  have Zjt:= m.pairC 1 0 2 0 (by decide)
  have Zkt:= m.pairC 1 0 11 0 (by decide)
  have Zlt:= m.pairC 1 0 25 0 (by decide)
  have Zmt:= m.pairC 1 0 28 0 (by decide)
  have Znt:= m.pairC 1 0 31 0 (by decide)
  have Zot:= m.pairC 1 0 41 0 (by decide)
  have Zpt:= m.pairC 1 0 47 0 (by decide)
  have Zqt:= m.pairC 1 0 61 0 (by decide)
  have Zrt:= m.pairC 1 0 62 0 (by decide)
  have Zst:= m.pairC 2 0 11 0 (by decide)
  have Ztt:= m.pairC 7 1 28 0 (by decide)
  have Zut:= m.pairC 7 1 52 0 (by decide)
  have Zvt:= m.pairC 7 1 61 0 (by decide)
  have Zwt:= m.pairC 11 0 61 0 (by decide)
  have Zxt:= m.pairC 19 0 28 0 (by decide)
  have Zyt:= m.pairC 19 0 61 0 (by decide)
  have Zzt:= m.pairC 25 0 28 0 (by decide)
  have ZAt:= m.pairC 25 0 61 0 (by decide)
  have ZBt:= m.pairC 26 0 28 0 (by decide)
  have ZCt:= m.pairC 26 0 47 0 (by decide)
  have ZDt:= m.pairC 26 0 61 0 (by decide)
  have ZEt:= m.pairC 26 0 62 0 (by decide)
  have ZFt:= m.pairC 28 0 31 0 (by decide)
  have ZGt:= m.pairC 28 0 41 0 (by decide)
  have ZHt:= m.pairC 28 0 47 0 (by decide)
  have ZIt:= m.pairC 28 0 52 0 (by decide)
  have ZJt:= m.pairC 28 0 61 0 (by decide)
  have ZKt:= m.pairC 28 0 62 0 (by decide)
  have ZLt:= m.pairC 31 0 61 0 (by decide)
  have ZMt:= m.pairC 41 0 61 0 (by decide)
  have ZNt:= m.pairC 47 0 52 0 (by decide)
  have ZOt:= m.pairC 47 0 61 0 (by decide)
  have ZPt:= m.pairC 52 0 62 0 (by decide)
  have ZQt:= m.pairC 61 0 62 0 (by decide)
  have ZRt:= m.conC 8 (by decide)
  have ZSt:= m.bitC 28 2 (by decide)
  have ZTt:= m.bitC 35 0 (by decide)
  have ZUt:= m.bitC 50 1 (by decide)
  have ZVt:= m.bitC 55 0 (by decide)
  have ZWt:= m.sepC 2 (by decide)
  have ZXt:= m.upC 2 0 [3,0,6] (by decide)
  have ZYt:= m.sepC 3 (by decide)
  have ZZt:= m.lowC 3 0 [2,1,7,11,19] (by decide)
  have Zau:= m.lowC 3 1 [2,1,7,11,19] (by decide)
  have Zbu:= m.upC 5 0 [7,13] (by decide)
  have Zcu:= m.upC 5 1 [7,21] (by decide)
  have Zdu:= m.upC 5 1 [1,21] (by decide)
  have Zeu:= m.upC 6 0 [7,14] (by decide)
  have Zfu:= m.sepC 7 (by decide)
  have Zgu:= m.upC 7 0 [6,5,3] (by decide)
  have Zhu:= m.upC 7 0 [6,5,39] (by decide)
  have Ziu:= m.upC 10 0 [11,8,26] (by decide)
  have Zju:= m.upC 10 0 [11,14,26] (by decide)
  have Zku:= m.lowC 10 1 [11,8,2,26,42] (by decide)
  have Zlu:= m.lowC 11 0 [10,9,15,27,43] (by decide)
  have Zmu:= m.upC 11 1 [10,27,43] (by decide)
  have Znu:= m.upC 11 1 [9,3,27] (by decide)
  have Zou:= m.upC 11 1 [15,3,27] (by decide)
  have Zpu:= m.lowC 12 1 [13,8,4,28,44] (by decide)
  have Zqu:= m.upC 14 0 [10,6,46] (by decide)
  have Zru:= m.upC 14 0 [6,30,46] (by decide)
  have Zsu:= m.lowC 14 1 [15,12,10,30,46] (by decide)
  have Ztu:= m.upC 15 0 [11,31,47] (by decide)
  have Zuu:= m.upC 15 1 [13,11,47] (by decide)
  have Zvu:= m.lowC 17 1 [16,21,25,1,49] (by decide)
  have Zwu:= m.upC 18 0 [19,26,50] (by decide)
  have Zxu:= m.upC 19 0 [18,17,27] (by decide)
  have Zyu:= m.lowC 19 0 [18,17,23,27,51] (by decide)
  have Zzu:= m.upC 19 1 [17,27,51] (by decide)
  have ZAu:= m.upC 23 1 [22,19,55] (by decide)
  have ZBu:= m.upC 23 1 [22,31,55] (by decide)
  have ZCu:= m.upC 23 1 [19,31,55] (by decide)
  have ZDu:= m.lowC 23 1 [22,21,19,31,7] (by decide)
  have ZEu:= m.lowC 24 1 [25,26,28,16,8] (by decide)
  have ZFu:= m.upC 25 1 [24,27,17] (by decide)
  have ZGu:= m.lowC 26 0 [24,30,18,10,58] (by decide)
  have ZHu:= m.lowC 29 1 [28,25,21,13,61] (by decide)
  have ZIu:= m.upC 32 1 [34,40,0] (by decide)
  have ZJu:= m.upC 33 1 [32,35,41] (by decide)
  have ZKu:= m.upC 33 1 [35,41,49] (by decide)
  have ZLu:= m.upC 34 0 [35,42,50] (by decide)
  have ZMu:= m.sepC 35 (by decide)
  have ZNu:= m.upC 35 0 [34,33,39] (by decide)
  have ZOu:= m.lowC 35 0 [34,33,39,43,51] (by decide)
  have ZPu:= m.lowC 35 0 [34,33,43,51,3] (by decide)
  have ZQu:= m.lowC 35 0 [34,39,43,51,3] (by decide)
  have ZRu:= m.lowC 35 0 [33,39,43,51,3] (by decide)
  have ZSu:= m.upC 35 1 [34,33,43] (by decide)
  have ZTu:= m.upC 35 1 [34,39,43] (by decide)
  have ZUu:= m.lowC 35 1 [34,33,39,43,51] (by decide)
  have ZVu:= m.lowC 35 1 [33,39,43,51,3] (by decide)
  have ZWu:= m.lowC 39 0 [38,37,47,55,7] (by decide)
  have ZXu:= m.upC 39 1 [38,35,47] (by decide)
  have ZYu:= m.upC 39 1 [38,47,55] (by decide)
  have ZZu:= m.upC 39 1 [37,47,55] (by decide)
  have Zav:= m.upC 39 1 [35,47,55] (by decide)
  have Zbv:= m.lowC 39 1 [38,37,35,47,7] (by decide)
  have Zcv:= m.upC 41 1 [45,33,57] (by decide)
  have Zdv:= m.upC 42 0 [46,34,10] (by decide)
  have Zev:= m.lowC 42 0 [43,40,46,34,58] (by decide)
  have Zfv:= m.lowC 42 0 [43,40,46,34,10] (by decide)
  have Zgv:= m.upC 43 0 [42,41,47] (by decide)
  have Zhv:= m.upC 43 0 [42,47,35] (by decide)
  have Ziv:= m.upC 43 0 [42,47,11] (by decide)
  have Zjv:= m.upC 43 0 [47,35,11] (by decide)
  have Zkv:= m.upC 43 1 [41,35,59] (by decide)
  have Zlv:= m.upC 44 0 [45,36,12] (by decide)
  have Zmv:= m.upC 45 0 [44,47,41] (by decide)
  have Znv:= m.upC 46 0 [47,44,42] (by decide)
  have Zov:= m.upC 46 0 [47,44,62] (by decide)
  have Zpv:= m.upC 47 1 [46,43,39] (by decide)
  have Zqv:= m.upC 47 1 [43,39,15] (by decide)
  have Zrv:= m.upC 48 1 [49,56,16] (by decide)
  have Zsv:= m.upC 48 1 [50,56,32] (by decide)
  have Ztv:= m.lowC 49 0 [48,53,57,33,17] (by decide)
  have Zuv:= m.lowC 49 1 [48,51,53,33,17] (by decide)
  have Zvv:= m.lowC 49 1 [51,53,57,33,17] (by decide)
  have Zwv:= m.lowC 50 0 [51,48,54,58,34] (by decide)
  have Zxv:= m.lowC 50 0 [51,48,54,58,18] (by decide)
  have Zyv:= m.lowC 50 0 [51,48,54,34,18] (by decide)
  have Zzv:= m.lowC 50 0 [48,54,58,34,18] (by decide)
  have ZAv:= m.upC 50 1 [54,34,18] (by decide)
  have ZBv:= m.lowC 50 1 [51,48,54,34,18] (by decide)
  have ZCv:= m.lowC 50 1 [51,54,58,34,18] (by decide)
  have ZDv:= m.sepC 51 (by decide)
  have ZEv:= m.upC 51 0 [50,49,55] (by decide)
  have ZFv:= m.upC 51 0 [50,49,35] (by decide)
  have ZGv:= m.upC 51 0 [50,49,19] (by decide)
  have ZHv:= m.upC 51 0 [50,55,35] (by decide)
  have ZIv:= m.upC 51 0 [50,55,19] (by decide)
  have ZJv:= m.upC 51 0 [50,35,19] (by decide)
  have ZKv:= m.upC 51 0 [49,55,19] (by decide)
  have ZLv:= m.upC 51 0 [49,35,19] (by decide)
  have ZMv:= m.upC 51 1 [50,49,55] (by decide)
  have ZNv:= m.upC 51 1 [50,55,59] (by decide)
  have ZOv:= m.upC 51 1 [50,55,35] (by decide)
  have ZPv:= m.upC 51 1 [50,55,19] (by decide)
  have ZQv:= m.upC 51 1 [49,55,59] (by decide)
  have ZRv:= m.upC 51 1 [49,59,35] (by decide)
  have ZSv:= m.upC 51 1 [49,59,19] (by decide)
  have ZTv:= m.upC 51 1 [55,59,35] (by decide)
  have ZUv:= m.upC 51 1 [55,59,19] (by decide)
  have ZVv:= m.upC 53 1 [55,49,37] (by decide)
  have ZWv:= m.upC 53 1 [55,49,21] (by decide)
  have ZXv:= m.lowC 53 1 [52,49,61,37,21] (by decide)
  have ZYv:= m.upC 54 1 [55,50,62] (by decide)
  have ZZv:= m.upC 54 1 [55,50,38] (by decide)
  have Zaw:= m.upC 54 1 [55,50,22] (by decide)
  have Zbw:= m.upC 54 1 [55,62,38] (by decide)
  have Zcw:= m.upC 54 1 [55,62,22] (by decide)
  have Zdw:= m.lowC 54 1 [55,52,50,38,22] (by decide)
  have Zew:= m.lowC 54 1 [52,50,62,38,22] (by decide)
  have Zfw:= m.lowC 55 0 [54,53,51,39,23] (by decide)
  have Zgw:= m.upC 55 1 [54,51,39] (by decide)
  have Zhw:= m.upC 55 1 [54,39,23] (by decide)
  have Ziw:= m.upC 55 1 [51,39,23] (by decide)
  have Zjw:= m.lowC 55 1 [54,53,51,63,39] (by decide)
  have Zkw:= m.lowC 55 1 [54,53,51,63,23] (by decide)
  have Zlw:= m.lowC 55 1 [54,51,63,39,23] (by decide)
  have Zmw:= m.lowC 55 1 [53,51,63,39,23] (by decide)
  have Znw:= m.upC 59 1 [58,51,43] (by decide)
  have Zow:= m.upC 59 1 [58,51,27] (by decide)
  have Zpw:= m.upC 59 1 [58,43,27] (by decide)
  have Zqw:= m.upC 59 1 [57,43,27] (by decide)
  have Zrw:= m.upC 61 0 [63,45,29] (by decide)
  have Zsw:= m.lowC 62 0 [60,58,54,46,30] (by decide)
  have Ztw:= m.upC 62 1 [54,46,30] (by decide)
  have Zuw:= m.upC 63 0 [62,61,55] (by decide)
  have Zvw:= m.upC 63 0 [62,61,47] (by decide)
  have Zww:= m.upC 63 0 [62,61,31] (by decide)
  have Zxw:= m.upC 63 0 [62,55,31] (by decide)
  have Zyw:= m.upC 63 0 [62,47,31] (by decide)
  have Zzw:= m.upC 63 0 [61,47,31] (by decide)
  have ZAw:= m.upC 63 0 [55,47,31] (by decide)
  have ZBw:= m.bitC 3 2 (by decide)
  have ZCw:= m.bitC 34 2 (by decide)
  have ZDw:= m.bitC 39 0 (by decide)
  have ZEw:= m.pairC 1 1 2 0 (by decide)
  have ZFw:= m.pairC 1 1 7 0 (by decide)
  have ZGw:= m.pairC 1 1 50 0 (by decide)
  have ZHw:= m.pairC 1 1 55 0 (by decide)
  have ZIw:= m.pairC 2 0 7 1 (by decide)
  have ZJw:= m.pairC 2 1 7 0 (by decide)
  have ZKw:= m.pairC 2 1 7 1 (by decide)
  have ZLw:= m.pairC 2 0 50 0 (by decide)
  have ZMw:= m.pairC 2 0 55 0 (by decide)
  have ZNw:= m.pairC 2 1 55 0 (by decide)
  have ZOw:= m.pairC 7 0 11 0 (by decide)
  have ZPw:= m.pairC 7 0 31 0 (by decide)
  have ZQw:= m.pairC 7 0 41 0 (by decide)
  have ZRw:= m.pairC 7 1 49 0 (by decide)
  have ZSw:= m.pairC 7 0 50 0 (by decide)
  have ZTw:= m.pairC 7 0 55 0 (by decide)
  have ZUw:= m.pairC 7 1 55 0 (by decide)
  have ZVw:= m.pairC 11 0 50 0 (by decide)
  have ZWw:= m.pairC 11 0 55 0 (by decide)
  have ZXw:= m.pairC 19 0 55 0 (by decide)
  have ZYw:= m.pairC 25 0 55 0 (by decide)
  have ZZw:= m.pairC 31 0 55 0 (by decide)
  have Zax:= m.pairC 35 0 55 0 (by decide)
  have Zbx:= m.pairC 41 0 55 0 (by decide)
  have Zcx:= m.pairC 47 0 49 0 (by decide)
  have Zdx:= m.pairC 47 0 55 0 (by decide)
  have Zex:= m.pairC 49 0 50 0 (by decide)
  have Zfx:= m.pairC 49 0 55 0 (by decide)
  have Zgx:= m.pairC 49 0 62 0 (by decide)
  have Zhx:= m.pairC 50 0 55 0 (by decide)
  have Zix:= m.pairC 55 0 62 0 (by decide)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro h2 h20 h25 h29 h37 h43 h45 h49 h53 h54 h56 h58 h59 h60 h64 h84 h96 h100 h106 h112 h114 h115 h120 h123 h127
    have u2:= negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
    have u20:= posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
    have u25:= negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
    have u29:= posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
    have u37:= negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
    have u43:= posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
    have u45:= posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
    have u49:= negOk (f:=f) (i:=49) (fun eq => h49 ((cell (p:=z) (x:=48) (s:=0) (by decide) (by decide)).mp eq))
    have u53:= posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
    have u54:= negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
    have u56:= posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
    have u58:= posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
    have u59:= negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
    have u60:= negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
    have u64:= negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
    have u84:= negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
    have u96:= posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
    have u100:= negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
    have u106:= posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
    have u112:= posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
    have u114:= posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
    have u115:= posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
    have u120:= negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
    have u123:= negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
    have u127:= posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
    have u65:= Zaa
    have u6:= Zba
    have u70:= Zca
    have u7:= Zda
    have u71:= Zea
    have u32:= (R u96 Zfa 96)
    have u48:= (R u112 Zga 112)
    have u57:= Zha
    have u121:= Zia
    have u61:= (R u58 (R u57 Zja 57) 58)
    have u41:= (R u58 (R u57 Zka 57) 58)
    have u122:= (R u58 Zla 58)
    have u128:= (R u96 (R u112 (R u127 Zma 127) 112) 96)
    have u5:= Zna
    have u69:= Zoa
    have u113:= (R u121 (R u115 (R u114 Zpa 114) 115) 121)
    have Tla:= R (R u70 ZBa 70) u69 69
    have Tma:= R (R u7 ZCa 7) u5 5
    have Tna:= R (R u71 ZDa 71) u69 69
    have Tta:= R u43 ZJa 43
    have TNa:= R u121 Zdb 121
    have TPa:= R (R Zfb u25 25) u59 59
    have TQa:= R (R Zgb u25 25) u59 59
    have TRa:= R Zhb u123 123
    have TTa:= R u96 Zjb 96
    have TZa:= R u127 (R u96 Zpb 96) 127
    have Thb:= R (R (R u43 Zxb 43) u41 41) u59 59
    have Tib:= R (R (R u43 Zyb 43) u41 41) u59 59
    have Tjb:= R u43 Zzb 43
    have Tub:= R u114 (R u115 ZKb 115) 114
    have TFb:= R (R ZVb u128 128) u122 122
    have Tgc:= R Zwc u60 60
    have Tjc:= R (R Zzc u100 100) u60 60
    have TCc:= R (R (R (R (R ZTb u123 123) u122 122) u128 128) Tub 116) (R u112 (R u106 ZAb 106) 112) 108
    have TDc:= R (R Zvc u60 60) TCc 124
    have TLc:= R (R (R ZQa u32 32) u48 48) (R u6 (R u7 ZEa 7) 6) 8
    have Tfd:= R (R Zsc u60 60) (R (R (R (R (R (R u114 ZIb 114) u113 113) u122 122) Tub 116) (R u70 (R u65 Zva 65) 70) 82) (R u70 (R u65 Zwa 65) 70) 98) 124
    have Ttd:= R (R (R (R Zcb u84 84) u120 120) (R u70 (R u71 ZGa 71) 70) 72) (R u71 Zab 71) 87
    have TEd:= R (R TPa (R u7 ZOa 7) 11) (R u7 ZPa 7) 31
    have TSd:= R (R Zuc u60 60) TCc 124
    have TTd:= R (R Ztc u60 60) TCc 124
    have Tme:= R (R (R (R ZAc u60 60) (R (R Zxc u60 60) (R u57 (R u58 ZSb 58) 57) 26) 62) TCc 124) (R (R (R (R (R ZXb u128 128) u122 122) (R u106 (R u112 ZCb 112) 106) 110) (R (R (R (R (R (R TFb (R (R (R ZWb u128 128) u122 122) (R (R Tla (R u96 Zmb 96) 86) (R u112 ZEb 112) 78) 94) 110) (R Tla (R u114 ZNb 114) 86) 118) (R (R TFb (R u114 ZMb 114) 118) (R u112 ZDb 112) 110) 102) Tfd 66) TDc 72) (R u96 Znb 96) 78) 94) (R u121 (R u127 ZUb 127) 121) 125) 126
    exact Cert123444.empty f (R (R Tjc TCc 124) (R (R (R (R (R Zyc u60 60) TCc 124) (R (R Tgc TCc 124) (R (R (R (R (R (R (R ZKa (R ZLa (R (R (R (R (R (R (R (R TLc TEd 15) Zic 144) (R (R (R (R Tma Zfc 135) Zac 199) TSd 8) TTd 3) 200) TEd 15) (R TPa (R TQa (R u7 ZYa 7) 19) 31) 23) (R Zmc (R (R (R (R TLc (R Zhc (R (R (R (R Tma (R Zec ZZb 193) 135) TTd 3) TSd 8) (R (R (R (R (R (R ZZa Zjc 151) (R u53 (R u29 ZWa 29) 53) 21) (R u20 ZUa 20) 19) (R u56 (R u20 Zbb 20) 56) 24) (R u53 (R u56 ZQb 56) 53) 55) (R u29 Zob 29) 31) 23) 194) 144) (R (R Thb (R u43 (R u45 ZGb 45) 43) 47) (R u43 ZIa 43) 11) 15) (R Zqc Zcc 213) 171) (R Zlc Zbc 209) 210) 214) 155) (R (R Tib (R Thb (R u7 Zub 7) 47) 35) (R (R (R (R (R (R (R Zvb u37 37) Znc 167) (R Zpc Zbc 209) 210) (R u56 Zwb 56) 40) (R u43 Ztb 43) 35) (R u53 (R u56 ZPb 56) 53) 55) (R u43 (R u45 ZFb 45) 43) 47) 171) 39) (R u6 ZNa 6) 14) 16) 10) Zgc 140) (R (R (R (R (R TQa (R (R (R Tib Tjb 44) Tta 11) (R (R (R (R (R (R u53 ZLb 53) u54 54) u49 49) u61 61) u37 37) (R (R (R (R (R (R u115 ZJb 115) u113 113) u123 123) ZTa 83) ZOb 119) Zsb 99) 55) 35) 19) (R Zoc Zdc 205) 171) (R Zkc Zdc 205) 155) (R Zrc Zdc 205) 181) Tta 11) 206) (R u20 Zib 20) 28) (R u20 Zza 20) 4) Tta 11) (R (R Tgc (R Tjc Tjb 36) 12) TCc 124) 44) 12) 27) (R Tme (R (R (R (R (R ZMa (R u106 ZHa 106) 74) (R (R (R (R (R ZAa u84 84) u100 100) (R u71 (R u65 Zxa 65) 71) 67) (R u70 (R u65 Zua 65) 70) 66) (R u70 (R u71 ZFa 71) 70) 72) 68) (R u112 (R u96 ZSa 96) 112) 80) (R u96 Zkb 96) 92) (R u112 (R u106 ZBb 106) 112) 108) 90) 76) (R Tme (R (R (R (R (R (R TRa TZa 95) TTa 92) TNa 89) (R (R (R (R (R u96 Zrb 96) u128 128) (R (R (R (R (R (R (R (R (R (R (R u65 Zta 65) u69 69) (R u71 (R u65 Zya 65) 71) 67) (R Tna (R u65 Zqa 65) 67) 73) (R Tna (R u65 Zsa 65) 67) 97) Tfd 66) (R Tna (R u65 Zra 65) 67) 81) TDc 72) (R (R (R (R (R u127 ZYb 127) u128 128) u123 123) (R u127 (R u112 ZHb 112) 127) 111) (R u127 (R u115 ZRb 115) 127) 119) 103) (R u115 ZVa 115) 87) (R u112 (R u96 ZRa 96) 112) 79) 80) (R (R TRa (R (R (R u96 Zqb 96) u128 128) (R Ttd (R (R Zeb u122 122) (R u70 ZXa 70) 82) 86) 88) 83) (R (R TRa Ttd 83) (R u96 Zlb 96) 86) 94) 88) TZa 95) 83) TTa 92) TNa 89) 90) 91) 36)
  · intro h20 h25 h27 h28 h36 h37 h43 h49 h53 h54 h58 h59 h60 h81 h82 h84 h91 h96 h102 h105 h106 h112 h114 h115
    have u20:= posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
    have u25:= negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
    have u27:= posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
    have u28:= negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
    have u36:= posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
    have u37:= negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
    have u43:= posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
    have u49:= negOk (f:=f) (i:=49) (fun eq => h49 ((cell (p:=z) (x:=48) (s:=0) (by decide) (by decide)).mp eq))
    have u53:= posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
    have u54:= negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
    have u58:= posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
    have u59:= negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
    have u60:= negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
    have u81:= posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
    have u82:= negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
    have u84:= negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
    have u91:= negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
    have u96:= negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
    have u102:= posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
    have u105:= posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
    have u106:= posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
    have u112:= posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
    have u114:= posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
    have u115:= posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
    have u98:= (R u114 (R u106 (R u102 ZBc 102) 106) 114)
    have u110:= (R u102 (R u106 (R u112 ZCc 112) 106) 102)
    have u57:= Zha
    have u121:= Zia
    have u61:= (R u58 (R u57 Zja 57) 58)
    have u122:= (R u105 (R u121 ZDc 121) 105)
    have u113:= (R u105 (R u121 ZEc 121) 105)
    have u89:= (R u105 (R u121 ZFc 121) 105)
    have u116:= (R (R (R (R (R u114 ZIb 114) u113 113) u122 122) u98 98) u82 82)
    have u118:= (R (R (R (R (R u114 ZGc 114) u113 113) u122 122) u98 98) u82 82)
    have u124:= (R u114 (R u115 (R u116 ZKb 116) 115) 114)
    have u126:= (R u102 (R u114 (R u118 ZMb 118) 114) 102)
    have u62:= (R (R (R ZAc u60 60) u124 124) u126 126)
    have u26:= (R u62 (R u57 (R u58 ZSb 58) 57) 62)
    have u90:= (R (R (R Zxc u26 26) u60 60) u124 124)
    have Tea:= R ZKa u28 28
    have Tva:= R (R Zwc u60 60) u124 124
    exact Cert123444.empty f (R (R Tva (R (R (R (R (R (R (R (R (R u90 ZKc 90) u89 89) u82 82) u122 122) (R (R (R Tea (R (R (R (R (R u27 Zgb 27) u28 28) u25 25) u59 59) (R Zkc (R Zgc Zdc 206) 205) 155) 140) (R Tea (R (R ZPc (R (R (R (R (R u81 ZIc 81) u82 82) u89 89) u113 113) (R (R (R (R (R (R (R u53 ZNc 53) u54 54) u49 49) u61 61) u37 37) ZJc 21) (R ZQc ZOc 207) 181) 85) 208) ZTa 83) 140) 19) ZHc 10) 74) (R u36 (R u20 Zza 20) 36) 4) (R u43 (R u27 ZJa 27) 43) 11) (R (R (R (R ZLc u91 91) u96 96) u84 84) u124 124) 92) (R Tva (R u36 (R u43 Zzb 43) 36) 12) 44) 12) (R (R (R (R (R (R u106 ZMc 106) u110 110) u98 98) u122 122) (R u112 (R u106 ZBb 106) 112) 108) (R u106 (R u90 ZHa 90) 106) 74) 76)
  · intro h2 h27 h42 h45 h53 h58 h60 h62 h89 h96 h105 h107 h112 h113 h115 h117 h120 h122 h127 h128
    have u2:= negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
    have u27:= posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
    have u42:= posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
    have u45:= posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
    have u53:= posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
    have u58:= negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
    have u60:= negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
    have u62:= posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
    have u89:= negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
    have u96:= posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
    have u105:= negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
    have u107:= posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
    have u112:= posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
    have u113:= negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
    have u115:= posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
    have u117:= negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
    have u120:= negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
    have u122:= negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
    have u127:= posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
    have u128:= negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
    have u1:= ZRc
    have u65:= Zaa
    have u6:= Zba
    have u70:= Zca
    have u7:= Zda
    have u71:= Zea
    have u91:= (R u27 ZSc 27)
    have u106:= (R u42 ZTc 42)
    have u109:= (R u45 ZUc 45)
    have u46:= (R u62 (R u42 (R u45 ZVc 45) 42) 62)
    have u111:= (R u127 (R u107 (R u112 ZWc 112) 107) 127)
    have u57:= Zha
    have u121:= Zia
    have u123:= (R u115 (R u127 (R u121 ZXc 121) 127) 115)
    have u61:= (R u53 (R u57 (R u62 ZYc 62) 57) 53)
    have u126:= (R u62 ZZc 62)
    have u5:= Zna
    have u69:= Zoa
    have u41:= (R u57 (R u45 (R u42 Zad 42) 45) 57)
    have u125:= (R (R (R (R (R (R u121 Zbd 121) u122 122) u123 123) u113 113) u105 105) u89 89)
    have u93:= (R u121 (R u127 (R u125 Zcd 125) 127) 121)
    have Tba:= R u65 Zed 65
    have Tca:= R u65 Zfd 65
    have Tda:= R u65 Zgd 65
    have Tia:= R (R u65 Zta 65) u69 69
    have Tja:= R u71 (R u65 Zid 65) 71
    have Tka:= R u71 (R u65 Zya 65) 71
    have Tna:= R (R (R u6 Zkd 6) u5 5) u2 2
    have Toa:= R u70 Zld 70
    have Tpa:= R u70 Zmd 70
    have Tsa:= R (R u71 ZDa 71) u69 69
    have Tva:= R u70 (R u71 Zod 71) 70
    have Tya:= R u42 Zqd 42
    have TDa:= R u112 (R u96 ZRa 96) 112
    have TEa:= R u112 (R u96 ZSa 96) 112
    have TLa:= R u53 ZWa 53
    have TXa:= R (R ZFd u89 89) u122 122
    have Tkb:= R u127 (R u96 ZPd 96) 127
    have Tlb:= R u127 (R u96 ZQd 96) 127
    have Tmb:= R u96 ZRd 96
    have Trb:= R u42 ZWd 42
    have Tsb:= R u115 (R u107 ZXd 107) 115
    have Ttb:= R u115 (R u107 ZYd 107) 115
    have TCb:= R (R (R (R u42 Zhe 42) u41 41) u46 46) u58 58
    have TDb:= R (R (R (R u42 Zie 42) u41 41) u46 46) u58 58
    have TEb:= R (R (R (R u107 Zje 107) u105 105) u111 111) u123 123
    have TFb:= R (R (R (R u107 Zke 107) u105 105) u111 111) u123 123
    have THb:= R u42 Zme 42
    have TJb:= R u112 (R u107 Zoe 107) 112
    have TKb:= R u112 (R u107 Zpe 107) 112
    have TPb:= R (R (R Zue u109 109) u106 106) u126 126
    have TRb:= R (R (R u112 Zwe 112) u111 111) u128 128
    have TTb:= R (R (R u112 Zye 112) u111 111) u128 128
    have Tbc:= R (R (R u115 ZEe 115) u113 113) u123 123
    have Tcc:= R (R (R u115 ZJb 115) u113 113) u123 123
    have Thc:= R u115 ZIe 115
    have Tic:= R u115 ZJe 115
    have Tqc:= R u127 (R u115 ZRb 115) 127
    have Trc:= R u127 (R u115 ZPe 115) 127
    have Tsc:= R (R (R ZTb u123 123) u122 122) u128 128
    have Ttc:= R (R (R ZQe u123 123) u122 122) u128 128
    have Tuc:= R (R (R (R u62 ZRe 62) u61 61) u58 58) u46 46
    have Tvc:= R (R (R (R u127 ZYb 127) u128 128) u123 123) u111 111
    have TXc:= R Zwc u60 60
    have Tad:= R Znf u93 93
    have Tbd:= R Zof u93 93
    have Ted:= R Zzc u60 60
    have Tfd:= R Zrf u60 60
    have Tod:= R Tsc TJb 108
    have Tyd:= R (R Zvc u60 60) (R (R (R TTb TJb 108) Tva 104) (R u70 (R u71 Znd 71) 70) 80) 124
    have TEd:= R Zaf Zbc 209
    have TGd:= R (R TEb (R u107 Zre 107) 108) Tsb 99
    have TQd:= R Tia (R u71 (R u65 Zjd 65) 71) 67
    have TSd:= R Tsa (R u65 Zqa 65) 67
    have TTd:= R Tsa (R u65 Zra 65) 67
    have TUd:= R Tsa (R u65 Zsa 65) 67
    have TXd:= R (R Tia (R Zkf u60 60) 67) (R Zsc u60 60) 66
    have Tde:= R (R TEb Tsb 99) (R u112 (R u107 Zne 107) 112) 108
    have TFe:= R (R Tvc (R (R (R (R TXd (R (R (R (R Ttc (R (R TRb Tmb 80) TPb 110) 92) Tpa 102) Toa 78) TJb 108) 124) Tda 97) Tba 73) Tca 81) 95) (R (R (R (R (R Tsa Zif 67) Zjf 72) Tqc 103) Trc 87) (R (R (R (R (R (R (R (R TRb (R TXd TJb 124) 108) TPb 110) Tpa 102) Toa 78) Tca 81) Tda 97) Tba 73) TDa 80) 79) 119
    have TKe:= R (R (R u70 ZBa 70) u69 69) TFe 66
    have TUe:= R (R (R (R (R ZBe u58 58) Trb 34) (R u53 ZMe 53) 54) ZFe 52) (R u57 (R u53 Zze 53) 57) 49
    have TVe:= R TEb TJb 108
    have TYe:= R TRb (R TTb (R (R (R Zge u120 120) Tva 72) (R u70 Zbe 70) 102) 104) 110
    have Tvf:= R Tuc (R u62 ZNd 62) 30
    have TIf:= R (R (R (R (R (R TFb TQd 99) (R Tia Tja 67) 75) TFe 66) (R TTd Tyd 72) 81) (R TUd Tyd 72) 97) (R TSd Tyd 72) 73
    have Teg:= R (R (R (R TVe (R Tsc (R Ttc (R TYe (R (R Tvc Tmb 95) (R u115 ZDe 115) 119) 80) 92) 116) 99) (R TVe Ttb 99) 103) TJb 108) (R (R Tsc Tic 116) (R u107 Zqe 107) 108) 100
    have Tyg:= R (R (R Zqf u93 93) u60 60) (R Tod (R (R Tad (R (R Tod (R (R Tad (R (R Tbd (R (R (R (R Zpf u93 93) u120 120) (R TCb (R Zbf (R (R Tad (R Tbd TUe 50) 36) (R Zdf ZUe 211) 178) 212) 170) 56) Trb 34) 50) (R u115 ZKb 115) 114) 36) Tic 100) 116) (R (R (R Zlf u93 93) (R (R Ttc (R u96 ZId 96) 92) (R u107 Zse 107) 108) 76) THb 12) 44) 36) Tic 100) 116) 124
    have TBg:= R TEb (R TYe (R TTb (R u71 Zfe 71) 104) 103) 99
    have TCg:= R (R Zmf u60 60) Teg 124
    have TEg:= R (R Zuc u60 60) Teg 124
    have TFg:= R (R (R Zsf u120 120) u60 60) Teg 124
    have THg:= R (R Ztc u60 60) Teg 124
    have TIg:= R (R TBg TEa 80) TKb 108
    have TKg:= R (R (R (R TDb (R TCb (R (R (R (R Tna ZVe 134) (R (R (R (R (R (R (R u1 Zdd 1) u2 2) u5 5) ZSe 129) ZZb 193) (R u42 ZUd 42) 33) (R u42 Zpd 42) 9) 194) Tya 14) (R TCb (R u42 ZVd 42) 34) 38) 34) 10) THb 44) TEg 8) THg 3
    have TMg:= R (R (R (R (R (R (R u7 ZCa 7) u5 5) (R ZXe (R Tna (R ZWe ZTe 195) 134) 196) 135) (R u53 (R u45 ZZd 45) 53) 38) (R u53 (R u45 Zae 45) 53) 39) THg 3) TEg 8
    have TQg:= R (R (R u53 ZKe 53) u61 61) (R (R (R u53 ZLb 53) u61 61) (R (R TMg (R u53 Zzd 53) 22) TLa 23) 37) 21
    have TSg:= R TXc Teg 124
    have TTg:= R (R Zxc u60 60) Teg 124
    have TUg:= R Ted Teg 124
    have TWg:= R (R (R TEb (R (R TXc (R Ted THb 36) 12) Tsb 100) 99) Zle 108) Teg 124
    have TYg:= R TFg (R u62 (R u53 ZNe 53) 62) 56
    have Tah:= R TTg (R TSg (R u27 ZGd 27) 12) 26
    have Twh:= R (R TTg (R (R Tyg (R (R (R Tuc (R Zgf (R (R (R ZEd u58 58) (R (R TSg (R (R (R TBg TKb 108) TGd 100) TEa 80) 76) (R u42 Zrd 42) 12) 10) (R ZZe Zbc 209) 154) 210) 190) TYg 54) (R u62 ZLd 62) 30) 29) (R u57 (R u27 ZDd 27) 57) 25) 26) (R Tah (R (R Tah (R (R (R TTb TEa 80) TKb 108) (R Tah (R (R (R (R TRb TEa 80) TKb 108) (R TBg (R u112 Zve 112) 108) 110) TEa 80) 76) 104) 76) TGd 100) 76) 28
    have Tyh:= R Twh (R (R (R (R (R (R (R (R ZCe u113 113) u122 122) Zwd 82) (R (R (R ZIb u113 113) u122 122) (R (R (R (R ZKc u89 89) u122 122) (R (R (R Zeb u89 89) u122 122) (R (R TKe (R u70 ZBd 70) 86) (R u70 Ztd 70) 78) 94) 74) (R u70 Zde 70) 102) 98) 118) Zwd 82) Tyd 72) (R u96 ZHd 96) 92) Thc 116) 90
    have Tai:= R TFg (R (R Tfd Teg 124) (R (R TUg (R (R (R TUe (R (R TCb (R Zdf (R Zbf ZUe 212) 211) 170) TWg 44) 178) (R (R Ted (R Tfd Trb 50) 36) Teg 124) 34) TIg 76) 36) Tde 100) 50) 56
    have Tei:= R (R (R Tvc (R (R (R TIf Tkb 87) Tlb 79) (R (R (R (R (R TFb (R (R (R (R (R (R (R (R Tcc (R Tia Tka 67) 83) TQd 99) TFe 66) TTd 81) TUd 97) TSd 73) Tyd 72) Ttb 103) 99) (R (R Tbc (R Tcc (R (R (R Zxd u91 91) Tka 67) Thc 84) 83) 116) (R (R (R Zsd u91 91) Tja 67) (R u65 Zhd 65) 73) 81) 75) Ttb 99) Tkb 87) Tlb 79) 103) 95) TIg 76) (R (R Tbc Tsb 99) (R u115 ZHe 115) 116) 100
    have Tgi:= R Tai (R Tei ZOb 119) 114
    exact Cert123444.empty f (R Tai (R (R TCg (R Tei (R (R (R (R TUg (R (R TIf (R TSg (R (R (R (R (R (R Tyg (R (R Tai (R Tei (R (R (R TIf (R (R (R (R (R TSg (R (R (R (R Tyg (R (R (R (R (R TQg Tvf 14) Zgf 190) Zef 181) Tgi 55) TYg 54) 29) (R (R TDb (R (R (R TQg (R (R (R Tuc (R (R (R (R (R (R u96 ZSd 96) u128 128) Tlb 95) TDa 80) (R (R Twh TXa 90) (R (R (R Zcb u120 120) (R u70 (R u71 ZGa 71) 70) 72) (R u70 ZXa 70) 86) 82) 88) ZKd 94) 30) Zhf 190) (R Zff ZUe 211) 212) 181) Tya 14) ZHc 74) 10) TEd 170) 210) Tyh 84) Tgi 55) 12) TWg 44) TIg 76) Tde 100) Zud 15) 79) Trc 87) Tqc 103) 119) 114) TYg 54) 29) (R (R (R (R Tyg (R (R Tai (R (R TCg (R (R (R (R (R (R Tuc (R (R (R (R (R (R (R u45 Zte 45) u46 46) u41 41) u61 61) (R (R (R u53 ZLe 53) u61 61) ZJd 21) 13) TMg 37) (R u62 ZMd 62) 22) 30) Tvf 14) (R Tyg (R TFg (R (R (R (R (R ZZa Zjc 151) TLa 21) (R u27 ZUa 27) 19) Zbb 24) (R u27 Zob 27) 31) 56) 29) 23) Zgf 190) Zef 181) Zcf 173) 20) Tyh 84) 114) Tgi 55) 29) TYg 54) (R (R (R TFg (R (R (R (R (R TKg (R Zyd ZCd 24) 22) (R ZYe Zbc 209) 148) TEd 170) ZGe 52) Zza 4) 56) (R TCb (R TDb (R TKg (R (R (R (R (R (R Twh (R TXa (R (R (R TKe Tyd 72) (R u96 Zlb 96) 86) (R u96 ZOd 96) 78) 94) 90) (R (R (R ZGc u113 113) u122 122) (R (R (R (R (R u112 Zxe 112) u111 111) u128 128) (R u70 Zce 70) 104) (R (R (R (R ZOe u117 117) u120 120) u126 126) (R u70 Zee 70) 102) 110) 118) 102) ZAd 86) ZHc 74) ZTd 98) Zvd 82) 22) 10) 34) 18) TEd 170) 210) (R u57 (R u53 ZAe 53) 57) 17) 49) (R u27 Zib 27) 28) TDa 80) Zud 15) TWg 44) 12) 79) TIg 76) 36) Trc 87) Tqc 103) Tde 100) 119) 20) Tyh 84) 114)
  · intro h29 h45 h46 h52 h54 h55 h56 h58 h60 h62 h64 h93 h100 h107 h112 h115 h117 h120 h127
    have u29:= posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
    have u45:= posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
    have u46:= posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
    have u52:= negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
    have u54:= negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
    have u55:= negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
    have u56:= posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
    have u58:= negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
    have u60:= negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
    have u62:= posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
    have u64:= negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
    have u93:= negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
    have u100:= negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
    have u107:= negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
    have u112:= posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
    have u115:= posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
    have u117:= negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
    have u120:= negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
    have u127:= posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
    have u1:= ZRc
    have u65:= Zaa
    have u6:= Zba
    have u70:= Zca
    have u7:= Zda
    have u71:= Zea
    have u110:= (R u46 Ztf 46)
    have u48:= (R u62 (R u45 (R u46 Zuf 46) 45) 62)
    have u42:= (R u62 (R u45 (R u46 ZVc 46) 45) 62)
    have u38:= (R u62 (R u45 (R u46 Zvf 46) 45) 62)
    have u14:= (R u62 (R u45 (R u46 Zwf 46) 45) 62)
    have u51:= (R u115 Zxf 115)
    have u57:= Zha
    have u121:= Zia
    have u123:= (R u115 (R u127 (R u121 ZXc 121) 127) 115)
    have u61:= (R u45 (R u57 (R u62 Zyf 62) 57) 45)
    have u126:= (R u62 ZZc 62)
    have u5:= Zna
    have u69:= Zoa
    have Taa:= R (R u1 Zdd 1) u5 5
    have Tia:= R u65 Zzf 65
    have Tja:= R u65 ZAf 65
    have Tka:= R (R u65 Zta 65) u69 69
    have Tma:= R u6 (R u1 ZCf 1) 6
    have Tna:= R u70 (R u65 Zua 65) 70
    have Toa:= R u70 (R u65 ZDf 65) 70
    have Tpa:= R u70 (R u65 Zva 65) 70
    have Tqa:= R u70 (R u65 Zwa 65) 70
    have Tsa:= R u71 (R u65 Zxa 65) 71
    have Tta:= R u71 (R u65 Zid 65) 71
    have Tua:= R u71 (R u65 Zya 65) 71
    have Tva:= R u71 (R u65 Zjd 65) 71
    have Tza:= R (R (R (R u6 Zkd 6) u5 5) u14 14) u38 38
    have TAa:= R u70 ZGf 70
    have TBa:= R u70 ZHf 70
    have TCa:= R u70 ZIf 70
    have TEa:= R (R u7 ZCa 7) u5 5
    have TIa:= R u71 ZMf 71
    have TKa:= R u71 ZOf 71
    have TLa:= R (R u71 ZDa 71) u69 69
    have TOa:= R u70 (R u71 Znd 71) 70
    have TQa:= R u70 (R u71 Zod 71) 70
    have TSa:= R u65 ZQf 65
    have Tkb:= R u45 (R u29 Zcg 29) 45
    have Tlb:= R u45 (R u29 Zdg 29) 45
    have Tmb:= R u70 Ztd 70
    have Trb:= R u71 Zgg 71
    have Ttb:= R u71 Zig 71
    have Tyb:= R u112 ZRa 112
    have Tzb:= R u112 ZSa 112
    have TCb:= R u65 Zog 65
    have TUb:= R u115 ZCg 115
    have TVb:= R u115 ZDg 115
    have TXb:= R u115 ZFg 115
    have TYb:= R u115 ZVa 115
    have Thc:= R u29 Zzd 29
    have Tqc:= R u70 ZBd 70
    have Txc:= R u71 ZXg 71
    have TCc:= R u56 Zch 56
    have TGc:= R u57 ZDd 57
    have THc:= R u57 (R u29 Zfh 29) 57
    have TJc:= R u57 (R u29 Zhh 29) 57
    have TKc:= R u121 Zdb 121
    have TLc:= R u121 Zih 121
    have TMc:= R u121 Zjh 121
    have TOc:= R Zlh u58 58
    have TPc:= R ZEd u58 58
    have TQc:= R Zmh u58 58
    have Ted:= R Zhb u123 123
    have Tfd:= R Zuh u123 123
    have Thd:= R Zwh u123 123
    have Tid:= R Zxh u123 123
    have TQd:= R (R u29 ZYh 29) u61 61
    have TRd:= R u29 ZZh 29
    have TTd:= R u62 (R u29 Zbi 29) 62
    have TUd:= R u29 Zci 29
    have TVd:= R u62 (R u29 ZLd 29) 62
    have Tbe:= R u29 Zfi 29
    have Tde:= R u29 Zhi 29
    have The:= R u127 Zpb 127
    have Tie:= R u127 ZPd 127
    have Tje:= R u127 ZQd 127
    have Tke:= R u127 Zki 127
    have Tle:= R u127 Zli 127
    have Toe:= R Zni u64 64
    have Tue:= R u65 Zri 65
    have TAe:= R Zvi u100 100
    have TGe:= R u45 Zae 45
    have THe:= R u45 Zzi 45
    have TIe:= R u70 ZAi 70
    have TJe:= R u70 Zce 70
    have TKe:= R u70 Zde 70
    have TPe:= R u71 ZDi 71
    have TTe:= R u57 (R u45 ZFi 45) 57
    have TUe:= R u121 ZGi 121
    have TWe:= R ZIi u110 110
    have TYe:= R ZKi u110 110
    have TZe:= R ZLi u110 110
    have Taf:= R ZMc u110 110
    have Tff:= R u112 ZAb 112
    have Tgf:= R u112 ZBb 112
    have Tif:= R u112 ZNi 112
    have Tlf:= R u45 ZGb 45
    have Tmf:= R u127 (R u112 ZHb 112) 127
    have Tnf:= R u127 (R u112 ZPi 112) 127
    have Tof:= R (R u112 ZQi 112) u110 110
    have Tqf:= R (R u112 Zwe 112) u110 110
    have Trf:= R (R u112 Zxe 112) u110 110
    have Tvf:= R u57 Zze 57
    have Twf:= R u57 ZUi 57
    have Txf:= R u57 ZAe 57
    have Tyf:= R u121 (R u115 Zpa 115) 121
    have TBf:= R (R (R ZBe u52 52) u54 54) u58 58
    have TCf:= R (R (R ZXi u52 52) u54 54) u58 58
    have TDf:= R (R (R ZYi u52 52) u54 54) u58 58
    have THf:= R u115 Zaj 115
    have TIf:= R (R u115 ZEe 115) u123 123
    have TJf:= R (R u115 Zbj 115) u123 123
    have TKf:= R (R u115 Zcj 115) u123 123
    have TLf:= R (R u115 ZJb 115) u123 123
    have TMf:= R u115 ZKb 115
    have TNf:= R u115 ZIe 115
    have TOf:= R u115 Zdj 115
    have TPf:= R (R (R ZLb u54 54) u55 55) u61 61
    have TQf:= R (R (R ZKe u54 54) u55 55) u61 61
    have TVf:= R u127 (R u115 ZRb 115) 127
    have TWf:= R u127 (R u115 ZPe 115) 127
    have TXf:= R (R (R (R (R u56 Zhj 56) u55 55) u54 54) u52 52) u64 64
    have TYf:= R u57 Zij 57
    have Tbg:= R (R (R u57 Zlj 57) u58 58) u61 61
    have Tcg:= R u121 Zmj 121
    have Tdg:= R u121 Znj 121
    have Tfg:= R u121 Zoj 121
    have Tgg:= R u121 Zpj 121
    have Thg:= R u121 Zqj 121
    have Tig:= R u121 Zrj 121
    have Tlg:= R u121 Ztj 121
    have Tmg:= R u121 Zuj 121
    have Tng:= R u121 Zvj 121
    have Tog:= R u121 Zwj 121
    have Tpg:= R u121 Zxj 121
    have Tqg:= R u121 Zyj 121
    have Trg:= R u57 Zzj 57
    have Tvg:= R ZTb u123 123
    have Twg:= R ZDj u123 123
    have Txg:= R ZQe u123 123
    have Tzg:= R ZFj u123 123
    have TAg:= R (R (R (R (R u62 ZGj 62) u61 61) u64 64) u58 58) u54 54
    have TBg:= R u127 ZHj 127
    have TCg:= R (R u127 ZIj 127) u123 123
    have TDg:= R (R u127 ZJj 127) u123 123
    have TEg:= R (R u127 ZKj 127) u123 123
    have TFg:= R (R u127 ZYb 127) u123 123
    have TGg:= R u112 (R u127 ZLj 127) 112
    have THg:= R u127 ZMj 127
    have TIg:= R u112 (R u127 Zma 127) 112
    have Thi:= R ZKk u42 42
    have Tmi:= R ZPk u60 60
    have TKi:= R Zvc u60 60
    have TPi:= R Znl u42 42
    have TRi:= R Zpl u117 117
    have TSi:= R Zwc u60 60
    have TWi:= R Ztl u100 100
    have TXi:= R Zul u42 42
    have TYi:= R Zvl u107 107
    have Taj:= R Zxl u117 117
    have Tbj:= R Zmf u60 60
    have Tej:= R ZAl u42 42
    have Tfj:= R ZBl u107 107
    have Thj:= R ZDl u117 117
    have Tij:= R Zxc u60 60
    have Tlj:= R ZGl u42 42
    have Tnj:= R ZIl u117 117
    have Toj:= R Zyc u60 60
    have Tqj:= R ZKl u42 42
    have Ttj:= R ZNl u117 117
    have Tuj:= R ZOl u60 60
    have Twj:= R (R ZQl u100 100) u117 117
    have Txj:= R (R Zzc u100 100) u60 60
    have Tyj:= R (R ZRl u42 42) u107 107
    have Tzj:= R ZSl u42 42
    have TAj:= R (R ZTl u42 42) u117 117
    have TCj:= R ZVl u107 107
    have TDj:= R (R ZWl u107 107) u117 117
    have TEj:= R (R ZXl u107 107) u60 60
    have TGj:= R Zrf u60 60
    have THj:= R (R ZZl u117 117) u60 60
    have TNj:= R TAg TRd 30
    have TSj:= R Taa (R Tza (R ZSe (R ZVe ZZb 194) 193) 134) 129
    have TVj:= R Tza (R ZWe ZTe 195) 134
    have TXj:= R TEa (R ZXe TVj 196) 135
    have TYj:= R Zfb ZJa 11
    have TZj:= R Zdf ZUe 211
    have Tek:= R TPf Tvf 49
    have Tmk:= R (R Txg Tif 108) TGg 128
    have Tok:= R (R TOc TVd 30) THc 25
    have Tqk:= R (R (R Zvh u123 123) ZJh 92) TKc 89
    have Tsk:= R Txg ZMh 92
    have Ttk:= R Zik Zdc 205
    have Tuk:= R Tvg TGg 128
    have TGk:= R ZAk ZOc 207
    have TIk:= R (R Twg ZUh 92) TOf 116
    have TJk:= R TAg TTd 30
    have TNk:= R (R Tfd ZJh 92) TKc 89
    have TPk:= R (R TAg ZAk 190) ZOc 207
    have TQk:= R TAg Zgf 190
    have TTk:= R ZVj Zcc 213
    have TYk:= R (R Txg Tng 122) ZJh 92
    have Tal:= R TJf TVb 83
    have Tcl:= R Tmk ZTh 92
    have Tpl:= R (R Ted ZKh 92) TVb 83
    have Tql:= R Tpl The 95
    have Trl:= R Tza ZVe 134
    have Ttl:= R TBf Tvf 49
    have Tyl:= R Zmk ZQj 215
    have Tzl:= R TCf Tvf 49
    have TCl:= R (R Zxb ZJa 11) Trg 59
    have TGl:= R Zqc (R Zmc Zcc 214) 213
    have THl:= R Zlc Zbc 209
    have TTl:= R Zqk Zbc 209
    have TZl:= R (R (R Tbg TJc 25) (R TCl (R Zok (R Zvk ZOc 207) 208) 171) 185) Trg 59
    have Tfm:= R (R ZIb (R ZCe (R TAe TKe 102) 118) 98) (R ZIb Tqa 98) 66
    have Tnm:= R (R (R (R Zej u117 117) u120 120) u126 126) (R (R (R (R Zfj u117 117) u120 120) u126 126) TCa 86) 102
    have Tqm:= R TXf (R TAg (R Zsk TGk 208) 190) 184
    have TAm:= R Tyj TTe 43
    have TBm:= R ZZe Zbc 209
    have TDm:= R Zff ZUe 211
    have TEm:= R Zzg Tpa 66
    have TFm:= R ZAg Tpa 66
    have TIm:= R (R ZZf u107 107) Tta 67
    have TKm:= R (R ZYf u107 107) Tta 67
    have TOm:= R (R Zcb u120 120) (R u70 (R u71 ZGa 71) 70) 72
    have TQm:= R (R (R Zge u100 100) u120 120) TQa 72
    have TSm:= R (R (R Zyi u100 100) u107 107) Tva 67
    have TTm:= R (R (R (R ZIb TNf 116) Zwd 82) Tyf 113) Tpg 122
    have Tfn:= R Tbg Zxk 185
    have Tin:= R Tbg Zyk 185
    have Tmn:= R Zjk ZQj 215
    have Ton:= R (R Tbg Zuk 185) Zdc 205
    have Tpn:= R (R Tbg Zvk 185) ZOc 207
    have Trn:= R (R Tbg Zwk 185) Zbc 209
    have Twn:= R Tka Tua 67
    have TLn:= R TLa (R u65 Zqa 65) 67
    have TMn:= R TLa (R u65 Zra 65) 67
    have TNn:= R TLa (R u65 Zsa 65) 67
    have TQn:= R (R Tka ZSk 67) ZEk 66
    have TRn:= R (R Tka Zal 67) ZNk 66
    have TWn:= R (R Tka (R Zkf u60 60) 67) (R Zsc u60 60) 66
    have TXn:= R (R Tka ZUk 67) ZHk 66
    have TZn:= R (R Tka (R ZXk u42 42) 67) Thi 66
    have Tio:= R ZKc (R Zrh (R TFm (R u70 ZRg 70) 86) 94) 82
    have Tjo:= R Tok Ztg 18
    have Tko:= R (R (R (R ZAa u100 100) Tsa 67) Tna 66) (R u70 (R u71 ZFa 71) 70) 72
    have Tpo:= R (R Toe TTd 30) Tbe 31
    have Tqo:= R (R (R (R TOc Ztg 18) ZDh 28) THc 25) TRd 30
    have Txo:= R TSj Tlb 9
    have TGo:= R (R (R Toe ZDh 28) TCc 24) TRd 30
    have TQo:= R ZIb (R ZZi (R TEm (R u70 ZSg 70) 86) 118) 82
    have TRo:= R Tzl Ztg 18
    have TSo:= R (R (R TOc Zrg 18) TUd 30) THc 25
    have Tap:= R (R TCf Zpk 178) Ton 206
    have Tdp:= R TAg TVd 30
    have Tlp:= R (R (R (R (R (R Tka ZTk 67) ZFk 66) TMn 81) TNn 97) TLn 73) Zel 72
    have Tqp:= R Tdp TGk 190
    have Tvp:= R (R Tqf Tgf 108) Tzb 80
    have Txp:= R Tyj Tff 106
    have TAp:= R (R Tvg TMf 116) Tlg 122
    have TNp:= R (R (R TOc (R TCf (R u57 Zkj 57) 49) 25) TTl 178) TBm 154
    have TUp:= R TBf (R Tfn TZj 212) 178
    have TZp:= R (R ZCe Zwd 82) Tpg 122
    have Tdq:= R Tzl Zug 18
    have Tgq:= R TDg TWf 119
    have Thq:= R TYj Trg 59
    have Tnq:= R (R (R Tpo (R Zkk TPk 208) 160) TCc 24) TTd 30
    have Toq:= R (R (R Txg ZQh 92) Tng 122) THg 128
    have Trq:= R (R (R TEg Tnf 111) TIg 128) Tje 95
    have Tsq:= R Tmk ZId 92
    have TEq:= R (R (R (R TWn (R (R (R (R Thi (R Taf Tmg 122) 106) Toa 74) Tqa 98) (R Thi Tff 106) 108) 124) (R u65 Zed 65) 73) (R u65 Zfd 65) 81) (R u65 Zgd 65) 97
    have TPq:= R (R Txg ZPh 92) Tif 108
    have TSq:= R (R (R u70 ZBa 70) u69 69) TEq 66
    have TTq:= R (R ZKc (R Zeb (R ZVf Tmb 78) 94) 74) TEq 66
    have TUq:= R (R Tka Tva 67) TEq 66
    have Ter:= R (R (R (R (R (R Tka ZQk 67) ZCk 66) TLn 73) TNn 97) TMn 81) Zcl 72
    have Tor:= R (R TDg Tie 95) TWf 119
    have Twr:= R ZMa (R Zbg (R TIm TSa 73) 75) 74
    have TFr:= R (R TKi (R (R (R (R (R u112 ZSi 112) u110 110) TQa 104) TOa 80) (R (R Zhl u42 42) Tff 106) 108) 124) (R TKi TGg 124) 128
    have TGr:= R (R Ted ZJh 92) TKc 89
    have TIr:= R Twg TOf 116
    have TNr:= R (R (R (R Toe ZBh 28) Tbe 31) TCc 24) TTd 30
    have TSr:= R (R (R TLa (R u71 ZWg 71) 87) Tua 67) TFr 72
    have TUr:= R TRo (R Zrk (R Tqo (R Zfk ZQj 215) 154) 216) 178
    have TYr:= R (R (R (R (R (R Tka ZVk 67) ZIk 66) TNn 97) TLn 73) TMn 81) TFr 72
    have Tbs:= R (R Tqm TTd 30) TCc 24
    have Tes:= R (R (R (R (R Twn TLn 73) TNn 97) TEq 66) TMn 81) TFr 72
    have Tgs:= R (R Tqo (R (R (R (R Toe TCc 24) Zkk 160) (R Zck ZOc 207) 208) TRd 30) 154) ZDh 28
    have Tis:= R (R (R (R (R (R Tka Tta 67) TNn 97) TMn 81) TEq 66) TLn 73) TFr 72
    have Tks:= R (R Tej Tng 90) Tmg 106
    have Tqs:= R (R (R TJf (R TIf (R TSr (R u71 ZCi 71) 103) 99) 83) Tdg 113) Ttb 79
    have Trs:= R Tof TQm 104
    have TIs:= R TSq TFr 72
    have TJs:= R (R (R (R TLa (R u71 ZYg 71) 87) TPe 103) Tva 67) TFr 72
    have TKs:= R (R (R (R ZFf u100 100) Tsa 67) Tna 66) TFr 72
    have TMs:= R TNn TFr 72
    have TNs:= R TLn TFr 72
    have TOs:= R TMn TFr 72
    have TRs:= R TJf (R TKf (R TSm TPe 103) 99) 119
    have TTs:= R Tgq Thg 125
    have TWs:= R TRo (R Tjo (R Zdk TZj 212) 154) 178
    have TYs:= R (R TIs Zlb 86) ZOd 78
    have Tft:= R (R TFg Tmf 111) TVf 119
    have Tkt:= R (R (R (R (R Tka (R ZYk u107 107) 67) (R ZLk u107 107) 66) TOs 81) TNs 73) TMs 97
    have Tot:= R (R (R TKf TVb 83) TNf 116) Tyf 113
    have TOt:= R (R (R (R TWn TMn 81) TNn 97) TFr 72) TNs 73
    have TSt:= R (R TQd TRd 30) THc 25
    have TWt:= R (R Zzl TTd 32) TVd 26
    have Tbu:= R (R Zyl TJc 27) THc 26
    have Tgu:= R Zwl (R ZMl TCc 32) 20
    have Thu:= R (R (R TYe Tqg 122) ZHa 74) Tgf 108
    have Tpu:= R (R (R TZn TNs 73) TMs 97) TOs 81
    have Tqu:= R (R (R (R TQn TMn 81) TNn 97) TFr 72) TNs 73
    have Tsu:= R Tdq (R (R TAg TUd 30) (R Zqk (R Zgf Zbc 210) 209) 190) 178
    have Tyu:= R (R (R Zmi u93 93) TKa 87) (R u71 ZNf 71) 79
    have TDu:= R TXi (R Tqj Tbs 32) 20
    have THu:= R (R Zml ZGd 12) Zzh 32
    have TIu:= R Tqf Trb 80
    have TKu:= R (R (R Thq Tbe 31) ZCh 28) TJc 25
    have TMu:= R (R Twg ZJh 92) Tng 122
    have TNu:= R (R Twg ZQh 92) Tng 122
    have TYu:= R Tyj (R Tqj (R TPi (R Tlj TKu 27) 12) 32) 43
    have Tfv:= R (R (R (R (R Tka (R ZWk u100 100) 67) (R ZJk u100 100) 66) TOs 81) TMs 97) TNs 73
    have Tiv:= R (R (R (R (R Tka (R Zbl u117 117) 67) (R ZOk u117 117) 66) TOs 81) TMs 97) TNs 73
    have Tkv:= R TCl (R TKu TGl 155) 171
    have Twv:= R TKf (R TIf (R Tes Txc 87) 119) 83
    have TBv:= R Twv (R (R TJf TJs 119) TSr 83) 99
    have TCv:= R TQo Tlg 122
    have TNv:= R Tgq Tke 95
    have TTv:= R (R Twv Tyf 113) TMf 116
    have TZv:= R Tot (R (R (R (R (R TJf TNf 116) Tyf 113) TVb 83) (R (R (R (R (R TLa TPe 103) TWf 87) Tva 67) TFr 72) (R (R (R Thd ZXf 75) Tle 95) ZNh 92) 79) 119) TVb 83) 99
    have Taw:= R (R (R Twg ZSh 92) Tng 122) TOf 116
    have Tew:= R (R Zfb (R u7 ZOa 7) 11) (R u7 ZPa 7) 31
    have Trw:= R Tio (R (R Tio (R TTq (R (R ZVf Toa 66) (R TFm TAa 86) 78) 82) 74) TSa 73) 74
    have Tqx:= R (R Tkt (R (R (R (R (R (R (R TRn (R Tiv (R (R (R Tap Tvf 49) Ztg 18) TTe 41) 53) 50) TTv 114) TUq 99) TNs 73) TOs 81) TMs 97) Trg 59) 43) TGc 25
    have Tux:= R (R (R (R TZn Tff 106) TNs 73) TMs 97) TOs 81
    have Tvx:= R Tpu Tmg 106
    have Thy:= R (R (R ZLa (R Zxb (R (R Tqf ZOi 111) Zjg 80) 47) 16) (R Zqc Zcc 213) 171) TTk 140
    have TDy:= R (R (R (R (R (R (R (R TPc (R u57 Zgh 57) 25) ZRf 10) (R Zek (R (R ZPf ZTj 137) Zcc 213) 214) 154) ZRf 10) ZWf 11) Tlb 13) TTe 41) THc 25
    have TNy:= R TOt (R (R (R (R (R (R (R TQn (R (R Tvg TOf 116) Tvx 122) 84) (R (R TYr (R Tkt (R (R (R (R (R (R (R (R (R (R TRn (R (R Tiv (R (R TXn (R (R Tlp TUr 26) Tqk 90) 91) Tis 75) 53) Tes 83) 50) TTv 114) TUq 99) TNs 73) TOs 81) TMs 97) (R (R (R Tlp (R (R (R Ter (R Tfv (R (R (R TKu (R Tkv (R Zmc (R (R (R ZLa (R Tqf Zjg 80) 16) TTk 140) ZOi 111) 214) 47) 155) ZJa 11) Zza 4) 36) 12) Tcl 76) Tks 122) 90) Tqx 26) ZBh 28) 27) (R TOt (R Tpu (R (R (R (R Txg TGg 128) Tff 108) Tmg 122) (R (R Tpu (R TOt (R Tfv (R (R (R (R Tkt (R (R Ter (R (R TYr (R (R Tqu (R (R Tlp (R (R (R (R (R TRn (R Tgs (R TYr (R (R (R (R (R TXn TNn 97) TLn 73) TMn 81) Zgl 72) Tbe 27) 32) 31) 50) TTv 114) TUq 99) TPq 91) Tmg 122) 26) ZTh 90) 20) ZVh 84) 32) (R (R (R Txg ZId 92) ZMi 108) Tmg 122) 96) 76) Zzb 12) 43) TMs 97) TOs 81) TNs 73) 36) 124) 106) (R TOt TGg 124) 128) 92) 106) 124) 44) TGg 128) TTe 41) 43) 32) (R (R (R (R (R (R (R (R Tlp (R (R (R Tvg Tvx 122) THg 128) (R (R Tqu (R (R TXn (R (R Thd The 95) ZMh 92) 91) Tqx 27) 20) TOf 84) 116) 26) Toq 90) Tux 108) TNs 73) Tes 83) TOs 81) TMs 97) Tis 75) 96) 20) TNs 73) TOs 81) TMs 97) TGg 128) Tux 108) 124
    have TUy:= R Tor TIg 128
    have TVy:= R TRi Tvf 53
    have TXy:= R (R ZJi u110 110) (R Taf (R u121 ZDc 121) 122) 105
    have TYy:= R TNy TVf 103
    have Tfz:= R Tnm TTm 114
    have Tzz:= R (R (R TNy (R (R Tka (R u71 ZKf 71) 67) TEq 66) 87) (R (R Tka (R u71 ZLf 71) 67) TEq 66) 103) (R (R Tka (R u71 ZJf 71) 67) TEq 66) 79
    have TFz:= R (R TNy Tie 87) Tje 79
    have TUz:= R (R TNy Tnf 79) Tmf 103
    have TWz:= R (R Tzz TMc 73) TLc 81
    have TeA:= R Trs TBa 102
    have TfA:= R ZCl (R Thj Tvf 53) 50
    have TuA:= R (R Tqf (R (R Zmg TOa 72) TeA 78) 80) TIu 79
    have TxA:= R (R Twg TMf 116) Tlg 122
    have TKA:= R (R (R Tsq (R (R (R (R Tzg ZId 92) Tif 108) THg 128) (R (R (R (R (R (R (R Twr (R (R TEg The 95) (R (R TNy Tmf 103) Trq 79) 111) 91) Tko 68) Trq 79) Tor 87) TOf 84) Tcg 125) Tzb 80) 116) 122) ZId 92) Tif 108
    have TMA:= R (R Tap Ztg 18) TGc 25
    have TUA:= R (R Tzz (R u121 ZHi 121) 73) TUe 97
    have TVA:= R (R (R TWe Zui 98) Tog 122) TUe 105
    have TnB:= R TFg TUz 111
    have TdC:= R (R (R TEg TUz 111) Tgq 87) TGg 128
    have TtC:= R (R TGr (R TMu (R (R (R TNk (R (R ZKc (R TTq TSa 73) 74) (R (R (R Trw TxA 114) TCb 81) ZJg 84) 82) 75) TKc 89) ZJh 92) 116) 83) Tng 122
    have TxC:= R (R Zoi (R Zrb (R TOm Zlb 86) 88) 94) Tyb 80
    have TQC:= R (R (R (R (R (R Txp (R (R (R TFg (R (R Tlj TCl 27) ZOi 47) 111) (R (R (R (R (R (R (R TNy (R TDu TxC 96) 79) TVf 103) TWf 87) Tff 106) Taw 84) TGg 128) ZCj 92) 119) TtC 91) 43) TAm 41) Tif 76) Tff 106) Zle 44) TGg 128
    have TAD:= R Tlj (R (R (R (R TGr (R (R (R Tfd Zjb 92) TKc 89) (R Trw TXb 81) 75) 83) Tng 122) ZQh 92) TKc 89) 91
    have TSD:= R (R TAD TxA 114) ZQh 92
    have TEE:= R Tzj (R Tej TWs 26) 50
    have TME:= R (R (R (R TXi (R (R (R TYu (R Zgk TPk 208) 155) TWt 30) TIk 96) 84) (R (R TAj (R TEE (R (R (R TCv (R (R (R (R (R TIf TMf 116) Tyf 113) (R TKf (R (R Zxd Tua 67) Txc 87) 83) 119) Tyf 113) (R (R (R Tfm (R TCv (R TEm (R (R TAe Tqa 66) TCa 102) 86) 98) 82) Tlg 122) Tue 97) 99) 98) Tyf 113) (R (R (R TKf (R TRs (R (R TQo Tja 81) (R TSm Tue 97) 98) 97) 99) (R TJf (R TKf TPe 99) 119) 103) (R (R Tfm TCb 82) Tja 97) 83) 81) 114) 53) ZGg 84) 20) ZCj 116) Zyh 28
    have TQE:= R (R Zkl (R Zyl Zib 27) 12) (R (R Zll ZFh 12) ZAh 27) 26
    have TeF:= R (R (R (R (R TdC (R (R (R (R (R (R (R TAj (R (R TXi TEE 20) (R TXi TQE 20) 28) 53) TIr 84) TxA 114) TME 92) (R (R (R TdC (R (R (R (R Twg (R Ted (R (R TnB THf 119) (R (R Ted Tke 95) TYb 83) 87) 83) 116) TGg 128) Tcg 122) Tig 89) 125) (R (R Tqj (R (R TXi ZOh 84) Tbs 20) 32) ZMh 96) 92) Tff 106) 91) Tcg 122) Tgg 113) 125) TGg 128) Tif 76) Tff 106) (R Txp (R (R (R (R (R TAj (R (R (R (R (R Tlj (R (R (R (R (R (R TPi (R (R (R (R (R (R (R TYu TNu 96) TQC 116) TtC 91) Tif 76) Tff 106) TGg 128) Zgk 155) 12) Tif 76) Tff 106) (R (R (R (R Tpn (R (R Tqj (R (R TNu (R (R (R (R Zol TxA 114) TQC 12) Tif 76) ZQh 92) 116) TGg 128) 96) Tvf 50) 49) TJc 25) TJk 32) TGk 190) 208) TAm 41) Tff 106) 27) TtC 91) Tif 76) Tff 106) TGg 128) 53) Tff 106) (R Zok (R (R (R TAj (R (R (R (R (R (R (R Tzj (R TxA (R Tqj ZQh 96) 92) 114) TJk 32) (R (R (R Tpn (R Tqj (R TAD TJc 27) 96) 25) Tvf 49) ZWi 114) 50) TJk 32) TGk 190) Taw 84) TAm 41) 53) Tif 76) TGg 128) 208) 171) Tff 106) (R (R (R (R (R TdC (R (R (R (R (R (R TYu (R (R TMu (R (R TNk (R (R Trw TMf 114) (R (R (R (R Ted (R Tqk (R (R TKm (R u65 Zhd 65) 73) (R u71 Zhg 71) 79) 75) 95) TXb 83) TKc 89) ZJh 92) 81) 75) ZJh 92) 116) Tng 122) 91) (R TSD Taw 84) 96) Zgk 155) (R (R (R (R Tqj TSD 96) TJk 32) TGk 190) Taw 84) 208) Tig 89) Taw 84) 125) TGg 128) Tif 76) Tff 106) Trg 27) 59) 43) 90
    have TqF:= R (R (R (R (R TxA (R TME Tyf 113) 92) Tlg 122) TGg 128) Tif 76) Tff 106
    have TvF:= R (R TPi Tif 76) Tff 106
    have TzF:= R (R (R TYj Zgk 155) Tpn 208) Trg 59
    have TGF:= R (R Tyj (R TAj (R TzF (R Tzj Tvf 50) 49) 53) 43) (R (R Zql ZGd 26) Zib 20) 28
    have TMG:= R TeF (R (R (R (R (R (R (R (R (R TeF (R (R (R (R (R (R (R (R (R TeF (R (R (R (R (R (R (R TvF (R Tlj TGF 27) 12) TIr 84) (R (R (R TME TGg 128) Tif 76) Tff 106) 92) TGg 128) TAm 41) Tff 106) Zei 31) 95) Tbu 25) TqF 114) (R (R TvF (R Tlj (R (R TGF (R (R (R Tyj TzF 43) (R (R Zzl THu 26) (R (R (R Zkl ZCh 12) THu 26) Zfa 96) 32) 28) TIk 96) 84) Tbu 25) 27) 12) ZTi 49) 113) TGg 128) Tif 76) TAm 41) Tff 106) Zei 31) 95) TqF 114) (R (R Tks (R (R Tlj (R Txp (R TvF (R (R (R (R (R (R (R Tin (R (R Zyb (R Zok Tpn 208) 171) (R (R (R TKf (R Zgb ZTa 19) 83) Zsb 99) (R Zhk ZQj 215) 155) 35) 216) Trg 59) (R Tzj (R TAj Tvf 53) 50) 49) ZJa 11) TAm 41) Tbu 25) ZGd 28) 12) 43) 27) ZAj 116) 26) Tdg 113) 122) TqF 114) Zle 44) Tff 106) (R (R (R (R (R TNy (R (R (R TCg TVf 119) (R (R (R Tqj (R (R TAj (R TXi (R Tzj (R Tej TUr 26) 50) 20) 53) (R TxA (R (R TJf TMf 116) Zth 83) 92) 114) 32) (R Tal TOf 116) 84) Tgg 113) 125) TVf 119) 103) TUz 111) Tle 79) Tke 87) The 96) 91) TGg 128) Tff 106) 95
    have TtH:= R (R (R TMG (R (R TeF (R (R (R (R (R Txp (R (R TMG (R (R (R TDu Tff 106) Taw 84) TGg 128) 90) (R (R TAj (R TPi (R Tlj (R TXi (R Tzj (R (R (R TzF Zib 28) TJc 25) Tvf 49) 50) 20) 27) 12) 53) The 91) 96) 43) Tif 76) TAm 41) Tff 106) Zei 31) 95) Taw 84) 90) TGg 128) (R TMG (R (R TeF (R (R TxA (R (R (R (R (R (R TBv (R (R (R (R (R (R u112 ZRi 112) u110 110) (R Trf ZBj 128) 108) (R TQm (R (R ZZi TIe 98) TJe 118) 102) 104) Trb 80) (R TBv Ttb 79) 111) 79) Tyu 103) ZQh 96) ZJh 91) Tyf 113) TMf 116) 92) TGg 128) 95) Tng 122) 90) 114
    have TGH:= R (R (R (R Txg (R (R (R ZHl (R (R Zwl (R ZMl (R (R TNr (R TXf (R Zlk (R Ztk ZUe 211) 212) 184) 160) Tgu 24) 32) 20) Toq 96) 27) TYk 91) ZSh 84) 92) Tng 122) TtH 108) TGg 128
    have TUH:= R (R ZCl (R ZMl (R ZHl (R (R (R (R TAg (R (R Tpo (R TJk (R Zkk TGk 208) 190) 160) (R Zgf (R Tgu (R (R (R (R ZHl (R (R TCj (R ZHl (R Zol (R (R (R TYj TGc 25) Trg 59) ZGd 28) 12) 27) 43) (R ZMl Tbe 32) 31) 27) (R (R Tzg ZVh 92) Tif 108) 76) TOf 116) THl 155) 84) 210) 24) 190) (R ZMl (R ZCl TRd 26) 32) 30) TGg 128) Zzh 28) 27) 32) 26) TGH 90
    have TdI:= R TdC (R TUH (R (R ZMl (R (R (R Txg (R (R Zwl Tbs 20) ZOh 84) 92) Tcg 122) TtH 108) 32) TGg 128) 91) 125
    have TwI:= R (R ZCl (R (R (R ZMl (R TUH (R TdI (R (R (R (R (R TCg (R (R Txg (R (R Zwl (R TGo (R Zkk (R TNj TGk 190) 208) 160) 20) ZOh 84) 92) Tcg 122) 125) (R TUH (R TdI (R (R TYy Tle 79) Tke 87) 95) 91) 119) TUz 111) Tke 87) Zei 31) 95) 91) 32) TGg 128) TtH 108) 26) TGH 90
    have TII:= R TwI (R (R (R TNy (R (R TwI (R (R (R (R (R TCg (R (R Txg (R Tqf ZRd 80) 92) Tcg 122) 125) TGg 128) TtH 108) TUz 111) Tie 87) 96) TVf 119) 103) Tje 79) Tie 87) 96
    have THJ:= R (R (R (R (R (R (R ZCl (R TwI (R (R (R ZYl u117 117) (R (R TFg (R TDg (R (R (R (R TCj (R Txg (R (R (R (R (R (R Zol (R ZHl (R Zwl (R (R (R (R (R ZPl u100 100) (R (R (R TZl (R (R (R (R (R (R (R Tza ZRj 134) TSo 22) (R (R Taa ZNj 129) ZOj 197) 198) Zek 154) Txf 17) Twf 33) Thy 214) 49) Zzb 44) Zza 4) 36) Trg 59) TDy 9) ZJa 11) 20) 27) 12) ZUh 84) Zyh 28) TTe 41) (R Tsk THg 128) 91) Tsq 76) 92) 43) TVd 30) Tcg 122) ZOi 47) 125) 111) (R (R TdC (R TwI (R (R (R (R (R (R Tqf (R TNy Tyb 79) 80) TWf 87) TBg 111) (R (R Tft TGg 128) TII 95) 103) TtH 108) TGg 128) 96) 125) TII 95) 119) 53) TII 95) 96) 26) TGH 90) ZMk 2) ZZk 3) Zil 8) TGg 128) TtH 108
    have TQJ:= R (R (R (R (R Tuk (R (R Zql (R (R ZCl (R Txg (R (R TUz (R Tfj (R (R (R (R Tgq (R (R (R (R (R (R Zyl (R (R TUp (R (R Tej TWe 106) ZTd 98) 34) Trg 59) 27) Tbu 25) (R (R (R (R TLf TYb 83) (R Tid (R (R (R TSm (R TKm Tia 73) 97) TKa 103) TIa 79) 75) 99) TYb 83) ZPh 76) 91) Tig 89) Tgg 113) TTs 105) 125) (R (R (R Zzl (R Zyl Tnq 27) 32) Tke 91) Tie 96) 95) TTe 41) TWf 119) 43) 87) Zyh 28) 92) 50) TfA 49) 20) TOf 84) 116) Tks 122) TAp 114) TGg 128) TtH 108
    have TRJ:= R Ttj (R (R TQk (R (R (R TNp Ztg 18) ZDh 28) TRd 30) 210) TRd 30) 32
    have TeK:= R TDj TWs 53
    have TrK:= R THJ (R (R (R TnB (R TFg (R TDg (R (R (R Txg (R (R TQJ (R TeK (R (R THJ (R (R (R (R (R (R (R (R TMA (R TVy (R (R TRJ (R (R (R Twr Tif 108) Tzb 80) ZId 92) 96) Tvf 53) 76) 49) (R (R TMA (R (R Tjo (R Twj (R Zek (R (R Thy Zzb 44) Zza 4) 214) 36) 154) Tvf 53) 49) ZJa 11) 12) TTe 41) TGg 128) TtH 108) ZSc 91) Tko 68) ZGg 84) 50) Trg 59) 43) 26) Zyh 28) 92) Tcg 122) TIa 79) 125) 111) 87) TGg 128) TtH 108) 50
    have TrM:= R THJ (R (R (R (R (R Tuk (R Txg (R (R Zql (R (R (R Tuk (R (R Taj (R (R (R (R (R (R TWi (R Txg (R TYi (R (R (R (R TUp (R TXi (R (R (R (R TCf (R (R (R (R (R (R Tin (R (R (R (R Zjl (R Zsl ZId 96) 76) TSt 32) TzF 12) Tmn 157) 216) Trg 59) (R (R TnB (R TWe TTs 105) 87) Zei 95) 31) Txo 13) Zqg 17) Tdq 22) 18) Zti 33) ZTd 98) Zpk 178) 106) 34) Ton 206) TTe 41) Trg 59) 43) 92) 36) TGg 128) ZDk 2) Zdl 8) ZRk 3) Tvf 49) 53) TOf 84) 116) TtH 108) Zyh 28) 26) TOf 84) 92) 116) (R (R (R (R TDg (R TCg (R Tqs (R TXi TOf 84) 116) 111) 95) Tmg 106) Tcg 125) TGg 128) 122) (R THJ (R (R (R (R (R Tfj TeK 26) (R (R (R Txg Tks 122) ZAh 26) Zyh 92) 28) (R (R (R (R (R (R TrK (R (R THJ (R (R (R (R (R (R Txg (R (R (R (R (R TUp (R TCg (R Zkl (R (R (R (R (R (R (R Tqj TWe 106) Tcg 122) Thg 105) TNr 32) ZId 96) ZTd 98) Zkk 160) 76) 125) 34) Tpn 208) TzF 12) TQJ 111) TTe 41) 92) TfA 49) Tks 122) (R TrK (R (R (R THJ (R (R (R TMA (R (R Tjo (R Zbk (R (R (R Ttj (R (R TDj (R TRi Thq 12) 43) TKA 76) 96) (R Zkc Zdc 205) 155) Tgs 32) 206) 154) Tvf 53) 49) TTe 41) TGg 128) 50) Trg 59) Zei 31) 95) 26) TGg 128) TtH 108) 50) Zei 31) 95) Trg 59) (R (R TQE (R (R Zzl TKA 96) ZAh 26) 76) (R (R Zql ZBh 20) Zzh 26) 32) 28) TGg 128) ZSc 91) ZGg 84) 43) TGg 128) TtH 108) 50) 20) TGg 128) TtH 108) 50
    have TbN:= R (R (R (R (R Tuk (R Txg (R (R (R (R Taj (R Tnj ZOh 91) 84) (R TWi (R Zrl (R (R (R Zsl (R TYi (R Zql (R (R Zjl (R (R (R (R (R TJk (R Zgf (R (R (R TNp (R (R (R Thj Ttl 53) (R (R Taj (R TDf Ztg 18) 20) Ttl 53) 26) (R (R TSj Zti 33) Zqg 17) 34) 18) TTl 178) Tsu 22) 210) 190) TDy 9) ZDk 2) Zdl 8) ZRk 3) 12) TRd 30) 26) 43) 32) TPq 76) Tsk 96) 91) 36) 53) Zyh 28) TOf 84) 92) 116) TGg 128) TtH 108) (R (R TDg (R TCg (R TUz (R Tqs (R (R Zrl TOf 84) TNv 91) 116) 87) 111) 95) Tcg 125) 122) TGg 128
    have ThN:= R (R (R (R TCg (R TUz (R Tlj TNv 91) 87) 111) Tmg 106) Tcg 125) TGg 128
    have TpN:= R (R (R (R (R Txg (R (R THJ (R TbN (R Zyl (R Tnj TWs 53) 26) 20) 50) Zyh 28) 92) ThN 122) TrM 27) TtH 108) TGg 128
    have TxN:= R (R (R (R (R TJk (R TFg (R ZBk (R (R Toe Tyl 160) Zei 31) 216) 95) 190) TWt 30) TCc 24) TQJ 111) TGg 128
    have TgO:= R (R (R (R THJ (R (R (R (R TbN (R (R TpN (R (R (R Thj TRJ 26) (R (R (R (R (R TpN (R (R Txg (R (R THJ (R TbN (R (R Zzl TWs 26) (R TxN TUr 26) 32) 20) 50) Zyh 28) 92) Tsk 96) 91) TtH 108) TGg 128) ThN 122) TrM 27) 53) Tsk 96) 91) ThN 122) 20) TrM 27) TGg 128) TtH 108) 50) (R (R Tbu (R (R (R (R (R Zzl (R (R Zql TxN 20) (R (R Zml (R Zkl (R Zjl ZDh 20) 26) 32) (R (R Zzl (R Zql ZGh 20) 32) (R (R Zsl ZEh 32) ZFh 20) 26) 12) 28) 32) (R (R (R ZEj u123 123) TOf 116) ZOh 92) 84) TPq 76) Tsk 96) Tks 122) 91) THc 26) 25) TGg 128) TtH 108
    have TiO:= R TFg (R TuA Tyu 103) 95
    have TFP:= R TgO (R (R (R (R Txg (R (R (R (R (R (R THJ (R (R (R ZFl u100 100) (R (R (R Zrl (R ZEl (R Zll (R (R Tnj (R TiO (R TUz (R (R TJk (R (R Zgf (R Zhf (R (R (R Trl (R (R (R Zyd u52 52) (R (R ZIg u52 52) (R (R (R ZBg u51 51) (R u7 (R u1 ZEf 1) 7) 3) (R u1 Zng 1) 17) 19) 18) (R ZYj ZZb 193) 147) 194) (R (R (R (R (R (R (R ZOg u54 54) Zak 150) ZUe 211) Thc 21) Zbh 24) (R u29 Zai 29) 30) Zsg 18) 22) (R ZYe Zbc 209) 148) 212) 210) ZTg 23) 190) TCc 24) 87) 111) 53) Zza 4) 12) 32) 20) ZGk 2) Zfl 8) 36) (R TgO (R (R (R (R (R (R (R THJ (R TiO (R (R (R (R ZJl u100 100) (R Zml (R (R ZLl u107 107) (R Ttj (R (R (R TZl Tvf 49) TTe 41) Zzb 44) 53) 43) 12) 36) (R (R (R TgO (R (R (R (R (R THJ (R Txg (R (R (R TiO (R (R (R TYi Tnq 20) (R (R (R (R (R (R Zjl (R (R TNr Zkk 160) Tpn 208) 20) TVy 49) (R (R (R TzF (R Tkv (R (R Twj Zzb 36) Tvf 53) 44) 49) TJc 25) Tbe 31) 12) Trg 59) TJc 25) TTe 41) 43) ZOi 47) 111) Zyh 28) ZSh 84) 92) 50) Tcl 76) Tng 122) Toq 96) TYk 91) 90) TtH 108) TGg 128) 32) ZOi 47) 111) 50) Toq 96) Tcl 76) TYk 91) Tng 122) TtH 108) TGg 128) 90) 27) 50) Toq 96) Tcl 76) TYk 91) Zyh 28) ZSh 84) 92) Tng 122) TtH 108) TGg 128) 90
    have TEQ:= R (R (R (R (R (R TFP (R (R (R (R (R TFP (R (R (R (R (R TdC (R (R TNy TIu 79) TUz 111) 95) TVf 103) TWf 87) TGg 128) TtH 108) 119) (R (R Txg (R Tuk (R TFP (R (R (R (R (R (R (R Tqf (R TNy (R (R (R ZWh Tyb 96) (R u112 Zlg 112) 76) (R (R Tid (R u71 Zfg 71) 75) Trb 95) 91) 79) 80) TOf 84) THf 83) TVf 103) TWf 87) Tig 89) TBg 111) 119) 116) 92) Tcg 122) 125) TtH 108) TGg 128) (R (R (R (R Txg (R (R (R (R (R (R TEg (R (R TDu (R (R (R TIs (R Tof (R TWe TIe 98) 104) 102) (R Trs TCa 102) 86) TeA 78) 106) Thg 105) 125) TuA 95) TUz 111) TVf 103) TWf 87) ZSh 84) 92) Tcl 76) Toq 96) Tng 122) 90) 119) TGg 128) TtH 108) TAp 114) TtH 108) TGg 128
    have TGQ:= R Tbj TEQ 124
    have THQ:= R Tij TEQ 124
    have TJQ:= R Tuj TEQ 124
    have TWQ:= R (R Zuc u60 60) TEQ 124
    have TXQ:= R THj TEQ 124
    have TYQ:= R TDg (R TCg (R TFz Tmf 103) 111) 95
    have TZQ:= R (R (R ZUl u42 42) u60 60) TEQ 124
    have TeR:= R (R Ztc u60 60) TEQ 124
    have TfR:= R (R (R (R (R (R (R Zrb ZLh 92) Tzb 80) (R Zoi (R (R (R (R TDg (R Ted Tig 89) 125) (R TOm (R u71 Zab 71) 87) 83) (R TOm (R u71 ZVg 71) 87) 119) (R u70 ZPg 70) 86) 94) 88) Tzb 80) ZLh 92) The 95) TIg 128
    have TwR:= R Trl TWQ 8
    have TAR:= R (R (R TEa (R Zec ZZb 193) 135) TeR 3) TWQ 8
    have TBR:= R (R (R Taa ZSe 129) ZZb 193) TeR 3
    have THR:= R (R Txo TWQ 8) TeR 3
    have TeS:= R Toj TEQ 124
    have TkS:= R (R (R (R TYQ Tig 125) (R (R TYy Trq 79) TUy 87) 119) Tig 125) TIg 128
    have ToS:= R (R (R (R TYQ TYy 119) Trq 79) TUy 87) TIg 128
    have TvS:= R TQf (R TPf (R (R (R (R (R TXj TGe 39) TeR 3) TWQ 8) Thc 22) (R u29 ZWa 29) 23) 37) 21
    have TDS:= R TGj TEQ 124
    have TES:= R TSi TEQ 124
    have TFS:= R TEj TEQ 124
    have TGS:= R Txj TEQ 124
    have THS:= R Tmi TEQ 124
    have TJS:= R (R Tuj ZDh 32) TEQ 124
    have TKS:= R (R Toj (R TEj Trg 43) 27) TEQ 124
    have TLS:= R (R Tij Tdp 26) TEQ 124
    have TNS:= R (R TSi (R Txj (R TEj Zzb 43) 36) 12) TEQ 124
    have TOS:= R (R THj (R TGj Tvf 50) 53) TEQ 124
    have TPS:= R (R Toj TJc 27) TEQ 124
    have TQS:= R (R Tbj (R Toj (R Tij ZAh 26) 27) 20) TEQ 124
    have TRS:= R (R Tij (R Toj (R Tuj Zzh 32) 27) 26) TEQ 124
    have TSS:= R (R TZp TNf 116) Tyf 113
    have THT:= R TeS (R THQ (R TES ZGd 12) 26) 27
    have TBU:= R (R TDS (R TLS (R THQ (R (R (R TeS (R (R THT (R TRS (R Zgf (R (R TQc (R (R ToS (R (R (R TZQ (R TYe Tgf 108) 106) Thg 105) Tcg 122) 125) ZHc 74) 10) TBm 154) 210) 96) 76) TGc 25) 27) (R TQS (R (R (R (R TRS (R (R ZCe (R ToS Tcg 125) 122) Zvd 82) 96) (R (R TRS (R TQS (R (R TeS (R THQ (R (R TES (R (R (R (R Zrb (R (R (R Trf (R TQm TJe 102) 104) TUz 111) Zdh 87) 88) TIg 128) Tzb 80) TFz 95) 76) ZGd 12) 26) 27) (R TeS (R TRS (R THQ (R (R TES (R (R (R TZQ Tvp 106) TIg 128) Tmf 111) 76) ZGd 12) 26) 96) 27) 103) 84) 96) Zyh 92) 118) Tyf 113) TNf 116) 84) 18) TVd 30) 26) 190) 114) (R THQ (R Tdp (R Zhf (R (R (R (R THT (R TRS (R (R Tqm (R (R (R (R Zrb (R TXQ (R (R (R THj (R TGj (R (R TAg (R TQf (R Zzk (R Zrc Zdc 205) 206) 181) 190) Tvf 49) 50) 53) TEQ 124) (R (R Tek (R (R (R (R (R (R Tdp (R TQd (R ZBk Tmn 216) 157) 190) TVd 30) THc 25) (R (R (R THj (R THR THe 33) 53) Tmi 2) TEQ 124) 13) (R u29 ZMg 29) 17) Tsu 22) 37) Zei 31) 21) 53) 95) TIg 128) Tzb 80) ZZg 88) 24) Zyh 92) 96) 76) TVd 30) ZWi 114) TDm 181) 212) 190) 26) 50
    have TWU:= R (R (R TYe (R (R Tzz ZSf 73) TVA 97) 74) Tgf 108) Tog 122
    have TiV:= R ToS (R (R (R Tvp (R TWU (R (R TUz (R (R (R (R (R TLf TSm 99) Tyf 113) TWf 119) TKa 103) (R u115 ZEg 115) 83) 87) (R TVA Tgf 108) 97) 81) 111) TIg 128) Thg 105) 125
    have TGV:= R THQ (R ToS (R (R (R (R (R TXQ (R (R TZQ (R TDS (R (R (R TGQ (R TFS (R (R (R (R (R (R (R Tbg THc 25) (R TPc (R Zbk (R Zuk Zdc 205) 206) 154) 185) THc 25) (R TUp (R (R TZe ZHc 74) ZTd 98) 34) 10) TKS 59) Tql 91) TTe 41) 43) 84) TWs 20) TOS 49) 50) 106) TkS 89) 53) THc 25) Tcg 122) Thg 105) TVd 30) 125) 26
    have TTW:= R (R TZQ (R ToS (R TGV (R TFS (R THQ (R (R (R TGV (R TFS (R (R THQ (R (R (R TXQ (R (R TES (R (R THQ (R (R (R (R Tdp (R Zgf (R (R Trn (R Tok (R (R (R (R TwR (R TXf (R u6 ZNg 6) 24) 22) TBR 194) Txf 17) Twf 33) 18) 49) TBm 154) 210) 190) THS 2) Zsk 184) Tqp 208) 26) TDy 9) 12) TiV 76) 53) THc 25) TVd 30) 26) TTe 41) 43) 114) (R TKS (R (R (R (R TES (R (R TGQ (R (R TGS (R (R (R TXQ (R (R THQ (R (R (R Tdp (R (R THQ (R (R (R TPc (R ZZe (R TQk Zbc 210) 209) 154) TVd 30) THc 25) 26) (R Zgf (R (R (R TZe (R Tok (R (R (R (R (R (R (R TOc THc 25) (R (R TSj Zpg 17) TSo 22) 18) TeR 3) TWQ 8) (R (R (R Znh u58 58) Tma 18) (R u6 (R u1 ZBf 1) 6) 10) 2) (R (R (R (R (R (R Zqi Znk 161) Zbc 209) Zxi 35) (R (R TwR TBR 194) THe 33) 37) Zpg 17) ZTd 34) 33) TSo 22) 18) 98) TBm 154) ZHc 74) 210) 10) 190) THS 2) TVd 30) 26) TTe 41) 53) Tcg 122) Thg 105) 36) TYf 49) 20) TDy 9) 12) TfR 76) (R (R Tpl (R (R Tal (R Tot (R TJs Zji 79) 99) 119) Tyf 113) 95) TNf 116) 84) TkS 89) 91) 59) TVd 30) 26) 43) 114) 125) 106) (R TBU (R (R (R TGQ (R (R THQ (R TES ZFh 12) 26) TfR 76) 20) Tql 84) TkS 89) 91) 28
    have TWW:= R TNj (R Zzk (R TFS (R (R (R Ton THc 25) TOS 49) TTe 41) 43) 206) 190
    have TGX:= R (R (R TJQ (R THQ TWW 26) 32) TTW 96) (R (R TJQ (R THQ (R TDS (R TNj (R Zgf (R (R (R (R TOc (R (R (R (R TJQ (R THQ (R TDS (R TNj (R ZBk (R (R (R Zzk (R (R (R TXQ (R (R TJQ (R THQ (R TNj (R Zhf (R (R Tek (R (R (R (R TXj TWQ 8) TeR 3) THS 2) TGe 39) 37) TDm 181) 212) 190) 26) 32) TTW 96) 53) (R (R TSt Tde 31) Tkb 13) 15) Ttk 157) 206) (R (R Toe (R u56 Zah 56) 24) (R u29 Zgi 29) 31) 23) Tyl 160) 216) 190) 50) 26) 32) TWt 30) TTW 96) Zug 22) 18) (R u57 Zjj 57) 25) TBm 154) TWt 30) 210) 190) 50) 26) 32) TTW 96) 59
    have TmY:= R TZQ (R TGX (R (R TJQ (R THQ (R (R (R (R TeS (R (R (R TGQ (R (R TFS (R (R (R TES (R TWU TUA 105) 76) TKu 12) (R (R (R (R TRs (R u121 (R u115 ZVi 115) 121) 113) Tja 97) TUb 83) TNf 116) 81) 43) Zgk 155) 84) TGo 20) Tbe 31) 27) (R TZQ (R TGX (R (R THQ (R TLS (R Zgf (R (R Tok (R (R (R (R Tbj (R Tij (R Tuj (R (R Tqm TCc 24) TRd 30) 32) 26) 20) TEQ 124) (R (R (R (R (R TRs (R (R ZIb Tyf 113) Zui 98) 97) TVb 83) TNf 116) Tyf 113) Tog 122) 84) Zvd 82) 18) TBm 154) 210) 190) 26) TTW 96) 114) 106) 91) Zkk 160) Tqp 208) 26) 32) TTW 96) 114) 106
    have TgZ:= R (R THQ (R TmY (R (R TGQ (R TBU (R TJQ (R (R TES (R TGS (R (R (R (R (R (R TZQ (R TDS (R TNj (R Zgf (R Zzk (R (R (R (R (R (R (R (R THQ (R TmY (R (R TGQ (R TBU (R TJQ (R (R TES (R TWW TZv 114) 76) ZEh 12) 32) 91) 84) TJS 20) 28) 26) TTW 96) (R (R TCf (R TBf (R (R (R (R (R (R (R Tij (R TQd THc 25) 26) TEQ 124) (R (R (R Ted TVb 83) (R (R TWe (R u121 ZFc 121) 105) Tfg 122) 89) Zei 95) 31) THR 13) Zti 33) ZTd 98) Zqg 17) 34) 18) TYf 49) 59) (R (R TQc (R TDf (R (R TXy ZTd 98) ZHc 74) 34) 10) Zug 18) 22) Ttk 157) TBm 154) TTl 178) Tgf 108) 206) 210) 190) 50) 106) TZv 114) THc 25) THS 2) TWt 30) Zyh 92) 36) 76) ZEh 12) 32) 91) 84) TJS 20) 28) 26) TTW 96
    have TUZ:= R TgZ (R (R (R TgZ (R (R (R (R (R (R (R Ted The 95) Zjb 92) TKc 89) (R (R (R Tes Tft 103) TYb 87) (R TxC TIa 87) 79) 83) The 95) Zjb 92) TIg 128) 90) Tql 84) TKc 89) 90
    have TKab:= R (R TXQ (R (R TZQ (R TFS (R (R (R (R (R (R (R (R TJQ (R (R (R (R TvS (R TFS (R TES (R (R (R (R Zxb ZIa 11) Tlf 47) TTe 41) TNS 44) 12) 43) 15) (R TgZ (R (R (R (R (R (R ZMa (R Tko (R Thu (R (R (R (R ZKc ZRh 92) ZHa 74) Tqg 122) (R TUA Zwg 81) 82) 105) 84) 68) (R (R (R (R TWz (R (R (R (R TYQ (R Zag (R (R (R (R (R (R Zpi (R Zoi (R TNy (R u71 ZUg 71) 87) 95) 88) Trq 79) TIg 128) Tig 125) Zoh 94) (R (R (R u112 Zye 112) (R u71 ZEi 71) 111) (R u71 ZBi 71) 104) 103) 74) 119) (R (R (R TIm Tia 73) Trq 79) Tig 125) 75) Zkb 92) Tig 125) 97) Tzb 80) TKc 91) TIg 128) 89) Tzb 80) Zkb 92) ZHa 74) Tgf 108) 90) 76) Zok 171) Zef 181) 96) Tpn 208) Trn 210) (R (R (R TJk (R Zzk Ton 206) 190) TPS 25) TOS 49) 32) TPS 25) TKS 59) (R (R TZQ (R TFS (R (R TJQ (R (R TJk (R TES (R Zhf (R ZBk (R (R (R TXQ (R TvS THS 2) 53) (R (R (R (R (R (R (R Zeg ZWj 143) ZQj 215) Tde 31) Tkb 13) ZIa 11) Tlf 47) Zkg 16) 15) TDm 181) 216) 212) 12) 190) (R TgZ (R (R (R (R (R (R (R Zrh Tqg 122) ZHa 74) ZIh 92) TKc 89) (R Thu (R TXy (R (R (R (R Zwi u100 100) Tqa 66) (R u65 Zsi 65) 97) (R (R (R (R Zdi u93 93) u126 126) TCa 86) TBa 78) 102) 98) 105) 94) ZHa 74) Tgf 108) 90) 76) 32) TUZ 96) 43) 106) TOS 49) 91) TTe 41) 43) 106) TOS 49) 53) THS 2
    have TYab:= R TXQ (R (R (R (R Zyb (R Zxb (R u7 Zub 7) 47) 35) (R (R (R (R (R (R Zvb u55 55) Znc 167) (R Zpc Zbc 209) 210) (R u56 Zwb 56) 40) Ztb 35) (R u45 ZFb 45) 47) 171) TTe 41) TGe 37) 53
    exact Cert123444.empty f (R TFS (R TGS (R TKab (R TZQ (R (R TGQ (R (R TJQ (R (R (R TES (R (R TeS (R (R (R (R (R (R (R (R (R TXQ (R TGS (R TFS (R (R TJQ (R (R (R TeS (R (R (R (R (R TKab (R (R TAg (R (R (R TXQ (R (R (R Tfn (R TQf TDm 181) 212) (R (R TzF TTe 41) (R u29 ZXh 29) 31) 21) TTe 41) 53) (R (R TwR (R (R (R (R (R (R TAR (R (R (R TCl (R Thq TGl 155) 171) Tlf 47) (R (R (R (R (R TEa ZXe 135) (R u29 Zii 29) 15) (R u29 Zob 29) 23) TeR 3) TWQ 8) 31) 15) TTe 41) (R (R (R Zgb (R Zkc (R (R (R ZHg u52 52) ZZj 148) Zdc 206) 205) 155) ZUa 19) (R (R Zvg Tma 2) (R TgZ Zkh 90) 26) 18) 23) ZXj 146) Txf 17) (R TVj TWQ 8) 196) 194) (R (R (R Tza ZSj 134) ZPj 201) TWQ 8) 202) 49) (R TAg (R u62 (R u29 ZMd 29) 62) 30) 22) 30) ZWi 50) 114) Zza 4) Zib 28) TYab 39) ZJa 11) 27) TKS 59) TUZ 91) 96) Tbs 32) 43) 36) 53) THS 2) (R Zgf (R (R (R ZLa (R (R (R (R (R (R (R (R ZQa u14 14) u48 48) (R u6 (R u7 ZEa 7) 6) 8) Tew 15) Zhc 144) TAR 194) Tew 15) (R Zfb (R Zgb (R u7 ZYa 7) 19) 31) 23) 16) THl 155) (R ZUj Zbc 209) 140) 210) 190) TYab 39) Zib 28) Zza 4) ZJa 11) TPS 25) TKS 59) 27) TNS 44) 12) TUZ 91) TiV 76) 96) Tbs 32) 20) (R TgZ (R TSS (R (R TgZ (R (R (R TSS (R TTm (R (R (R (R (R (R TIs (R (R (R (R Zrh (R ZFd (R (R ZLc TEQ 124) Zwd 84) 82) 92) Tqc 94) (R (R TSS (R (R TTm (R (R (R TIs (R (R Tzz ZTf 73) (R (R (R ZKg Zyg 82) (R u70 ZQg 70) 88) TUb 83) 81) 86) Zui 97) ZBc 102) 98) TNf 116) 118) ZUf 78) 74) TWz 89) 86) TKs 68) Zui 97) TKe 102) (R (R (R (R (R ZOe u117 117) u120 120) u126 126) TAa 86) TBa 102) 78) (R (R (R (R (R ZKc (R TWz (R (R (R TZe Zui 98) Tog 122) TUe 105) 97) 89) Tog 122) Zwd 82) ZRh 92) ZHa 74) 76) 98) 118) (R (R (R (R (R (R (R (R TZp (R ZIb (R (R ZKc (R Zeb (R (R TSq Tqc 86) Tmb 78) 94) 74) TKe 102) 98) 118) Tpg 122) Zwd 82) TFr 72) Tyf 113) TNf 116) ZHh 92) TKc 89) 91) Tpg 122) 90) (R (R (R (R (R (R TIs (R (R Zeb Tqg 122) Zxg 82) 86) TYs 94) (R (R (R Zrh ZOd 94) ZUf 74) Tqg 122) 78) ZHd 92) (R Tfz TKe 98) 102) (R (R (R (R (R (R (R (R TKf TUq 99) (R Twn TEq 66) 83) (R Tfz (R (R (R (R (R (R TIs (R (R Zsh (R Zqh Tfg 89) 122) Zxg 82) 86) TYs 94) (R (R (R (R TIs (R (R ZLg Zeh 88) TKs 68) 86) TKe 102) Zph 82) ZHa 76) 74) (R (R (R (R Zgj u117 117) u120 120) TAa 86) TBa 102) 78) TKe 102) Zui 114) 98) 97) (R Tnm TNf 114) 116) TMc 73) TLc 81) (R u121 Zsj 121) 113) ZHd 92) 89) 96) 118) 90) 84) 106) 114) 36) 43)
  · intro h2 h25 h27 h29 h45 h49 h50 h53 h54 h55 h56 h58 h60 h62 h64 h89 h91 h114 h122
    have u2:= negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
    have u25:= negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
    have u27:= posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
    have u29:= posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
    have u45:= posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
    have u49:= negOk (f:=f) (i:=49) (fun eq => h49 ((cell (p:=z) (x:=48) (s:=0) (by decide) (by decide)).mp eq))
    have u50:= posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
    have u53:= posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
    have u54:= negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
    have u55:= posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
    have u56:= posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
    have u58:= negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
    have u60:= negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
    have u62:= posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
    have u64:= posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
    have u89:= negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
    have u91:= negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
    have u114:= negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
    have u122:= negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
    have u1:= ZRc
    have u65:= Zaa
    have u6:= Zba
    have u70:= Zca
    have u7:= Zda
    have u71:= Zea
    have u93:= (R u29 Zam 29)
    have u109:= (R u45 ZUc 45)
    have u117:= (R u53 Zbm 53)
    have u119:= (R u55 ZOb 55)
    have u51:= (R u53 (R u56 (R u55 Zcm 55) 56) 53)
    have u63:= (R u53 (R u56 (R u55 Zdm 55) 56) 53)
    have u39:= (R u53 (R u56 (R u55 ZPb 55) 56) 53)
    have u23:= (R u53 (R u56 (R u55 ZQb 55) 56) 53)
    have u120:= (R u56 Zem 56)
    have u52:= (R u64 (R u55 (R u56 Zfm 56) 55) 64)
    have u57:= Zha
    have u121:= Zia
    have u61:= (R u53 (R u57 (R u62 ZYc 62) 57) 53)
    have u126:= (R u62 ZZc 62)
    have u128:= (R u64 Zgm 64)
    have u48:= (R u56 (R u62 (R u64 Zhm 64) 62) 56)
    have u32:= (R u56 (R u62 (R u64 Zim 64) 62) 56)
    have u5:= Zna
    have u69:= Zoa
    have Taa:= R (R (R u1 Zdd 1) u2 2) u5 5
    have Tba:= R u65 Zed 65
    have Tca:= R u65 Zfd 65
    have Tda:= R u65 Zgd 65
    have Tha:= R u65 Zhd 65
    have Tia:= R u65 Zzf 65
    have Tja:= R u65 ZAf 65
    have Tka:= R (R u65 Zta 65) u69 69
    have Tma:= R u70 (R u65 ZDf 65) 70
    have Tna:= R u70 (R u65 Zva 65) 70
    have Toa:= R u70 (R u65 Zwa 65) 70
    have Tqa:= R u7 (R u1 Zkm 1) 7
    have Tsa:= R u71 (R u65 Zid 65) 71
    have Tta:= R u71 (R u65 Zya 65) 71
    have Tua:= R u71 (R u65 Zjd 65) 71
    have Txa:= R (R (R u6 Zkd 6) u5 5) u2 2
    have Tya:= R u70 Zmm 70
    have Tza:= R u70 Znm 70
    have TCa:= R u70 ZHf 70
    have TDa:= R u70 ZIf 70
    have TFa:= R (R (R (R u7 ZCa 7) u5 5) u23 23) u39 39
    have TLa:= R u71 ZMf 71
    have TMa:= R u71 ZNf 71
    have TNa:= R u71 ZOf 71
    have TOa:= R (R u71 ZDa 71) u69 69
    have TQa:= R u70 (R u71 ZFa 71) 70
    have TRa:= R u70 (R u71 Znd 71) 70
    have TSa:= R u70 (R u71 ZGa 71) 70
    have TTa:= R u70 (R u71 Zod 71) 70
    have TVa:= R u65 ZQf 65
    have Tfb:= R u27 ZJa 27
    have TBb:= R u70 ZJm 70
    have TEb:= R u71 Zhg 71
    have TFb:= R u71 ZLm 71
    have TPb:= R u50 ZOm 50
    have TRb:= R u50 Zsg 50
    have TSb:= R u50 Ztg 50
    have Ttc:= R (R Zlh u25 25) u58 58
    have Tuc:= R (R ZEd u25 25) u58 58
    have Twc:= R Zqh u89 89
    have Txc:= R (R Zeb u89 89) u122 122
    have Tyc:= R (R Zrh u89 89) u122 122
    have Tzc:= R (R ZKc u89 89) u122 122
    have TAc:= R (R ZFd u89 89) u122 122
    have TBc:= R (R u27 Zfb 27) u25 25
    have TDc:= R u27 ZAh 27
    have TEc:= R u27 ZGd 27
    have TFc:= R u27 Zib 27
    have TRc:= R ZWh u91 91
    have TWc:= R u62 (R u29 ZLd 29) 62
    have Tnd:= R Zrb u128 128
    have Tod:= R u65 Zri 65
    have Tqd:= R u65 Zjn 65
    have Ttd:= R u50 Zti 50
    have Tud:= R u50 Zln 50
    have Tvd:= R u50 Zmn 50
    have Twd:= R u50 ZWd 50
    have TCd:= R Zrn u114 114
    have TXd:= R u70 ZJn 70
    have TZd:= R u70 ZAi 70
    have Tbe:= R u70 ZLn 70
    have Tde:= R u71 Zfe 71
    have Tee:= R u71 ZNn 71
    have Tfe:= R u71 ZCi 71
    have Tne:= R u57 ZUn 57
    have Toe:= R u57 (R u45 Zad 45) 57
    have Tpe:= R u57 (R u45 ZFi 45) 57
    have Tse:= R u121 ZXn 121
    have Tte:= R u121 ZGi 121
    have Tue:= R u121 ZHi 121
    have Tve:= R u121 ZYn 121
    have Twe:= R u121 ZZn 121
    have Txe:= R Zhe u58 58
    have Tye:= R Zie u58 58
    have TBe:= R ZIi u122 122
    have TCe:= R ZKi u122 122
    have TDe:= R Zco u122 122
    have TEe:= R ZLi u122 122
    have Ttf:= R u62 (R u45 ZVc 45) 62
    have Tvf:= R u62 (R u45 Zwf 45) 62
    have TBf:= R (R Zue u109 109) u126 126
    have TDf:= R u45 ZGb 45
    have TPf:= R ZQi u128 128
    have TRf:= R Zwe u128 128
    have TSf:= R Zxe u128 128
    have TTf:= R Zye u128 128
    have TUf:= R ZSi u128 128
    have TVf:= R u121 ZVi 121
    have TWf:= R (R (R (R (R u50 ZBe 50) u49 49) u52 52) u54 54) u58 58
    have TXf:= R (R (R (R (R u50 ZXi 50) u49 49) u52 52) u54 54) u58 58
    have TYf:= R (R (R (R u50 ZKo 50) u49 49) u52 52) u54 54
    have Tdg:= R ZJb u119 119
    have Tig:= R (R ZPo u114 114) u120 120
    have Tmg:= R (R (R (R (R u57 Zlj 57) u58 58) u61 61) u49 49) u25 25
    have Tog:= R u121 ZRo 121
    have Tpg:= R u121 ZSo 121
    have Tqg:= R u121 Zpj 121
    have Trg:= R u121 Zqj 121
    have Tug:= R u27 (R u57 Zzj 57) 27
    have Tvg:= R u121 ZTo 121
    have Twg:= R u121 ZUo 121
    have Txg:= R u121 ZVo 121
    have Tyg:= R u121 ZXc 121
    have Tzg:= R u121 ZWo 121
    have TAg:= R u121 ZXo 121
    have TBg:= R ZYo u91 91
    have TCg:= R (R ZTb u122 122) u128 128
    have TDg:= R (R ZDj u122 122) u128 128
    have TEg:= R (R ZQe u122 122) u128 128
    have TGg:= R (R ZZo u122 122) u128 128
    have TIg:= R (R (R (R u62 ZRe 62) u61 61) u58 58) u54 54
    have TJg:= R (R ZIj u128 128) u119 119
    have TKg:= R (R ZJj u128 128) u119 119
    have TLg:= R ZKj u128 128
    have TSh:= R Zmp u48 48
    have TTh:= R Zsc u60 60
    have TUh:= R Znp u63 63
    have Tqi:= R Zwp u32 32
    have Twi:= R ZBp u48 48
    have Txi:= R ZCp u51 51
    have Tzi:= R Zvc u60 60
    have TBi:= R ZEp u63 63
    have TEi:= R Zml u32 32
    have TIi:= R ZHp u48 48
    have TJi:= R Zwc u60 60
    have TKi:= R ZIp u63 63
    have TMi:= R Zsl u32 32
    have TQi:= R ZJp u48 48
    have TSi:= R Zmf u60 60
    have TTi:= R ZLp u63 63
    have TUi:= R Zzl u32 32
    have TYi:= R ZNp u48 48
    have Taj:= R Zxc u60 60
    have Tbj:= R ZPp u63 63
    have Tcj:= R ZJl u32 32
    have Tdj:= R ZKl u32 32
    have Tej:= R ZLl u32 32
    have Tfj:= R (R ZQp u32 32) u48 48
    have Tgj:= R (R ZRp u32 32) u51 51
    have Tij:= R (R ZSp u32 32) u63 63
    have Tlj:= R ZVp u48 48
    have Tnj:= R Zzc u60 60
    have Toj:= R ZXp u63 63
    have Tqj:= R ZYp u48 48
    have Tsj:= R ZUl u60 60
    have Ttj:= R Zaq u63 63
    have Tuj:= R Zbq u48 48
    have Twj:= R ZXl u60 60
    have Txj:= R Zdq u63 63
    have Tyj:= R (R Zeq u48 48) u51 51
    have Tzj:= R (R Zfq u48 48) u60 60
    have TAj:= R (R Zgq u48 48) u63 63
    have TCj:= R (R Ziq u51 51) u63 63
    have TDj:= R (R Zjq u60 60) u63 63
    have TFj:= R TFa ZXe 135
    have TKj:= R Zje ZXd 99
    have TOj:= R Taa (R Txa (R ZSe (R ZVe ZZb 194) 193) 134) 129
    have TQj:= R Txa (R ZWe ZTe 195) 134
    have TSj:= R Tqj (R Tlj Twd 36) 42
    have TUj:= R Zdf ZUe 211
    have Tck:= R (R TEg ZNi 108) Tvg 123
    have Tkk:= R (R Tmg Zuk 185) Zdc 205
    have Tpk:= R TCg ZAb 108
    have Trk:= R Zdk TUj 212
    have Txk:= R Zdf (R Zbf ZUe 212) 211
    have Tyk:= R (R Zao u58 58) Txk 170
    have TAk:= R Zhp Zcc 213
    have TDk:= R (R TDg ZSh 92) Zdj 116
    have TKk:= R (R (R Zlo Zro 108) Tse 105) Txg 123
    have TLk:= R TEg ZQh 92
    have TOk:= R (R (R u45 Zyo 45) u61 61) Ztf 46
    have Thl:= R (R TWf (R Txe Txk 170) 178) Twd 34
    have Tkl:= R TWf Twd 34
    have Tml:= R TXf TSb 18
    have Tol:= R Twi ZAb 112
    have Tsm:= R (R Zxb Tfb 11) Tug 59
    have Tum:= R (R TBf Tya 78) Tza 102
    have Txm:= R Zok (R Zvk ZOc 207) 208
    have Tym:= R Tmg Txm 185
    have TDm:= R TBi (R (R (R (R (R ZCo u109 109) u126 126) ZWc 112) Tza 102) Tya 78) 127
    have TGm:= R (R (R (R ZJo u109 109) (R u71 Zom 71) 79) (R u71 Zpm 71) 103) TDm 107
    have TIm:= R (R Tmg Zvk 185) ZOc 207
    have Thn:= R Tzi (R TGm (R Tum (R (R (R TEg Tol 108) (R TGm (R (R Tum (R (R (R Zzp (R (R TCg (R (R Zzp (R (R Tqi (R (R Zcl (R (R Zyp (R Txi ZJe 115) 100) (R (R (R (R Zxb Tym 171) Zzb 44) Tpe 41) Tfb 11) 36) 12) ZId 76) 96) ZOi 47) 43) TDm 107) 116) Tug 59) 43) TDm 107) Tol 108) 106) Tvg 123) 127) 92) Tvg 123) 106) 127) 124
    have Tjn:= R TJg Tzg 123
    have Tln:= R (R (R Zbp u128 128) u119 119) (R (R (R ZYb u128 128) u119 119) (R u121 ZQo 121) 123) 125
    have TEn:= R (R (R TKj Tse 105) TAg 123) Zqo 108
    have THn:= R TCg Tvg 123
    have TLn:= R Ttc Trk 154
    have TOn:= R Zxk (R TWf TUj 178) 212
    have TPn:= R Tmg TOn 185
    have TUn:= R (R Tmg (R Tsm Txm 171) 185) Tug 59
    have TYn:= R (R (R Tmg Toe 41) TOn 185) Twd 34
    have Tao:= R (R TCe Zro 108) Tse 105
    have Too:= R ZEm Zlm 68
    have Tro:= R (R (R TDg ZUh 92) Zdj 116) Twg 123
    have Tuo:= R ZMa Zlm 68
    have TAo:= R (R Zwi u114 114) Toa 66
    have TCo:= R (R ZRm u91 91) Tta 67
    have TDo:= R (R ZZf u91 91) Tsa 67
    have TFo:= R (R Zsd u91 91) Tsa 67
    have TGo:= R Zmg TRa 72
    have TJo:= R (R Zge u120 120) TTa 72
    have TOo:= R Zzn Tua 67
    have TRo:= R (R Zyn Tod 97) Tua 67
    have TVo:= R (R (R TGg Zxo 108) ZOo 116) ZVh 92
    have Tap:= R Tmg Zlp 185
    have Tdp:= R (R Tmg Zwk 185) Zbc 209
    have Tfp:= R Tka Tsa 67
    have Thp:= R Tka Tta 67
    have Tip:= R Tka Tua 67
    have Tup:= R TOa (R u65 Zqa 65) 67
    have Tvp:= R TOa (R u65 Zra 65) 67
    have Twp:= R TOa (R u65 Zsa 65) 67
    have TCp:= R (R Tka ZQk 67) ZCk 66
    have TDp:= R (R Tka ZTk 67) ZFk 66
    have TGp:= R (R Tka (R Zkf u60 60) 67) TTh 66
    have TIp:= R (R Tka ZXk 67) ZKk 66
    have Tdq:= R (R TCg ZJe 116) Twg 123
    have Tfq:= R (R TCg Txg 123) Zro 108
    have Tiq:= R (R (R TEg Txg 123) Zse 108) ZId 92
    have Tjq:= R Tdq Zqe 108
    have Tkq:= R (R TXf Zpk 178) Tkk 206
    have Tlq:= R Tkq TSb 18
    have Tuq:= R (R (R (R TDp Tvp 81) Twp 97) Tup 73) Zel 72
    have Tvq:= R Ttj Toe 42
    have Tgr:= R (R (R TBc (R Zgk TIm 208) 155) Tfb 11) Tug 59
    have Tlr:= R Tkl (R Zpk Tkk 206) 178
    have Twr:= R (R (R (R Tye (R Zhp (R Tuc (R Zek Zcc 214) 154) 213) 170) Ttf 46) TWc 30) Zrd 10
    have TCr:= R (R (R Tzc (R TAc (R Tln Zdn 95) 94) 92) Tna 82) Tma 74
    have TDr:= R (R TJg Trg 125) Tpg 123
    have TEr:= R Tck ZId 92
    have TZr:= R Twr Toe 41
    have Tps:= R (R TTh (R ZCk TEr 76) 124) TEc 12
    have Tws:= R (R (R (R (R TDp (R TSh (R (R (R (R (R (R TSh (R (R Tln (R (R (R (R (R TDp (R TGp (R (R (R (R (R TCp (R (R (R (R (R (R (R TEg (R (R TRf ZRd 80) TBf 110) 92) TDe 106) (R u70 Zmd 70) 102) Tma 74) Toa 98) (R u70 Zld 70) 78) (R (R (R (R ZLk (R ZKk (R Twr Tpe 41) 42) 43) ZAb 106) Zoe 107) Zle 44) 108) 12) TEr 76) Tca 81) Tda 97) Tba 73) 124) 26) TCr 90) Tda 97) Tba 73) Tca 81) 95) TDr 105) 112) (R TGp Tvg 124) 123) Tda 97) Tba 73) Tca 81) Tps 28) 112) 26) TCr 90) Tda 97) Tba 73) Tca 81
    have Tct:= R (R ZIk u32 32) (R TUh (R Tws (R (R (R (R (R Tws (R TGp (R (R (R (R (R (R (R TKg (R TDp (R (R (R (R TSh (R (R (R ZLk (R TCp (R (R TIp (R (R (R TDe Toa 98) Tma 74) ZAb 108) 106) (R (R (R (R Tsm (R Tuc (R Zbk (R Zoc Zdc 205) 206) 154) 171) Zrd 10) Zoo 44) Tne 41) 42) 12) 43) TEr 76) ZWc 107) 112) (R TSh Tps 112) 28) TWc 30) Trg 105) 26) 125) (R (R (R Tzc ZQh 92) Tna 82) Tma 74) 90) Tvg 123) ZOi 47) Tda 97) Tca 81) Tba 73) 124) 111) Tda 97) Tca 81) Tba 73) (R (R (R (R (R TOa Zif 67) Zjf 72) (R TSh ZHb 112) 103) ZQd 79) ZPd 87) 95) 111) 127) 96
    have Tlt:= R Tdq Zvo 108
    have Tot:= R (R (R u70 ZBa 70) u69 69) Tct 66
    have Tpt:= R (R (R Tdg Thp 83) Tip 99) Tct 66
    have Tqt:= R Tip Tct 66
    have Ttt:= R Tfp Tct 66
    have Tut:= R (R Tka (R u71 ZJf 71) 67) Tct 66
    have TCt:= R TCe ZHa 74
    have TFt:= R Zbg (R ZMa (R TDo TVa 73) 74) 75
    have TVt:= R Tzi (R TBi (R Twi (R (R (R (R TTf TRa 80) TTa 104) (R (R (R TUf Thn 110) TTa 104) TRa 80) 111) (R (R (R (R Zzp (R (R (R (R TSf (R (R (R (R (R Twi TTf 112) Thn 111) TTa 104) TRa 80) (R Twi (R (R (R Tzi (R TBf ZAb 106) 124) Tya 78) Tza 102) 112) 108) 110) TTa 104) TRa 80) ZWc 111) 107) (R (R (R Zhl (R Zyp (R (R (R (R Txe (R Zbf (R (R TYf Zdf 178) ZUe 211) 212) 170) Ttf 46) Twd 34) Tne 41) 36) 42) (R Tqi (R Tzi (R (R (R (R Tzi (R (R TWf (R (R Zyp (R Twi Zvo 112) 100) (R (R Zhl Tol 106) Twd 42) 36) 34) Zjp 178) 124) (R (R Tzi (R (R (R Zup (R (R (R (R Tnd (R (R (R Twi (R (R (R Zzp (R Zcl (R TBc Tfb 11) 12) 43) ZNi 76) Zoe 107) 112) (R (R Zcl (R Twi ZNi 112) 76) TFc 12) 28) Zei 31) 95) TRa 80) TSa 88) Zgk 155) 20) (R (R (R ZLg (R Txi Zdj 115) 116) TQa 68) TSa 88) 84) (R Tzi (R (R Zzp (R Twi Zoe 112) 107) Tug 43) 124) 59) 124) ZOc 208) 207) Zvd 82) (R (R (R Zup (R Zel TSb 26) 20) ZQh 90) ZUh 84) 92) 124) 96) 18) Zle 44) 43) Zvo 100) ZAb 106) 108) 112) 127) 124
    have TYt:= R (R Tyc ZHa 74) Zkb 92
    have Tfu:= R (R Tzc ZRh 92) ZHa 74
    have Tju:= R (R (R TOa (R u71 ZWg 71) 87) Tta 67) TVt 72
    have Tnu:= R (R (R (R Tpt Tvp 81) Twp 97) Tup 73) TVt 72
    have Tru:= R (R Tdg ZEg 83) TVf 113
    have Tsu:= R (R TJg ZFo 111) Tzg 123
    have TAu:= R ZGn (R ZHn (R (R TCd Toa 66) TZd 102) 104) 98
    have TGu:= R (R (R (R (R Tfp Twp 97) Tvp 81) Tct 66) Tup 73) TVt 72
    have TIu:= R TUi ZPd 96
    have TPu:= R TTf ZSa 80
    have TRu:= R TEg Tvg 123
    have TUu:= R (R (R Tot Zzo 78) ZCc 102) TVt 72
    have TWu:= R TFo TVa 73
    have Tev:= R TRf (R TTf (R TJo (R u70 Zbe 70) 102) 104) 110
    have Tlv:= R Tot TVt 72
    have Tmv:= R Twp TVt 72
    have Tnv:= R Tup TVt 72
    have Tov:= R Tvp TVt 72
    have Tqv:= R (R TKg Tpg 123) Trg 125
    have TAv:= R Tml (R (R (R Ttc TWc 30) TSb 18) Trk 154) 178
    have TEv:= R (R Tlv Zlb 86) ZOd 78
    have TFv:= R Zno (R Zko Tpg 105) 123
    have TQv:= R (R (R (R (R Tka ZYk 67) ZLk 66) Tov 81) Tnv 73) Tmv 97
    have Tcw:= R (R TOj (R u45 (R u29 Zdg 29) 45) 9) (R u45 (R u29 ZGm 29) 45) 14
    have Tnw:= R (R (R (R (R Tka (R Ztp u63 63) 67) TUh 66) Tmv 97) Tnv 73) Tov 81
    have Tww:= R (R (R (R Zsn u114 114) Toa 66) TZd 102) ZDn 100
    have TDw:= R (R (R (R (R (R Tka (R Zqp u48 48) 67) TSh 66) Tup 73) Tvp 81) Twi 72) Tmv 97
    have TKw:= R TKg Tyg 123
    have TNw:= R Ttt TVa 73
    have TSw:= R Twj (R Tsj (R TJi Zoo 12) 42) 43
    have Tax:= R (R Zje Zoe 108) Txg 123
    have Thx:= R (R (R (R Tml TLn 178) TSb 18) ZFh 28) TWc 30
    have Tkx:= R (R TRf ZSa 80) ZBb 108
    have Tmx:= R TCt Zuo 108
    have Tnx:= R (R ZTm Zdh 88) ZPm 83
    have Txx:= R (R Tyc TEv 94) ZHd 92
    have TGx:= R TRu ZQh 92
    have TRx:= R (R (R ZTm Zxg 82) ZHd 92) Zeh 88
    have TSx:= R (R (R (R (R TDe Tse 105) Zso 108) ZHa 74) (R Tmx (R TYt (R TEv Tbe 102) 94) 110) 98) Tse 105
    have TTx:= R (R (R (R (R (R TYf Twd 34) TSb 18) Tyk 178) Twd 34) Zrd 10) Zme 44
    have Tly:= R Tck ZTh 92
    have Tqy:= R Ttj (R Toj (R Tbj (R TTi (R TKi TTx 12) 20) 26) 36) 42
    have Tsy:= R Tax ZYd 99
    have Tvy:= R (R Zbg Zlm 68) Zan 92
    have TVy:= R Tnd ZPd 95
    have Tfz:= R TOo (R TDo Tia 73) 97
    have TjA:= R (R (R (R ZVm (R (R Tyc (R (R (R Tuo (R Tzj Zwo 112) 108) TVo 124) Zgn 80) 94) Zan 92) 88) (R (R Tzc (R (R Tyc (R Txx (R (R (R (R (R (R (R (R Tzc (R (R (R (R (R (R ZEm (R Tuo (R (R TBg (R TCo TVy 87) 127) Zgo 107) 108) 75) (R (R Tuo ZVh 92) Zxo 108) 124) Zlm 68) Zan 92) Zwg 81) ZSm 88) 82) Zan 92) (R (R (R (R (R (R (R (R (R (R Too (R ZVm Zgn 88) 80) (R (R Thp Tct 66) (R u65 Zog 65) 81) 83) Ttt 75) Zlm 68) Zan 92) (R (R Tnd (R (R Zcn u93 93) u91 91) 95) (R (R Too ZMm 80) Zwm 75) 79) 73) (R (R ZFn (R Zkn TXd 101) 104) Zon 98) 97) ZMo 99) ZQm 87) Tyg 127) 115) (R (R Tzc (R (R Tyc (R Txx (R (R (R (R (R (R (R ZFm (R (R (R TCo (R (R TBg (R Tln (R ZHo u109 109) 111) 127) TNa 103) 87) (R (R TDj Tyg 127) TVo 124) 115) Zre 107) 108) (R (R (R (R TCo (R (R (R ZHn (R ZGn (R (R (R ZSn u120 120) TTa 72) TZd 102) 98) 104) (R Tfz Zjo 107) 99) TNa 103) 87) (R (R (R (R (R (R (R (R Thp Tup 73) Twp 97) Tct 66) Tvp 81) TVt 72) (R ZHn ZPn 104) 103) ZMo 99) ZQm 87) 115) ZDm 108) Zlm 68) 75) TVo 124) Zen 95) ZMm 79) ZSa 112) Zlm 68) 102) 94) Zwg 81) 82) Zan 92) 80) ZSm 88) Zlm 68) Tpg 105) Tog 113) 102) 94) Zwg 81) 82) Zan 92) 83) Zan 92) Zlm 68
    have ToA:= R (R Tlv (R Twc Zxg 82) 86) TEv 94
    have TvA:= R (R (R Tuo (R ZHn (R ZGn (R (R ToA TZd 102) ZNm 78) 98) 104) 80) Zlm 68) Zan 92
    have TEA:= R (R Tzj Zxo 124) Zwo 112
    have TIA:= R (R Tlv (R Zhn Zeh 88) 86) TEv 94
    have TkB:= R (R (R (R (R (R (R TGu (R (R TvA (R (R (R (R TDo (R (R (R ZEe u119 119) ZXd 99) TAg 123) 107) (R ZGn (R TAu Tqd 97) 98) 113) Zqm 73) ZHa 106) 74) Zxn 99) 103) (R (R (R (R (R (R (R (R (R Tut (R Tuo (R (R (R ZHn (R ZGn (R TIA TZd 102) 98) 104) Zrm 78) Zvn 99) 74) 97) ZMm 80) TEb 95) Zwm 73) TEA 108) (R (R ZUm ZCg 83) Zwg 82) 81) Zlm 68) Zan 92) ZNo 116) 79) (R (R ZVm Zdh 88) ZQm 83) 87) ZNo 116) Zlm 68) Zan 92) TEA 108
    have TpC:= R (R (R (R (R (R Tuo (R (R TvA (R (R (R TGu (R (R (R TDo (R (R (R ZVm (R (R TDj Tln 127) Zfn 95) 88) TCo 83) Tha 81) 73) (R (R ZHn Tfe 99) Tee 104) 111) Zwn 107) 103) (R (R TvA (R (R (R (R (R (R (R (R ZLg Zlm 68) Zan 92) (R ZVm (R (R (R TCo (R (R Tfz TLa 79) TNa 103) 87) (R (R (R (R (R (R Zke Ttt 75) Tqt 99) Zio 111) Zho 105) Zun 97) Zxm 73) 107) Zwg 81) 83) 82) Zdh 88) Zlm 68) Zan 92) TkB 115) TjA 123) 99) TEA 108) 87) (R (R (R ZEj u122 122) ZSh 92) ZOo 116) 124) 99) TjA 123) 80) (R (R (R (R (R (R (R (R (R (R TNw (R (R ZGn (R TDo Zun 107) 99) (R TNw (R (R (R Tlv (R (R (R ZVm TCo 83) (R (R (R (R ZVm (R Zhn Tju 95) 83) Zdh 88) TLa 79) TNa 103) 87) Zeh 88) 86) TEv 94) Zon 102) 97) 98) 97) (R (R (R (R Tov (R TDo (R TAu Zwn 99) 107) 103) (R ZUm ZPm 83) 87) Zwg 82) Tja 97) 81) ZBm 80) Zrm 78) Zqm 73) ZHa 106) Zlm 68) Zan 92) TEA 108) TkB 115) 74) Zlm 68) Zan 92) TEA 108) TkB 115
    have TIC:= R (R (R (R TpC (R (R (R (R (R (R TpC (R (R (R (R Tuo (R (R (R (R ZLg (R ZUm (R TCo (R u71 Zab 71) 87) 83) 88) (R (R (R Zoi u128 128) ZZm 94) TEb 95) 82) TkB 115) Zlm 68) 74) ZMm 80) Zan 92) TEA 108) 79) (R (R TAu TOo 99) Tja 97) 81) (R (R (R Tuo ZHa 74) Zuo 108) ZRh 92) 106) ZMm 80) Zym 107) TMa 103) 79) Zlm 68) TEA 108) TkB 115
    have TSC:= R Tzj ZRn 112
    have ToD:= R Tzj ZSa 112
    have TDD:= R (R (R (R TIC (R (R (R (R (R (R TFt ToD 80) (R TIC (R (R (R (R (R (R (R Tuo (R (R (R (R TIA (R (R (R TNw (R (R ZEn TSC 104) Zon 98) 97) (R (R TIA (R (R (R (R Tzj (R (R ZEn (R ZRi (R (R TCd Tbe 102) Toa 66) 110) 98) ZRn 104) 112) Tja 97) ZOo 124) TFb 111) 102) TEb 95) 81) ZOo 124) 102) TEb 95) (R (R (R (R Tzj ZRi 112) TFb 111) (R (R (R (R ZAo u109 109) u126 126) (R (R (R ZBo u109 109) u126 126) TCa 78) 102) TPu 112) 110) ZCn 104) 99) Zrm 78) 74) TFb 111) ZMm 80) Zlm 68) Zan 92) TEA 108) ZOo 124) 116) 79) Zlm 68) Zan 92) TEA 108) ZOo 124) 116) (R (R (R TDe (R Tmx (R Txx Tbe 102) 110) 98) (R (R (R Tzc (R Ttt Zwg 81) 82) Tue 73) Tte 97) 105) ZHa 74) 106) Zan 92) TEA 108
    have TVD:= R Ttt (R (R (R TGu (R (R ZEn (R (R Txc TEv 94) ZPn 102) 104) Zwn 99) 103) Tnx 87) Zwg 82) 81
    have TcG:= R (R ZRl Toe 42) Tpe 43
    have TmG:= R (R (R (R (R (R (R TFv Ttt 75) Tqt 99) (R TDw (R (R (R Tnw ZDo 103) ZEo 79) ZWc 127) 112) 111) Tov 81) Tnv 73) Tmv 97) (R TDw Zoe 112) 108
    have TnG:= R (R Tlq Tpe 41) Tug 59
    have TLG:= R (R (R (R (R TGp Tvp 81) Twp 97) TVt 72) Tnv 73) (R (R (R TOa (R ZVk u32 32) 67) TVt 72) (R (R Tnw (R (R (R Tuq (R TCg (R (R (R TOa (R Zrp u51 51) 67) TVt 72) (R (R (R (R (R (R (R (R Tka ZSk 67) ZEk 66) Tvp 81) Twp 97) TVt 72) Tnv 73) (R (R TQv TnG 43) TmG 107) 20) Zdj 84) 115) 116) 26) TGx 90) Tvg 123) 127) (R (R (R (R TDw (R (R TIp (R (R (R TQv (R (R (R (R (R (R (R Tka ZWk 67) ZJk 66) Tov 81) Tmv 97) Tnv 73) TYn 36) Tug 59) 43) TmG 107) Zvo 100) 42) ZAb 106) 112) Tnv 73) Tmv 97) Tov 81) 108) 96) 124
    have TcH:= R (R (R (R (R (R (R (R TCg (R (R TCj Twg 115) Tvg 127) 123) (R TEg (R Tev (R (R TRc (R Tln ZRd 95) 96) Zdj 84) 80) 92) 116) Tsy 103) Zoe 108) TAg 123) Trg 105) Zkh 90) ZWc 111
    have TeH:= R (R TLG ZFo 103) ZGo 79
    have TAH:= R (R (R TLG (R (R Tka (R u71 ZKf 71) 67) Tct 66) 87) (R (R Tka (R u71 ZLf 71) 67) Tct 66) 103) Tut 79
    have TFH:= R TJi (R Tsj (R Tnj Zme 36) 42) 12
    have THH:= R TSw (R TFH ZXd 100) 107
    have TmI:= R (R TLG ZPd 87) ZQd 79
    have ToI:= R (R TAH Tve 97) Twe 73
    have TqI:= R (R TLG ZPi 79) ZHb 103
    have TKI:= R (R (R (R Zlo ZWc 111) Zoe 108) Txg 123) (R TDr ZWc 111) 105
    have TOI:= R TUn Tpe 41
    have TSI:= R (R (R Tyj (R ToI (R (R (R TDr (R TKg (R (R (R Tov ZPd 87) ZHb 103) (R u71 Zig 71) 79) 95) 111) Tpg 123) Trg 125) 81) 112) (R (R (R TKw (R TLG ZQd 79) 95) Tsu 103) (R TKw ZPd 95) 87) 115) Trg 125
    have TeJ:= R (R Tgj (R (R (R (R (R TEg (R TDr Zdo 111) 108) TRc 92) (R ToI (R (R (R (R (R (R (R Zcj Zdj 116) ZCg 83) TVf 113) Twg 123) (R TCg Zeo 108) 99) Zdj 116) Txg 123) 81) 84) Txg 123) TSI 96) 115) TSI 96
    have TDJ:= R (R TAj TeJ 127) (R (R (R Tij TeJ 127) (R (R TEg (R (R (R (R Tqy Tse 106) TeJ 127) ZTn 41) ZUh 84) 92) Txg 123) 96) Zoe 108) 112
    have TEJ:= R TDJ Tiq 76
    have TGJ:= R Tev ZCm 80
    have TQJ:= R (R Tfj TEJ 96) (R (R TDJ (R Tij (R (R (R (R Tck (R TKI (R TGJ Tsu 103) 75) 92) ZWc 111) Trg 125) Zse 108) 127) 76) TEJ 96) 112
    have TnK:= R (R (R Zje ZYd 99) Zpo 108) TAg 123
    have ThL:= R (R (R ZUp (R (R ZRl (R (R (R Thl Ttf 46) Zle 44) TcG 41) 42) ZAb 106) 36) Zvo 100) Zoe 107
    have TiL:= R (R Thl Toe 41) Ttf 46
    have ToL:= R (R (R ZZp u51 51) (R (R (R ZWp u51 51) (R (R TYn (R (R Zcq u51 51) Tug 43) 59) Zoe 107) 36) Zvo 100) 42) ZAb 106
    have TaM:= R ThL (R (R (R (R (R (R (R (R ThL (R (R (R (R (R (R (R ZTp (R ZFp (R (R (R (R (R Zyb (R (R (R (R (R (R Ztn u39 39) u51 51) Tqa 3) (R TPn Tud 34) 33) Zfp 163) (R TFa (R Zep Zdp 203) 135) 204) 35) Tfb 11) (R (R Zyb (R u7 (R u1 Zjm 1) 7) 11) Tqa 35) 3) Zxp 8) (R (R (R Zxb ZIa 11) TDf 47) Tpe 41) 15) 12) 42) Zle 44) ZNi 76) Zvo 100) TcG 41) ZAb 106) Zoe 107) 43) (R (R Znl TiL 42) (R (R (R (R (R ThL (R Tln (R Tsm ZOi 47) 111) 43) TcG 41) Zoe 107) ZAb 106) Zle 44) 12) 36) ZNi 76) ZAb 106) Zle 44) (R Zok (R (R TIm TcG 41) Zoe 107) 208) 171) ZAb 106) Tug 59) 43
    have TjM:= R Zql (R Zul (R Zjl TZr 12) 42) 26
    have TPM:= R ToL (R TaM (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R ZFp (R ZGp (R Znl (R Tlr Tug 59) 42) 43) 36) ZNi 76) Zvo 100) TcG 41) ZAb 106) Zoe 107) (R (R (R ZBl (R ZGp (R Zvl (R ZUp (R ZRl TTx 42) 36) 20) 12) 26) Tgr 43) (R (R Zql TEc 26) TFc 20) 28) 12) (R (R TDg Zdj 116) Twg 123) 84) (R ToL (R (R (R (R (R (R (R TjM (R (R Tdj (R TEi (R Tcj (R (R Tdj (R TEi (R TUi TZr 26) 12) 42) Zme 44) 36) 12) 42) Tro 96) 84) (R (R ZMp (R ZTp (R ZFp TZr 12) 42) 26) (R (R ZAl TAv 26) TiL 42) 36) 20) Zyh 28) Zle 44) ZNi 76) Zvo 100) ZAb 106) 115) 92) ZNi 76) Zvo 100) TcG 41) ZAb 106) Zoe 107) Zei 31) 95) 115
    have TZM:= R (R (R (R (R (R TaM (R (R ToL (R TPM (R (R TMi (R TEi (R (R TEi (R Tej Tgr 43) 12) TFc 28) 12) 20) TDk 84) 90) 115) Zei 31) 95) TcG 41) ZNi 76) ZAb 106) Zoe 107) Tvg 123
    have TUN:= R ToL (R (R TPM (R (R TaM (R (R (R (R (R (R ThL (R (R Znl (R Zul (R Tgr TFc 28) 20) 12) (R TaM (R TZM (R (R (R (R TLG (R TPM (R (R (R (R (R TPM (R (R (R Tye Ttf 46) Toe 41) (R (R (R Zbf (R (R TZM (R (R (R TIg (R TXf (R (R Txc Zvd 82) ZKd 94) 18) 30) Ttf 46) ZQh 92) 96) TUj 178) 212) Zgf 190) (R Zaf Zbc 209) 210) 170) 90) Zle 44) (R (R Tyc (R Tzc (R (R (R TEv (R (R (R TSf (R (R TIg (R Zgf (R (R TXf Zqk 178) Zbc 209) 210) 190) Ztf 46) 110) ZQn 104) Zvd 18) 102) (R (R TGo (R u70 ZHm 70) 78) Zen 96) 80) ZKd 30) 82) 94) ZHc 74) 10) ZNi 76) ZQh 92) 90) 103) ZQd 79) TqI 111) ZPd 87) 96) 95) 42) 43) ZNi 76) TcG 41) ZAb 106) Zoe 107) Zei 31) 95) TDk 84) 90) Tvg 123) 115
    have TVN:= R (R THn (R (R Zql (R (R ZMp (R (R (R (R (R TqI (R ZBl (R (R (R (R (R (R (R TPn (R (R (R (R (R (R TXf (R (R ZAl (R ZMp Tkl 36) 42) (R (R (R TBe (R TOk Tcw 13) 110) TPb 17) TRb 22) 106) 18) Ttd 33) Tvd 38) ZTd 98) Zpk 178) Zcf 173) 34) Tkk 206) Tdp 210) Tug 59) Tqv 105) TIu 95) Tpe 41) 43) 87) ZWc 107) ZOi 47) Zop 3) Zvp 8) 36) Tlt 100) 20) Zdj 84) 116) TUN 108
    have TbO:= R (R (R Tln (R TEg (R (R TVN TAv 26) Zyh 28) 92) 111) Tvg 123) TUN 108
    have TLP:= R (R (R (R THn (R TEg (R (R Zql (R (R (R THn (R (R (R (R (R Ztl (R (R TEg (R (R Zvl (R (R (R (R (R Tap (R TPn (R Zul (R (R (R (R (R (R TXf (R (R (R (R (R (R Zjl (R TMi ZId 96) 76) Tgr 12) (R (R Tln (R (R (R TBe TOk 110) ZOi 47) Tqv 105) 111) Zei 95) 31) Tcw 13) (R u50 Zqg 50) 17) (R TXf (R u50 Zug 50) 18) 22) 18) Tvd 38) Ttd 33) ZTd 98) (R Zip Zcc 213) 173) Zpk 178) 106) 34) 214) Tkk 206) TYn 42) Tpe 41) Tug 59) 43) (R (R (R (R TEg (R TKI (R (R (R Tjn (R (R TcH TGJ 76) Tsy 103) 125) TQJ 105) ZWc 111) 75) 92) Tvg 123) TUN 108) Tlt 100) 107) 92) Tvg 123) 36) Tlt 100) Zdl 8) ZRk 3) Zdj 84) 116) TUN 108) Zyh 28) 26) Zdj 84) 92) 116) (R (R (R TbO (R (R (R (R ZBl (R (R TKI (R (R (R (R (R Tuq TIu 87) Tsy 103) TEb 79) TQJ 105) ZWc 111) 75) Tlt 100) 107) TAv 26) (R TEg Zyh 92) 28) (R (R (R TbO (R (R (R (R (R TEg (R (R (R (R (R TPn (R TJg (R Zkl (R (R (R (R (R TIg (R TUi TWc 26) 30) (R (R (R (R Tdj Ttf 42) TBe 106) Ztf 110) Trg 105) 46) ZId 96) ZTd 98) Zzk 190) 76) 125) 34) Tkk 206) Tgr 12) TVN 111) Tpe 41) 92) TnG 26) Tvg 123) TUN 108) Zei 31) 95) Tug 59) (R (R (R Zkl TFc 12) TDc 26) (R (R TUi TEr 96) TDc 26) 76) 28) 43) 95) Tvg 123) TUN 108) 20) Tvg 123) TUN 108
    have TVP:= R Tln (R (R (R Tev (R TGo (R Tev (R (R (R TPf TJo 104) (R u70 ZIm 70) 110) TCa 102) 80) 78) 80) (R Tev (R u71 Zgg 71) 80) 79) (R (R (R (R Zmi u93 93) u91 91) TMa 79) TNa 87) 103) 95
    have TcQ:= R (R Tgj (R (R (R (R THn (R (R Tig (R TEg ZUh 92) 84) Tvg 123) 116) TUN 108) (R (R (R (R TEg (R (R (R (R ZKp u51 51) (R (R ZOp u51 51) TAv 26) 20) TLP 115) Zyh 28) 92) Tvg 123) TUN 108) (R (R THn ZOo 116) Zvo 108) 84) 100) TLP 115) 96) TLP 115
    have ThQ:= R (R (R TcQ (R (R THn (R Tgj ZJe 115) 116) TLk 96) 90) TUN 108) Tvg 123
    have TiQ:= R Tgr Tpe 41
    have TCQ:= R (R (R TcQ (R (R (R (R (R (R TcQ (R (R (R (R (R TVP (R (R Tcj (R TEi (R Tej (R TOI Zzb 44) 43) 12) 36) ZOi 47) 111) TLk 96) Tly 76) TUN 108) Tvg 123) 90) ThQ 100) (R TVP ZWc 111) 107) ThQ 100) Tly 76) TLk 96) 90) Tvg 123) TUN 108
    have TFQ:= R (R (R Zje Tzg 123) (R Tev (R TTf Tde 104) 103) 99) ZWc 111
    have THQ:= R (R Tij TCQ 127) Tiq 96
    have TQQ:= R (R (R (R Tax (R Zmo (R (R (R (R TDe TAo 98) (R TFo Tia 73) 97) TWu 74) ZEo 79) 75) 111) Txg 123) Zoe 108) Tse 105
    have TRQ:= R (R (R (R (R u121 Zbd 121) u122 122) u89 89) (R (R (R (R Zap u126 126) u117 117) u109 109) u93 93) 125) ZLo 113
    have TdR:= R (R (R (R (R (R Tfq (R TEg (R (R (R (R (R (R (R TBe Zro 108) Tse 105) (R (R (R TUf (R TPf (R TGo (R u71 ZKm 71) 79) 111) 80) (R (R TJo (R (R (R Zje Tse 105) ZDo 111) Tde 99) 103) TZd 102) 104) (R (R TCe Zzo 110) ZUf 74) 78) 98) Tse 105) TLk 96) ZAb 108) (R (R (R Tig (R TQQ TRQ 99) 115) ZCc 102) ZSh 84) 110) 92) 116) TCQ 127) Txg 123) Zoe 108) THQ 76) Tse 105
    have TLR:= R TSi (R TTi (R TQi TCQ 112) 127) 124
    have TNR:= R Tij (R Tfj TCQ 112) 127
    have TOR:= R (R (R ZOl u32 32) u60 60) TNR 124
    have TQR:= R TCj (R Tyj TCQ 112) 127
    have TRR:= R TQR ZJe 115
    have TzS:= R TQR (R TNR (R (R (R (R (R TTi (R TAj (R Toj (R (R (R (R Tbj (R Ttj (R TLk ZAb 108) 106) 90) Tkl 42) Tml 26) (R Zkp (R (R (R Ttj (R (R (R (R Txe (R (R Zbo u58 58) (R (R (R TKi (R (R (R ZMa ZSa 80) ZNi 108) ZId 92) 76) ZHc 74) Zme 12) 10) 44) Ttf 46) (R Ttj (R Toj Twd 36) 42) 34) Tvq 41) 42) (R (R (R (R (R (R Tbj Tlq 26) (R Txj Tug 43) 59) (R Txj Tpe 43) 41) TLk 90) (R (R (R (R (R (R Tax (R Zmo (R (R TQQ (R (R Tao ZCc 110) TWu 74) 102) ZEo 79) 75) 111) (R Tfq (R (R (R (R Tao (R TDe (R (R (R TAo Tod 97) ZBn 100) ZCc 102) 98) 110) Zoe 108) Tse 105) (R Tfq (R (R (R (R (R (R (R Tfq (R (R (R (R (R (R (R (R TDe (R (R TDe (R (R Zsm Tma 66) (R TDe (R TBe TBb 110) 74) 78) 74) (R (R (R TKk (R Zmo (R (R Zyn Tua 67) Tfe 103) 99) 111) Tia 97) TVa 75) 73) 74) Txg 123) Tse 105) TRQ 115) TCQ 127) THQ 76) Tse 105) TdR 90) 116) Zoe 108) Txg 123) (R (R (R (R (R (R (R TKk (R Zmo (R TRo Tfe 103) 99) 111) Txg 123) Tse 105) Zro 108) (R TRo (R TWu TMa 79) 103) 75) (R (R (R (R (R TQi (R TMi (R TTi (R (R (R (R Zql (R TJg TcH 125) 26) Tiq 76) ZWc 111) (R (R TLk Zoe 108) Txg 123) 90) 127) 96) 112) Tjq 100) TAg 123) (R Tbj (R (R (R (R TWf TLn 178) TSb 18) TDc 28) TWc 30) 26) 20) Zdj 84) 115) ZTd 34) 98) TCQ 127) THQ 76) TdR 90) 116) 74) 116) 99) Txg 123) Zoe 108) THQ 76) Tse 105) 107) ZAb 108) 106) TAk 170) 214) 178) 36) 112) 20) Twg 123) (R (R (R ZAa (R u71 (R u65 Zxa 65) 71) 67) (R u70 (R u65 Zua 65) 70) 66) TQa 72) 68) Zdj 84) TRR 100) 96) 115
    have TjT:= R TYi Thx 26
    have TKT:= R TQR (R (R TzS (R (R TQi (R TNR (R TzS (R (R TQR (R (R (R TIi (R (R (R (R Tqj (R (R (R Tqj (R Tlj Tkl 36) 42) (R (R Zkp (R (R Txe (R TRu Zle 108) 44) TAk 170) 214) Toe 41) 178) TSj 34) 42) (R Tqj Ttf 42) 46) ZId 92) (R (R (R TEg ZId 92) ZMi 108) Tvg 123) 106) 76) (R (R (R (R (R (R (R (R Tln (R (R (R (R (R (R Tuj TiQ 43) (R TLG (R (R TJg (R (R (R (R Tjn (R (R (R Zke (R Tnu ZYd 103) 99) Tqg 113) TDr 105) 125) TAg 123) (R (R (R (R (R Tdg (R (R Zxd u91 91) Tta 67) 83) Twg 123) Zdj 84) (R TFo Tha 73) 81) ZYd 99) 75) Tqg 113) 125) Twg 123) 103) 107) TFc 28) ZQd 79) ZPd 87) Zei 31) 95) Zzm 76) TCQ 112) (R (R TYi (R TGx (R (R Tuj (R (R TeH (R (R Tqj (R (R (R (R (R TWf Tyk 178) (R (R (R Tzc (R Tyc (R (R (R ZAg u114 114) Tna 66) (R u70 ZRg 70) 86) 94) 82) ZQh 92) ZHc 74) 10) Toe 41) Tru 81) TSj 34) 42) Zfo 99) 87) Zro 106) 107) (R TOI ZOi 47) 43) 108) 90) Thx 26) 111) Twg 123) Zdj 84) TCQ 112) (R (R (R TjT TGx 90) Zle 108) TCQ 112) 44) 12) TRR 100) 115) TCQ 112) 127) 96) 20) TCQ 112) 127) Zdj 84) 115
    have TOT:= R (R TDg Txg 123) TKT 116
    have TnU:= R (R (R (R TQR (R TNR (R TOT (R (R (R (R (R (R (R TjM (R TIi TjT 12) 20) (R Tqj (R Tlj (R TIi Zme 12) 36) 42) 44) Zyh 28) ZQh 90) ZUh 84) Tjq 100) ZId 76) 92) 96) 115) (R TQR (R TNR (R TOT (R (R (R (R (R (R (R (R (R Tqy Tvq 41) Tpk 106) TCQ 127) Twg 123) ZQh 90) ZUh 84) Tjq 100) TKT 116) ZId 76) 92) 96) 115) 112) Tfq 106) TKT 116
    have TxU:= R Tfj (R TQR (R (R (R (R TAj (R TYi (R (R TDg Tvg 123) ZQh 92) 90) 127) (R (R (R Tuj (R TQi (R TYi TnG 26) 20) 43) TnU 107) Zkh 90) 26) TKT 116) Tro 84) 115) 96
    have TNU:= R TxU (R (R Tij (R (R TxU (R (R Txj (R (R TQR (R (R (R (R (R (R (R Ttj (R (R Toj Tlr 36) (R Ttj (R Txj Tne 43) 42) 41) 42) (R (R Tbj (R TTi Tlq 20) 26) (R (R (R TGg ZOo 116) ZUh 92) Zvo 108) 84) 100) TcG 41) (R TDg ZQh 92) 90) Tpk 106) TKT 116) Twg 123) 115) Tug 59) 43) TCQ 127) 112) TnU 107) 96) TCQ 127) 112
    have TPU:= R TDj TNU 124
    have TSU:= R (R Zuc u60 60) (R (R ZDp u63 63) (R (R ZAp u48 48) TCQ 112) 127) 124
    have TTU:= R Tzj TNU 124
    have TUU:= R (R (R Zhq u51 51) u60 60) TNU 124
    have TVU:= R (R (R (R TLG (R TJg ZHb 111) 103) (R TKg ZPd 95) 87) (R (R TLg ZPi 111) ZQd 95) 79) Tyg 123
    have TnV:= R (R Ztc u60 60) (R (R Zpp u48 48) (R (R Zsp u63 63) TCQ 127) 112) 124
    have ToV:= R TLG (R Tln ZPd 95) 87
    have TIV:= R (R (R Taa (R Zcp (R TFj ZTe 196) 195) 129) TSU 8) TnV 3
    have TSV:= R (R (R TRf ZWc 111) ZSa 80) Zpe 108
    have TiW:= R (R Twj Tug 43) TNU 124
    have TjW:= R TJi TNU 124
    have TkW:= R Taj TNU 124
    have TlW:= R Tsj TNU 124
    have TmW:= R Twj TNU 124
    have TnW:= R Tnj TNU 124
    have ToW:= R (R Tsj (R Tnj Twd 36) 42) TNU 124
    have TpW:= R (R TFH (R (R TSw (R (R Tzj (R TSw (R (R (R (R Zje TAg 123) (R TDj ZWc 127) 111) Zle 108) THH 99) 107) 112) (R Tzj (R (R (R (R (R (R (R TFv ZXd 99) Zne 108) (R TDj (R TFo (R TLg TEb 95) 79) 127) 75) (R (R (R (R (R (R (R Tnu (R Tpt Tru 81) 87) ZEo 79) ZDo 103) TAg 123) (R u121 ZEc 121) 113) Tve 97) Twe 73) 111) TAg 123) Trg 125) Twe 73) 112) 105) 107) THH 99) 100) TNU 124
    have TqW:= R (R Twj (R TJi (R Tnj Zzb 36) 12) 43) TNU 124
    have TrW:= R (R TSi (R Taj TDc 26) 20) TNU 124
    have TsW:= R (R Taj (R (R TIg (R Zgf (R Zzk (R Tdp (R (R (R (R (R (R (R u29 ZYh 29) u25 25) u61 61) (R (R (R (R (R u29 Zbn 29) u25 25) u61 61) TWc 30) (R (R TIV (R u53 (R u29 ZMg 29) 53) 17) (R u45 (R u29 Zcg 29) 45) 15) 21) 13) (R u57 (R u45 ZWn 45) 57) 9) (R u57 (R u45 ZVn 45) 57) 33) (R Zik Zdc 205) 157) 41) 206) 210) 190) TWc 30) 26) TNU 124
    have TAW:= R TkW (R TjW TEc 12) 26
    have TtX:= R TAW (R TOR (R TTU (R (R TPU (R TrW (R (R (R Tnd (R (R (R Tzj (R Tln TqI 111) 112) TNU 124) Zdh 87) 88) (R TTU (R TPU (R TOR (R TAW (R (R TmI (R (R (R (R (R TSf (R (R TsW Ztf 46) TiW 59) 110) (R TPu Zpe 108) 107) ZSa 80) Zei 31) ZHb 111) 103) (R TPU (R TTU (R TOR (R TmI (R (R (R (R TAW (R (R TnW (R (R (R (R TlW (R TYn TiW 59) 42) TSV 107) Tkx 106) (R (R (R (R TsW TiW 59) TFQ 107) Zve 108) Ztf 46) 110) 36) ZSa 80) 76) Zei 31) TDr 105) ZHb 111) 103) 96) 112) 127) 104) 76) 96) 127) 112) 95) Zyh 92) 84) 127) ZSa 80) 112) 96) 76
    have TXX:= R (R (R (R Tuo (R (R (R Zbg (R TRf (R TFt TFb 79) 111) 75) (R TFt (R (R TBf (R (R TPu ZRn 104) ZPi 111) 102) TBb 78) 79) 110) (R (R (R Tuo (R TSV (R (R (R (R (R Tvy Zre 108) (R (R ZMa (R Ztm Tma 66) 74) Zxm 73) 75) Zlm 68) Zre 108) TBb 78) 110) 74) ZSa 80) Zwo 108) 107) 74) Zwo 108) ZSa 80) Zlm 68
    have TfY:= R (R TOR (R TrW (R TAW (R TtX (R TPU (R (R TTU TXX 112) (R TPU (R TtX (R TAW (R TrW (R TOR (R (R TTU (R (R (R (R (R (R (R (R (R Tvy Zwo 108) ZSa 80) (R TFt (R (R (R (R Tkx TUu 110) (R (R (R Tnd Zan 92) ZMm 80) Zeh 88) 86) TEb 95) TFb 111) 79) 75) ZSa 80) Zan 92) Zlm 68) Zuo 108) (R (R (R (R (R (R TLG (R (R Zlo Zre 108) Zym 75) 79) (R (R (R (R Zje Zwn 99) Zqo 108) Tzg 123) Tse 105) 103) TeH 111) Tzg 123) Tse 105) (R TVy Zdh 88) 87) 107) ZSa 80) 112) Zyh 92) 96) 84) 76) 100) 127) 106) 127) 100) 76) 84) 96) Zyh 92
    have TIY:= R (R (R (R ToV (R (R (R Tev ZEo 111) ZRa 80) TMa 103) 79) (R (R TnK Tse 105) ZDo 111) 103) Zpo 108) ZWc 111
    have TLY:= R TVU (R (R TIY (R (R (R TEn (R (R (R (R (R Zmo Zqo 108) Tse 105) ZXd 99) TAg 123) (R (R TGu ZFo 103) ZGo 79) 75) 111) (R (R Tdg ZQm 83) Tyg 123) 87) ZXd 99) 100) Tqg 113) 125
    have TjZ:= R TOR (R (R TkW (R TPU (R TUU (R TTU (R TVU (R (R (R (R TTU (R (R TlW (R TkW (R TPU (R TOR (R (R (R (R TIg (R (R Tuc (R (R TIg Zgf 190) (R ZZe Zbc 209) 210) 154) (R TLR (R Zgf (R (R (R TjW (R (R (R TnW TXX 100) Zan 92) Tkl 36) 76) (R Zqk Zbc 209) 178) Zrd 12) 210) 84) 10) 190) TAv 20) TWc 30) Ttf 46) 96) 127) 26) 42) TfY 28) 112) (R (R TLR (R (R TmW (R (R (R (R (R Tmg (R Tuc (R Zbk (R Zuk Zdc 205) 206) 154) 185) (R TPn (R (R (R (R TIg (R TEe Ztf 110) 46) ZTd 98) ZHc 74) Zgf 190) 34) 10) Tdp 210) TiW 59) Tpe 41) 43) TLY 107) 84) TAv 20) 106) Trg 105) TWc 30) 125) 112) 115) 127) 26) TfY 28) 96
    have ToZ:= R (R TIg (R u62 (R u29 ZNd 29) 62) 30) Tvf 46
    have TRZ:= R TUU (R TPU (R TjW (R (R TmW (R (R (R TUn TDf 47) Tpe 41) TqW 44) 43) TIY 107) 12) 127) 115
    have TVZ:= R TTU (R TUU (R TOR (R TPU TVU 127) 96) 115) 112
    have TWZ:= R TVZ Trg 125
    have TJab:= R (R TUU (R TTU (R TPU (R TOR (R (R (R ToV TnK 103) ZWc 111) (R (R Tln ZQd 95) ZPi 111) 79) 96) 127) 112) 115) TWZ 105
    have Tqbb:= R TOR (R (R TLR (R (R TmW (R (R (R (R Tkq (R (R (R (R (R (R TIg (R (R (R TjZ Txc 90) (R (R (R TjW (R TiQ (R (R (R (R Tmg Zxk 185) (R (R (R (R (R (R u53 ZNc 53) u54 54) u49 49) u61 61) (R (R (R (R TFa (R ZXe TQj 196) 135) (R u53 (R u45 ZZd 45) 53) 38) TnV 3) TSU 8) 37) (R Zff ZUe 211) 181) 212) (R u29 ZXh 29) 21) (R u27 (R u29 Zii 29) 27) 15) 31) 12) Zyh 28) (R TjZ TYt 90) 76) 92) ZKd 94) 30) (R (R TOR (R TTU (R (R (R (R (R (R (R (R (R TFj TSU 8) TnV 3) TRZ 15) (R TjZ (R TCt ZBb 108) 90) 76) (R TPU (R TUU (R (R (R TmW (R TBe (R (R TPn ZTd 34) Tpe 41) 98) 43) Zto 108) (R TEn ZWc 111) 107) 115) 127) 100) (R (R (R TQj TSU 8) Tvf 14) (R u62 (R u45 Zvf 45) 62) 38) 196) Ztf 110) TiW 59) TJab 107) 112) 96) TWZ 105) 46) ToZ 14) TRb 22) Zvd 82) Zgf 190) 18) Tdp 210) Tpe 41) TiW 59) 43) TJab 107) 20) (R TUU (R TPU (R TVZ (R TOR (R TTU (R (R (R (R (R TjZ (R (R (R (R Tlv (R Txc Zxg 82) 86) TEv 94) (R (R Tyc ZOd 94) ZUf 74) 78) ZHd 92) 90) (R TmW (R (R TjW (R (R (R (R (R (R (R (R TPn (R TnW (R (R (R (R (R (R (R (R Zyb Tym 171) (R (R TEe (R (R (R (R ZAm ZHc 10) (R (R (R ZQa u32 32) u48 48) (R u6 (R u7 ZEa 7) 6) 8) 16) ZAn 4) Zic 144) 74) ToZ 14) 35) (R (R (R (R TFa Zfc 135) Zac 199) TSU 8) TnV 3) 200) ZTd 98) Zgc 140) Zgf 190) TqW 44) TRZ 15) 36) 34) Tkk 206) Tdp 210) (R TjZ (R (R (R (R TBe (R TCe (R (R Tlv ZUf 78) Zpn 102) 74) 98) Trg 105) Zto 108) TUu 110) 90) 100) Tfb 11) Tpe 41) ZCc 110) TDa 86) 12) TiW 59) 43) 102) (R TjZ (R (R (R Tfu (R (R (R TCe TUu 110) ZBb 108) Zxg 86) 82) ZHa 74) (R Tfu (R (R (R TAH Tue 73) Tte 97) Zwg 81) 82) 105) 90) 76) TLY 107) TWZ 105) 112) 96) 125) 127) 115) 84) 96
    have TEbb:= R (R TTU (R TOR (R TPU (R TUU (R TlW (R (R (R (R TnW (R (R (R Tkl (R (R Zdf (R (R (R Txe Toe 41) Zbf 170) ZUe 212) 211) TpW 44) 178) ToW 34) (R (R (R (R TFQ TDr 105) Zpe 108) ZWc 111) ZSa 80) 76) 36) (R (R TKj Zne 108) TAg 123) 100) ZWc 111) Ttf 46) 42) 115) 127) 96) 112) TWZ 105
    exact Cert123444.empty f (R (R TlW (R (R (R (R TmW (R (R (R TPn (R Tkq (R Tap (R (R (R (R (R (R (R TIg (R TLR (R (R (R (R (R (R (R (R TOj TPb 17) TRb 22) TSU 8) TnV 3) (R (R TjZ TAc 90) (R (R (R (R (R (R ZPf u25 25) ZTj 137) Zcc 213) ZHc 10) (R (R Tcw TSU 8) TnV 3) 13) (R (R TIV (R u27 Zum 27) 9) (R u27 Zvm 27) 15) 11) 74) 9) TPb 17) (R u6 ZWm 6) 22) ZKd 94) 20) 30) (R TOR (R TUU (R (R TlW (R (R (R (R (R (R TmW (R (R TlW (R (R TPn Tne 41) ToW 34) 42) (R (R (R (R (R (R TIg (R (R TjZ (R Tkq (R (R (R (R Twc (R (R Tye Tne 41) ZHc 10) 74) Zgp 170) Zvd 82) Tkk 206) 18) 90) ZKd 94) 30) Toe 41) Ttf 46) TpW 44) (R TjZ (R (R (R (R (R Tzj (R (R Zbg ZSa 80) Zan 92) 112) Zlm 68) (R (R TIC (R (R TDD (R (R (R (R (R (R (R TVD (R (R ZEn (R (R (R (R (R Tuo (R ToA ZNm 78) 80) (R (R (R TIA ZBm 80) Zrm 78) Zan 92) 74) Zan 92) TEA 108) TSC 102) 104) Zun 99) 97) (R TIC (R (R (R TDD (R (R TIC (R (R (R TDj (R Tzj (R (R TTf ZWc 111) Zne 108) 112) 127) ZOo 124) Tww 104) 116) TSx 106) 107) ToD 80) ZOo 124) 116) 98) Zlm 68) Zan 92) TEA 108) Zxm 73) Zym 79) 107) ZOo 124) 116) (R (R TIC (R (R TDD (R (R (R (R (R (R (R (R Ttt (R TVD (R (R (R (R (R (R TGu (R TDj (R (R ZOn u119 119) ZFo 111) 127) 103) Tnx 87) (R (R (R TCd (R u70 ZKn 70) 102) (R u65 Zin 65) 97) Toa 66) 101) (R (R (R (R Zqn u114 114) Toa 66) Tod 97) ZBn 100) 99) Tww 104) Zwg 82) 98) 81) (R (R (R TDD (R (R (R TIC (R (R (R (R (R (R (R ZEn (R (R (R Tlv (R (R TRx (R TCo (R (R ZXm (R u71 ZUg 71) 88) (R u71 ZYm 71) 85) 87) 83) Zxg 82) 86) TEv 94) Zon 102) 98) (R (R Zkn (R (R (R (R (R ZIn u109 109) u117 117) u69 69) (R u71 ZMn 71) 103) TXd 102) 101) Tww 98) 104) (R TDD (R (R (R (R (R (R (R (R (R (R (R Zje (R Zke (R TFo Zre 76) 75) 108) Zun 99) Tia 73) (R ZEn (R (R TGu (R (R (R (R (R ZIo u109 109) (R (R (R Tlv (R (R Tyc Zrm 74) TEv 94) 78) Zkb 92) ZRn 102) 112) TRx 86) ZPd 127) Tju 83) 87) Tee 103) 104) 111) Tqd 98) Tog 123) Zlm 68) TEA 108) Zym 79) Zun 99) Tve 105) 107) 113) Tve 105) Zun 99) Tja 81) Zlm 68) 116) TkB 115) TSx 106) 107) (R (R (R Tuo ZNm 80) Zrm 74) Zan 92) 78) TEA 108) 97) (R (R (R (R (R Zej u117 117) u120 120) u114 114) u126 126) (R (R (R (R (R Zfj u117 117) u120 120) u114 114) u126 126) TDa 86) 102) 118) Zlm 68) Zan 92) Zxm 73) Zym 79) TSx 106) 107) ZOo 124) 116) TEA 108) 95) 75) TVo 124) TEA 108) 90) 76) (R TjZ ZHd 90) 92) 100) 43) Zgf 190) Tdp 210) TiW 59) TEbb 107) Toe 41) 42) Tqbb 106) 115) 96) 84) ToZ 14) Zvd 82) (R u50 Znn 50) 38) Tud 33) Zgf 190) 214) 18) 34) Tdp 210) TiW 59) 43) TEbb 107) Ttf 46) Toe 41) 42) Tqbb 106)
  · intro h36 h43 h45 h46 h52 h54 h55 h56 h58 h60 h64 h93 h100 h114 h115 h117 h120 h190
    have u36:= posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
    have u43:= posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
    have u45:= posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
    have u46:= negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
    have u52:= negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
    have u54:= negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
    have u55:= negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
    have u56:= posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
    have u58:= negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
    have u60:= negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
    have u64:= negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
    have u93:= negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
    have u100:= negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
    have u114:= posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
    have u115:= posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
    have u117:= negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
    have u120:= negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
    have u190:= posOk (f:=f) (i:=190) ((endpointIff z 61 (by decide)).mpr h190)
    have u1:= ZRc
    have u65:= Zaa
    have u6:= Zba
    have u70:= Zca
    have u7:= Zda
    have u71:= Zea
    have u107:= (R u43 Zkq 43)
    have u109:= (R u45 ZUc 45)
    have u50:= (R u114 ZWi 114)
    have u51:= (R u115 Zxf 115)
    have u57:= Zha
    have u121:= Zia
    have u206:= (R u190 Zzk 190)
    have u207:= (R u190 ZAk 190)
    have u208:= (R u207 Zlq 207)
    have u210:= (R u190 Zgf 190)
    have u205:= (R u206 Zmq 206)
    have u191:= (R Znq u208 208)
    have u5:= Zna
    have u69:= Zoa
    have u41:= (R u57 (R u45 (R u43 ZFi 43) 45) 57)
    have u113:= (R u121 (R u115 (R u114 Zpa 114) 115) 121)
    have u209:= (R u210 Zbc 210)
    have u140:= (R ZPc u208 208)
    have u148:= (R Zoq u208 208)
    have u154:= (R ZZe u209 209)
    have u155:= (R Zkc u205 205)
    have u157:= (R Zik u205 205)
    have u170:= (R Zaf u209 209)
    have u171:= (R Zoc u205 205)
    have u173:= (R Zpq u205 205)
    have u181:= (R Zrc u205 205)
    have u184:= (R Zsk u208 208)
    have u185:= (R Zuk u205 205)
    have u40:= (R (R (R (R (R (R u56 Zqq 56) u55 55) u54 54) u52 52) u64 64) u184 184)
    have u24:= (R (R (R (R (R (R u56 Zhj 56) u55 55) u54 54) u52 52) u64 64) u184 184)
    have u8:= (R u24 (R u6 (R u7 Zrq 7) 6) 24)
    have u88:= (R u24 ZZg 24)
    have u104:= (R u40 Zsq 40)
    have u39:= (R u56 (R u36 (R u40 Zwb 40) 36) 56)
    have u38:= (R u56 (R u36 (R u40 Ztq 40) 36) 56)
    have u48:= (R u56 (R u36 (R u40 Zuq 40) 36) 56)
    have Tca:= R (R u1 Zdd 1) u5 5
    have Tja:= R u65 Zhd 65
    have Tla:= R u65 ZAf 65
    have Tma:= R (R u65 Zta 65) u69 69
    have Tna:= R u6 (R u1 Zxq 1) 6
    have Toa:= R u6 (R u1 ZBf 1) 6
    have Tpa:= R u6 (R u1 ZCf 1) 6
    have Tqa:= R u6 (R u1 Zyq 1) 6
    have Tra:= R u70 (R u65 Zua 65) 70
    have Tsa:= R u70 (R u65 Zva 65) 70
    have Tta:= R u70 (R u65 Zwa 65) 70
    have Txa:= R u71 (R u65 Zxa 65) 71
    have Tya:= R u71 (R u65 Zid 65) 71
    have Tza:= R u71 (R u65 Zya 65) 71
    have TAa:= R u71 (R u65 Zjd 65) 71
    have TFa:= R (R (R (R u6 Zkd 6) u5 5) u8 8) u38 38
    have TGa:= R u70 Zmm 70
    have THa:= R u70 Znm 70
    have TJa:= R u70 ZHf 70
    have TKa:= R u70 ZIf 70
    have TLa:= R (R u70 ZBa 70) u69 69
    have TMa:= R (R (R (R u7 ZCa 7) u8 8) u5 5) u39 39
    have TNa:= R u71 Zom 71
    have TOa:= R u71 ZAq 71
    have TPa:= R u71 Zpm 71
    have TVa:= R u71 ZOf 71
    have TWa:= R (R u71 ZDa 71) u69 69
    have TYa:= R u70 (R u71 Znd 71) 70
    have TZa:= R u1 ZBq 1
    have Tab:= R u1 ZCq 1
    have Tqb:= R u43 ZIa 43
    have Trb:= R u43 ZJa 43
    have Txb:= R ZKa u140 140
    have TEb:= R u45 Zdg 45
    have THb:= R u70 ZHm 70
    have TIb:= R u70 Ztd 70
    have TKb:= R u7 ZTq 7
    have TNb:= R u71 Zhg 71
    have TPb:= R u71 Zig 71
    have TWb:= R u1 Zng 1
    have TYb:= R u65 Zog 65
    have TZb:= R ZIc u113 113
    have Tgc:= R u114 Zar 114
    have Thc:= R u114 Zbr 114
    have Tkc:= R u114 Zwd 114
    have Tlc:= R u114 Zcr 114
    have Tsc:= R u115 ZDg 115
    have Ttc:= R u115 ZFg 115
    have Tuc:= R u115 ZVa 115
    have THc:= R u6 Zhr 6
    have TKc:= R u70 ZSg 70
    have TLc:= R u70 ZBd 70
    have TRc:= R u71 ZXg 71
    have TXc:= R u56 (R u24 Zch 24) 56
    have TZc:= R u57 ZDd 57
    have Tad:= R u57 Zfh 57
    have Tcd:= R u57 Zhh 57
    have Tdd:= R u121 Zdb 121
    have Ted:= R u121 Zih 121
    have Tfd:= R u121 Zjh 121
    have Tgd:= R u121 Zor 121
    have Thd:= R u121 Zpr 121
    have Tjd:= R (R Zlh u58 58) u154 154
    have Tkd:= R (R ZEd u58 58) u154 154
    have Tld:= R (R Zqr u58 58) u154 154
    have Tnd:= R (R Znh u58 58) u154 154
    have Tyd:= R Ztr u155 155
    have Tzd:= R Zfb u155 155
    have TAd:= R Zgb u155 155
    have Tpe:= R Zbn u157 157
    have Tqe:= R ZYh u157 157
    have THe:= R ZEr u93 93
    have TZe:= R Zmi u93 93
    have Tcf:= R Zrb u88 88
    have Tdf:= R Zpi u88 88
    have Tef:= R u65 Zri 65
    have Tff:= R u65 Zsi 65
    have Tjf:= R u114 Zui 114
    have Tkf:= R u114 ZBc 114
    have Tlf:= R Zvi u100 100
    have Tqf:= R u45 Zzi 45
    have Tsf:= R u70 ZLn 70
    have Ttf:= R u70 Zde 70
    have Tuf:= R u70 Zee 70
    have Tvf:= R u71 ZCi 71
    have Twf:= R u71 ZDi 71
    have Txf:= R u71 ZEi 71
    have Tyf:= R u121 ZGi 121
    have TCf:= R (R (R (R Zhe u41 41) u46 46) u58 58) u170 170
    have TDf:= R (R (R ZQr u41 41) u46 46) u170 170
    have TEf:= R (R (R (R Zie u41 41) u46 46) u58 58) u170 170
    have TPf:= R (R (R u43 Zxb 43) u41 41) u171 171
    have TQf:= R (R (R u43 Zyb 43) u41 41) u171 171
    have TTf:= R u36 (R u43 ZWr 43) 36
    have TUf:= R u43 Zoo 43
    have TVf:= R u36 (R u43 Zzb 43) 36
    have Tag:= R (R ZXr u107 107) u100 100
    have Tcg:= R u45 ZZr 45
    have Teg:= R (R (R (R u45 Zyo 45) u46 46) u41 41) u173 173
    have Tng:= R ZCo u109 109
    have Tog:= R Zue u109 109
    have Tqg:= R u43 (R u45 Zds 45) 43
    have Trg:= R u43 (R u45 ZGb 45) 43
    have TAg:= R ZRi u104 104
    have TBg:= R Zxe u104 104
    have TCg:= R Zye u104 104
    have TDg:= R ZSi u104 104
    have TEg:= R u57 ZUi 57
    have TFg:= R u57 ZAe 57
    have TGg:= R u114 Zis 114
    have TIg:= R u114 Zks 114
    have TJg:= R (R u114 ZZi 114) u113 113
    have TKg:= R (R u114 ZCe 114) u113 113
    have TLg:= R (R u114 ZIb 114) u113 113
    have TMg:= R (R u114 ZGc 114) u113 113
    have TNg:= R u115 Zaj 115
    have TOg:= R (R u115 ZEe 115) u113 113
    have TPg:= R (R u115 Zbj 115) u113 113
    have TQg:= R (R u115 Zcj 115) u113 113
    have TRg:= R (R u115 ZJb 115) u113 113
    have TSg:= R u114 (R u115 ZKb 115) 114
    have TTg:= R u114 (R u115 ZIe 115) 114
    have TUg:= R u115 Zdj 115
    have TWg:= R (R (R ZLb u54 54) u55 55) u181 181
    have TXg:= R (R (R ZKe u54 54) u55 55) u181 181
    have Tah:= R u114 ZMb 114
    have Tbh:= R u114 ZNb 114
    have Tch:= R (R ZOe u117 117) u120 120
    have Tdh:= R u115 ZRb 115
    have Teh:= R u115 ZPe 115
    have Tgh:= R u57 Zij 57
    have Tjh:= R (R (R (R u57 Zlj 57) u58 58) u41 41) u185 185
    have Tkh:= R u121 Zqs 121
    have Tlh:= R u121 Zmj 121
    have Tmh:= R u121 ZDc 121
    have Tnh:= R u121 Zoj 121
    have Toh:= R u121 ZQo 121
    have Tph:= R u121 Zrs 121
    have Tqh:= R u121 Zqj 121
    have Trh:= R u121 Zrj 121
    have Tsh:= R u121 ZFc 121
    have Tth:= R (R u121 Zbd 121) u113 113
    have Tuh:= R u121 Zss 121
    have Tvh:= R u114 (R u121 Ztj 121) 114
    have Twh:= R u121 Zuj 121
    have Txh:= R u121 Zvj 121
    have Tyh:= R u114 (R u121 Zts 121) 114
    have Tzh:= R u121 Zus 121
    have TAh:= R u121 Zvs 121
    have TBh:= R u114 (R u121 Zwj 121) 114
    have TCh:= R u114 (R u121 Zxj 121) 114
    have TDh:= R u121 Zyj 121
    have TEh:= R u43 (R u57 Zws 57) 43
    have TFh:= R u57 Zxs 57
    have TGh:= R u43 (R u57 Zzj 57) 43
    have THh:= R u121 ZTo 121
    have TIh:= R u115 (R u121 ZUo 121) 115
    have TJh:= R u121 Zys 121
    have TKh:= R u115 (R u121 ZXc 121) 115
    have TLh:= R u121 Zzs 121
    have TMh:= R u115 (R u121 ZAs 121) 115
    have TYh:= R u57 ZEs 57
    have Tai:= R u45 (R u57 Zyf 57) 45
    have Tbi:= R u57 ZFs 57
    have Tci:= R u57 ZGs 57
    have Tdi:= R u45 (R u57 ZHs 57) 45
    have Tei:= R u57 ZIs 57
    have Tfi:= R u45 (R u57 ZJs 57) 45
    have Tgi:= R u57 ZKs 57
    have Thi:= R u45 (R u57 ZLs 57) 45
    have Tii:= R u121 ZUb 121
    have Tsi:= R (R (R ZRs u64 64) u55 55) u191 191
    have Tti:= R (R (R ZSs u64 64) u55 55) u191 191
    have Tui:= R (R ZTs u64 64) u191 191
    have Tmj:= R Zmt u93 93
    have Tpj:= R Zpt u48 48
    have Tqj:= R ZPk u60 60
    have Trj:= R Zsc u60 60
    have TGj:= R ZBp u48 48
    have TIj:= R Zvc u60 60
    have TOj:= R Zlf u93 93
    have TRj:= R ZHp u48 48
    have TYj:= R Zxt u93 93
    have Tbk:= R ZJp u48 48
    have Tck:= R Zmf u60 60
    have Tgk:= R Zzt u93 93
    have Tik:= R ZNp u48 48
    have Tjk:= R Zxc u60 60
    have Tmk:= R ZBt u93 93
    have Tpk:= R ZCt u48 48
    have Tqk:= R Zyc u60 60
    have Ttk:= R ZFt u93 93
    have Tuk:= R ZGt u93 93
    have Tvk:= R (R ZHt u93 93) u48 48
    have Twk:= R (R ZIt u93 93) u117 117
    have Txk:= R (R Zqf u93 93) u60 60
    have Tyk:= R ZJt u93 93
    have Tzk:= R ZKt u93 93
    have TBk:= R ZQp u48 48
    have TCk:= R ZOl u60 60
    have TFk:= R ZYp u48 48
    have TJk:= R (R ZNt u48 48) u117 117
    have TKk:= R (R Zfq u48 48) u60 60
    have TLk:= R ZOt u48 48
    have TMk:= R Zgq u48 48
    have TQk:= R Zjq u60 60
    have TYk:= R Tti ZJr 31
    have Tbl:= R TLa Tbh 86
    have Tfl:= R Tca (R TFa (R ZSe (R ZVe ZZb 194) 193) 134) 129
    have Tml:= R Tzd Trb 11
    have Tzl:= R (R Tjd ZLd 30) Tad 25
    have TCl:= R (R (R Zvh ZJh 92) TJh 123) Tdd 89
    have TDl:= R ZDj TSg 116
    have TEl:= R Tdf ZBr 94
    have TFl:= R Zot TDf 42
    have TGl:= R TMa Zdt 135
    have TQl:= R (R Tld Toa 10) Tpa 18
    have Tam:= R Tmj (R Zqt Tbi 62) 29
    have Thm:= R TLa Zmb 86
    have Tkm:= R (R (R ZEj ZSh 92) Txh 122) TUg 116
    have Tsm:= R (R ZDj Tvh 122) TUg 116
    have Txm:= R (R ZDj ZUh 92) TUg 116
    have Tzm:= R ZQe (R TFl ZAb 106) 108
    have TEm:= R ZDk Tsc 84
    have TFm:= R TEm (R (R ZHg u52 52) u148 148) 20
    have TVm:= R (R (R Tnd Zzr 30) Toa 10) Tpa 18
    have Tcn:= R (R (R (R (R Tzm Txh 122) ZJh 92) Toa 10) Tqa 34) TJh 123
    have Tnn:= R TDl ZJh 92
    have TPn:= R (R (R ZLq u140 140) Tna 4) Toa 10
    have TQn:= R Tyd Tcd 25
    have TYn:= R (R ZQe Txh 122) ZJh 92
    have Tco:= R Znt (R Tpj Zbt 112) 96
    have Tno:= R (R (R Zlt (R ZDk (R TCl Tsc 83) 84) 90) ZGh 20) ZEh 26
    have Tso:= R Txm Tvh 122
    have TPo:= R (R Zrt (R Tam ZVs 126) 127) (R (R Zqt (R Tpj ZYs 112) 126) TYh 62) 63
    have Tmp:= R Tpj (R (R Zot (R (R TDf Toa 10) Tqa 34) 42) ZAb 106) 112
    have Typ:= R Tqe ZLd 30
    have TUp:= R (R Tpj Tcn 112) TPo 128
    have Tlq:= R Tqj (R (R (R ZGk (R (R (R (R (R (R ZGk (R (R (R (R (R (R (R ZGk (R (R (R Zlt (R (R Znt (R (R ZQe (R Tmj (R (R (R (R (R Zlt Tld 26) Txh 90) Toa 10) Tpa 18) Tad 25) 29) 122) ZMh 92) 96) (R (R (R ZQe (R (R ZDk TXc 20) ZOh 84) 92) TJh 123) (R (R (R TFl Twh 106) Toa 10) Tqa 34) 122) 32) 26) TYn 90) TJh 123) 91) Tmp 108) (R ZGk (R Tpj (R (R (R Znt (R Zqt (R (R Zlt (R (R (R TCl (R TFm ZTa 19) 83) Tna 4) Tpa 18) 90) TVm 26) 62) 32) ZYs 126) Zbt 96) 112) 91) 128) TVf 44) ZIq 75) Trb 27) (R (R (R (R Tmj (R (R (R (R ZQe (R Zlt (R (R (R (R Zuh (R Zqt (R Typ Zei 31) 62) 95) Tad 25) Tuh 126) Tnh 89) 26) 122) TYn 90) TJh 123) Tmp 108) 29) (R (R Zlt (R Tco ZEh 32) 26) (R TCl (R Tco (R TEm ZGh 20) 32) 83) 90) 128) TVf 44) Zyh 92) 28) 91) Trb 27) (R Tqj (R (R (R (R ZGk (R (R TPn (R (R (R (R (R Znt (R (R Zlt (R (R ZDk Tso 84) ZFh 20) 26) (R (R TDl Txh 122) TJh 123) 90) 96) Tno 32) (R Tco (R TPn Tno 28) 32) 128) TJh 123) Zyh 92) 28) TVf 44) 91) Trb 27) (R (R (R (R (R (R Tpj (R Znt (R ZGk (R (R (R (R (R (R ZQa u8 8) u48 48) (R Zhc (R (R (R (R ZQq u5 5) (R Tqj (R (R (R Zqt (R (R (R Zlt Tzl 26) Tcn 90) Tpa 18) 62) (R (R (R (R Zlt (R Tld Tad 25) 26) (R (R TEl Zjb 92) Zat 128) 90) Toa 10) Tpa 18) 126) Zbt 128) 124) 29) Zet 141) ZZb 193) 194) 144) (R u1 Zvq 1) 9) (R u6 Zzq 6) 14) Zjg 80) 91) 96) 112) (R Tpj (R (R ZGk (R (R (R (R (R Tqj (R (R Zqt (R (R Zlt (R TCl (R (R TFm Tna 4) Tpa 18) 83) 90) TVm 26) 62) (R (R (R (R Zlt (R Tld (R Tmj Tad 29) 25) 26) (R (R (R (R (R (R Tzm ZJh 92) Toa 10) Tqa 34) TJh 123) ZYs 128) Tuh 122) 90) Toa 10) Tpa 18) 126) 124) ZIq 75) ZJq 28) ZKq 44) (R (R (R (R (R (R (R ZBg u51 51) (R Zht (R TGl ZOj 198) 197) 147) Zjt 3) (R u1 Zwq 1) 17) (R u7 (R u24 Zjr 24) 7) 23) Trb 27) TKb 15) 19) 91) Trb 27) 112) 32) Trb 27) ZKq 44) ZJq 28) TKb 15) 16) ZIq 75) 124) 13) ZIq 75) (R (R (R Zlt (R (R ZGk (R (R Zlt (R TQl (R u57 Zps 57) 25) 26) TUp 90) 91) (R (R (R Znt (R ZDk (R Txm (R Tam Tuh 126) 122) 84) 96) ZFh 20) ZEh 32) 28) 26) TUp 90) TPo 128) 61) TJh 123) 91) Trb 27) TVf 44) 124
    have Tpq:= R ZTb TIh 123
    have Ttq:= R (R ZDj ZTh 92) Txh 122
    have Twq:= R Tsi Tei 61
    have TDq:= R (R Tmk Tad 29) TZc 27
    have TJq:= R (R ZVb Tah 118) ZDb 110
    have TNq:= R (R ZVm u88 88) Tsc 83
    have TOq:= R Tkd Zrd 10
    have TPq:= R TEf Zrd 10
    have TVq:= R TDf Zrd 10
    have TYq:= R Zcp ZTe 195
    have Tjr:= R (R TPf Trb 11) TGh 59
    have Tlr:= R TPq TUf 44
    have Tnr:= R (R Tpq Tvh 122) TSg 116
    have Tsr:= R TGj (R (R TIj (R TGj (R Tnr Zfs 128) 112) 124) Zes 108) 112
    have Tzr:= R TIj ZLj 124
    have TCr:= R Zbp (R ZYb Toh 123) 125
    have TJs:= R TIj (R (R (R TGj (R (R Tog (R (R Zcl (R Zhl (R (R (R (R ZEp (R (R (R Zel (R (R Zgl Tjr 27) (R (R Tnn TJh 123) Tuh 122) 91) 90) TPq 26) Tqg 47) 63) (R TGj (R TIj (R (R Zcl (R (R (R (R Tog (R Zhl (R (R (R (R TGj (R (R (R (R TIj (R (R Tog (R (R Zcl (R Zhl (R (R (R (R ZKj (R (R (R (R TZe (R TEf (R (R (R (R Zel Tnn 90) Zrd 26) Tuh 122) THh 123) 10) 91) TNa 79) TOa 87) Zle 44) 95) THh 123) Tsr 111) Tii 125) 42) 12) ZNi 76) 126) ZAb 106) 124) TGa 78) THa 102) Zgs 128) 112) (R (R Zel TPq 26) (R (R TEl ZQh 92) TYa 80) 90) 96) Zle 44) Zgs 128) 42) 126) ZAb 106) TGa 78) THa 102) 12) ZNi 76) 124) 112) 127) Zle 44) Zgs 128) 42) 12) ZNi 76) 126) ZAb 106) 112) TGa 78) THa 102) 124
    have TRs:= R ZIj Tii 125
    have TTs:= R TIj (R (R (R (R (R ZTb (R TGj ZYs 112) 128) TJs 108) Tyh 122) TIh 123) TSg 116) 124
    have TUs:= R (R Tsi Tdi 61) Tqg 47
    have TWs:= R (R Tsi (R (R Zut u117 117) Tci 53) 61) Tqg 47
    have TXs:= R ZEp Tzr 127
    have Tht:= R TXs TEh 63
    have Tqt:= R (R (R (R (R (R (R Tng (R TCg (R (R (R (R (R (R (R (R Tng (R TCg (R TXs TWs 63) 128) 112) TTs 126) THa 102) TGa 78) TYa 80) TJs 108) Tsr 111) Tht 59) 128) 112) TTs 126) THa 102) TGa 78) TYa 80) TJs 108) Tsr 111
    have Tzt:= R (R TLg (R TKg (R Tlf Ttf 102) 118) 98) (R TLg Tta 98) 66
    have TGt:= R Tbk TXc 20
    have TLt:= R Zwh (R Zvr Tph 89) 123
    have TNt:= R (R ZEt TEh 63) TGh 27
    have Tcu:= R ZWb TAh 122
    have Teu:= R (R ZEj Tvh 122) TUg 116
    have Tfu:= R Zzg Tsa 66
    have Tgu:= R Tlf Tta 66
    have Tiu:= R (R ZYf u107 107) Tya 67
    have Tju:= R (R (R TWa (R u71 ZYg 71) 87) Twf 103) TAa 67
    have Tnu:= R (R (R Zyi u100 100) u107 107) TAa 67
    have Tpu:= R (R (R TLg TTg 116) Tkc 82) TCh 122
    have Tqu:= R (R Zdr u51 51) (R u7 (R u1 ZEf 1) 7) 3
    have Tru:= R (R ZXq u50 50) Tpa 2
    have Ttu:= R Txm TIh 123
    have Tvu:= R (R Zhb Tsc 83) TMh 123
    have Twu:= R (R (R TQf TVf 44) Trb 11) TGh 59
    have TBu:= R (R Tca ZNj 129) ZOj 197
    have TFu:= R Tma Tza 67
    have TLu:= R TWa (R u65 Zqa 65) 67
    have TMu:= R TWa (R u65 Zra 65) 67
    have TNu:= R TWa (R u65 Zsa 65) 67
    have TRu:= R (R Tma (R Zkf u60 60) 67) Trj 66
    have Tcv:= R (R (R Zrh ZOd 94) ZUf 74) TDh 122
    have Tev:= R TMk Tqg 63
    have Tiv:= R ZSp TXc 32
    have Trv:= R (R ZDj ZMh 92) TJh 123
    have Txv:= R TBk TGt 32
    have TDv:= R TLg (R TJg (R Tfu TKc 86) 118) 82
    have TFv:= R (R (R Tjd Zrg 18) Zci 30) Tad 25
    have TOv:= R Tjh TEg 49
    have TSv:= R Tti Tei 61
    have TVv:= R (R Tkd Tad 25) ZLd 30
    have Tgw:= R (R (R (R (R (R Tma ZTk 67) ZFk 66) TMu 81) TNu 97) TLu 73) Zel 72
    have Tlw:= R TOq ZFh 28
    have Ttw:= R (R Tcf ZLh 92) ZSa 80
    have Txw:= R (R TCg TYa 80) (R (R TDg Tsr 110) TYa 80) 111
    have Tzw:= R (R TBg (R (R ZJo u109 109) u107 107) 111) Tqt 110
    have TJw:= R Twq Tqg 47
    have TKw:= R TOq ZEh 28
    have TLw:= R (R (R ZEj TSg 116) TIh 123) Tvh 122
    have TPw:= R ZFj (R ZZo Tkh 122) 123
    have TRw:= R (R Tkd (R u57 Zgh 57) 25) ZRf 10
    have Tax:= R (R TKg Tkc 82) TCh 122
    have Tdx:= R TVq TUf 44
    have Tgx:= R Tml TGh 59
    have Tmx:= R Tjr Tqg 47
    have Tox:= R (R (R ZQe ZQh 92) Txh 122) Zbt 128
    have Tux:= R TAd Tcd 25
    have Twx:= R (R (R (R Tpq TSg 116) ZYs 128) Tuh 122) ZNi 108
    have TEx:= R (R (R (R (R Trj (R (R (R TLg TSg 116) Tsa 82) Tta 98) 124) (R TRu Tvh 124) 122) (R u65 Zed 65) 73) (R u65 Zfd 65) 81) (R u65 Zgd 65) 97
    have TJx:= R (R ZVb Tii 125) ZWs 128
    have TLx:= R TLa TEx 66
    have TQx:= R (R Tma TAa 67) TEx 66
    have TZx:= R (R (R (R TLa Zbs 102) Zcs 78) TEx 66) Tqt 72
    have Tcy:= R Zsh (R Zqh Tnh 89) 122
    have Tdy:= R Ttu ZMj 128
    have Toy:= R TLx TLc 86
    have Tzy:= R ZKc (R Zeb (R Toy TIb 78) 94) 74
    have TCy:= R ZPs (R ZNs Tlh 125) 122
    have Ttz:= R (R TIj (R (R Txw (R (R (R (R Zcl (R (R (R (R Tzw TYa 80) TNa 79) TPa 103) (R (R ZXb (R (R (R (R (R (R Zhl (R (R (R (R Tgw (R (R (R ZDj (R (R (R TLg (R Tdx ZTd 34) 98) (R Zhl (R (R (R (R Tgw (R (R Tnd Zvd 18) Zrd 10) 26) TNa 79) TOa 87) TPa 103) 42) 82) Zyh 28) 92) TSg 116) Tuh 122) 26) TNa 79) TOa 87) TPa 103) 42) (R (R ZDj (R (R (R TLg (R Tzt (R Tth Tff 105) 97) 98) Zrr 89) Zsr 82) 92) TSg 116) 90) Tuh 122) THh 123) Tii 125) ZKd 30) 94) Tii 125) 127) 12) ZNi 76) ZAb 106) Tuh 122) 108) Tqt 110) 124) (R TIj ZYs 124) 128
    have TAz:= R TXs (R (R Zvt (R (R (R Tsi Tht 59) Tai 61) Tqg 47) 62) Ttz 126) 63
    have TBz:= R Tvu ZKh 92
    have TZz:= R TIj (R (R ZEp (R (R Zcl (R (R (R (R (R TBg (R (R (R Zgl (R (R Zel (R Tnn Txh 122) 90) TPq 26) 91) Tjr 27) ZOi 47) 111) THh 123) Tqt 110) TYa 80) TUf 44) 12) TAz 128) 127) (R TWs TEh 59) 63) 124
    have TbA:= R (R ZKj Zpb 95) TLh 123
    have TcA:= R TIj ZNi 124
    have TfA:= R (R TZz (R Txw TcA 108) 76) Tzr 128
    have TMA:= R TGj (R (R ZEp (R (R (R Zhl (R Txw (R TIj ZAb 124) 108) 106) (R TZz (R (R (R Zwp (R Txw (R TIj Zbt 124) 128) 96) (R TIj (R (R ZEp (R (R TZz (R (R Txw (R (R (R TZz (R (R (R Zvt (R (R ZEp (R (R TAg (R (R Tui TYh 61) ZOi 47) 111) Tqt 110) 63) TfA 127) 62) Ttz 126) ZNi 108) 76) TYa 80) Tht 59) 128) ZNi 108) 76) (R (R Ztt u93 93) ZFr 29) 31) 63) TfA 127) 124) 32) TcA 108) 76) 42) Tzr 128) 127) (R (R (R (R (R Tzw TAz 128) TYa 80) TNa 79) TPa 103) ZQs 127) 63) 112
    have TPA:= R (R (R (R (R ZQe ZId 92) ZMi 108) Twh 122) ZMj 128) THh 123
    have TQA:= R (R (R ZLg u88 88) ZSh 92) Tkc 82
    have TWA:= R (R Tjd TZc 25) Zzh 28
    have TbB:= R Tdy Tvh 122
    have TdB:= R (R (R TWa (R u71 ZWg 71) 87) Tza 67) TMA 72
    have TfB:= R (R TPf Tqg 47) TEh 59
    have TgB:= R (R Tti Tdi 61) TEh 59
    have TkB:= R (R (R Tkd ZLd 30) Zrd 10) Tad 25
    have TmB:= R (R (R Tml TZc 25) TGh 59) ZGd 28
    have TnB:= R (R (R (R (R TFu TLu 73) TNu 97) TEx 66) TMu 81) TMA 72
    have TFB:= R (R (R TLx Zzo 78) ZCc 102) TMA 72
    have TGB:= R (R Zxd Tza 67) TRc 87
    have TNB:= R (R (R Zvh (R TQg (R TPg (R Tju TNb 79) 119) 99) 75) TMh 123) TMA 72
    have TZB:= R TLx TMA 72
    have TbC:= R (R (R (R ZFf u100 100) Txa 67) Tra 66) TMA 72
    have TdC:= R (R (R Thm Znb 78) TEx 66) TMA 72
    have TfC:= R (R (R (R TLa ZEb 78) ZDb 102) TEx 66) TMA 72
    have ThC:= R TLu TMA 72
    have TjC:= R (R (R Tbl Tah 102) TEx 66) TMA 72
    have TkC:= R (R (R (R TLa ZDr 78) ZCr 86) TEx 66) TMA 72
    have TqC:= R TPg (R TQg (R Tnu Twf 103) 99) 119
    have TKC:= R (R (R (R ZXb ZWs 128) Tii 125) Tzh 122) ZCb 110
    have TOC:= R (R TZB Zlb 86) ZOd 78
    have TRC:= R (R (R (R Tqu (R Tru (R Zft (R ZYj ZZb 193) 194) 146) 147) THc 22) (R u7 Zkr 7) 23) TWb 17
    have TVC:= R (R ZKi TFB 110) ZBb 108
    have TmD:= R (R (R TBz (R TNB TTg 116) 95) ZKh 92) Tsc 83
    have TvD:= R TjC Znb 78
    have TID:= R Zeb Zjb 92
    have TND:= R TYj TXc 20
    have TPD:= R TQk TEh 63
    have TUD:= R (R (R (R TRu TMu 81) TNu 97) TMA 72) ThC 73
    have TaE:= R Txk (R TQk TJw 63) 29
    have TmE:= R TOj Trb 12
    have TtE:= R Tmk ZIr 27
    have TDE:= R Tzk (R ZSp (R ZEt Zfi 27) 32) 29
    have TME:= R (R ZJj Teh 119) TKh 123
    have TRE:= R Tcy Zrm 74
    have TUE:= R (R ZOs TkC 94) TAh 122
    have TVE:= R (R Tdf ZSa 80) Zan 92
    have TbF:= R (R (R Tpe Tad 25) ZLd 30) Tbi 61
    have TlF:= R (R (R (R Tqe Zfi 31) Zbi 30) Tbi 61) Tcd 25
    have TqF:= R (R Znl TVf 12) TTf 42
    have TwF:= R (R (R Tgx ZCh 28) Tcd 25) Zfi 31
    have TzF:= R (R (R ZDj ZJh 92) Txh 122) TJh 123
    have TGF:= R (R ZDj ZQh 92) Txh 122
    have TJF:= R (R (R TPw ZId 92) ZNi 108) Zbt 128
    have TaG:= R TOj Tlr 12
    have ThG:= R (R (R (R TLx (R u70 ZSq 70) 78) Tuf 102) TMA 72) TLc 86
    have ToG:= R (R (R ZKj ZQd 95) Zma 128) ZPi 111
    have TuG:= R (R (R (R (R (R (R (R (R (R (R (R (R ZVb (R ZWb (R Thm ZEb 78) 94) 110) Tbl 118) TJq 102) Tyh 122) Zat 128) TEx 66) TMA 72) (R ZXb ZEb 110) 78) Zat 128) Tyh 122) (R TdC TJq 102) 94) Zat 128) Tyh 122
    have TEG:= R (R Tch (R u70 ZGf 70) 86) TJa 102
    have TJG:= R Teu ZVh 92
    have TMG:= R (R (R Txb (R u36 Zza 36) 4) Trb 11) Zrd 10
    have TUG:= R TQg (R TOg (R TnB TRc 87) 119) 83
    have TcH:= R TUG (R (R TPg (R Tju TMA 72) 119) TdB 83) 99
    have TdH:= R TDv Tvh 122
    have ThH:= R (R ZTb ZYs 128) Tuh 122
    have TpH:= R (R Tzt (R TdH (R Tfu (R Tgu TKa 102) 86) 98) 82) Tvh 122
    have TrH:= R TME ZPd 95
    have TsH:= R Tsm ZSh 92
    have TBH:= R (R (R (R ZLe u54 54) u55 55) u181 181) (R (R (R (R Zms u54 54) u55 55) u181 181) (R u57 Zos 57) 49) 61
    have TKH:= R (R (R (R (R TQg Tsc 83) TTg 116) TMh 123) (R (R (R (R TPg TTg 116) Tsc 83) (R (R (R (R (R TWa Twf 103) Teh 87) TAa 67) TMA 72) (R (R (R TLt ZXf 75) Zli 95) ZNh 92) 79) 119) Tsc 83) 99) TKh 123
    have TNH:= R Tax TTg 116
    have TiI:= R (R Zrh Trh 89) Tlh 122
    have TnI:= R ThH ZAb 108
    have ToI:= R (R TJG ZMi 108) TIh 123
    have TqI:= R (R Ttk (R Tti TtE 31) 32) (R (R (R Tti (R ZEl ZFr 32) 31) (R TYk TFh 59) 27) Tei 61) 29
    have TvI:= R (R (R Zur u155 155) TmE 11) TQn 29
    have TbJ:= R TUD (R (R (R (R (R (R TUG TSg 116) TIh 123) TQx 99) (R TNu TMA 72) 97) ThC 73) (R TMu TMA 72) 81) 124
    have TfJ:= R TUs TEh 59
    have TpJ:= R Tpq ZLj 128
    have TrJ:= R TrH Zma 128
    have THJ:= R (R (R TbJ (R (R Tma (R u71 ZKf 71) 67) TEx 66) 87) (R (R Tma (R u71 ZLf 71) 67) TEx 66) 103) (R (R Tma (R u71 ZJf 71) 67) TEx 66) 79
    have TRJ:= R (R TbJ ZPd 87) ZQd 79
    have TYJ:= R TbJ Tdh 103
    have TZJ:= R (R Tsm ZOh 92) TJh 123
    have TyK:= R (R TQg (R TqC (R (R TDv Tla 81) (R Tnu Tef 97) 98) 97) 99) (R TPg (R TQg Twf 99) 119) 103
    have TAK:= R TGF Zbt 128
    have TCK:= R TuG Tii 125
    have TDK:= R (R (R (R ZEj ZJh 92) Tvh 122) TJh 123) TSg 116
    have THK:= R (R TbJ ZPi 79) ZHb 103
    have TJK:= R TfC Tbh 86
    have TSK:= R (R (R (R Tcu (R ZXb TJK 110) 118) ZWs 128) Tii 125) (R (R (R (R TJx TfC 110) TjC 118) ZDr 78) ZCr 86) 94
    have TUK:= R (R THJ Tfd 73) Ted 81
    have TZK:= R TzF TSg 116
    have TbL:= R TCy Zat 128
    have TcL:= R TbL ZBr 94
    have TfL:= R (R Twk Thi 29) Tfi 53
    have TkL:= R TdC ZDb 102
    have TlL:= R ZSp TEh 63
    have ToL:= R ZKl (R Zml (R Zzl (R (R Ttk (R ZLt TVv 62) 29) Zrd 10) 26) 12) 42
    have TwL:= R (R (R ZEj TUg 116) TIh 123) ZOh 92
    have TCL:= R (R TDl Tvh 122) TIh 123
    have TEL:= R (R TdH (R (R (R (R (R TOg TIh 123) TSg 116) (R TQg TGB 83) 119) TIh 123) (R TpH Tef 97) 99) 98) (R TyK (R (R Tzt TYb 82) Tla 97) 83) 81
    have TLL:= R (R Tnr (R (R (R (R (R TEL Ttq 90) ZMi 106) TSg 116) Tvh 122) (R Tsm ZVh 92) 84) 108) TIh 123
    have TNL:= R (R TLL (R (R ZDj ZPh 92) TJh 123) 91) TSg 116
    have TZL:= R TDg ZUq 80
    have ThM:= R THJ ZTf 73
    have TjM:= R (R THJ (R u121 ZHi 121) 73) Tyf 97
    have TCM:= R (R (R (R (R (R ZFd (R (R (R ZOs TjC 118) ZRr 110) (R (R (R ZFd ZUf 74) Tmh 122) Tsh 89) 78) 74) Tmh 122) Tqh 125) Tsh 89) (R (R (R (R TZB (R (R TMg Tkf 98) TjC 118) 102) Tmh 122) ZDr 78) ZCr 86) 94) (R TjM Thc 81) 82
    have TDM:= R Tvk ZLj 112
    have TEM:= R ZFd TUK 89
    have TlN:= R Txk (R Ttk (R (R (R (R (R TJx (R ZXb (R TjC (R (R (R TDg (R (R (R Tgk (R TOj (R Tuk (R TKw (R (R (R (R TDq (R Tth (R (R (R (R TpH (R TdH Tff 98) 97) TjM 106) (R (R (R Tth Tgd 89) TLh 123) (R (R (R (R ZPr u107 107) u109 109) Tja 73) Tla 97) 105) 81) (R (R (R Tvu TNB 95) ZOh 92) Tsc 83) 84) 105) 91) Znr 89) THh 123) TSg 116) 25) 42) 12) 26) ZNi 76) ZAb 106) 108) THb 80) ZKd 30) 78) 94) 118) (R (R (R Tgk (R (R Tuk (R TaG TNL 76) 42) ZCb 106) 26) TSK 90) ZWs 128) 110) TSK 90) Tii 125) ZWs 128) 32) 124
    have TzN:= R (R Tiu Tja 73) TNb 79
    have TaO:= R (R (R ZTb Zbt 128) ZAb 108) Twh 122
    have TdO:= R (R (R Tvk TaO 112) TSg 116) TIh 123
    have TuO:= R (R TYj (R (R Ttk TXc 32) TdO 96) 20) (R Tvk (R (R Tgk (R (R (R Ttk (R (R TOj (R (R (R (R (R Tzk (R Tmk (R (R (R (R Tml ZIr 31) TZc 25) ZCh 28) TGh 59) 27) 63) TwL 91) TpJ 127) ZAb 108) Twh 122) 12) (R (R (R Ttk (R TND ToI 84) 32) (R TLw ZId 92) 96) ZMi 108) 76) 32) TdO 96) TSg 116) 26) (R Tvk (R (R (R Tvk (R TLw ZAb 108) 112) (R (R (R Tmk (R (R (R (R Tzk (R (R (R Twk (R Tti Tci 61) 53) TFh 59) (R TDE (R (R Ttk TtE 32) (R TDE (R (R ZEl ZJr 27) ZFr 32) 63) 29) 63) 31) 63) TpJ 127) TSg 116) Twh 122) 27) (R TDK (R Tvk ZAb 112) 108) 91) ZQh 96) 92) ZAb 108) 112) 90) 112) 84
    have TaP:= R (R (R Tgk (R (R (R ZEj (R Tvk ZNi 112) 108) ZTh 92) Tvh 122) 90) (R (R Tyk (R (R TLL (R Tvk ZYs 112) 128) ZSc 91) 126) (R (R (R (R (R (R Tuk (R Ttk (R (R (R Tjd (R (R TLg (R (R (R Ttk (R (R TND TJG 84) TIh 123) 32) (R TCf Zle 44) 108) ZTd 34) 98) Zvd 82) 18) Zzh 28) (R (R Tgk (R Ttk Zzr 32) 26) (R (R Zzl Zbi 32) ZLd 26) 29) 30) 32) 42) TuO 106) Zkh 90) TZc 25) Tvh 122) (R Tvk TJF 112) 96) 62) 26) TIh 123
    have TzP:= R Ttk (R (R TOj (R (R Tuk (R (R Tvk (R (R (R (R (R Tzk (R Tmk (R TqI TFh 59) 27) 63) (R Tyk Tai 62) 61) (R (R TOj (R (R Tuk (R (R (R (R Tvk (R (R Tzk TfB 63) TlN 127) 112) TUf 44) TmE 11) Tuh 122) 42) TuO 106) 12) TaP 76) 126) ZSc 91) (R (R (R Tgk Tlr 26) (R TND TsH 84) 90) ZLj 128) 127) 112) TIh 123) 42) TuO 106) 12) TaP 76) 32
    have TKP:= R Twk (R (R (R Tsi Tci 61) Tqg 47) TEh 59) 53
    have TWP:= R (R Tzk (R (R (R (R (R Tmk (R (R (R Tzk (R (R (R Tgk (R TOj (R (R Tuk Tlr 42) TuO 106) 12) 26) TzF 90) TDM 128) 127) TKP 63) TSg 116) 91) (R (R (R TzP (R (R (R Tuk (R (R Tgk TaG 26) TaP 76) 42) TuO 106) (R TGF (R TzP (R Tvk Zbt 112) 96) 128) 90) 96) TIh 123) TSg 116) 27) TNL 76) TDM 128) Tvh 122) 127) TKP 63
    have TXP:= R Txk TWP 124
    have TzQ:= R (R (R (R ZKj THh 123) THK 111) TME 87) ZLj 128
    have TOQ:= R (R (R (R (R Zql (R Zul (R Zjl Tlr 12) 42) 26) ZOh 84) ZJh 90) (R ToL TXc 32) 20) ZMh 96
    have TtR:= R TWP (R (R (R (R (R (R TzQ (R (R (R (R Zwt (R (R TCr (R (R ZDt (R (R (R (R ZDj (R (R (R TQf (R (R TQg (R TAd ZTa 19) 83) Zsb 99) 35) TGh 59) Zyh 28) 92) TSg 116) Trb 11) Tcd 25) 27) (R (R (R ZDj (R Zhb TNg 83) 116) (R (R TOQ ZJh 90) Zyh 28) 92) THh 123) 91) 119) (R (R TzQ (R (R Zwt (R (R (R (R THK (R (R (R ZDt (R (R (R Zhb Tuc 83) TMh 123) (R (R (R (R (R (R TRg Tuc 83) TMh 123) (R Zxh (R (R (R Tnu (R Tiu (R u65 Zzf 65) 73) 97) TVa 103) (R u71 ZMf 71) 79) 75) 99) Tuc 83) ZPh 76) TIh 123) 92) 91) Tjr 27) ZHj 119) 87) ZOi 47) Zle 44) Trh 89) 12) Tii 126) 125) ZNi 76) 111) 12) Tii 126) Trh 89) Tlh 122) 125) THh 123) ZLj 128) Zle 44) ZNi 76) ZAb 106) 29
    have TNR:= R (R (R (R (R (R Zjl (R (R Zml (R TCL ZQh 92) 96) TXc 32) 20) TsH 84) (R (R (R (R (R (R (R (R (R (R (R (R TQg (R TOg TGB 119) 83) (R (R Tzt Thc 82) Tla 97) 81) TsH 84) (R (R (R ZEl (R Zrl TXc 20) 32) Twu 27) Zsb 35) 99) TGF 96) TSg 116) TsH 84) THh 123) Txh 122) TZK 91) ZAb 106) ZLj 128) 12) THh 123) ZNi 76) ZLj 128
    have THS:= R (R (R TWP (R (R (R (R (R (R (R ZDt (R Zll (R ZGl (R Zrl (R (R Zyl (R (R ZDj ZSh 92) Txh 122) 90) TkB 26) 84) 42) 12) 62) (R (R Zql (R Zul (R Zjl TkB 12) 42) 26) (R (R ToL (R (R ZKl (R Znl (R ZGl TwF 27) 12) 32) (R (R Zkl TwF 12) (R (R (R (R (R Zpl u117 117) (R (R (R Zkl (R TOj Tzl 29) 26) (R TVv (R TbF (R Tjh (R (R (R (R (R (R (R (R (R TlF (R Tpe (R (R Tfl THc 22) Tab 9) 21) 13) Zfi 31) Tbi 61) Zbi 30) Tcd 25) Tpa 2) (R u1 ZWq 1) 17) TOv 33) ZGq 14) 49) 21) 10) 18) Zst 3) 53) TmB 12) TGh 59) Zfi 31) 26) 42) 32) Ttu 96) 84) 27) (R (R TEL ZGg 84) THh 123) 20) ZCj 116) Zyh 28) THh 123) TfL 61) 29) ZZc 126) (R (R Tgk (R Zyl Tcd 27) 29) TDq 26) 25
    have TTS:= R (R TtR (R (R (R (R TzQ (R (R (R TCL THS 92) (R (R TtR (R (R (R (R (R TzQ (R (R (R (R (R ZDj (R Zhb (R (R (R TCr THK 111) TNg 119) (R (R (R Zhb Zki 95) Tuc 83) TLh 123) 87) 83) 116) THh 123) ZLj 128) Tlh 122) Trh 89) 125) (R TOQ Zyh 28) 92) ZNi 76) ZAb 106) ZZc 126) 62) TNR 90) 91) Tlh 122) 125) ZLj 128) ZNi 76) ZAb 106) 62) TNR 90
    have TFT:= R (R Tnr ZLj 128) (R (R TTS (R (R (R (R TTS (R (R (R (R (R (R TCL (R (R (R ZDt (R ZAt (R Zwt TmB 12) 26) 27) THS 62) (R (R (R TCL (R (R TTS (R (R (R (R (R (R ZWh (R TcH (R (R (R (R TAg (R TBg ZBj 128) 108) (R TfC (R (R TKg (R TJg (R (R (R (R Tgu (R TQg Tef 99) 97) Tsf 102) ZSr 106) Zfr 83) 98) 82) Tbh 118) 86) 110) (R u71 Zgg 71) 80) (R TcH TPb 79) 111) 79) 84) (R (R TZe TVa 87) (R u71 ZNf 71) 79) 103) TuG 96) Tii 125) THh 123) ZNi 76) 95) Tvh 122) 92) ZLj 128) TSg 116) 126) 92) Tvh 122) ZLj 128) ZNi 76) ZAb 106) Zei 31) 95) (R (R (R TbJ (R (R TCL (R (R TPg TSg 116) Zth 83) 92) Tdh 119) 103) Zli 79) Zki 87) 91) THh 123) ZLj 128) 95) TNR 90) 108
    have TjU:= R (R (R ZKi (R ZLi (R (R TUE (R (R TiI (R TCy (R TCk ZBj 124) 128) 92) TkC 94) 125) Tkf 102) 98) 108) TDh 122) TCM 105
    have TPU:= R TZx (R (R (R (R TZx (R (R (R (R ZFd (R TUK (R TMg Tjf 98) 97) 89) (R TZx (R (R (R (R (R TMg ZUr 98) TDh 122) TjC 118) Zcs 78) Tlc 82) 86) 74) Tlc 82) TjC 118) 86) Zcs 78) TDh 122) ZCr 94) 86
    have TWU:= R (R ZXb (R ZWb TJK 118) 110) Tyh 122
    have TZU:= R (R ZKc (R Tcy (R TUK (R (R (R (R ZLi (R TMg ThG 118) 110) Tjf 98) TBh 122) Tyf 105) 97) 94) 89) TBh 122
    have TfV:= R TLk TFT 112
    have ThV:= R (R (R (R ZDj ZMj 128) THh 123) ZQh 92) Txh 122
    have TGV:= R (R (R ZLp (R Tiv (R TMk (R TAK TSg 116) 112) 96) 20) (R (R Tkm (R TMk (R (R (R TQA TbC 68) ZNi 76) TUg 116) 112) 108) TIh 123) 84) TIh 123
    have TyW:= R Tso Zbt 128
    have TaX:= R (R (R TMk (R (R (R ZPp (R ZQt (R TMk (R (R Zaq (R (R (R (R (R (R (R ZPp (R ZLp (R TyK (R Tiv (R (R TLg (R TdH TYb 81) 82) (R (R (R ZIp Tdx 12) ZTd 34) TJF 76) 98) 96) 83) 20) 26) Tvh 122) TSg 116) (R (R ZSp (R (R (R (R (R ZEt (R (R ZSp (R ZIp TKw 12) 32) TZc 25) 27) (R (R TPw ZVh 92) ZNi 108) 76) TZJ 91) (R (R TLw (R (R ZIp (R (R (R (R TVq (R Tnd (R (R TLg Zvd 82) ZTd 98) 18) 34) TUf 44) Zrd 10) ZEh 28) 12) ZNi 76) 108) (R (R (R ZPp (R (R Zaq (R (R ZEt (R (R (R ZIp (R (R ZSp (R TMk (R (R ZQt (R TKw Zzr 30) 62) ThH 126) 112) 32) ZUh 96) 12) ZVh 76) TZc 25) 27) ZOh 91) 42) TIh 123) 26) ZSh 90) ZBj 108) 92) 128) Zzr 30) 32) TyW 96) 84) TSg 116) TIh 123) Tvh 122) 42) (R TMk (R (R (R TMk (R (R (R (R ZQt (R ZSp (R (R ZLp (R (R ZPp (R (R ZEt (R TWA (R (R (R ZLp (R (R (R (R TLw (R (R (R ZIp (R (R ZEt (R ZPp (R ZIp TmB 12) 26) 27) (R (R (R (R TAd (R (R (R (R Tqu (R Tca (R Zgt TYq 196) 129) 147) TWb 17) (R TQf (R u43 (R u36 Zxi 36) 43) 35) 33) ZGr 23) 19) Trb 11) TRw 9) TVf 44) 31) 12) TJG 76) Zyh 28) 92) Zsp 3) Zrt 2) TIh 123) 84) TNt 59) TZc 25) 18) 27) Zzr 30) 26) TwL 91) 84) Tiv 20) 32) 62) TGV 90) Twh 122) ZAb 108) 112) (R Tnr Zbt 128) 96) ZAb 108) 112) 106) 112) 62) 26) TGV 90) (R (R Zaq TnI 106) (R (R TWP (R (R ZSp (R (R (R ZIp (R (R ZEt TwF 27) (R ZIp (R (R ZPp Tlr 26) TzF 90) 12) 91) 12) (R ThH ZNi 108) 76) ZYs 128) 32) (R (R (R TMk (R TuG (R (R (R (R ZLp (R (R (R (R ZDj (R (R (R (R (R ZPp (R ZEt (R ZIp TMG 12) 27) 26) Zyh 28) TJF 76) Trv 91) TGF 90) 92) Toh 123) (R Zaq TTf 42) 44) ZTc 106) 20) TSg 116) Tso 84) Toh 123) 125) 112) Tyh 122) ZZs 128) 96) 29) TIh 123) 42) 126) 112) TSg 116) TIh 123
    have TcX:= R TWP (R (R TMk (R Twq Tev 47) 63) TEh 59) 29
    have ThX:= R TQk TaX 124
    have TiX:= R TCL ZMj 128
    have TkX:= R ZJj (R ZIj (R TRJ ZHb 103) 111) 95
    have TGX:= R (R Zpp u48 48) TFT 112
    have TYX:= R (R Ztc u60 60) (R (R Zsp (R (R (R Zsp (R (R (R (R (R (R u43 ZVr 43) u41 41) u171 171) (R u7 (R u1 Zjm 1) 7) 11) (R u7 (R u1 Zkm 1) 7) 35) TEh 59) 63) TGX 127) Tqg 47) 63) TGX 127) 124
    have TZX:= R (R Ttw Zpb 95) Zma 128
    have TeY:= R (R (R Tca ZSe 129) ZZb 193) TYX 3
    have TfY:= R TBu TYX 3
    have ThY:= R (R TMa (R ZXe (R TFa (R ZWe ZTe 195) 134) 196) 135) TYX 3
    have ToY:= R (R TFa ZVe 134) TeY 194
    have TxY:= R TMg (R (R (R THe ZZm 90) (R u70 ZRg 70) 86) TIb 78) 82
    have TCY:= R (R TbJ Zli 79) Zki 87
    have TTY:= R TaX TfJ 63
    have TWY:= R TbL TdC 94
    have TaZ:= R (R TQA TUg 116) (R TbC (R (R TLw (R (R (R Ttq (R TQA (R Tpu (R Tax (R (R (R (R Tch (R (R Tcy TKc 82) TLc 94) 86) Ttf 102) ZOq 74) (R (R TNH (R TjC (R TRE ZMs 94) 78) 118) Tkc 82) 126) 118) 98) 68) 128) TIh 123) TSg 116) 108) ZTh 92) 76) 68
    have TrZ:= R (R TlF (R (R (R (R (R (R TBH (R TWg (R (R (R (R TvI (R (R Tqu Zit 147) (R (R (R Tca Zct 129) ZPj 201) TYX 3) 202) 19) TEg 33) Tgh 59) ZMg 17) 49) 21) (R Zkt (R (R (R Txb Tlq 11) Tna 4) Toa 10) 12) 2) (R u56 (R u24 Zah 24) 56) 23) TXc 20) TEb 9) Tcg 37) 13) Tbi 61
    have THZ:= R TJk (R TWP (R TBk (R (R (R ZKj (R (R (R (R Tpk (R (R (R Tnr (R TCL (R (R TrZ Zyh 28) Zle 44) 92) 108) TNL 76) Tvh 122) 27) TCY 91) Zei 31) (R (R ZIj Tdh 119) TKh 123) 103) 95) ZOi 111) TIh 123) 32) 29) 53
    have Thab:= R TaX (R TgB ZFr 31) 63
    have Tjab:= R TBk (R TWP Thab 29) 32
    have Tkab:= R Tjab (R (R (R THZ (R (R ZTb (R (R ZDj (R (R TJk (R TWP (R TBk (R (R (R Tpk (R TrZ Zfi 31) 27) (R TBk (R (R THZ (R (R (R ZDj (R TGt ZOh 84) 92) TIh 123) Tlh 122) 125) TSg 116) 32) 91) TNL 76) 32) 29) 53) Zyh 28) 92) Zle 44) 108) Tlh 122) 125) TSg 116) TIh 123) 127
    have Tuab:= R (R (R (R (R (R Teu ZOh 92) TJh 123) (R TNq (R TbC (R (R (R (R (R TPg Tsc 83) TMh 123) TUg 116) (R TLt ZUs 95) 119) ZMq 75) 76) 68) 108) Tsc 83) ZOh 92) TUg 116
    have Tvbb:= R Txv (R (R Tkab (R Tev (R (R Tpk (R TJk (R (R (R (R TBk (R Tik (R (R (R TWA Zzr 30) (R (R (R Tkd Zzr 30) TZc 25) (R (R (R (R (R TWg (R TBH (R (R (R (R (R TAd (R Tru (R (R Zft TeY 194) TZa 9) 146) 11) THc 22) TFg 17) TEg 33) TRC 19) 21) 49) (R (R TJk (R TBk (R (R (R (R Tjh (R u57 ZYc 57) 61) (R (R (R TLg (R TKg (R (R (R TZB (R (R Tru (R Zft (R TeY (R (R (R Tzd (R (R (R (R TMa Zec 135) ZZb 193) ZHr 15) (R Tzd (R TAd (R u7 ZYa 7) 19) 31) 23) 31) TYX 3) TZa 11) 9) 194) 146) ZAd 22) 86) Ttf 102) TEG 78) 118) 98) Tvh 122) TFg 17) 49) Tqf 33) ZZc 126) 32) 53) Zvd 82) 37) (R Tev (R Tkab (R (R Tpk TGh 27) Tuab 91) 128) 127) 59) TQl 2) TZc 25) 10) 18) Zzh 28) 26) 32) Tai 61) ZGg 20) TUg 116) 53) 27) Tuab 91) 127) 128) TaZ 90) 84
    have Twbb:= R Tvbb TiX 96
    have Tfcb:= R Tvbb (R ThV TSg 116) 96
    have Tvcb:= R Tev (R (R Tvbb (R (R TFk (R TWP (R Tbk (R (R Tik (R (R (R (R Twbb (R TRj ZId 76) 92) Tlw 12) Tad 25) ZLd 30) 26) Tfcb 90) 20) 29) 42) TbB 84) 96) (R Tev (R (R Tvbb (R Tev (R (R Tbk (R Tik (R (R TWP (R (R (R TJk (R (R Twbb (R (R (R Tpk (R (R TyK (R (R (R (R (R Typ Tad 25) Tbi 61) (R TvI (R (R TWg Tgh 49) Tcg 37) 59) 13) (R (R Tvbb (R Tev (R TWP (R Tik (R (R (R (R TVv (R (R (R TRj (R Tik (R ThY ZFq 14) 26) 12) Trg 15) TPA 76) 10) TFv 22) (R Zlt TQl 26) 2) Tad 25) 26) 29) 127) 96) Zob 23) 31) ZTa 19) 83) TSg 116) 27) ZMh 91) Zyh 28) 92) TfL 61) 53) Twh 122) TPA 76) 29) TIh 123) 26) 20) TbB 84) 127) 96) Tfcb 90) 127) 106) 127
    have TVcb:= R (R (R ZQt TgB 63) (R (R (R ZQt (R Tyk (R ZLt ZFr 32) 29) 63) TfV 127) (R (R (R (R ZDt (R (R Zyt (R TLk (R (R (R (R ZMt (R ZAt (R (R Zwt (R TMG TqF 44) 12) (R (R Zkl (R Zyl Zib 27) 12) (R (R Zll ZFh 12) ZAh 27) 26) 28) 26) 42) TJF 76) TAK 90) TaO 106) 112) 20) (R (R TLk TyW 112) TIh 123) 84) 27) (R (R (R Trv (R TLk Zbt 112) 128) Tvh 122) TSg 116) 91) TSg 116) TIh 123) 96) 31) TfV 127
    have Tddb:= R TWP (R Zzl (R (R (R (R (R ZEl (R (R (R Tkd ZGd 28) Zrd 10) TZc 25) 27) TKw 32) (R (R Zsl TZJ 84) Tlw 20) 91) ZYs 128) Tad 25) 26) 29
    have TYdb:= R (R Zml (R (R TaX (R (R (R (R (R TWP (R Zzl (R (R Zml (R (R TaX (R (R (R (R ZKl (R Tddb (R (R (R (R Tui (R (R ThY ZKr 23) (R (R (R TPf Trg 47) Tqb 11) TUf 44) 15) 31) Tqg 47) Zyr 14) Zci 22) 30) 42) (R (R TWU (R (R (R (R TnI (R (R (R TCy (R ZIi TGg 98) 118) ZAb 108) ZCb 110) 116) TIh 123) Tuh 122) Tqh 105) 125) ZYs 128) 106) (R TlL TFT 127) 59) Tei 61) 63) Znt 2) 12) TFT 127) 26) 29) (R (R Zml (R (R (R (R ZKl (R TnI TSg 116) 106) Tddb 42) ZKd 30) TIh 123) 12) Twx 76) 94) Twx 76) (R (R ZKl (R (R (R ZEl Tmx 27) TZK 91) TUf 44) 42) (R (R (R (R (R (R (R TjU (R (R ZIi (R TMg (R (R TCk (R TJg (R TCy ZBs 128) 116) 124) ZZm 94) 82) 108) (R TjU (R (R (R (R (R (R TZB (R (R TCy (R (R (R (R TKg Tlc 82) Tbh 118) (R Zeb (R TCk ZCs 124) 92) 116) Tlc 82) 128) TUK 89) 86) TkC 94) Tjf 97) Tkf 102) TDh 122) ZUf 78) 74) 98) 74) TDh 122) TCM 105) (R TjC (R (R (R ZLi (R (R TEM Tjf 97) TIg 82) 98) ZDr 94) ZUf 74) 78) 118) TDh 122) TCM 105) TPU 110) 106) 90) ZYs 128) 63) TFT 127) 12) Twx 76
    have Toeb:= R (R (R (R TEL TaO 106) TSg 116) TyW 84) TIh 123
    have Tweb:= R (R TVcb (R TYdb (R (R (R Toeb Tuh 122) (R TVcb (R TYdb (R (R (R Trv TSg 116) ZYs 128) Tuh 122) 96) 126) 91) (R (R (R Tox (R (R TEl (R (R (R TcL TjC 118) ZUq 78) Zhs 110) 80) ZYs 128) 108) TIh 123) ZQh 92) 90) 96) 126) (R TWP (R Thab TFT 127) 29) 32
    have Txeb:= R TTY TFT 127
    have TEeb:= R (R TRj (R (R Tik (R TRj Tlr 12) 26) (R (R (R (R Tpk TDK 91) (R Tjr TUf 44) 27) Tvcb 47) Tag 108) 90) 12) ZTc 106
    have Tdfb:= R (R TEeb (R (R (R TMk (R TBk (R (R Tik (R TEeb (R TGt (R (R (R (R TJG (R (R (R TCf (R Tpk (R (R (R TLg (R TWA Zvd 18) 82) Zzr 30) ZTd 98) 27) 34) Zle 44) TKH 91) 108) TIh 123) Tvh 122) TSg 116) 84) 76) 26) (R TBk (R TGt TaZ 84) 32) 90) 32) 127) TfJ 63) (R TTY (R TiX ZId 92) 127) 96) 76) Txeb 112
    have Txfb:= R Tpk (R Tweb (R (R ZEt (R (R (R Tsi Tqg 47) TNt 59) Tai 61) 63) TFT 127) 62) 112
    have Tyfb:= R Tqk Txfb 124
    have Tzfb:= R TiI (R ZLi ThG 110) 94
    have TDfb:= R (R TaE TPD 59) TTY 124
    have TRfb:= R (R (R (R (R (R TkX Trh 125) Tph 123) (R (R TYJ ToG 79) TrJ 87) 119) Trh 125) Zma 128) TKh 123
    have TWfb:= R (R (R (R (R TkX TYJ 119) ToG 79) TrJ 87) Zma 128) TKh 123
    have Tpgb:= R ToY Tqf 33
    have Tsgb:= R TXP Tad 29
    have TTgb:= R (R TBk (R TGt (R (R (R (R (R (R TBk (R TGt (R (R TRj (R TVcb (R (R TFk ToI 106) Tdfb 42) 62) 76) Txeb 112) 84) 32) Txeb 112) (R (R TRj (R (R Txv Txeb 112) (R (R (R (R ZDj TUg 116) TIh 123) ZVh 92) (R Tjab ZVs 127) 128) 84) 76) Tuh 122) 126) Txeb 112) (R (R (R (R TBk (R Tpk (R Tvk (R TRj TwF 12) 29) 27) 32) (R (R TNq ZOh 92) TUg 116) 91) TbC 68) Zzm 76) 12) Txeb 112) 84) 32) Txeb 112
    have TRhb:= R TTgb (R (R TTgb (R (R (R (R Txfb (R (R (R TTgb (R (R (R (R (R TCL (R (R (R Txfb (R (R TyK (R (R TWP (R (R ThX (R (R TVcb (R TRj (R (R Tjr TVf 44) Tvcb 47) 12) 62) (R (R (R (R (R (R (R (R (R (R ZVb ZXs 128) Tii 125) (R ZXb TvD 94) 118) ZXs 128) Tii 125) Tyh 122) (R (R TZx (R (R ZWb Tbh 118) TdC 94) 86) Zbs 102) 110) ZXs 128) Tii 125) Tyh 122) 126) 127) (R TQn ZJr 31) 63) 29) ZTa 19) 83) Tso 84) 27) Trv 91) Zyh 28) 92) (R (R (R ZEj ZMi 108) Twh 122) ZId 92) 76) TSg 116) TIh 123) (R (R Toeb (R Trv Zbt 128) 91) TSg 116) 112) 96) Twh 122) TGh 59) 27) Trv 91) Twh 122) TSg 116) 96) (R (R TaX (R TcX Zbt 112) 63) ZMj 127) 128) 96
    have TYhb:= R (R TaX TcX 63) (R TTgb (R (R (R (R (R (R TEL TIh 123) TSg 116) (R TTgb (R TiX ZMh 92) 96) 91) TRhb 106) Tdy 84) Tvh 122) 96) 127
    have Tiib:= R (R TYhb (R (R Tweb (R (R (R TYhb (R Tweb (R (R (R (R Tuk (R Zaq TJw 63) 29) TFT 127) Tdfb 42) TRhb 106) 62) 112) (R Zaq TEh 63) 59) Tdfb 42) 62) TFT 127) 112) TRhb 106
    have TQib:= R Tiib (R (R (R (R TTgb (R Tiib (R (R TMk (R (R (R (R (R ZQe ZMj 128) THh 123) ZQh 92) Txh 122) Tag 108) 127) TfJ 63) 90) 96) Txeb 112) (R (R TVcb (R (R TFk Txeb 112) Tdfb 42) 62) (R TTgb (R Tiib (R (R (R (R (R TGF ZZs 128) (R (R (R (R ZQe ZZs 128) Tuh 122) ZQh 92) (R (R (R TEl (R (R (R Tcu ZZs 128) ZBr 94) (R TiI ZNq 74) 125) 80) (R TjC (R TRE (R u114 Zjs 114) 82) 78) 118) ZBr 94) 108) 116) ZZs 128) TIh 123) ZQh 92) 90) 96) 126) 76) (R (R (R TTgb (R (R TWP (R TRj (R (R (R (R Tbk (R (R Txfb (R TaX (R (R (R Tgx Zib 28) ZJr 31) Tcd 25) 63) 27) ThV 127) 20) (R (R (R TTgb (R (R (R (R (R (R (R (R (R TID TOC 94) Tdd 89) (R TZB Tlc 86) 82) (R (R (R (R Tth TCh 122) Tdd 89) TMh 123) (R (R (R (R TLg (R TKg (R (R Tzy TMA 72) Ttf 102) 118) 98) Tdd 89) ZJh 92) (R (R (R TKg (R TJg (R (R TZB Tkf 102) Tlc 86) 98) 82) TDh 122) (R (R Tzfb (R (R (R (R (R Tzfb ThM 74) (R (R (R (R (R ZKc (R Zeb (R TKg (R TLg (R (R Toy Ttf 102) TIb 78) 98) 118) 94) 74) Ted 89) TCh 122) TMA 72) Thc 82) 81) TBh 122) (R (R (R (R (R Zkn u113 113) Tjf 98) Tyf 105) (R (R (R (R (R (R Zhn u88 88) (R (R (R ZVq TYa 72) (R (R Zrh THb 94) (R u70 ZRq 70) 74) 78) (R (R (R (R Zuh (R (R (R (R (R (R Zvh (R (R (R (R (R (R Tma Tya 67) TNu 97) TMu 81) TEx 66) TLu 73) TMA 72) 75) ZLr 87) Zjb 92) Tdd 89) TdB 83) Zji 79) 95) Tdd 89) TMh 123) (R u71 Zfg 71) 75) 79) 80) (R (R TbJ Zji 79) ZLr 87) 95) Tdd 89) Zjb 92) (R u115 ZNr 115) 103) 99) ZZm 94) 97) (R u70 ZOr 70) 101) 74) Tkf 98) 118) 82) 125) 102) TSg 116) Twh 122) Tcv 78) ZMh 92) Tdd 89) 96) TjM 105) (R (R (R (R (R Zhb (R TCl TzN 75) 95) Ttc 83) TIh 123) Tdd 89) ZJh 92) 81) 91) TSg 116) (R (R (R Tkm TIh 123) (R (R Tpu (R TZU ZTr 74) 98) ZSh 92) 108) Tkc 82) 84) 12) 29) (R Tox ZAb 108) 112) 96) TIh 123) (R (R TLw ZMi 108) ZTh 92) 76) 106) 90
    have TRib:= R TKk TQib 124
    have TSib:= R TCk TQib 124
    have TTib:= R (R ZAc u60 60) TQib 124
    have TWib:= R (R Zwc u60 60) TQib 124
    have TXib:= R Tjk TQib 124
    have TYib:= R (R ZUl u60 60) TQib 124
    have Tajb:= R (R (R ZZl u117 117) u60 60) TQib 124
    have Tbjb:= R Tqj TQib 124
    have Tcjb:= R Tck TQib 124
    have Tgjb:= R (R Tqk TGh 27) TQib 124
    have Thjb:= R TPD TQib 124
    have Tjjb:= R (R Txk (R Tqk Tcd 27) 29) TQib 124
    have Tkjb:= R (R (R TKk (R (R (R (R (R (R (R ZKj THK 111) TrH 87) Zma 128) TKh 123) (R TkX (R (R (R TUD ZQd 79) ZPd 87) Tdh 103) 119) 95) Zma 128) TKh 123) 112) Tii 125) TQib 124
    have Tljb:= R (R Tck (R Tqk (R Tjk ZAh 26) 27) 20) TQib 124
    have Tmjb:= R (R Tjk (R Tqk (R TCk Zzh 32) 27) 26) TQib 124
    have Tojb:= R (R (R (R (R (R TbJ (R (R ZJj Zki 95) TLh 123) 87) (R ZJj (R TRs TPb 111) 95) 79) (R (R TRs ZWs 128) ZHb 111) 103) Tii 125) TLh 123) ZWs 128
    have Tvjb:= R (R (R Teg (R (R (R (R (R u45 Zas 45) u46 46) u41 41) u173 173) (R (R (R (R (R Tfl Zpg 17) Zrg 22) TYX 3) Tqf 33) Tab 9) 37) 13) Toa 2) Tfi 61
    have TFjb:= R Tcjb TXc 20
    have TJjb:= R (R TKg (R u114 Zyg 114) 82) TTg 116
    have TPjb:= R (R (R (R ToY ZGq 14) ZEq 9) Toa 2) TFg 17
    have Tbkb:= R TXP (R (R ThX (R (R (R TJw TlL 59) ZQs 127) (R TSv ZFr 31) 32) 63) Thjb 59) 29
    have Tfkb:= R TVE TLc 94
    have TEkb:= R Tyfb (R (R ThX (R TUs TFh 59) 63) (R (R Tmjb (R (R Tyfb (R TXib (R (R TWib (R (R TRib (R (R Tcf ZSa 80) Zma 128) 112) TRJ 95) 76) ZGd 12) 26) 27) (R Tyfb (R Tljb (R Tmjb (R (R (R TaE (R TQk (R Tqk TFh 27) 63) 59) TQib 124) (R TXib (R (R TWib (R (R TRib (R (R (R (R (R TBg (R Tch Tuf 102) 110) ZHb 111) Tfkb 86) Zma 128) ZSa 80) 112) Tkjb 126) 76) ZGd 12) 26) 127) 96) 84) 27) 103) 96) Zyh 92) 127) 27
    have TIkb:= R Tyfb (R TXib (R TWib ZGd 12) 26) 27
    have THlb:= R (R Tyfb (R TTib (R ThX (R (R (R Tsi TFh 59) TYh 61) Tqg 47) 63) 62) 27) (R TTib (R (R TXib (R TIkb (R Tmjb (R (R TXP (R (R TXib (R TXP (R (R (R Tljb (R Tyfb (R (R (R TIkb (R Tmjb (R (R (R Zmh u58 58) u154 154) (R (R TRib (R TWfb (R Tajb (R (R (R (R (R (R TYib (R Tjh (R TPjb TOv 33) 49) 42) Tgjb 59) TVC 106) TJjb 86) Tqh 105) Tlh 122) 53) 125) 112) ZHc 74) 10) 96) 76) TEkb 118) TZc 25) 27) 84) (R Tljb (R (R (R Tmjb (R (R TKg (R (R TRib TWfb 112) Tlh 125) 122) Zvd 82) 96) TEkb 118) TTg 116) 84) 18) ZLd 30) 29) 26) (R TRib (R (R (R Tajb (R (R TbF (R Tcf Zei 95) 31) Zzd 21) 53) Zma 128) ZSa 80) 112) 22) 29) Zyh 92) 96) 76) 26) (R (R Tyk Thi 29) Tai 62) 61) 62) 127
    have Tcmb:= R (R TIkb (R Tljb (R Tmjb (R THlb (R (R TRib (R (R (R (R TVE Zat 128) (R (R TdC (R (R (R (R (R TJg TTg 116) (R (R (R TBg Tsf 110) (R (R (R TQg (R TOg (R (R (R Zns u120 120) u117 117) TRc 87) 119) 83) (R Tnu Tvf 103) 99) (R (R TOg Txf 119) Tvf 99) 103) 111) (R u114 ZMr 114) 97) 98) TTg 116) (R (R (R ZXb (R ZVb TvD 118) 94) Tkh 122) Toh 125) 123) Tyh 122) 102) TkL 110) 94) Zat 128) ZSa 80) 112) (R THlb (R TRib (R Tmjb TCK 96) 112) 126) 127) 126) 96) 84) 76) TEkb 118
    have Tzmb:= R ThX (R (R (R TqI TNt 59) (R (R Tzk (R (R ZPt u117 117) Tgi 53) 29) Tdi 63) 61) ZQs 127) 63
    have Tgob:= R (R Tajb (R Tyfb (R TSib (R Tbkb (R TRib (R (R (R TWU (R (R (R (R TXib (R (R (R TYib (R (R (R Tkd (R Tjh (R (R TPjb TEg 33) (R u56 (R u24 Zmr 24) 56) 22) 49) 10) TZc 25) Tgjb 59) 42) (R TRib (R (R (R (R Tzmb (R Tyfb (R TSib (R TKC (R (R (R (R TJx (R (R TWib (R (R (R (R TlN TuG 96) Tii 125) Tyh 122) TwF 29) 12) (R (R TjC (R TDg THb 80) 78) ZBb 108) 76) 118) ZCb 110) Tzh 122) ZWs 128) 94) 32) 27) 127) (R Tbkb (R TKC (R (R Tojb (R (R (R TZB (R (R (R (R (R ZLi (R (R (R (R (R Tth Tzh 122) Tii 125) TLh 123) (R (R THJ Thd 73) Tgd 81) 89) Tjf 97) 98) Tzh 122) (R TjM (R (R (R (R TDg (R (R (R (R (R TZb (R (R (R (R Zgr u93 93) u69 69) u117 117) (R u70 Zir 70) 86) 85) Ttc 83) (R (R TZb TRc 83) (R u71 Zlr 71) 85) 87) (R (R (R (R (R Zvh (R THJ (R u65 ZDq 65) 73) 75) (R (R Zvh (R Zhb TzN 95) 75) Tgd 89) 81) (R Zwr TQib 124) 92) (R u114 ZZq 114) 84) TYb 83) 82) ZBb 76) 108) TLh 123) Tsh 89) Tla 97) 81) 105) THb 80) TIb 74) 78) (R (R THe TKa 86) TJa 78) 102) ZWs 128) 119) (R (R TKC (R (R TJx TLc 118) ZCb 110) 94) Tzh 122) 86) 94) 127) 91) ZCb 110) (R (R TSib (R (R Tzmb (R (R (R (R (R (R (R (R ZLi (R (R (R ZLi (R (R (R TEM TkC 94) Tjf 97) Tkf 102) 98) TPU 110) (R (R TUE TIg 118) Tkf 102) 82) 98) TAh 122) TPU 110) TCM 105) (R (R (R TUE (R (R ZOs Tzh 122) (R TxY Tkf 98) 94) 102) TjC 118) ZUf 78) 74) Tii 125) Tzh 122) TPU 110) 127) (R (R TFjb (R (R (R (R Zeb ZHh 92) Tdd 89) Tkc 82) TCh 122) 84) (R TkC (R (R (R (R (R ZLi TxY 74) Tkf 98) Tah 118) TCM 105) Tzh 122) 102) 94) 91) 32) TPU 110) 90) 112) 106) Tcmb 28) 26) TfL 61) (R Tbkb (R TRib (R TSK TAh 122) 112) 127) 90) ZKd 30) 94) Tii 125) ZWs 128) 112) 127) 32) 27) 53) (R Tbkb (R TRib (R Tojb (R (R (R (R (R ZKj (R THK TME 87) 111) TKh 123) ZWs 128) (R TCY Tdh 103) 95) Tii 125) 119) 112) 127) 91
    have THob:= R (R TEl ZSa 80) Zkb 92
    have Tarb:= R Tgob (R TRib (R TuG (R (R (R (R Tgob (R TRib (R TuG (R (R (R TXib (R ThX (R TXP (R (R TXib (R TRib (R Tgob (R TuG (R (R TXP (R (R Tyfb (R (R ThX TYk 63) TCK 127) 27) (R Tgob (R TRib (R (R Tgob (R TRib (R (R TYib (R TWib (R (R Tcjb (R Tgob (R TRib (R (R TXP (R (R TCy (R Tlw ZKd 30) 94) Tad 25) 29) Zat 128) 112) 96) 20) (R Tgob (R (R Tgob (R (R ThX Tkjb 127) (R Tajb (R (R (R Tyfb (R Tti (R TXP ZJr 29) 31) 27) (R Tgob (R (R (R (R TRib TuG 112) (R (R Tvu (R TNB Tsc 83) 95) Trh 89) 125) TTg 116) ZKh 92) 96) 91) Tci 61) 53) 63) 96) (R Tgjb (R Thjb (R (R (R (R (R (R Tgob (R (R (R (R (R (R ZKj Tii 125) Zpb 95) ZXs 128) TLh 123) (R (R (R (R (R (R TLt Zpb 95) (R (R (R TbA (R ZJj (R (R (R ZHo u109 109) u107 107) Txf 103) 119) 111) TLh 123) (R u71 ZLm 71) 79) 75) ZXs 128) Zpb 95) Tii 125) Tsc 83) 111) ZKh 92) 96) (R (R (R TbA Zma 128) THK 111) (R (R (R (R (R (R Zhb ZKh 92) Zpb 95) TLh 123) Zer 83) (R (R (R (R TLt ZLr 95) Zer 83) ZKh 92) (R (R Tiu Thd 73) Ttw 76) 75) 89) ToG 79) 87) 112) TLh 123) Zpb 95) ZXs 128) Tii 125) 127) 91) 59) 96) 84) 12) 42) (R TjC (R (R TZL (R (R (R ZYr u107 107) u100 100) TQib 124) 108) Zat 128) 78) 118) 112) 96) (R (R (R (R Tgob (R TRib (R Tcf Zat 128) 112) 96) (R (R Tgob (R TRib (R (R ThX (R TuG (R Tti ZDs 61) 125) 63) TCK 127) 112) 96) Zei 31) 95) ZLh 92) ZSa 80) 76) 112) 96) 91) 29) ZDs 61) 125) 96) 112) 26) (R (R Tyfb TYk 27) (R Tgob (R TRib (R TuG (R (R (R (R ThX (R (R (R TYib (R TWib (R (R TYib (R TEf TqF 44) 42) Zrd 10) 12) 42) (R (R (R Zoi (R Tti Zei 31) 95) ZLh 92) ZSa 80) 76) ZDs 61) 63) TCK 127) Zat 128) TkL 94) 125) 112) 96) 91) 110) 29) 63) 26) TCK 127) ZDs 61) 125) 112) 96) (R (R (R Tgob (R TuG (R (R (R (R (R ZIi (R (R (R TWY TjC 118) Tkf 102) TZL 78) 98) ZCb 110) Zat 128) Tyh 122) Tqh 105) 125) 96) (R TXib (R Tajb (R ThX (R TXP (R TWib (R (R (R (R Tjh (R (R (R TfB (R (R (R (R (R (R Tca (R TMa (R Zcp (R ZXe ZTe 196) 195) 135) 129) (R u43 ZWf 43) 9) Tqb 15) TYX 3) Tlq 2) (R Tui ZKr 31) 23) 11) TFg 17) TEg 33) 49) Tad 25) Tqg 47) Zle 44) 12) 29) 63) 53) 26) 108) (R Tgob (R TuG (R (R (R (R (R (R (R (R ZIi (R ZVb Tqh 125) 105) Tzh 122) (R TWY Tkf 102) 98) ZBb 108) ZCb 110) Zat 128) (R (R (R (R (R (R (R ZKi ZCb 110) Tzh 122) (R (R (R (R (R (R (R TZB (R ZIi Tkf 98) 102) TFB 110) (R (R THJ ZSf 73) (R TKg Tgc 82) 81) 86) TjC 118) (R (R (R ZIi Tjf 98) TBh 122) Tyf 105) 97) ZHq 78) ZCb 110) 74) TBh 122) ZBb 108) (R (R TjC (R (R (R (R ZJi (R ZMc Tmh 122) 105) (R Zco (R TZx (R TjM (R (R (R TMg Tgc 82) Tbh 118) Tyh 122) 81) 86) 105) 110) TBh 122) ZHq 74) 78) TGg 98) 116) ZBb 108) 118) Tqh 105) 125) 96) 76) 106) TCK 127) ZDs 61) 125) 112) 96
    have Tsrb:= R TRib (R (R Tgob (R TRib (R (R Tarb (R (R Tgob (R TRib (R (R Tarb (R (R (R Tyfb (R (R (R ThX (R TWib Tmx 12) 63) TCK 127) (R Tgob (R (R TqF THob 76) Zat 128) 96) 44) 27) (R Tgob (R (R (R (R (R (R TID ZBr 94) TAh 122) Tdd 89) (R (R (R Tdf (R (R TZB (R (R TcL Tah 118) TfC 110) 102) ZUq 78) 80) Tlc 86) Zjb 92) 82) ZBr 94) Zat 128) 96) 91) (R Tgob (R (R (R TCy (R (R (R ZXb (R ZPs (R (R (R ZLi (R ZFd TIg 82) 98) Trh 89) Tqh 105) 118) 125) TDh 122) (R TjC ZUf 78) 74) 118) TPU 110) ZBr 94) 96) 106) 90) Zat 128) 112) 96) THob 76) 90) Zat 128) 112) 96) (R Tgob (R Thjb TCK 127) 96) 59) 112
    have Ttrb:= R TTib Tsrb 126
    have TCrb:= R TJjb Tfkb 118
    have TZsb:= R Ttrb (R TXib (R TDfb (R TRib (R TXP (R (R (R Tajb (R (R (R TDfb (R TRib (R Ttrb (R TXib (R TXP (R (R (R Tajb (R (R (R (R (R Tjh TfL 61) (R Tzl (R Tkd (R (R (R (R (R TWib (R (R (R (R (R Tcjb (R (R Tvjb (R (R TBH Tpgb 37) (R (R (R TGl Trg 15) TYX 3) ZWa 23) 21) 47) TFv 22) 20) TfY 198) (R (R Tyfb (R (R Twu (R Tux (R (R (R TQg TTg 116) ZTa 83) Zsb 99) 19) 35) Trb 11) 27) TmD 91) 84) ZFq 14) TRw 9) 12) (R TWfb (R TXP (R (R (R (R (R (R (R TVC (R Zco (R (R (R (R (R ZPq (R Tyfb (R (R TCg (R Tux (R (R (R (R TRg Tnu 99) ZTa 83) ZHj 119) ZHb 103) 19) 111) ZIq 11) 27) 75) TZX 91) (R (R (R (R ZAa u100 100) Txa 67) Tra 66) (R u70 (R u71 ZFa 71) 70) 72) 68) TCrb 84) Tjf 97) 98) 86) ZBb 108) ZSa 80) TKh 123) Zma 128) Tlh 122) Tqh 105) 29) 125) 76) ZHc 74) TFg 17) TEg 33) 10) 18) 49) Tbjb 2) TKh 123) TRfb 89) 53) Tsgb 25) ZLd 30) 29) 26) 62) 112) 127) (R (R Tgjb (R (R Tcjb (R (R TWib (R (R Tzl (R (R (R (R (R TWg (R TXg (R (R ToY Zzd 22) Tqf 33) 21) 37) Tbjb 2) Tfi 61) Zpg 17) (R (R Tkd ZAr 30) ZFq 10) 14) 18) TRw 9) 12) TZX 76) 20) TmD 84) 91) Tgh 49) 59) TRfb 89) 53) Tsgb 25) ZLd 30) 29) 112) 127) 26) 62
    have Tdub:= R (R TXib (R Ttrb (R TDfb (R TRib (R (R TWfb (R (R (R TXP (R (R (R TYib (R Tzl (R Tkd (R (R (R TWib (R (R TDfb (R TRib (R (R TYib (R TXib (R (R Ttrb (R TXP (R (R Tkd (R (R TWib (R (R (R Tzl (R Tajb (R (R Tcjb (R (R Tvjb (R (R (R Tyfb (R (R (R (R (R (R (R (R (R (R TGl (R (R Tpe ZWa 21) (R (R (R TMa ZXe 135) Zob 23) Zii 15) 31) 23) (R Tca TYq 129) 196) TBu 198) Tcd 25) TYX 3) Tgi 61) (R (R TGl TYX 3) (R (R (R TBH ZWa 21) Tpgb 37) Zci 22) 23) 30) TfY 198) (R TOv TfL 61) 33) Trg 15) 27) Tgjb 59) Zpg 17) 47) TZX 91) 20) Tbjb 2) 53) 18) (R (R (R Tkd ZGq 10) Zyr 30) Tad 25) 14) ZEq 9) 76) Zrd 12) 10) ZLd 30) 29) 62) Tsgb 25) 26) 42) TZsb 106) 112) 127) (R (R (R TKg (R TLg (R (R Tch Tsrb 126) Ttf 102) 98) 118) TCrb 86) TTg 116) 84) 76) Zrd 12) Zvd 82) 10) 18) 42) TZsb 106) ZLd 30) 29) Tlh 122) Tsgb 25) 125) Zma 128) 112) 127) 62) 26) (R Tcmb (R TRib (R TDfb (R (R (R Tcjb (R (R TXib (R TWib ZFh 12) 26) TZX 76) 20) (R TBz Zpb 95) 84) TRfb 89) 127) 112) 91) 28
    have Tgub:= R (R (R (R (R (R Txk (R TQk (R TSv (R TCk ZFr 32) 31) 63) 29) TQib 124) ZQs 127) Tdub 96) Thjb 59) ZQs 127
    have Tevb:= R (R TXib (R (R (R Tyfb (R (R TSib (R TXib (R Ttrb (R TXP (R (R (R Tzl (R TbF (R (R (R (R Tyd Zzh 28) TZc 25) Tgjb 59) TRC 19) 21) 18) TXc 20) Zfi 31) 29) 62) 26) 32) Tdub 96) 27) (R (R ThX (R Ttrb (R (R TSib (R TXib (R TXP (R (R TYib (R TVv (R (R TWib (R TFjb TKH 84) 76) Zrd 12) 10) 42) (R Ttrb (R (R TXP (R TXib (R (R ThX (R (R Tzl (R (R (R (R TCk (R Tck TXc 20) 32) TQib 124) (R (R (R (R TqC (R TLg Tjf 98) 97) Tsc 83) TTg 116) TBh 122) 84) Zvd 82) 18) TKh 123) 127) Tgub 63) 26) 29) Tdub 96) 62) 106) 29) 26) 32) Tdub 96) 62) 127) Tgub 63) 91) (R (R ThX Tgub 63) (R (R Tcjb (R Tcmb (R TSib (R (R TWib TKH 76) ZEh 12) 32) 91) 84) (R (R TCk ZDh 32) TQib 124) 20) 127) 28) 26) Tdub 96
    exact Cert123444.empty f (R (R TSib (R (R Tcjb (R (R (R Tevb Tpu 90) (R TYib (R (R TCf TTf 44) ZTd 34) 42) 98) (R Tevb (R TNH (R (R Tevb (R (R (R TNH (R Tpu (R (R (R (R (R (R TZB (R (R (R (R Zrh (R ZFd (R (R ZLc TQib 124) Tkc 84) 82) 92) TLc 94) (R (R (R Tpu (R (R (R TZB (R ThM (R (R (R ZKg u88 88) ZYq 82) (R u115 ZCg 115) 83) 81) 86) Tjf 97) Tkf 102) 98) TTg 116) ZUf 78) 74) TUK 89) 86) TbC 68) Tjf 97) Ttf 102) (R TEG Tsrb 126) 78) (R (R (R TZU Tkc 82) ZRh 92) ZHa 74) 76) 98) 118) (R (R (R (R (R (R (R Tvu ZHh 92) Tdd 89) TNB 95) Tsc 83) Tdd 89) TTg 116) ZHh 92) 91) TCh 122) 90) (R (R (R (R (R (R TZB (R (R Zeb TDh 122) Zxg 82) 86) TOC 94) Tcv 78) ZHd 92) (R Tpu Ttf 98) 102) (R (R (R (R (R (R (R TQg TQx 99) (R TFu TEx 66) 83) (R Tpu Tjf 98) 97) Ted 81) Tfd 73) Tph 123) TTg 116) 89) 96) 118) 90) 106) 84) TXc 20) 32) (R TDfb (R Tajb (R (R Ttrb (R TXP (R (R TRib (R (R (R (R (R (R (R Tjh Tgjb 59) TfL 61) Tjjb 25) (R (R (R Tcjb (R (R (R (R (R Teg TfL 61) (R (R (R (R (R (R u45 Zte 45) u46 46) u41 41) u173 173) TfL 61) (R (R (R ThY (R (R (R Zxr u157 157) TfL 61) ZNd 30) 14) Zls 21) Trg 15) 37) 47) (R (R (R Tfl (R u45 ZGm 45) 14) TEb 9) TYX 3) 13) (R u56 (R u24 Zbb 24) 56) 23) (R u56 (R u24 ZCd 24) 56) 22) 20) TEg 33) (R Tevb (R (R (R (R (R (R Tax (R TLg (R Tzy Ttf 102) 98) 118) TCh 122) Tkc 82) TMA 72) TTg 116) ZHd 92) 90) 84) 49) Tjjb 25) TRfb 89) (R Tevb (R (R (R (R (R (R (R Zhb Zpb 95) Zjb 92) Tdd 89) TLh 123) (R (R Tcf (R (R (R TnB (R (R TCr ZHb 111) Tdh 119) 103) Tuc 87) ZRa 79) 80) Zpb 95) 83) Zjb 92) Zma 128) 90) 91) 112) (R Tajb (R (R (R TXg Tfi 61) ZMg 21) TFg 49) 53) 17) 29) 62) Tbjb 2) 53) 127) 96)
  · intro h2 h25 h27 h29 h41 h43 h45 h49 h53 h54 h55 h58 h59 h60 h62 h64 h93 h117
    have u2:= negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
    have u25:= negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
    have u27:= posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
    have u29:= posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
    have u41:= negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
    have u43:= posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
    have u45:= posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
    have u49:= negOk (f:=f) (i:=49) (fun eq => h49 ((cell (p:=z) (x:=48) (s:=0) (by decide) (by decide)).mp eq))
    have u53:= posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
    have u54:= negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
    have u55:= negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
    have u58:= negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
    have u59:= negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
    have u60:= negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
    have u62:= posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
    have u64:= posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
    have u93:= negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
    have u117:= negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
    have u1:= ZRc
    have u65:= Zaa
    have u6:= Zba
    have u70:= Zca
    have u7:= Zda
    have u71:= Zea
    have u91:= (R u27 ZSc 27)
    have u107:= (R u43 Zkq 43)
    have u109:= (R u45 ZUc 45)
    have u57:= Zha
    have u121:= Zia
    have u61:= (R u53 (R u57 (R u62 ZYc 62) 57) 53)
    have u126:= (R u62 ZZc 62)
    have u128:= (R u64 Zgm 64)
    have u5:= Zna
    have u69:= Zoa
    have u185:= (R (R (R (R (R (R (R u57 Zlj 57) u58 58) u59 59) u61 61) u49 49) u41 41) u25 25)
    have u205:= (R u185 Zuk 185)
    have u207:= (R u185 Zvk 185)
    have u209:= (R u185 Zwk 185)
    have u210:= (R u209 ZRt 209)
    have u208:= (R u207 Zlq 207)
    have u190:= (R Zgf u210 210)
    have u206:= (R u205 Zmq 205)
    have u191:= (R Znq u208 208)
    have u140:= (R Zgc u206 206)
    have u148:= (R ZZj u206 206)
    have u154:= (R Zbk u206 206)
    have u155:= (R Zgk u208 208)
    have u157:= (R ZSt u210 210)
    have u164:= (R ZTt u206 206)
    have u170:= (R Zgp u206 206)
    have u171:= (R Zok u208 208)
    have u173:= (R Zcf u210 210)
    have u178:= (R Zpk u206 206)
    have u179:= (R ZUt u208 208)
    have u181:= (R Zef u210 210)
    have u184:= (R ZVt u206 206)
    have u37:= (R (R (R (R (R (R u53 ZLb 53) u54 54) u55 55) u49 49) u61 61) u181 181)
    have u21:= (R (R (R (R (R (R u53 ZKe 53) u54 54) u55 55) u49 49) u61 61) u181 181)
    have u85:= (R u21 ZJc 21)
    have u22:= (R u53 (R u29 (R u21 Zzd 21) 29) 53)
    have u23:= (R u53 (R u29 (R u21 ZWa 21) 29) 53)
    have u17:= (R u53 (R u29 (R u21 ZMg 21) 29) 53)
    have u38:= (R u53 (R u45 (R u37 ZZd 37) 45) 53)
    have u39:= (R u53 (R u45 (R u37 Zae 37) 45) 53)
    have u33:= (R u53 (R u45 (R u37 Zzi 37) 45) 53)
    have Taa:= R (R (R (R (R u1 Zdd 1) u2 2) u5 5) u17 17) u33 33
    have Tba:= R u65 Zed 65
    have Tca:= R u65 Zfd 65
    have Tda:= R u65 Zgd 65
    have Tja:= R u65 ZAf 65
    have Tka:= R (R u65 Zta 65) u69 69
    have Tla:= R u70 (R u65 Zua 65) 70
    have Tma:= R u70 (R u65 ZDf 65) 70
    have Tna:= R u70 (R u65 Zva 65) 70
    have Toa:= R u70 (R u65 Zwa 65) 70
    have Tra:= R u7 (R u1 Zjm 1) 7
    have Tta:= R u7 (R u1 Zkm 1) 7
    have Tua:= R u71 (R u65 Zxa 65) 71
    have Tva:= R u71 (R u65 Zid 65) 71
    have Twa:= R u71 (R u65 Zya 65) 71
    have Txa:= R u71 (R u65 Zjd 65) 71
    have TFa:= R u6 Zbu 6
    have TGa:= R (R (R (R (R u6 Zkd 6) u5 5) u2 2) u22 22) u38 38
    have THa:= R u70 Zmm 70
    have TIa:= R u70 Zcu 70
    have TJa:= R u70 Znm 70
    have TKa:= R u70 Zld 70
    have TLa:= R u70 Zdu 70
    have TMa:= R u70 Zmd 70
    have TNa:= R u70 ZGf 70
    have TOa:= R u70 ZHf 70
    have TPa:= R u70 ZIf 70
    have TQa:= R (R u70 ZBa 70) u69 69
    have TRa:= R u7 Zeu 7
    have TSa:= R (R (R (R u7 ZCa 7) u5 5) u23 23) u39 39
    have TTa:= R u71 Zom 71
    have TUa:= R u71 ZAq 71
    have TVa:= R u71 Zpm 71
    have TZa:= R u71 ZMf 71
    have Tab:= R u71 ZNf 71
    have Tbb:= R u71 ZOf 71
    have Tcb:= R (R u71 ZDa 71) u69 69
    have Teb:= R u6 (R u7 Zgu 7) 6
    have Tfb:= R u6 (R u7 ZEa 7) 6
    have Tgb:= R u6 (R u7 Zrq 7) 6
    have Thb:= R u6 (R u7 Zhu 7) 6
    have Tib:= R u70 (R u71 ZFa 71) 70
    have Tjb:= R u70 (R u71 Znd 71) 70
    have Tkb:= R u70 (R u71 ZGa 71) 70
    have Tlb:= R u70 (R u71 Zod 71) 70
    have TAb:= R u27 Zju 27
    have TBb:= R u43 (R u27 ZJa 27) 43
    have TIb:= R ZKa u140 140
    have TJb:= R ZLa u140 140
    have TUb:= R (R (R Zpu u69 69) u93 93) u109 109
    have TWb:= R u70 ZHm 70
    have TXb:= R u70 ZIm 70
    have TYb:= R u70 Ztd 70
    have Tec:= R u71 Zgg 71
    have Tfc:= R u71 ZKm 71
    have Thc:= R u71 ZLm 71
    have Tic:= R u71 Zig 71
    have Ttc:= R u65 Zog 65
    have TEc:= R u27 Zwu 27
    have TVc:= R u70 ZQg 70
    have TWc:= R u70 ZRg 70
    have TXc:= R u70 ZSg 70
    have TYc:= R u70 ZBd 70
    have Tad:= R u71 Zab 71
    have Tcd:= R u71 ZVg 71
    have Tdd:= R u71 ZWg 71
    have Ted:= R u71 ZXg 71
    have Tfd:= R u71 ZYg 71
    have Tnd:= R u121 Zih 121
    have Tod:= R u121 Zjh 121
    have Trd:= R (R (R Zlh u25 25) u58 58) u154 154
    have Tsd:= R (R (R ZEd u25 25) u58 58) u154 154
    have Ttd:= R (R (R Zqr u25 25) u58 58) u154 154
    have TAd:= R (R (R (R u27 Ztr 27) u25 25) u59 59) u155 155
    have TBd:= R (R (R (R u27 Zfb 27) u25 25) u59 59) u155 155
    have TCd:= R (R (R (R u27 Zgb 27) u25 25) u59 59) u155 155
    have TFd:= R u27 Zzh 27
    have TGd:= R u27 ZAh 27
    have THd:= R u27 ZGd 27
    have TId:= R u27 ZBh 27
    have TJd:= R u27 ZCh 27
    have TKd:= R u27 Zib 27
    have TXd:= R ZWh u91 91
    have TYd:= R (R (R (R u29 ZYh 29) u25 25) u61 61) u157 157
    have Tae:= R u29 ZZh 29
    have Tbe:= R u62 (R u29 Zbi 29) 62
    have Tde:= R u62 (R u29 ZLd 29) 62
    have The:= R (R Zdi u93 93) u126 126
    have Tie:= R (R ZHu u93 93) u126 126
    have Tke:= R u27 (R u29 Zfi 29) 27
    have Tle:= R u27 (R u29 Zii 29) 27
    have Tme:= R u27 (R u29 ZJr 29) 27
    have Tpe:= R (R Zmi u93 93) u91 91
    have Tqe:= R (R Zcn u93 93) u91 91
    have Twe:= R Zoi u128 128
    have Txe:= R Zrb u128 128
    have Tye:= R Zpi u128 128
    have Tze:= R u65 Zri 65
    have TAe:= R u65 ZIu 65
    have TKe:= R u43 ZLu 43
    have TVe:= R ZQu u164 164
    have Tff:= R u70 ZAi 70
    have Tif:= R u70 ZLn 70
    have Tjf:= R u70 Zde 70
    have Tkf:= R u70 Zee 70
    have Tmf:= R u71 ZNn 71
    have Tnf:= R u71 ZBi 71
    have Tof:= R u71 ZCi 71
    have Tpf:= R u71 ZDi 71
    have Tqf:= R u71 ZEi 71
    have TAf:= R u121 ZGi 121
    have TBf:= R u121 ZHi 121
    have TEf:= R (R (R Zhe u41 41) u58 58) u170 170
    have TFf:= R (R (R Zie u41 41) u58 58) u170 170
    have TGf:= R (R (R Zao u41 41) u58 58) u170 170
    have TPf:= R (R (R (R u43 Zev 43) u41 41) u59 59) u171 171
    have TRf:= R (R (R (R u43 Zxb 43) u41 41) u59 59) u171 171
    have TSf:= R (R (R (R u43 Zyb 43) u41 41) u59 59) u171 171
    have TVf:= R u43 Zgv 43
    have TWf:= R u43 ZWr 43
    have TXf:= R u43 Zoo 43
    have TYf:= R u43 Zhv 43
    have TZf:= R u43 Ziv 43
    have Tag:= R u43 Zzb 43
    have Tlg:= R ZXr u107 107
    have Tng:= R (R (R (R u45 Zyo 45) u41 41) u61 61) u173 173
    have Tpg:= R u45 Zmv 45
    have Tqg:= R u62 (R u45 Zuf 45) 62
    have Trg:= R u62 (R u45 ZVc 45) 62
    have Tvg:= R (R ZCo u109 109) u126 126
    have Twg:= R (R Zue u109 109) u126 126
    have Tyg:= R u43 (R u45 Znv 45) 43
    have TAg:= R u43 (R u45 Zds 45) 43
    have TBg:= R u43 (R u45 ZGb 45) 43
    have TFg:= R (R ZJo u109 109) u107 107
    have TJg:= R ZQi u128 128
    have TKg:= R Zwe u128 128
    have TLg:= R Zxe u128 128
    have TMg:= R Zye u128 128
    have TNg:= R ZSi u128 128
    have TOg:= R u121 Zpa 121
    have TPg:= R u121 Zrv 121
    have TQg:= R u121 Zsv 121
    have TRg:= R u121 ZVi 121
    have TTg:= R (R (R (R ZBe u49 49) u54 54) u58 58) u178 178
    have TUg:= R (R (R (R ZXi u49 49) u54 54) u58 58) u178 178
    have TVg:= R (R (R ZKo u49 49) u54 54) u178 178
    have Teh:= R (R (R (R Zwv u49 49) u55 55) u59 59) u179 179
    have Tfh:= R (R (R (R Zxv u49 49) u55 55) u59 59) u179 179
    have Tgh:= R (R (R Zyv u49 49) u55 55) u179 179
    have TTh:= R (R ZOe u117 117) u126 126
    have TUh:= R (R ZXv u117 117) u126 126
    have Tci:= R Zdw u117 117
    have Tdi:= R Zew u117 117
    have Tji:= R Zjw u128 128
    have Tli:= R Zlw u128 128
    have Tmi:= R Zmw u128 128
    have Tni:= R u121 Zqs 121
    have Toi:= R u121 Zmj 121
    have Tpi:= R u121 Znj 121
    have Tqi:= R u121 Zoj 121
    have Tri:= R u121 ZQo 121
    have Tsi:= R u121 ZRo 121
    have Tti:= R u121 ZSo 121
    have Tui:= R u121 Zrs 121
    have Tvi:= R u121 Zpj 121
    have Twi:= R u121 Zqj 121
    have Tyi:= R u121 ZEc 121
    have Tzi:= R u121 ZFc 121
    have TBi:= R u121 Ztj 121
    have TCi:= R u121 Zuj 121
    have TDi:= R u121 Zvj 121
    have TEi:= R u121 Zwj 121
    have TFi:= R u121 Zxj 121
    have TGi:= R u121 Zyj 121
    have THi:= R u121 ZTo 121
    have TIi:= R u121 ZUo 121
    have TJi:= R u121 ZXc 121
    have TQi:= R ZTb u128 128
    have TRi:= R ZDj u128 128
    have TSi:= R ZQe u128 128
    have TVi:= R ZZo u128 128
    have TWi:= R (R (R (R Zap u126 126) u117 117) u109 109) u93 93
    have TYi:= R (R (R (R (R u62 ZRe 62) u61 61) u58 58) u54 54) u190 190
    have Tdj:= R ZIj u128 128
    have Tej:= R ZJj u128 128
    have Tfj:= R ZKj u128 128
    have Tij:= R u62 (R u64 Zuw 64) 62
    have Tjj:= R u62 (R u64 Zvw 64) 62
    have Tkj:= R u62 (R u64 Zww 64) 62
    have Tlj:= R u64 Zxw 64
    have Tnj:= R u62 (R u64 Zhm 64) 62
    have Toj:= R u62 (R u64 Zim 64) 62
    have Tpj:= R u62 (R u64 Zzw 64) 62
    have TSj:= R Zsc u60 60
    have TKk:= R Zuc u60 60
    have TLk:= R Zvc u60 60
    have TQl:= R (R Taa Zcp 129) ZTe 195
    have TSl:= R TSa (R ZXe TQl 196) 135
    have TUl:= R (R Tdj Tni 123) Toi 125
    have TVl:= R Teh TKe 35
    have TYl:= R Tdj THi 123
    have Tcm:= R Taa (R TGa (R ZSe (R ZVe ZZb 194) 193) 134) 129
    have Tim:= R Tfj THi 123
    have Tpm:= R TRf TBb 11
    have Tqm:= R TAd TEc 19
    have Trm:= R TBd TBb 11
    have Ttm:= R (R TTg ZFe 52) ZWd 34
    have Twm:= R Tfh TEc 19
    have Tym:= R (R u121 Zbd 121) TIi 123
    have Tzm:= R Tym TDi 122
    have TCm:= R (R Tcb Tfd 87) Tpf 103
    have TKm:= R TSi ZNi 108
    have TLm:= R TKm THi 123
    have TQm:= R TQi ZRv 116
    have TUm:= R TRi ZQh 92
    have Tan:= R TRi ZUh 92
    have Ten:= R TRi ZSh 92
    have Tfn:= R Ten TDi 122
    have Tin:= R Tgh TKe 35
    have Tkn:= R (R TSi ZQh 92) TDi 122
    have Tmn:= R (R TQi ZQv 116) TBi 122
    have Ton:= R TPf TKe 35
    have Tpn:= R TPf Tyg 47
    have Ttn:= R Tin TEc 19
    have Tvn:= R (R TRi ZTh 92) TDi 122
    have Txn:= R (R TSi ZTh 92) TDi 122
    have TLn:= R ZIb TOg 113
    have TOn:= R ZXp (R Zgx ZLv 50) 36
    have TSn:= R (R (R (R Tmi TUh 118) Tlb 104) TJa 102) TIa 86
    have Tho:= R (R ZZi Tff 98) (R u70 Zce 70) 118
    have Tjo:= R (R Tcm (R u45 (R u29 Zdg 29) 45) 9) (R u45 (R u29 ZGm 29) 45) 14
    have Tko:= R Tng Tjo 13
    have Tlo:= R TTg ZWd 34
    have Too:= R Tsd Zrd 10
    have Tpo:= R Too Tbe 30
    have Tqo:= R TLk TBi 124
    have TCo:= R ZUw Tnj 56
    have TNo:= R (R (R ZBp (R (R (R (R (R (R TLk (R (R TCo Tmi 120) ZAj 116) 124) TUh 118) TIa 86) TJa 102) Tkb 88) Tlb 104) 48) (R (R TLk (R (R (R (R (R Zhl (R (R ZRw (R ZUw (R Zyp Ttm 36) 56) 50) TSn 120) 42) Zvo 100) TBi 114) ZAj 116) TCi 106) 124) Tkb 88) 112) Tqo 114
    have TTo:= R TUg Ztg 18
    have TUo:= R TEf Ztf 46
    have Tap:= R Zcl (R TBd (R (R (R (R TSl TAb 15) (R u27 Ziu 27) 9) Zfu 8) ZIw 3) 11) 12
    have Tdp:= R TCd TBb 11
    have Tep:= R TSf TBb 11
    have Thp:= R TSa (R ZXe (R TGa (R ZWe ZTe 195) 134) 196) 135
    have Tip:= R TSn Tkb 88
    have Tjp:= R Tip ZWi 114
    have Top:= R Trm Tke 31
    have Tqp:= R (R TRi ZNv 116) TIi 123
    have Tup:= R TBd Tke 31
    have TDp:= R (R (R ZTm (R ZLg (R (R (R (R ZCp Tfh 51) Zdj 115) ZDv 52) ZTa 19) 116) 83) Tib 68) Tkb 88
    have Tiq:= R (R (R (R (R TRi (R Txe (R Tqe THi 127) 95) 123) TTa 79) TUa 87) Tjb 80) Tkb 88
    have Tvq:= R TLk (R (R TLk (R (R (R (R TLk (R Tiq (R (R TLk (R (R Zup (R (R (R Txe (R (R Zup (R ZCp Twm 51) 20) (R (R ZUw (R (R (R TAd (R (R Zcl (R (R ZBp ZNi 112) Tnj 48) 76) TKd 12) 28) (R (R (R (R ZBp (R Tap ZNi 76) 112) Tnj 48) Zxu 28) Zei 31) 19) Zei 31) 56) ZNv 120) 115) 95) Tjb 80) Tkb 88) 20) TDp 84) 124) Zvd 82) 116) 124) TNo 122) (R Tiq ZDv 116) 52) TNo 122) 124) (R (R (R Zup (R Zel Ztg 26) 20) ZQh 90) ZUh 84) 92) 124
    have TOq:= R Zcl Top 12
    have Tcr:= R (R (R (R (R TBd (R (R TOq ZEm 76) ZIq 75) 11) Tke 31) TId 28) Tib 68) Tjb 80
    have Txr:= R TLk (R (R (R (R (R Zup (R Zwp (R (R Tcr (R (R (R Zcl (R (R (R Zhl (R Zyp (R TGf ZWd 34) 36) 42) Zxo 100) ZMi 106) 76) (R Zwp (R Zup (R Tcr (R (R (R (R (R TIb (R (R Zlu u140 140) (R (R (R Zyp (R ZBp Zvo 112) 100) Ztu 48) Zza 36) 16) 4) Zle 44) TBb 11) ZGh 28) ZHc 10) 74) 20) 32) 12) ZHc 10) 74) Zle 44) 32) 20) TDp 84) Zvd 82) (R (R Zwp (R TLk (R (R (R Zel (R TOq ZTh 76) 90) (R (R (R (R (R (R (R Zup (R (R ZKg (R Zcl (R Tdp ZTa 19) 12) 83) ZVh 76) 84) Ztg 20) Tib 68) Tkb 88) Zvd 82) Zyh 28) ZCj 116) 26) Zyh 28) 124) 32) Tvq 96) 92) Tvq 96) 124
    have TCr:= R (R (R Zyp (R Zhl (R (R (R (R (R Ztv u49 49) u54 54) u58 58) u178 178) ZWd 34) 42) 36) ZAb 106) Zvo 100
    have TKr:= R TYi Ztf 46
    have TYr:= R (R (R (R TLk (R (R ZBp (R (R (R (R (R Zwp (R ZUw (R Tye (R TSn ZCj 116) 92) 120) 96) Tnj 56) Tpj 32) Tjb 80) Tkb 88) 48) TCr 112) 124) (R TLk (R (R (R (R ZBp (R TYi Tqg 46) 48) TCr 112) Txr 18) ZKd 30) 124) 94) ZWi 114) Txr 18
    have TZr:= R Tpm Tyg 47
    have Tas:= R TEf ZWd 34
    have Tbs:= R TEf Trg 46
    have Tcs:= R Tbs ZWd 34
    have Tfs:= R (R TFf Zrd 10) TXf 44
    have Ths:= R (R Twg THa 78) TJa 102
    have Tis:= R Tpm ZOi 47
    have Tks:= R (R TRf TXf 44) TBb 11
    have Tps:= R (R TFg TTa 79) TVa 103
    have Tss:= R Trd Ztg 18
    have THs:= R (R TRf Tag 44) TBb 11
    have TIs:= R TCd TEc 19
    have TTs:= R Zyp Ttn 36
    have Tkt:= R TYi ZKd 30
    have Tlt:= R (R (R ZHo u109 109) u107 107) ZAb 112
    have TAt:= R TLk (R Tps (R Ths (R (R (R (R (R (R TSi Tlt 108) (R Tps (R (R Ths (R (R (R (R Ths (R (R TQi (R (R (R (R Zwp (R (R ZUw (R (R (R (R Zup (R ZCp TTs 51) 20) ZTv 100) ZNv 115) ZUv 84) 120) Toj 56) 32) (R (R (R (R Zup (R Zcl (R (R (R Zyp (R (R ZCp TIs 51) ZJe 115) 100) THs 36) TBb 11) 12) 20) ZId 76) ZUh 84) Zyh 28) 96) ZDv 52) ZOi 47) 116) TCi 122) 106) Tlt 108) TTa 79) TVa 103) 106) THi 123) 127) 92) THi 123) TCi 122) TTa 79) TVa 103) 106) 127) 124
    have TBt:= R TYi Tde 30
    have THt:= R (R Zbp u128 128) (R (R ZYb u128 128) Tri 123) 125
    have TIt:= R Tep TKe 35
    have TTt:= R TVl ZHv 52
    have Tdu:= R (R (R (R (R (R (R Tvg TMg 112) TJa 102) THa 78) Tjb 80) (R (R (R Tvg TJa 102) THa 78) (R (R (R TLk (R Twg ZAb 106) 124) THa 78) TJa 102) 112) 108) Tlb 104) TAt 111
    have Thu:= R (R TQi ZNv 116) TIi 123
    have Tku:= R (R (R (R (R ZVu ZKu 98) Tib 68) Tlb 104) ZRv 116) Zkv 108
    have Tlu:= R TUm ZQv 116
    have Tnu:= R (R ZLi Toa 98) Tma 74
    have Tou:= R Tpn TKe 35
    have Tqu:= R (R Teh ZFv 52) TKe 35
    have Tsu:= R Tlo ZFv 52
    have Twu:= R (R Zco Toa 98) Tma 74
    have TAu:= R Teh ZJv 52
    have TEu:= R Twm ZJv 52
    have TGu:= R (R ZIb (R ZCe (R Zvi Tjf 102) 118) 98) (R ZIb Toa 98) 66
    have TIu:= R TQi THi 123
    have TKu:= R (R TSf Tag 44) TBb 11
    have TPu:= R Tli Zav 104
    have TRu:= R (R TRi ZSv 116) TBi 122
    have TVu:= R Zuv (R Zvv Tpi 122) 113
    have Tdv:= R Trm THd 28
    have Tfv:= R Zzg Tna 66
    have Tgv:= R Zvu Tna 66
    have Thv:= R Zrn Toa 66
    have Tiv:= R (R ZRm u91 91) Twa 67
    have Tkv:= R (R (R ZZf u91 91) u107 107) Tva 67
    have Tlv:= R (R Zxd u91 91) Twa 67
    have Tqv:= R Zmg Tjb 72
    have Trv:= R ZDu Tkb 72
    have Tuv:= R Zsm Tma 66
    have Tvv:= R Zge Tlb 72
    have Tyv:= R (R Zyi u107 107) Txa 67
    have Tzv:= R (R Zzn u107 107) Txa 67
    have TAv:= R (R Zrn Tif 102) Toa 66
    have TFv:= R (R Tan Zdj 116) TIi 123
    have THv:= R (R Ten ZUv 116) TDi 122
    have TIv:= R TTo ZGv 52
    have TJv:= R (R (R TRi TBi 122) ZUh 92) ZSv 116
    have TKv:= R (R Tdj (R Tfj (R TCm ZQd 79) 95) 119) Txa 67
    have TLv:= R Tlo ZHv 52
    have TMv:= R TSl (R u7 (R u1 ZEf 1) 7) 3
    have TSv:= R Tka Twa 67
    have TTv:= R Tka Txa 67
    have Tkw:= R Tcb (R u65 Zqa 65) 67
    have Tlw:= R Tcb (R u65 Zra 65) 67
    have Tmw:= R Tcb (R u65 Zsa 65) 67
    have Tqw:= R (R ZFf Tua 67) Tla 66
    have Trw:= R (R Zau Tua 67) Tla 66
    have Tuw:= R (R Tka Tua 67) Tla 66
    have Txw:= R (R Tcb Zif 67) Zjf 72
    have Tzw:= R (R Tka ZSk 67) ZEk 66
    have TAw:= R (R Tka Zal 67) ZNk 66
    have TBw:= R (R Tka Zrp 67) ZGw 66
    have TCw:= R (R Tka ZQk 67) ZCk 66
    have TDw:= R (R Tka ZTk 67) ZFk 66
    have TFw:= R (R Tka Ztp 67) Znp 66
    have TGw:= R (R Tka (R Zkf u60 60) 67) TSj 66
    have THw:= R (R Tka Zqp 67) Zmp 66
    have TJw:= R (R Tka ZXk 67) ZKk 66
    have TKw:= R (R Tka ZNw 67) ZHw 66
    have TLw:= R Ton TWf 44
    have TOw:= R (R Tqm TId 28) Tke 31
    have TPw:= R Tss ZDh 28
    have TQw:= R (R Trd Tde 30) Ztg 18
    have TUw:= R (R Zsh Tma 74) Tna 82
    have TXw:= R Zco (R ZIi (R u70 ZJm 70) 110) 74
    have Tax:= R (R (R ZAa Tua 67) Tla 66) Tib 72
    have Tgx:= R (R (R Tnu Tvg 110) TKa 78) TMa 102
    have Tlx:= R (R (R Zrh ZOd 94) ZUf 74) TGi 122
    have Tnx:= R (R ZHn Tof 99) Tmf 104
    have Tqx:= R TPw Tae 30
    have Txx:= R (R (R TSi ZId 92) ZMi 108) TCi 122
    have Tyx:= R (R TQi ZJe 116) TIi 123
    have TBx:= R (R (R ZEe TIi 123) ZKb 116) TOg 113
    have TIx:= R (R TGu Ttc 82) Tja 97
    have TNx:= R ZIb (R ZZi (R Tfv TXc 86) 118) 82
    have TQx:= R (R Thp ZLw 3) ZSw 8
    have TSx:= R ZMl (R ZRp ZKb 115) 114
    have TYx:= R (R TUg ZKv 52) Ztg 18
    have Tny:= R (R (R (R TDw Tlw 81) Tmw 97) Tkw 73) Zel 72
    have Tzy:= R (R TSf Tra 11) Tta 35
    have TDy:= R (R (R TMg Tjb 80) Tlb 104) (R (R (R TNg TAt 110) Tlb 104) Tjb 80) 111
    have TJy:= R (R ZSl TBi 114) TCi 106
    have TKy:= R (R (R TVg ZWd 34) ZLv 52) Ztg 18
    have TLy:= R ZMa ZSa 80
    have TPy:= R (R ZFj u128 128) (R TVi Tni 122) 123
    have TYy:= R ZSp Toj 32
    have TGz:= R (R (R (R (R (R (R (R (R ZIp (R (R (R (R (R (R Ttd (R Tsd (R (R (R (R ZSp (R Zgx (R (R ZLp Ztg 20) ZUh 84) 50) 96) ZIb 114) Tae 32) Zvd 82) 30) 18) Zyh 28) Tsi 113) Tni 122) Zow 116) (R (R (R Zaq Zco 106) Zrd 42) ZHc 74) 10) 12) Zpw 108) Tti 105) Tni 122) (R (R (R ZLp (R ZSp (R (R Trd Tae 30) (R (R (R Zgx ZIb 114) Ztg 50) Zvd 82) 18) 32) 20) ZId 96) ZVh 84) 76) Zyh 28) Tsi 113) Tni 122) Zow 116
    have TOz:= R TNg Zav 104
    have TPz:= R Tzv Tze 97
    have TQz:= R TKu TKe 35
    have TgA:= R (R TGf Zrd 10) TXf 44
    have TJA:= R (R (R ZIp (R ZLp (R TIs TBb 11) 20) 12) ZUh 84) ZId 76
    have TVA:= R (R ZIp TKu 12) TKe 35
    have TtB:= R ZVu ZTv 116
    have TvB:= R (R TUh TNa 86) TOa 102
    have TyB:= R Tpm TVf 44
    have TFB:= R TKw Tnj 56
    have TOB:= R ZIk Tpj 32
    have TRB:= R (R Tup TJd 28) TBb 11
    have TiC:= R (R Zmp (R TOB (R (R (R (R ZKk (R Zmp (R (R (R (R (R (R (R ZEu u91 91) u93 93) (R TUw ZQh 92) 90) Tba 73) Tca 81) Tqi 122) (R (R TYi Tpg 46) ZKd 30) 94) 48) 42) Tnu 106) Tzi 105) Tqi 122) 96) 48) (R (R Tvg TMa 102) TKa 78) 110
    have TkC:= R TKw Tij 56
    have TRC:= R (R (R (R TiC (R (R (R (R (R (R (R ZFk (R TUw (R The (R Tkn (R (R (R (R TCw (R ZKk (R ZJk (R (R ZEk (R (R (R (R ZNk (R TBw (R TKw TLv 56) 51) 50) THv 120) TFv 115) TRu 114) 84) TKd 20) 36) 42) 12) Zvo 100) ZAb 106) ZNi 76) 108) 96) 94) 90) (R (R TiC (R (R (R (R ZCk TKm 76) THd 12) Tqi 122) Tui 123) 112) Zyh 92) 26) Zyh 92) TKa 78) TLa 86) Tqi 122) Tui 123) 112) Tda 97) Tca 81) Tba 73
    have ToD:= R Twu ZAb 108
    have TyD:= R TiC (R (R (R (R ZCk (R (R (R (R (R (R (R TUw The 94) ZTh 92) TKa 78) TLa 86) Tqi 122) (R TLy ZTh 92) 96) ZNi 108) 76) (R (R (R (R (R (R (R TiC (R (R (R TRi (R TSi (R (R (R ZKk (R ZJk (R (R ZNk (R (R TBw TQz 51) ZKb 115) 114) (R Tlo ZDv 52) 50) 36) 42) Zvo 100) ZAb 106) 108) 116) Tqi 122) Tui 123) 112) Tda 97) Tca 81) Tba 73) (R (R ZIk Tup 32) ZQh 96) 92) TRC 28) TBb 11) 12) Tla 68) Tma 74) 112
    have TCD:= R TiC (R (R (R TSi Tqi 122) Tui 123) ZNi 108) 112
    have THD:= R (R ZNk (R (R (R (R (R Tzw Tss 20) ZUv 84) Tba 73) Tca 81) Tda 97) 50) ZQv 114
    have TsE:= R TSi ZVh 92
    have TvE:= R Zcj (R Tlv Zaw 87) 83
    have TwE:= R ZEe TvE 119
    have TAE:= R (R (R (R TGw (R (R (R (R (R TDw (R TiC (R (R ZKk (R (R TCw (R (R (R Tsd (R (R (R (R (R TDw Tde 26) TyD 90) Tca 81) Tda 97) Tba 73) 30) TRC 28) Zrd 10) 12) (R (R (R (R (R TDw (R TiC (R (R (R (R (R TCD (R (R ZIk (R (R TQi (R (R TKw (R TCD (R (R ZIk Toj 32) ZId 96) 92) 56) THD 120) 116) Tae 30) 32) ZId 96) 92) ZNi 108) Tqi 122) Tui 123) TRC 28) 112) 26) TyD 90) Tda 97) Tba 73) Tca 81) 76) 42) (R (R ToD Tqi 122) Tzi 105) 106) 112) 26) TyD 90) Tda 97) Tba 73) Tca 81) 124) Tba 73) Tca 81) Tda 97
    have TYE:= R (R (R (R (R TTg (R ZEk (R (R Teh (R ZUm (R (R ZTm (R ZJk (R (R (R (R (R Zfw u55 55) u54 54) u184 184) ZNu 40) ZZg 24) 36) 88) ZOo 100) 116) 35) ZUh 92) 84) 34) Twm 20) Tna 82) Tla 68) ZEv 52
    have TlF:= R (R Tzw Twm 20) TJv 84
    have TGF:= R Txw (R (R (R (R Txw (R (R (R (R (R (R TBw (R (R TKw (R ZNk (R TSj TYE 124) 50) 56) Zbw 120) 51) Tba 73) Tda 97) Tiv 83) ZRb 115) Tca 81) 103) (R (R (R (R TBw (R (R (R (R (R (R TVu (R (R (R (R (R TSj (R TlF THi 123) 124) Tba 73) Tca 81) Tda 97) ZDv 52) 116) Tna 82) Toa 98) TTh 118) TMa 102) TLa 86) 51) Tba 73) Tca 81) Tda 97) 114) ZRb 115) Zbw 120) 103
    have TlG:= R Twm ZIv 52
    have TuG:= R TGF (R (R (R (R TGF (R (R (R (R (R (R (R TKw (R ZNk (R TBw (R TGw TYE 124) 51) 50) 56) Tba 73) Tca 81) Tda 97) Ted 83) ZPe 115) Zcw 120) 87) (R (R (R (R (R (R (R (R (R (R (R (R ZGc (R TGw TBi 124) 122) TTh 118) Tna 82) TMa 102) Toa 98) TLa 86) Tca 81) Tba 73) Tda 97) (R (R (R (R (R (R TBw (R (R (R TVu (R (R TSj TlF 124) ZDv 52) 116) Tna 82) Toa 98) 51) Tca 81) Tba 73) Tda 97) TTh 118) Tsi 123) 113) TMa 102) TLa 86) 114) ZPe 115) Zcw 120) 87
    have TfH:= R (R (R (R ZKc ZQh 92) Tna 82) Tma 74) TAE 89
    have TgH:= R (R Tsd Tde 30) Zrd 10
    have ThH:= R TgH THd 28
    have TOH:= R TuG (R (R (R (R (R TGw (R (R (R (R (R (R Tfj (R (R (R (R (R Zmp (R (R TCw (R Tpm TZf 44) 12) (R (R (R ZEm ZId 92) Tla 68) Tma 74) 76) 48) Tfc 80) Thc 75) ZPi 112) ZOi 47) 111) THi 123) Tba 73) Tca 81) Tda 97) ZQd 95) 124) Tba 73) Tca 81) Tda 97) (R TuG (R (R (R (R (R (R (R (R (R (R ZKk (R Zmp (R (R (R (R Zsu (R TRf ZIq 11) 75) (R (R (R (R (R TCw TyB 12) ZMm 76) Tba 73) Tca 81) Tda 97) 80) Tyg 47) TVf 44) 48) 42) Tgx 106) (R (R (R (R (R (R (R TuG (R (R (R (R (R Zsu (R (R (R (R Zku u91 91) u107 107) Tva 67) (R (R TLg (R TKg (R (R (R Tvv (R Txe Zhw 88) 120) Zmu 92) Zwo 100) 108) 104) (R Twg (R Twu ZBb 108) 106) 110) 76) 75) ZRa 80) TMa 102) Tab 103) ZQd 95) 79) Toi 122) Twi 105) ZHj 111) TUb 77) Tba 73) TKa 78) 112) TUb 77) ZHj 111) Twi 105) Toi 122) Tba 73) TKa 78) ZQd 95) 79) 125) 79
    have TVH:= R (R (R (R (R ZKc (R ZFd (R THt Zdn 95) 94) 92) Tna 82) Tma 74) TAE 89) TUl 122
    have TgI:= R (R Tdj Twi 125) Tti 123
    have TjI:= R (R (R (R (R (R Tko Tyg 47) ZEw 3) ZFw 8) (R (R (R (R (R (R TJw Tnu 106) Tpg 42) Ztf 110) Tba 73) Tca 81) Tda 97) 46) TUl 122) TgI 105
    have TkI:= R TLm ZId 92
    have TnI:= R TKg ZRd 80
    have TTI:= R (R TSj (R ZCk TkI 76) 124) THd 12
    have TdJ:= R (R (R (R (R (R (R TDw (R (R Zmp (R (R (R (R (R (R (R Zmp (R (R THt (R (R (R (R (R (R TDw (R TGw (R (R (R (R (R TCw (R (R (R (R (R (R (R TSi (R TnI Twg 110) 92) Zco 106) TMa 102) Tma 74) Toa 98) TKa 78) (R (R ZKk TgH 42) ZAb 106) 108) 12) TkI 76) Tca 81) Tda 97) Tba 73) 124) 26) TVH 90) Tda 97) Tba 73) Tca 81) TUl 122) 95) TgI 105) 112) TjI 48) (R TGw THi 124) 123) Tda 97) Tba 73) Tca 81) TTI 28) 112) TjI 48) 26) TVH 90) Tda 97) Tba 73) Tca 81) TUl 122) TOH 119
    have TfK:= R TdJ (R (R (R (R (R (R (R (R TdJ (R TGw (R (R (R (R (R (R (R Tej (R TDw (R (R (R (R (R (R (R (R TDw (R (R Zmp (R (R ZKk (R (R ZCk (R (R TRi (R TFB THD 120) 116) ZId 92) 76) TgH 12) 42) Tgx 106) 48) Tde 30) 26) TfH 90) Tca 81) Tda 97) Tba 73) (R (R TCw (R (R TJw ToD 106) Tks 42) 12) TkI 76) 112) (R (R Zmp (R (R (R TSj (R ZEk (R (R TRi (R (R (R (R TFB ZUv 120) Tba 73) Tca 81) Tda 97) 116) THi 123) 84) 124) TGd 20) Zyh 92) 48) TTI 112) 28) Twi 105) 26) 125) TfH 90) THi 123) ZOi 47) Tda 97) Tca 81) Tba 73) 124) 111) TOH 119) Tda 97) Tca 81) Tba 73) (R (R Tej Toi 125) Tni 123) 122) TOH 119) (R (R (R Txw (R (R (R (R (R (R (R (R Tko ZEw 3) ZFw 8) ZOi 47) (R THw Tqg 48) 46) ZHb 112) Tca 81) Tda 97) Tba 73) 103) ZQd 79) ZPd 87) 95) 111
    have TtK:= R (R (R (R (R ZCk (R TSj (R TLy ZNi 108) 124) 76) THd 12) Zyh 92) Tla 68) Tma 74
    have TdL:= R (R (R (R Znp (R Zmp Tjj 48) 63) TfK 127) (R (R ZFk (R TSj (R TfH TDi 122) 124) 90) (R (R (R (R TGw (R (R Znp (R (R (R (R (R (R (R Znp (R (R (R (R TPy (R (R Znp (R (R (R TkC Tba 73) Tca 81) Tda 97) 63) THD 120) 116) Tde 30) (R (R (R (R (R TCw (R Trm TtK 28) 12) ZId 76) Tba 73) Tca 81) Tda 97) 92) Tme 31) 63) TtK 28) (R (R TCw Trm 12) ZNi 76) 108) Tba 73) Tca 81) Tda 97) Tme 31) 63) TtK 28) 124) Tba 73) Tca 81) Tda 97) 26) 112) TfK 127
    have TeL:= R TPy ZTv 116
    have TlL:= R ZKk Too 42
    have TtL:= R TXd ZUv 84
    have TUL:= R TZr TZf 44
    have TFM:= R (R (R Zmp TOB 48) (R (R ZIk (R (R TSj (R (R Znp (R (R (R (R (R (R ZCk (R (R (R (R (R (R ZMa (R ZFm (R Tkv (R u71 Zfg 71) 79) 75) 80) Tba 73) Tla 68) Tma 74) (R (R Tzw (R (R (R ZHw (R (R TQi (R (R ZNk Tss 50) TBi 114) 122) THD 116) 120) Toj 56) TFd 28) 20) ZVh 84) 92) ZNi 108) 76) (R (R (R (R TGw (R (R Zmp TUL 48) (R (R ZIk (R (R (R (R (R (R (R (R (R (R (R (R (R (R ZIk (R (R (R (R (R TlL (R ZMc TCi 122) 106) Tma 74) Toa 98) TFd 28) Tae 30) 32) TdL 96) (R (R (R TJw (R Zco (R (R (R ZIk (R (R TSi (R TQi (R ZHw TtL 120) 116) 92) Toj 56) 32) TdL 96) Tti 123) 105) 106) Tfs 42) Ztf 46) 110) Tma 74) Toa 98) Zzm 76) (R (R ZIk (R (R (R ZKk Tpo 42) TCi 106) TFd 28) 32) TdL 96) 122) Zkh 90) Tda 97) Tca 81) Tba 73) (R TlL ZAb 106) 108) Tae 30) TFd 28) 32) TdL 96) 112) 124) Tba 73) Tca 81) Tda 97) 12) Tba 73) Tca 81) Tda 97) THi 123) 127) (R (R ZIk Tkj 32) TdL 96) 63) 124) Tae 30) 32) TdL 96) 112) TdL 96
    have THM:= R TFf Trg 46
    have TUM:= R (R ZFk (R (R (R (R (R (R (R (R ZFd The 94) (R (R ZFk (R (R (R (R TGw TDi 124) Tba 73) Tca 81) Tda 97) 90) TFM 26) 122) Tna 82) Tma 74) TKa 78) TLa 86) TAE 89) TdL 96) 90) TFM 26
    have TXM:= R (R TEf TVf 44) Tpg 46
    have TdN:= R Tyx Zvo 108
    have TeN:= R (R TQi Zvo 108) ZTv 116
    have TfN:= R TQa TUM 66
    have ThN:= R (R (R ZJb TSv 83) TTv 99) TUM 66
    have TiN:= R TTv TUM 66
    have TsN:= R TAd (R TBd (R (R ZVw TBb 12) TEc 51) 11) 19
    have TwN:= R (R (R (R TCw Tkw 73) Tmw 97) Tlw 81) Zcl 72
    have TBN:= R TfN TYc 86
    have TQN:= R ZHn (R ZVu TPz 98) 99
    have TVN:= R Zbg (R ZMa (R Tkv (R u65 ZQf 65) 73) 74) 75
    have TbO:= R (R Tip ZNv 116) TOg 114
    have TqO:= R (R (R (R (R TLk (R ZUw (R ZBp (R (R TDy (R TLg (R (R (R (R Zyp (R (R ZCp Ton 51) TbO 115) 36) ZOi 47) Zvo 100) Zle 44) 111) 108) Tdu 110) 112) 120) 124) Tjj 48) Tij 56) Tjb 80) Tlb 104
    have TXP:= R TLk (R (R (R ZEp (R (R ZCp (R (R ZUw (R (R (R Zwp (R TLk (R ZBp (R TDy (R (R (R (R Zcl (R Zyp TIt 36) 12) Zle 44) Zvo 100) TkI 76) 108) 112) 124) 96) Tnj 48) Toj 32) 56) (R TLk (R ZCp (R (R ZEp (R (R (R (R (R Zwp (R (R ZBp (R TDy (R TLg (R (R (R (R Zyp Ton 36) ZOi 47) Zle 44) Zvo 100) 111) 108) 112) Tpj 48) 32) (R ZCp (R (R (R (R (R Zel (R (R TRi (R (R (R Zyp Tin 36) ZTv 100) ZDv 52) 116) ZQh 92) 90) (R (R (R (R (R (R Txe (R Tfj (R (R Zcl (R Tis (R (R (R ZBp TZf 48) TDy 112) Zle 108) 44) 12) ZId 76) 111) 92) (R (R (R (R (R (R (R (R Tye (R (R Tap ZId 76) Zyh 28) 92) Tie 94) Zei 31) THa 78) TIa 86) Tjb 80) Tkb 88) Zkh 90) 95) Tjb 80) Tkb 88) Tvi 125) Tsi 123) 26) (R (R (R (R (R Zup (R (R ZVm ZUv 116) ZUh 92) 84) TEc 20) ZTa 83) Tib 68) Tkb 88) 19) Tpi 122) Tsi 123) 51) 96) Tdu 110) Tjb 80) Tlb 104) 127) TqO 63) 51) 124) 120) 51) Tpi 122) 127) TqO 63) (R (R ZRw (R (R ZUw (R (R ZBp (R TDy (R (R (R (R Zhl (R Zyp Tcs 36) 42) Zle 44) Zvo 100) ZAb 106) 108) 112) Tnj 48) 56) TbO 120) 50) TOg 114) 115) 124
    have TZP:= R (R (R (R Tli ZNv 116) Tkb 88) Tlb 104) ZYv 119
    have TpQ:= R (R Zhl (R TDy (R TLk ZAb 124) 108) 106) (R (R Zcl (R (R (R (R (R Tpm (R TLg ZOi 111) 47) Tdu 110) Tjb 80) Tlb 104) TXf 44) 12) (R TDy (R TLk ZNi 124) 108) 76) 42
    have TwQ:= R (R ZBp Tpj 48) TpQ 112
    have TyQ:= R (R ZBp Tjj 48) TpQ 112
    have TNQ:= R (R ZBp Tnj 48) TpQ 112
    have TZQ:= R Zhl (R (R ZUw (R TLk (R Tjp (R (R (R Zyp Tlo 36) ZTv 100) ZDv 52) 116) 124) 120) TNQ 56) 42
    have TxR:= R (R (R ZUw (R Tjp (R TUg ZDv 52) 116) 120) TNQ 56) (R TZQ (R (R (R (R TZQ (R (R ZUw (R (R (R (R (R (R (R Zyp (R (R Tjp (R (R TTg (R (R ZEn Tzv 99) ZTd 98) 34) ZDv 52) 116) (R (R (R ZIi (R ZRw TYr 50) 108) ZJu 98) TAf 105) 97) 100) (R (R ZBp (R TZr Zjv 44) 48) TpQ 112) 36) TVa 103) Tib 68) Tlb 104) ZWi 114) (R (R ZUw TNQ 56) (R (R ZEp (R TLk TZP 124) 127) TyQ 63) 120) 115) 120) TNQ 56) 106) (R TLk TCi 124) 122) Tdu 110) Txr 108) 106) 18
    have TQR:= R (R TLk (R (R Zcl (R (R Zwp (R (R (R (R (R (R Tye Tie 94) THa 78) TIa 86) Tjb 80) Tkb 88) ZId 92) 96) TwQ 32) 76) TxR 12) 124) (R (R ZEp (R TLk (R (R (R Zcl (R Txn TYr 108) 76) TxR 12) THi 123) 124) 127) TyQ 63) 90
    have TcS:= R ZEp TyQ 63
    have ThS:= R (R ZRw (R TTs Tku 100) 114) TQR 50
    have TmT:= R TLk (R Zup (R (R TLk (R Zup (R (R ZRw (R (R (R ZBp (R (R (R (R (R (R ZCp (R (R (R (R Zup (R (R ZCp (R (R ZRw (R (R ZBp (R (R Zyp (R (R Zcl (R (R (R ZUw (R (R ZEp (R (R (R (R (R u43 Zfv 43) u41 41) u171 171) TBb 11) (R u45 Zov 45) 47) 63) TZP 127) 120) TNQ 56) Zjv 44) 12) (R (R ZRw (R (R (R (R ZUw (R (R (R ZEp (R (R Zwp Tkj 32) (R TVi ZId 92) 96) 63) TIu 127) ZQv 116) 120) TNQ 56) ZMi 108) TEi 122) 114) TQR 50) 76) 36) Tku 100) 48) TpQ 112) 114) TQR 50) 115) ThS 51) 20) (R (R Zcj (R Tlv (R (R ZCe (R TTh (R (R ZEp Tjj 63) TZP 127) 120) 118) Ttc 82) 81) 83) Zsb 99) 35) TIi 123) ZKb 116) 115) ThS 51) TJa 102) TIa 86) TUa 87) TXP 113) 48) TpQ 112) TEi 122) 114) TQR 50) 20) 124) (R (R ZCp (R (R ZRw (R (R Zyp (R (R ZUw (R TcS TZP 127) 120) ZGe 56) 36) Tku 100) 114) TQR 50) 115) (R (R ZRw (R (R TLk (R Zyp Tku 100) 124) ZJv 36) 114) TQR 50) 51) 52) 20) 124
    have TpT:= R (R ZRw (R TLk Tku 124) 114) TQR 50
    have TVU:= R (R ZRw (R (R TLk (R (R Zwp TwQ 32) (R (R (R (R (R Tny (R (R Zhl (R (R ZBp (R TBt Tpg 46) 48) TpQ 112) 42) (R (R ZBp (R (R ZRw (R TLk (R (R Zyp (R TmT (R (R Zcl (R (R (R ZCp Tou 51) (R TmT (R (R (R TcS (R (R (R TmT (R (R ZRw (R (R (R ZBp (R (R (R (R ZEe (R TCo ZYv 120) 119) Tyv 99) TVa 103) TXP 113) 48) TpQ 112) ZIe 116) 114) TQR 50) 84) TpT 100) TJi 123) 127) (R (R (R TLk (R (R ZRw (R (R (R (R (R ZLi (R (R (R (R Tka ZKw 67) Zjf 66) (R (R (R (R (R Zcj Zdj 116) ZCg 83) TRg 113) TIi 123) Tyv 99) 81) Zui 97) 98) (R (R ZRw (R (R (R (R (R (R ZRw (R (R (R (R (R ZEj TIi 123) ZKb 116) (R (R Tuv ZVh 76) (R (R ZEj ZSh 92) TDi 122) 90) 92) THa 78) ZIe 116) 114) TQR 50) TIi 123) (R (R (R Tuv (R (R (R (R ZIb ZIe 116) Zwd 82) TOg 113) TFi 122) 90) ZTr 98) ZMi 76) 108) THa 78) TEi 122) 114) TQR 50) 74) Tdu 110) TVa 103) TEi 122) 114) TQR 50) 124) TAf 105) (R u65 Zzf 65) 73) 97) TpT 100) 84) 115) Zjv 44) 12) (R (R (R (R (R TVN TTa 79) Tib 68) Tjb 80) ZVh 92) ZMi 108) 76) 84) 36) Tku 100) 124) 114) TQR 50) 48) TpQ 112) 106) 26) TTa 79) TUa 87) TVa 103) (R (R ZRw (R (R (R ZUw (R Tlu (R (R (R (R (R (R Txe Tqe 95) TTa 79) TUa 87) Tjb 80) Tkb 88) THi 127) 123) 120) TNQ 56) ZQh 92) 114) TQR 50) 90) 96) 124) Tqo 122) 114) TQR 50
    have TWU:= R (R TAd Tke 31) TEc 19
    have TaV:= R (R (R Tcb Tdd 87) Twa 67) TVU 72
    have TeV:= R (R (R (R ThN Tlw 81) Tmw 97) Tkw 73) TVU 72
    have TjV:= R (R (R (R (R (R Tka ZVk 67) ZIk 66) Tmw 97) Tkw 73) Tlw 81) TVU 72
    have TvV:= R (R (R (R TBw Tmw 97) Tkw 73) Tlw 81) TVU 72
    have TzV:= R (R TGz (R (R (R (R (R (R (R ZIp (R (R ZSp (R (R Ziq (R TJA Zyh 28) 51) TIi 115) 96) (R (R Zaq TgA 42) (R (R (R ZKi (R Tsd ZHc 10) 74) TKr 110) Tae 30) 106) 32) 12) (R (R Zix (R TYy ZId 96) 56) (R (R Ziq (R (R ZXp (R (R TVA (R (R ZLp TAu 20) ZVh 84) 76) TKe 35) 36) (R (R Ziq (R (R (R ZSp TJA 96) (R TGz (R (R Zgx (R (R Zaq (R (R (R (R (R (R (R (R (R ZIp (R (R (R (R (R ZIb (R ZCe (R (R TQa ZWv 86) Tjf 102) 118) 98) (R TYi (R (R (R Zgq (R (R TNg Zuu 80) Zav 104) 112) Ztf 110) Tpj 48) 46) 78) Znp 66) ZEp 72) (R Trd Zvd 18) 82) 76) TgA 12) Tae 30) Zyh 28) Tsi 113) Tni 122) Zpw 108) Zow 116) ZTd 34) 42) ZKu 106) 114) (R (R (R TGz (R (R (R Ziq (R ZLp (R (R TVg Ztg 18) ZGv 52) 20) 51) (R (R ZSp (R (R ZIp (R (R (R (R (R Tsd (R (R (R (R Zaq (R ZKi TKr 110) 106) Zrd 42) ZHc 74) Tae 30) 10) Zpw 108) Tti 105) Tni 122) Tae 30) 12) ZVh 76) 32) ZUh 96) 84) ZTd 34) 98) TIi 115) Zyh 28) 50) 98) 32) Zyh 28) 51) TIi 115) 100) 51) TIi 115) 120) 76) Zyh 28) Tni 122) Tti 105) Zpw 108) ZTd 34) 98) THi 127
    have TAV:= R (R (R TQi ZKb 116) TIi 123) TBi 122
    have TFV:= R TUm TDi 122
    have TGV:= R Tlu TDi 122
    have THV:= R ZBv (R ZCv Tsi 123) 113
    have TJV:= R (R (R (R (R TSv Tkw 73) Tmw 97) TUM 66) Tlw 81) TVU 72
    have TKV:= R TJV Ted 87
    have TPV:= R ZGn (R ZHn (R Thv Tff 102) 104) 98
    have TUV:= R (R (R (R (R (R Tka Tva 67) Tmw 97) Tlw 81) TUM 66) Tkw 73) TVU 72
    have TbW:= R Zzl Tpj 32
    have TkW:= R (R (R (R (R Tny (R (R Zzl (R (R TYi (R TYd (R u37 (R u45 Zlv 45) 37) 13) 46) Tbe 30) 32) ZQd 96) 79) Zbw 103) TDi 90) Zei 31) Tfd 87
    have TlW:= R ZUu Zvo 108
    have TMW:= R (R (R (R (R ZCl (R (R (R Tfj (R Tdj (R (R (R ZYw (R (R Zzl (R (R (R Tny (R (R (R ZOp (R (R (R Zql (R TTg (R (R ZYw (R ZAl (R ZOp (R ZMp TLv 36) 51) 42) 56) (R (R TlW ZTd 98) ZOo 116) 100) 34) 84) ZEv 52) TlG 20) 51) Tnf 104) ZRb 115) 103) TKv 99) ZQd 79) 96) Toj 32) 56) TkW 120) Tfd 87) 119) 95) Tni 123) Toi 125) 50) TBi 114) TDi 90) TCi 106) TVU 72
    have TOW:= R TMg ZRd 80
    have TUW:= R ZOp Tqu 51
    have TbX:= R (R (R ZAl (R (R ZCl (R (R (R (R (R ZAl Tbs 42) TCi 106) TDi 90) ZWd 34) TWf 44) 50) TBi 114) 42) TDi 90) TCi 106
    have TjX:= R (R TtB (R ZHn (R TAv Tze 97) 99) 98) Trw 68
    have TrX:= R (R (R (R (R TeL (R TJg (R (R TjX ZUh 84) ZId 76) 110) 92) Zvo 108) Zav 104) ZTv 116) TVU 72
    have TsX:= R TUW ZZv 115
    have TBY:= R (R (R ZCl (R (R ZAl (R (R ZMp (R (R (R (R (R (R (R (R ZCl (R (R ZAl (R (R ZMp (R (R (R (R (R (R TJg TUo 110) TWf 44) ZWd 34) (R (R (R (R (R (R ZMp (R (R Tny (R (R (R (R (R ZOp (R TVl (R (R ZWp (R ZKp ZLv 20) 36) (R (R Ztl ZGv 20) ZFv 36) 51) 52) 51) ZVm 84) Tcd 88) Zaw 115) TKV 83) 87) TsX 103) 36) (R (R TLg TUo 110) ZRa 80) 79) Tqw 68) Zqw 92) ZNi 76) ZAj 116) 108) TWf 44) ZWd 34) 36) TrX 100) 42) TCi 106) 50) TBi 114) TDi 90) TVU 72) (R (R (R TUW (R (R (R ZCl (R (R ZAl (R (R ZMp (R (R (R Tny (R (R Txe (R (R (R Zkl (R Zql (R (R (R ZRu u164 164) Zza 4) ZLv 52) 20) 12) ZUh 84) ZId 76) 92) ZRa 80) 79) Zaw 87) ZWd 34) 36) TrX 100) 42) TCi 106) 50) TDi 90) TBi 114) 115) Zhw 88) Zsq 40) 104) TsX 103) (R (R (R ZMp (R (R (R TeL TOW 92) Zvo 108) Zav 104) 100) TbX 36) TDi 90) 95) TWf 44) 36) TrX 100) 42) TCi 106) 50) TDi 90) TBi 114
    have TUZ:= R (R (R (R (R ZCl (R (R (R (R ZPp (R (R (R Zzl (R ZYw (R (R ZMp (R (R (R ZOp (R (R Zbj (R (R (R (R ZCl (R (R ZAl (R (R ZPp (R (R Zzl (R (R ZYw (R (R ZMp (R (R ZOp (R (R (R (R (R ZEe (R (R (R (R (R ZPu u164 164) (R (R ZOu u164 164) (R TSf (R (R (R (R Tli (R (R Zql (R (R Zkl (R (R (R Zbg ZSa 80) ZId 92) ZNi 108) 76) Zza 12) 20) ZCu 84) 88) ZIq 75) Zsq 104) ZYt 68) 11) 40) 4) TWf 44) ZWd 34) Zsb 35) 99) ZNv 116) TBY 119) Tpi 113) Tni 123) 115) Tqu 51) 36) TrX 100) 120) Tij 56) 96) Tkj 32) 63) TMW 127) 42) TCi 106) 50) TBi 114) TDi 90) (R (R Zql (R (R (R Zkw u128 128) ZCu 88) (R (R (R (R TPy (R Tli (R (R (R (R Tye (R ZLg (R Tgv TYc 86) 82) 94) Tqw 68) Zqv 80) ZNi 76) 104) 108) ZCg 81) ZCu 88) ZUh 92) 118) 84) ZLv 20) 52) 83) ZNv 116) 115) Tqu 51) TBY 119) 36) TrX 100) 120) 96) Tij 56) Tkj 32) 63) TMW 127) Tpi 113) Tni 123) 50) TBi 114) TCi 106) TDi 90) TVU 72
    have Tdab:= R (R (R (R ZPp (R (R (R Zzl (R ZYw (R (R Txe ZCu 88) ZUh 92) 120) 96) Tij 56) Tkj 32) 63) Tfc 80) Tic 95) ZPi 127
    have TTbb:= R (R Zkl Tks 12) ZId 76
    have Trcb:= R (R (R (R TUZ (R (R ZMp (R (R (R ZAl (R (R (R (R (R ZMp (R (R TUZ (R (R ZAl (R (R (R (R (R (R ZPp (R (R Tej (R Tny (R (R (R Zzl (R (R ZYw (R TPu ZTv 116) 120) Toj 56) 32) ZPd 96) (R u71 ZUg 71) 88) 87) 95) ZHb 103) 127) (R (R (R (R (R Zzl (R ZYw (R (R TeL (R TPu (R (R (R (R (R Tny Tnx 103) Trw 68) ZBu 87) ZUh 84) ZId 76) 88) 92) ZTv 116) 120) 96) Tij 56) Tkj 32) Zvo 108) TVU 72) 63) Tni 123) Toi 125) TDi 90) (R (R (R (R (R (R ZPp (R (R (R Zzl (R ZYw (R TeL (R (R Zkl (R Tep TXf 44) 12) ZId 76) 92) 120) 96) Tij 56) Tkj 32) 63) ZPi 127) Zvo 108) (R ZPp (R (R (R (R Zzl (R ZYw (R (R (R TeL (R ZHn (R Trw ZId 76) 68) 92) Zav 104) ZTv 116) 120) 96) Tij 56) Tkj 32) Zsb 99) 63) 35) Tdab 84) ZPi 127) 79) 42) TCi 106) 111) Zvo 108) 100) TbX 36) TDi 90) TVU 72) (R (R Tny (R (R (R (R (R ZPp (R (R ZYw (R (R (R Zzl (R (R (R Zqb u128 128) Tkt 94) TTbb 92) 96) Toj 32) Trg 46) 56) Zcw 120) 127) (R (R (R (R (R Zzl (R ZYw (R (R (R TeL (R (R (R (R TtB (R ZHn TPz 99) 98) Trw 68) ZUh 84) ZId 76) 92) Zav 104) ZTv 116) 120) 96) Tij 56) Tkj 32) Zvo 108) TVU 72) 63) (R (R (R ZYw (R ZPp Tij 63) 56) ZPe 127) Zaw 120) 115) Tfd 95) Tcd 88) 87) Tqf 103) 119) 42) ZOi 47) (R (R (R (R (R (R ZPp (R (R (R Zzl (R ZYw (R TOz (R (R (R TeL (R TjX ZId 76) 92) Zav 104) ZTv 116) 110) 120) 96) Tij 56) Tkj 32) 63) Tdab 84) Tfc 80) ZPi 127) Zvo 108) TVU 72) 79) 100) TbX 36) 111) TCi 106) TBi 114) TDi 90
    have TDcb:= R (R (R (R Zbj (R ZEe (R TaV Tof 103) 99) 83) Tpi 113) Tni 123) Tic 79
    have THcb:= R (R (R ZNp Tnj 48) Trcb 112) TDi 90
    have TMcb:= R (R ZPp (R (R (R ZNp Tjj 48) Trcb 112) TDi 90) 63) TDi 90
    have TUcb:= R (R (R ZYw (R TMcb (R (R (R TYl (R Tfj TkW 95) 119) Tni 123) Toi 125) 127) 120) THcb 56) TDi 90
    have Theb:= R (R TMcb (R TUcb (R (R ZNp (R (R (R (R ZYw (R (R ZAl (R (R (R TMcb (R TUcb (R (R ZNp (R (R (R Tej (R (R (R Tny (R TbW ZPd 96) 87) (R (R (R TMcb (R TUcb (R (R ZNp (R (R ZAl (R (R (R ZYw (R (R (R (R (R (R ZOp (R (R (R Tli (R (R ZMp TLw 36) ZTv 100) 116) (R ZMp (R (R Tji (R (R (R TfN (R (R ZUu (R ZFn (R (R Trw (R TbW ZCu 96) 84) Zxo 76) 68) 108) Tjf 98) 102) TvB 78) TVc 86) 118) ZTv 116) 100) 88) TLw 36) 51) (R (R (R TYl (R (R ZEe Tof 99) ZNv 116) 111) Tpi 113) Toi 125) 115) Tmf 104) Tof 99) Tni 123) TBi 114) 120) THcb 56) ZOi 47) 42) TCi 106) 48) Trcb 112) 111) 127) TDi 90) TVU 72) 103) Tic 79) 95) Tni 123) Toi 125) 48) Trcb 112) 111) 127) TDi 90) (R (R (R (R Tny (R (R TYi (R (R (R Zzl (R Twe TTbb 92) 96) ZKd 94) Tpj 32) 30) Tfc 80) 79) Ztw 95) Zcw 87) Tqf 103) 119) 42) TCi 106) 120) THcb 56) ZOi 47) (R (R (R ZAl Trg 42) TCi 106) TDi 90) 46) 48) Trcb 112) 111) 127) TDi 90
    have Tieb:= R Zzl (R ZYw Toj 56) 32
    have Tleb:= R (R TPy ZUv 116) ZUh 92
    have Tmeb:= R TSi THi 123
    have Tyeb:= R (R (R TfN Zzo 78) ZCc 102) TVU 72
    have TEeb:= R TKg (R TMg (R Tvv (R u70 Zbe 70) 102) 104) 110
    have Tcfb:= R TfN TVU 72
    have Tefb:= R Tqw TVU 72
    have Tffb:= R Trw TVU 72
    have Tifb:= R Tmw TVU 72
    have Tjfb:= R Tkw TVU 72
    have Tkfb:= R Tlw TVU 72
    have Tlfb:= R (R (R (R (R ZKc (R Zeb (R ZCe (R ZIb (R (R TBN Tjf 102) TYb 78) 98) 118) 94) 74) TPg 113) Tnd 89) TFi 122) TVU 72
    have Tmfb:= R (R (R Trw ZTh 76) ZSh 84) TVU 72
    have Tpfb:= R (R (R Tej ZPe 119) Tti 123) Twi 125
    have Tqfb:= R (R Tfj ZPi 111) ZQd 95
    have Tzfb:= R (R Tcfb Zlb 86) ZOd 78
    have TCfb:= R Tyv (R u71 Zfe 71) 103
    have TKfb:= R Tli (R Tji (R Trv TVc 86) 118) 88
    have TTfb:= R (R (R TFw Tifb 97) Tjfb 73) Tkfb 81
    have TWfb:= R (R (R (R TGw Tlw 81) Tmw 97) TVU 72) Tjfb 73
    have Tfgb:= R Zix (R ZZw Tkj 32) 63
    have Tggb:= R Zgq Tnj 48
    have Tkgb:= R (R Zix (R Zdx Tjj 48) 63) (R Tggb Tij 63) 56
    have Twgb:= R ZFm (R Zbg (R (R Ztm Tma 66) (R u70 ZRq 70) 78) 80) 74
    have Tzgb:= R Zex Twm 51
    have TCgb:= R Tfgb Tij 56
    have TGgb:= R Zix Tggb 56
    have THgb:= R TFw TkC 63
    have TLgb:= R (R ZZw (R Zdx Tpj 48) 32) (R (R ZQp Tnj 48) Toj 32) 56
    have TMgb:= R Tyv Tze 97
    have TSgb:= R TjV Tkj 32
    have TWgb:= R ZJl (R ZRp (R ZZw TTt 56) 51) 36
    have TZgb:= R ZTp (R ZZp (R Zbx TTt 56) 51) 36
    have Tbhb:= R Tfgb (R TYy TCgb 63) 56
    have Tfhb:= R Zix (R ZLp (R Ziq TlG 51) 20) 56
    have Tghb:= R ZMl (R Zfx Toj 56) 32
    have Tlhb:= R (R Zzl Tbe 32) Tde 26
    have Tqhb:= R Zax (R ZWw TQz 12) 36
    have Trhb:= R Zhx Tqhb 51
    have Tshb:= R (R Tej ZYv 119) TJi 123
    have Txhb:= R TAv Zcv 106
    have TPhb:= R ZIp (R (R Zgq (R (R TRf Tyg 47) TZf 44) 48) TBb 11) 12
    have TZhb:= R ZXp TVA 36
    have Thib:= R (R Zgq (R ZSp Tpj 32) 48) (R (R ZQp Tjj 48) Tkj 32) 63
    have Trib:= R (R ZSp Tke 32) Tme 63
    have Twib:= R TVe (R (R (R (R ZWu u39 39) u38 38) Thb 8) (R TSa (R Zec (R ZDw ZZb 194) 193) 135) 168) 40
    have Tyib:= R (R (R (R Tzw Tlw 81) Tmw 97) TVU 72) Tjfb 73
    have TDib:= R (R (R TVe TKe 35) Teb 4) Thb 40
    have TEib:= R (R (R (R THw Tkw 73) Tlw 81) ZBp 72) Tifb 97
    have TMib:= R ZSl (R ZAl (R ZKl (R Zul Tqx 20) 32) 26) 50
    have TQib:= R ZSw (R Zxp TDib 36) 51
    have TSib:= R (R Tpe Tab 79) Tbb 87
    have Tijb:= R Zbx (R ZKl Toj 32) 56
    have Tmjb:= R (R Ztl Twm 20) TTt 36
    have Tojb:= R (R Tmeb ZQh 92) TDi 122
    have Txjb:= R Ztl TVl 36
    have TDjb:= R TYi Tlhb 30
    have TIjb:= R ZKl (R Znl (R (R Trm TJd 28) (R ZKl Tke 32) 31) 12) 32
    have TKjb:= R (R Zml THd 12) TFd 32
    have TMjb:= R ZRp (R ZVw TRB 12) 32
    have Tfkb:= R (R TPy ZId 92) ZNi 108
    have Tlkb:= R Zml (R ZJl TQz 36) 12
    have Tpkb:= R ZKl (R Zml (R Zzl (R Too Tlhb 30) 26) 12) 42
    have Tskb:= R TPy ZVh 92
    have Tvkb:= R (R TPy ZTh 92) ZNi 108
    have TDkb:= R Tskb ZNi 108
    have THkb:= R TRi THi 123
    have TQkb:= R ZSp TRB 32
    have TRkb:= R (R (R TIu ZTv 116) Zkv 108) TCi 122
    have Tclb:= R (R Tskb Zxo 108) ZOo 116
    have Tglb:= R (R (R (R (R Tka ZWk 67) ZJk 66) Tkfb 81) Tifb 97) Tjfb 73
    have Tllb:= R (R TeL Zxo 108) ZId 92
    have Tylb:= R TQi (R TPy TzV 92) 123
    have TElb:= R (R TPy ZOo 116) ZUh 92
    have TGlb:= R (R (R TVN ZNi 108) ZId 92) ZSa 80
    have THlb:= R Zsl TlG 20
    have TYlb:= R (R (R (R (R (R (R (R ZCe Zwd 82) TFi 122) (R ZIb (R (R ZKc (R Zeb (R TBN TYb 78) 94) 74) Tjf 102) 98) 118) TFi 122) Zwd 82) TVU 72) ZSh 92) ZSv 116
    have TZlb:= R TRu ZSh 92
    have Tpmb:= R Tmi (R Tji (R Trv Tcd 87) 119) 88
    have Tqmb:= R TTfb (R u64 Zyw 64) 63
    have Tsmb:= R (R TRi ZUv 116) ZUh 92
    have Tzmb:= R (R (R TQi ZPo 116) TsE 84) ZNi 108
    have TMmb:= R TDkb ZUv 116
    have TNmb:= R TLm ZTh 92
    have TQmb:= R Zbj (R Zcj Tpf 99) 119
    have TSmb:= R Zcj (R ZEe TKV 119) 83
    have Tanb:= R Zaq (R ZXp (R ZPp (R ZLp (R Zgx TKy 50) 20) 26) 36) 42
    have Tcnb:= R (R Zcj TiN 99) (R TSv TUM 66) 83
    have Tinb:= R Zaq (R ZXp (R ZLp (R Zgx (R (R (R Zgx TTg 50) TOn 52) ZWd 34) 50) 20) 36) 42
    have Tlnb:= R TSmb (R (R Zbj (R (R TCm Txa 67) TVU 72) 119) TaV 83) 99
    have Tnnb:= R TNx TBi 122
    have Ttnb:= R ZXp Ttm 36
    have Tunb:= R TQi Zpv 108
    have THnb:= R (R (R (R (R (R (R (R THV TiN 99) Tlw 81) Tmw 97) Tkw 73) TJV 83) TVU 72) ZYv 119) ZNv 116
    have TMnb:= R Zax TEu 36
    have TOnb:= R Tyib TEu 20
    have TQnb:= R (R TsE ZMi 108) TCi 122
    have Teob:= R (R TSmb TOg 113) ZKb 116
    have Tiob:= R (R ZEe ZMv 116) TOg 113
    have Tjob:= R ZMl TRB 32
    have Tkob:= R Tfn Zdj 116
    have Tqob:= R (R (R TKw Tjfb 73) Tkfb 81) Tifb 97
    have Tsob:= R Zml Trm 12
    have Txob:= R Zaq (R Zgx (R ZXp ZWd 36) 50) 42
    have TMob:= R (R (R (R (R ZMa (R (R (R (R (R (R (R Zrh TGi 122) ZHa 74) (R ZKi Tzi 105) 89) TXb 110) TWb 94) TGi 122) ZHa 74) 80) ZMi 108) ZTh 92) ZUf 74) Tax 68
    have TVob:= R (R (R (R (R (R (R Ziq TZhb 51) TIi 115) TMob 76) (R (R (R (R (R (R (R (R (R (R ZIi ZKu 98) TEi 122) (R ZZi (R ZIb (R (R (R TfN TXc 86) Tkf 102) TXw 78) 82) 118) 110) ZKu 98) TVU 72) Tti 105) Tsi 113) Tni 122) Zkv 108) ZRv 116) 100) TYlb 84) Tui 89) Tsi 113
    have Tzpb:= R (R TMg Tqf 111) Tnf 104
    have THpb:= R (R Tli Zaw 119) (R (R Zbj Tad 83) Tcd 119) 88
    have TKpb:= R (R Tiob (R Teob ZZv 103) 119) TIi 123
    have TMpb:= R (R Tiob TvE 119) TOg 113
    have Tsqb:= R (R (R (R (R Tcnb (R (R (R TQi (R TMpb (R (R (R Tyv (R (R TQmb Tlv 83) THpb 87) 103) TCfb 104) (R (R (R (R (R (R Tcnb (R (R (R TMpb (R (R TQi (R (R (R Tlg (R (R (R (R Thib (R (R (R Zbj ZOv 116) ZYv 119) TJi 123) 127) Tlv 83) THpb 87) ZTu 104) 100) TFV 96) Tvn 76) 108) TDi 122) 99) TYlb 84) Tod 89) 73) TOg 113) ZNv 116) TIi 123) Zvo 112) Zkv 106) 100) 99) 108) TYlb 84) Tod 89) 73) TIi 123) ZNv 116) TDi 122) TOg 113
    have Ttqb:= R ZKl Trg 42
    have Thrb:= R Thib ZYv 127
    have Txrb:= R Tsqb (R (R (R (R (R (R (R TQi (R TMpb (R (R (R (R (R Tsqb (R (R (R (R TMpb (R (R (R TRi (R (R TLn (R (R Tzm (R (R Zbj (R TWi ZYv 127) 119) (R Tsqb (R (R (R (R TMpb (R (R (R (R TQi (R Tlg (R (R (R TRi (R (R TLn (R (R Tzm (R Tlv (R (R (R THpb (R (R TWi THt 127) Tunb 111) 104) Tdd 95) ZAv 119) 87) 125) ZFu 89) 82) Tze 98) 92) TAe 105) TOg 113) 112) 108) TDi 122) Tvn 76) Zvn 100) 99) Tfn 84) ZNv 116) TIi 123) 97) 83) 125) ZFu 89) 82) Tze 98) 92) TDi 122) TAe 105) 99) Tfn 84) ZNv 116) TIi 123) 97) TOg 113) (R (R (R (R TKfb Thrb 119) THpb 87) (R (R Zbv Tlb 72) Tho 102) 104) ZAb 112) 106) ZNr 103) Zvn 100) 99) 108) Tfn 84) TDi 122) TFV 96) TIi 123) ZNv 116) TOg 113) 97
    have Tyrb:= R TKfb ZZv 119
    have Tesb:= R (R (R (R (R Txrb (R (R (R TQi (R (R (R (R (R (R Tiob Thrb 119) (R (R (R (R Txrb (R (R ZIb (R (R (R (R (R (R (R TQi (R (R (R Tyv Tyrb 103) TCfb 104) ZSu 100) 108) TFV 96) Tja 97) (R (R (R Zbj ZEg 83) Zaw 119) TRg 113) 87) TIi 123) TYlb 84) Tnd 89) 98) Zbr 82) 81) TDi 122) ZNv 116) TOg 113) 99) TFV 96) TIi 123) ZNv 116) (R (R TGu ZAb 106) Zvo 100) 112) 108) Zbr 82) Tja 97) 81) TOg 113) TIi 123) ZNv 116) TDi 122
    have Tfsb:= R TYi Trg 46
    have Tftb:= R (R (R (R (R (R TQi (R (R (R (R (R (R (R TwE (R (R (R (R (R (R (R (R (R TQi (R (R (R (R Tinb (R (R (R (R Zsl (R Zml (R Tsob TKd 28) 12) 20) Tkj 32) Trib 31) Tvkb 76) 63) TFV 96) ZAb 106) Zvo 100) 108) Tfn 84) TDi 122) ZNv 116) TIi 123) Tesb 114) (R (R TYl (R Tej (R THV (R (R Tpe Tdd 87) ZPi 79) 83) 95) 111) ZYv 119) 127) TFV 96) Tvi 125) 113) (R (R (R (R ZEe (R (R (R (R (R TQi (R (R (R (R (R (R Tym TRg 113) TWi 125) (R (R ZPr u107 107) u109 109) 105) Tnd 89) (R u65 Zhd 65) 73) ZAb 106) 108) TIi 123) ZNv 116) TDi 122) ZYv 127) 119) TRg 113) TIi 123) ZNv 116) 81) Tfn 84) ZNv 116) TIi 123) (R Tyv (R (R Tyrb Tbb 87) TCfb 104) 103) 99) Zvo 100) 108) TDi 122) TFV 96) Tfn 84) ZNv 116) TIi 123
    have TLtb:= R (R (R (R (R Tftb (R (R (R (R TQi (R (R (R (R Tinb (R (R (R (R (R TQi (R Tftb (R (R (R TwE (R (R (R TPf TAg 47) Zle 44) Zsb 35) 99) TQg 113) Tja 81) 97) 108) Tfn 84) TDi 122) TIi 123) ZNv 116) 63) Tesb 114) Zvo 100) ZAb 106) 108) (R (R (R (R Zbj (R Tlv (R (R THpb (R THt Tunb 111) 104) Tdd 95) 87) 83) ZYv 119) TIi 123) ZNv 116) 127) TQg 113) Tja 81) 97) Tfn 84) TDi 122) ZNv 116) TIi 123
    have TQtb:= R (R (R (R Thib TLtb 112) TFV 96) TIi 123) ZNv 116
    have TRtb:= R Tqp TDi 122
    have TUtb:= R ZXp (R Ziq (R ZLp TEu 20) 51) 36
    have Taub:= R TElb Zvo 108
    have Tmub:= R Tqv TXb 78
    have Txub:= R Zcj (R Tlv Ted 87) 83
    have TBub:= R TPy ZQh 92
    have TLub:= R (R (R (R (R (R (R TGw (R (R (R (R TeV (R ThN (R (R ZJb ZEg 83) TRg 113) 81) 87) (R Zcj TKV 83) 119) (R TQi Tpi 122) 113) TIi 123) 124) TiN 99) Tjfb 73) Tifb 97) Tkfb 81) Zle 108) ZDv 116
    have TWub:= R (R TvV (R (R (R (R (R Tzw (R (R (R TEib (R TwN TMmb 76) 112) Tag 12) TYf 48) 84) ZJv 20) Tjfb 73) Tkfb 81) Tifb 97) 51) TLub 115
    have Tewb:= R TWfb (R (R TvV (R (R (R (R (R (R (R (R (R (R TKw (R (R (R (R (R (R (R TAw Tifb 97) Tkfb 81) Tjfb 73) (R Tglb (R Tzw (R ZGn (R (R (R TJw (R (R TwN TXf 12) (R (R Twgb ZVh 92) Zlm 68) 76) 42) (R (R (R (R (R ZLg (R ZUm (R Tiv Tad 87) 83) 88) (R Tlfb Zbr 82) 81) Zwd 82) ZSh 92) ZSv 116) 90) ZKu 106) 98) 84) 100) 114) ZIv 20) ZHv 36) ZEv 50) 56) (R (R Tglb (R (R (R (R (R (R (R (R (R (R TvV (R TAw (R (R Tzw (R ZHn (R (R TEib (R (R TwN TZf 12) Tclb 76) 48) Zav 112) 104) 84) ZGv 20) 50) 51) TLub 115) (R (R Tglb (R (R (R (R (R (R (R (R ZHn (R (R TEib (R ZGn (R (R TJw TVf 42) ZKu 106) 98) 48) Zav 112) 104) Tuw 68) ZDv 116) TiN 99) Tjfb 73) Tifb 97) Tkfb 81) Zle 108) 100) TWub 36) 114) ZDv 116) Tuw 68) TiN 99) Tjfb 73) Tifb 97) Tkfb 81) Zle 108) 100) TWub 36) 120) TUV 75) Tuw 68) TiN 99) Tjfb 73) Tifb 97) Tkfb 81) Zle 108) ZDv 116) 51) TLub 115) 124
    have Tfwb:= R (R ZHn Zav 104) ZTv 116
    have TFxb:= R TWfb (R (R (R (R (R (R (R (R TJw (R (R (R (R TEib (R Tglb (R TwN (R (R TKw (R (R Zbg (R (R (R Twgb Tjfb 73) TUV 75) (R (R (R TjV (R (R TTfb Tlj 63) TNmb 127) 32) TDi 122) ZSa 96) 90) 80) (R (R (R (R (R (R (R TWfb (R TJw (R (R TEib (R (R Tglb (R (R TKw (R (R TwN (R (R (R (R (R (R TjV (R Tny (R Tyib (R (R (R TWfb (R (R (R (R TJw (R (R TwN (R (R Tny (R (R TjV (R (R (R (R (R TEib (R (R Tglb (R (R TKw (R TPV (R (R (R (R Tylb ZRv 116) Zvo 108) TBi 122) Tlj 63) 114) 56) Tfwb 120) 100) TWf 36) 112) TVf 48) Zle 108) TiN 99) Tuw 68) 32) ZId 96) 26) ZTh 90) 76) TXf 12) 42) Tjfb 73) Tifb 97) Tkfb 81) 124) (R (R (R TAw (R TvV (R (R (R Zyu u148 148) TEc 19) Ztg 18) 51) 50) ZJe 115) ZRv 114) 116) Zch 24) 20) 26) 32) ZVh 84) ZTh 90) ZId 96) Zyh 28) Tewb 52) 76) TXf 12) 56) Tfwb 120) 100) TWf 36) 112) TVf 48) 42) 124) Zle 108) TiN 99) Tuw 68) Tifb 97) Tjfb 73) Tkfb 81) 92) 56) Tfwb 120) 76) 100) 112) TXf 12) TWf 36) TVf 48) 42) TUV 75) Tuw 68) TiN 99) Tjfb 73) Tifb 97) Tkfb 81) Zle 108) 124
    have TIxb:= R TjV Toj 32
    have Tbyb:= R (R (R TWfb (R TFxb (R (R (R (R (R (R (R (R (R TAw (R Tyib (R TvV (R THgb (R TIxb (R TWfb (R (R (R Tny TIv 26) Tojb 90) Zle 108) 124) 96) 127) 51) 20) 50) Tyx 115) (R (R (R TQi ZOo 116) Zkv 108) TCi 122) 84) (R (R TQm Zkv 108) TCi 122) 114) Tjfb 73) Tkfb 81) Tifb 97) Zle 108) TCi 122) 106) 124) (R TWfb (R (R (R (R THgb Tkfb 81) Tjfb 73) Tifb 97) THi 127) 124) 123) Zem 120
    have Txyb:= R (R Tglb (R (R TWfb (R (R (R (R (R (R TFxb (R TWfb (R (R Tglb (R (R TwN (R TIxb Txx 96) 76) Tag 12) 36) Tbyb 100) 124) 106) (R (R (R (R TEib (R TwN (R Tbhb TGlb 96) 76) 112) Tag 12) TYf 48) THi 127) 123) Tuw 68) Tjfb 73) Tkfb 81) Tifb 97) 124) Zem 120) 36) Tbyb 100
    have TKyb:= R (R Tqob (R (R (R (R (R TWfb (R (R (R (R (R Tglb (R TEib Tfwb 112) 100) TZf 48) Tag 36) Tuw 68) TiN 99) 124) Zle 108) Tifb 97) Tkfb 81) Tjfb 73) 120) Txyb 56
    have Tqzb:= R (R TwN (R (R Tqob (R (R TWfb (R TFxb (R (R (R (R (R TTfb (R (R (R (R (R TvV (R Tglb (R Tyib Ttn 20) 36) 51) TsE 84) TRkb 100) THnb 115) THi 123) 127) TSgb 63) (R (R TwN (R (R Tqob (R (R (R (R TWfb (R (R (R (R Tglb (R TEib TYf 48) 36) TGlb 112) Tllb 100) Tuw 68) 124) Tifb 97) Tkfb 81) Tjfb 73) 120) Txyb 56) 76) TKyb 12) 96) Tewb 52) TCi 122) 106) 124) Zle 108) 120) Txyb 56) 76) TKyb 12
    have Trzb:= R Tfwb Zvo 108
    have Ttzb:= R TvV Tqm 51
    have TUzb:= R Ttzb TIi 115
    have TiAb:= R (R (R ZVm ZCu 88) ZUh 92) ZUv 116
    have TCAb:= R (R Tglb (R (R (R (R (R (R (R (R Tny (R (R (R TvV TOnb 51) TRtb 115) ZQh 92) 90) (R Tyib (R TTfb (R (R (R TTfb (R (R Tyib (R (R (R (R (R (R Tyib (R (R (R (R (R (R TJw (R Tyib (R (R (R (R TTfb (R (R Tyib (R Ttzb TGd 28) 20) Tme 31) 63) (R (R (R TAw (R TRi (R (R (R TwN (R Ttd Zrd 10) 12) ZId 76) Ztg 18) 92) 50) ZNv 116) TKpb 114) 115) TiN 99) TGd 28) 20) 42) Tjfb 73) Tifb 97) Tkfb 81) (R (R TAw TQw 50) TBi 114) 122) TGd 28) 20) Tkfb 81) Tjfb 73) Tifb 97) TUzb 123) TGd 28) 20) Tme 31) 63) (R (R (R TwN Tdv 12) Txx 76) (R (R TUzb TGd 28) Tme 31) 123) 106) Tme 31) 63) 20) 26) TiAb 84) Tuw 68) Tjfb 73) Tkfb 81) Tifb 97) TJV 83) 36) (R (R (R (R (R TTfb (R (R (R TEib Tjj 48) Trzb 112) TiN 99) 63) Tuw 68) Tjfb 73) Tkfb 81) Tifb 97) 100
    have TaBb:= R TCAb (R (R (R (R (R (R (R Tglb (R (R (R (R TEib (R TJw (R TwN (R TyB Tyg 47) 12) 42) 48) Tllb 76) TRkb 106) Trzb 112) 100) (R TCAb (R (R TvV (R (R (R (R (R (R TOnb TiAb 84) Tuw 68) Tjfb 73) Tkfb 81) Tifb 97) TJV 83) 51) THnb 115) 127) 36) Tuw 68) TiN 99) Tjfb 73) Tifb 97) Tkfb 81) 127
    have TLBb:= R TwN TKu 12
    have TXBb:= R (R (R TTfb TSgb 63) TaBb 96) (R (R TvV (R (R (R (R (R (R (R (R TJw (R (R TAw (R (R Tbs Tqzb 44) ZWd 34) 50) (R (R (R (R (R (R (R (R TvV (R (R Tny (R TOnb (R (R (R (R ZLg (R ZUm (R Tiv ZAu 87) 83) 88) Tlfb 81) ZSh 92) Zwd 82) 84) 90) (R (R (R (R TJw (R (R (R (R TjV (R (R (R TTfb (R (R (R TIu (R TwN (R TEib ZNi 112) 76) 108) Tpj 48) (R Too ZEh 28) 12) 127) Tkj 63) Tae 30) 32) TaBb 96) TBi 122) ZQv 116) 42) Tjfb 73) Tifb 97) Tkfb 81) 26) 51) ZQv 116) TKpb 115) Tuw 68) TiN 99) Tjfb 73) Tifb 97) Tkfb 81) 114) 42) Tjfb 73) Tifb 97) Tkfb 81) (R (R (R (R Tzw (R TLBb TQnb 76) 84) (R (R TvV TEu 51) THnb 115) 20) TKe 35) THi 123) 106) Tifb 97) Tkfb 81) Tjfb 73) 51) THnb 115) 127
    have TLCb:= R (R (R (R (R (R (R (R (R (R (R Tglb (R (R TEib (R (R (R (R (R (R (R (R Tglb (R (R TEib (R (R (R TjV (R TPV (R (R Tqmb TIu 127) TBi 122) 114) 32) TaBb 96) ZTv 116) 48) Trzb 112) 100) TXBb 36) Tuw 68) TiN 99) Tjfb 73) Tifb 97) Tkfb 81) (R (R TwN TUL 12) Zxo 76) 108) 48) Trzb 112) 100) TXBb 36) Tuw 68) TiN 99) Tjfb 73) Tifb 97) Tkfb 81) (R (R (R (R Tglb (R (R TEib (R (R TjV (R Tqmb TRkb 127) 32) TaBb 96) 48) Trzb 112) 100) TXBb 36) Tuw 68) TiN 99) 106) Tjfb 73) Tkfb 81) Tifb 97
    have TNCb:= R TAw (R (R TKw TYx 56) TLCb 120) 50
    have TTCb:= R (R (R (R (R (R TNCb Teob 114) TIi 123) TiN 99) Tjfb 73) Tkfb 81) Tifb 97
    have TdDb:= R Tpm (R (R TJb (R TEeb Zjg 80) 16) ZOi 111) 47
    have TlDb:= R (R (R (R (R TKw Toj 56) TLCb 120) Tjfb 73) Tifb 97) Tkfb 81
    have TMDb:= R (R (R TTfb (R (R TjV (R (R (R TjV (R (R (R (R (R (R (R (R Zcj (R Tny (R (R (R Tzw TFv 84) TTCb 20) Tpi 122) 26) 113) TFV 90) TJV 83) TiN 99) Tjfb 73) Tifb 97) Tkfb 81) TIi 123) 96) TlDb 32) (R (R (R Tyib (R (R Tny (R (R (R (R (R TEib (R TFB THnb 120) 48) Tkfb 81) Tifb 97) Tjfb 73) (R (R (R Tglb (R (R (R (R TJw (R (R (R TAw Tlo 50) Teob 114) TiN 99) 42) Tjfb 73) Tifb 97) Tkfb 81) 36) ZDv 52) (R (R (R (R TSi ZAb 108) TCi 122) THi 123) ZQh 92) 106) 112) 90) TTCb 26) 20) ZJe 100) Zdj 84) 116) 96) TlDb 32) 127) (R (R (R (R TkC TLCb 120) Tjfb 73) Tifb 97) Tkfb 81) 63) TIi 123
    have TiEb:= R (R (R (R (R TKw (R TIxb (R (R (R TvV (R (R (R (R (R TKw (R (R Tojb (R (R TEib (R (R (R TwN (R Tglb TIt 36) 12) Zvo 100) TkI 76) 112) Tnj 48) 108) Tqzb 44) 56) TLCb 120) Tifb 97) Tjfb 73) Tkfb 81) 51) TMDb 115) TDi 122) 96) 56) TLCb 120) Tifb 97) Tjfb 73) Tkfb 81
    have TjEb:= R TjV TlDb 32
    have TzEb:= R (R (R TNCb Tjfb 73) Tkfb 81) Tifb 97
    have TGEb:= R (R Tny (R (R Tglb (R (R (R Tyib TzEb 20) ZRv 114) ZOo 84) 100) (R TjEb (R (R TvV (R (R (R (R (R TKw (R (R (R (R TEib (R TLBb TGlb 76) 112) Tnj 48) TKe 35) Tuw 68) 56) TLCb 120) Tifb 97) Tjfb 73) Tkfb 81) 51) TMDb 115) 96) 36) 26) TiEb 90
    have TOFb:= R TWfb (R (R (R (R (R TKw (R (R TTfb Tij 63) (R (R Tny (R (R (R (R TvV (R (R (R (R (R TKw (R (R (R (R (R (R (R (R (R Tzw (R (R (R (R (R TvV (R (R (R (R (R TKw (R TQi (R TRi (R (R (R TjV (R TwN (R (R (R TEib (R Tglb Zvo 100) 112) TQz 36) (R u64 ZAw 64) 48) 12) 32) ZVh 76) ZUh 96) 92) 108) 56) TLCb 120) Tifb 97) Tjfb 73) Tkfb 81) 51) TMDb 115) THi 123) TGEb 116) (R (R TJw (R THM (R (R Tcm ZGq 14) ZEq 9) 10) 42) TCi 106) 122) 84) TzEb 20) (R (R Tka ZWt 67) ZEw 66) 3) (R (R Tka ZJw 67) ZFw 66) 8) Tqzb 44) Tjfb 73) Tkfb 81) Tifb 97) (R (R TQi (R (R Tyib (R (R Tglb (R (R TEib Tnj 48) Zvo 112) 100) TEu 36) 20) (R (R TjEb TJv 96) THi 123) 84) 108) TBi 122) 114) 56) TLCb 120) Tifb 97) Tjfb 73) Tkfb 81) 51) TMDb 115) THi 123) TGEb 116) 26) TiEb 90) 127) 56) TLCb 120) Tifb 97) Tjfb 73) Tkfb 81) 124
    have TJGb:= R (R Zcj (R (R Zbj (R Zcj (R Tyv Tpf 103) 99) 119) (R (R TNx Tja 81) TMgb 98) 97) 99) TQmb 103
    have TXGb:= R (R TOFb ZPi 79) ZHb 103
    have TbHb:= R (R (R TGu Zbr 82) TPg 113) Tja 97
    have TcHb:= R ZEe Txub 119
    have TfHb:= R TEeb (R (R (R TJg Tvv 104) TXb 110) TOa 102) 80
    have TlHb:= R (R Zzl TKjb 26) (R (R (R Zkl TJd 12) TKjb 26) Zfa 96) 32
    have TsHb:= R ZVw (R ZZp (R ZOp TgH 26) 42) 12
    have TvHb:= R TEeb Tec 80
    have TwHb:= R (R TEeb (R Tqv TfHb 78) 80) TvHb 79
    have TyHb:= R Tzpb (R (R TJg Tmub 110) Tnf 104) 80
    have TBHb:= R Tzmb (R (R (R ZEj ZVh 92) ZOo 116) Zxo 108) 100
    have TFHb:= R Tlnb Tic 79
    have THHb:= R (R (R TRi ZKb 116) TBi 122) TIi 123
    have TIHb:= R TPy ZJe 116
    have TfIb:= R (R (R (R TkI (R Tfkb (R (R (R (R (R (R TVN Tax 68) Tqfb 79) Zdj 84) ZJe 100) Toi 125) ZSa 80) 116) 122) ZId 92) TIi 123) ZNi 108
    have TcJb:= R (R Tfgb (R (R (R ZZw (R TLgb (R (R (R Zfx (R (R ZYw (R (R TYi (R (R Trd TFd 28) (R (R (R Zbx (R ZXw (R (R (R (R (R ZEj Zdj 116) TIi 123) ZVh 92) ZMi 108) TCi 122) 84) 106) Ztg 20) Trg 42) 18) 46) Tae 30) 26) Txn 90) 50) ZNi 108) (R (R TAV (R (R (R (R (R (R (R (R (R (R Tnnb (R (R TRi (R TXd (R (R (R (R (R TBx Txub 119) TOg 113) TIi 123) (R (R (R TGu (R Tnnb (R Tfv (R (R Zvi Toa 66) TPa 102) 86) 98) 82) TBi 122) (R TMgb ZNr 103) 97) 99) (R Tyx Zxo 108) 100) 76) 92) TIi 123) 98) TOg 113) (R TJGb TIx 83) 81) Tvn 90) ZMi 106) (R (R TQm Zxo 108) TBi 122) 100) TOg 113) ZKb 116) TBi 122) (R TRu ZVh 92) 84) 108) TIi 123) 114) 112) 32) (R (R (R (R (R Zbx (R Zdx (R (R (R (R Zfx (R Zax (R Tas TYf 44) 36) 50) TIHb 100) (R (R Zdx (R (R (R (R Zcx (R Zfx Tnj 56) 48) (R (R (R (R Zax (R Zbx (R (R TEf Tpg 46) ZWd 34) 42) 36) ZMi 106) Zxo 100) Zle 44) 50) THHb 114) ZId 92) 48) TfIb 112) 108) (R Zbx (R Zdx Tpg 48) 42) 46) 48) 42) THHb 114) TfIb 112) (R Txx THi 123) 106) ZId 92) 96) TIi 123) 127) (R (R (R (R (R Zbx (R Zfx (R (R Zax (R (R (R Zbx (R Zdx TXM 48) 42) (R (R (R Tfkb (R ZYw (R (R ZXw TKy 20) Zdj 84) 26) 116) Tkn 90) ZNi 108) 112) ZWd 34) 36) (R TIHb Zxo 108) 100) 50) 42) THHb 114) Txx 106) ZId 92) TIi 123) 96
    have TnJb:= R (R Zhx (R (R (R (R Zhx (R ZXw (R ZZw TOw 32) 20) 51) Tclb 84) TcJb 115) (R (R (R TPy (R (R (R (R (R Zax (R ZWw (R ZXw Tclb 84) 76) 100) Twm 20) ZMu 36) Zzm 12) ZDv 52) 116) Zxo 108) ZId 92) 96) 51) TcJb 115
    have TyJb:= R (R (R (R Zhx (R Teh (R Zhx (R Zax TKe 36) 51) 35) 51) ZDv 52) TnJb 100) TcJb 115
    have TGJb:= R (R Zix (R (R (R (R Zhx (R ZXw (R TMnb TnJb 100) 20) 51) TcJb 115) TQnb 84) THi 123) 127) (R (R TCgb ZQs 127) (R (R (R TPy TyJb 116) ZId 92) ZMi 108) 96) 63
    have TgKb:= R (R Zax (R (R (R (R (R Zbx (R (R (R Zax (R TEf (R (R Zfx (R TPy (R (R (R TQi (R Tbhb THi 127) 123) ZId 96) TBi 122) 92) 114) ZWd 50) 34) 36) TnJb 100) Trg 46) 42) TGJb 106) TyJb 116) (R (R Zbx (R (R Zax TWf 36) TnJb 100) 42) TGJb 106) 44) (R (R Zdx (R (R Zhx (R (R Tpn Zle 44) TKe 35) 51) TcJb 115) 48) ZNi 112) 108) 36) TnJb 100
    have ThKb:= R ZZp Trg 42
    have TiKb:= R TYi Tbe 30
    have TmKb:= R (R ZVw Tpm 12) (R TPf (R (R ZFp Tpm 12) TKe 36) 35) 51
    have TnKb:= R ZWw TgKb 76
    have ToKb:= R Zul Trg 42
    have TrKb:= R Tzmb THi 123
    have TxKb:= R (R Thu ZAb 108) TCi 122
    have TFKb:= R THt TXGb 111
    have TOKb:= R (R TIu ZOo 116) Zvo 108
    have TpLb:= R (R Tim TXGb 111) (R (R Tej TJi 123) ZPe 119) 87
    have TcNb:= R (R Zax (R Zfx Tas 50) 36) Trg 46
    have TeNb:= R Zbx (R TcNb (R ZWw (R Zbx (R (R (R THHb (R (R (R (R ZWw (R ZYw TgH 26) 12) (R (R (R TcHb (R Tep Zsb 35) 99) TbHb 81) Tkob 84) 90) Zyh 28) ZKb 116) 92) TOg 113) TBi 122) 42) 12) 114) 42
    have TmNb:= R (R (R (R (R (R (R (R Zhx TeNb 115) (R (R Tqhb ZNi 76) Zvo 100) 51) (R (R (R (R (R (R ZOp (R (R (R ZRp TiKb 32) (R (R ZZp (R (R ZWp (R (R TFV (R (R (R Zex Tlo 50) ZDv 52) TGV 114) 116) THi 123) 36) Zvo 100) 42) ZAb 106) 96) ThKb 46) 90) (R ZVw (R ZZp ThH 42) 12) 26) ZNi 76) ZAb 106) (R (R (R Tshb (R TFKb (R THt (R (R (R THpb Zpv 104) Tvi 113) ZNv 116) 111) 87) 125) ZYv 119) THi 123) 115) (R (R (R (R (R (R (R (R (R (R (R TmKb (R (R Tfj (R (R TRi (R (R Txjb ZUv 84) ZDv 52) 116) Toi 122) 125) ZOi 111) 47) THi 123) Zxf 115) (R (R (R (R TmKb (R (R THt (R (R (R TOFb (R (R (R Ztl (R Zjl TQz 12) 36) (R (R (R (R TIjb (R Tpkb (R (R Zkl (R (R Thp (R (R Tsd ZGq 10) (R u29 Zyr 29) 30) 14) ZOw 8) 26) TRB 12) 32) 42) Tfn 90) Tsmb 96) Tzy 3) 84) Zud 15) 79) Zbw 103) Zcw 87) 119) ZOi 111) 47) ZCj 116) Zqw 122) Zyh 28) 92) (R (R (R (R (R TmKb (R (R Tfj (R (R TRi (R Tfh ZDv 52) 116) Toi 122) 125) ZOi 111) 47) TEc 19) (R (R (R TmKb (R (R (R (R (R (R Zzv u49 49) u55 55) u59 59) u179 179) (R TCd (R u43 Zdv 43) 11) 35) TEc 19) 47) Zyh 28) Zxf 115) 92) THi 123) Zxf 115) 20) THi 123) Zle 44) Zxf 115) Zvo 100) ZNi 76) ZAb 106) 51) 120) THi 123) Zle 44) ZNi 76) Zvo 100) ZAb 106
    have ToNb:= R (R TcHb TbHb 81) Tkob 84
    have TyNb:= R TmNb (R (R (R (R (R (R (R (R ZTp (R ZFp (R THM (R (R Tcm Zqd 14) Zpd 9) 10) 12) 42) Zxp 8) TTt 36) Tzy 3) Zle 44) ZNi 76) Zvo 100) ZAb 106) 56
    have TINb:= R (R (R (R (R ZFp (R (R (R (R (R TSf (R (R (R (R Ztn u33 33) u39 39) Tta 3) (R TSa (R Zdt (R ZCw ZOj 197) 198) 135) 163) 35) TBb 11) Tzy 3) Zxp 8) (R (R TRf TBg 47) TAb 11) 15) 12) Zle 44) ZNi 76) Zvo 100) TyNb 51
    have TdPb:= R (R (R (R (R TmNb (R TINb (R (R ZVw (R Znl (R (R (R (R Zml (R Zol (R (R TFV TIi 123) ZKb 116) 114) 96) Tas 50) Toj 32) Trg 46) 42) 115) (R TINb (R (R (R (R (R (R TmNb (R (R (R (R (R (R (R ZZp (R (R TmKb (R (R TKu (R (R Zex (R (R ZKp (R (R (R TIb (R Trm (R (R (R (R (R TSa ZXe 135) (R u7 Zru 7) 15) Tta 3) TQl 196) Zpd 9) 31) 10) TKd 28) Zza 4) 20) TZlb 84) 114) Tas 50) 35) TBb 11) 47) ThKb 46) 42) ZSw 8) Tzy 3) (R TpLb (R (R (R (R (R TIjb (R (R (R Tjob Tlo 50) (R (R Zfx (R Zax (R ZXw ZLv 20) 36) 50) (R (R Ztl (R ZPl ZKv 50) 20) (R (R Zwl ZFe 50) ZGe 20) 36) 56) 52) (R ToNb (R TKu Zsb 35) 99) 114) 42) TFV 96) (R (R (R THt Tis 111) (R (R (R (R (R TmNb (R (R (R (R (R (R TOFb (R (R Tijb (R (R TSx Tlo 50) Toj 32) 42) (R (R Twe (R Txe (R (R Zcb Tkb 72) Zlb 86) 88) 94) ZRa 80) 96) 79) ZRb 103) ZPe 87) ZAb 106) Zem 120) TyNb 51) 56) Tkob 84) THi 123) ZDv 52) ZCj 92) 119) Zle 44) 116) Tvi 113) Tkob 84) 125) 115) THi 123) Zvo 100) Zem 120) 56) TDi 122) TyNb 51) ZNi 76) ZAb 106) Zle 44) 36) 12) 36) 56) TyNb 51) ZNi 76) ZAb 106) Zle 44
    have TgPb:= R ZMp (R ZTp (R ZFp TgH 12) 42) 26
    have ThPb:= R TJGb (R Tlv TIx 81) 83
    have TlPb:= R TgPb (R (R ZSl (R ZAl TYx 26) 50) (R (R (R ZCl (R Zol TgH 12) 26) Tas 50) Trg 46) 42) 36
    have TyPb:= R Zql (R Zul (R Zjl TgH 12) 42) 26
    have TFPb:= R (R (R (R (R TyPb (R (R Tpkb Toj 32) TFv 96) 84) (R (R (R TlPb (R TJGb (R ThPb (R (R (R (R (R TSmb Tyv 99) (R Teob (R TNx Tze 98) 99) 97) ZEg 81) TZa 79) Tbb 103) 87) 83) 114) ZGg 84) THi 123) 20) ZCj 116) Zyh 28) Zle 44
    have TIPb:= R (R Zkl TKd 12) TGd 26
    have TDQb:= R (R (R (R (R TmNb (R (R (R (R TgPb (R (R TgPb (R TsHb TVl 51) 36) (R TsHb ZHv 51) 52) 36) (R (R TlHb (R (R (R (R ZKp (R Txjb (R (R Zhx (R ZKp (R ZWp ZGe 36) 20) 56) (R (R Zax (R Ztl ZIv 20) 56) (R (R ZXw ZHv 56) ZJv 20) 36) 51) 52) 51) Zem 120) (R TmKb (R (R ZOp (R ZMp TTt 36) 51) (R (R (R Tfj (R TYi (R (R (R Tan Toi 122) Tri 123) (R (R (R ZTp (R ZZp TVl 51) 36) Trg 42) ZDv 52) 116) 46) 125) Tde 30) ZOi 111) 26) 47) 84) TIPb 20) 96) THi 123) 28) (R (R TmNb (R (R (R (R (R TpLb (R (R (R (R (R (R (R TyPb TlPb 20) (R (R Ztl (R Zwl (R (R Zul Tas 42) ToKb 46) 50) 36) TIPb 20) 28) (R (R TRi Zdj 116) TIi 123) 84) THHb 114) TFPb 92) Toi 122) Tvi 113) 125) Zle 44) ZNi 76) Zvo 100) ZAb 106) 56) TdPb 90) 115) TdPb 90) 56) Zle 44) ZNi 76) Zvo 100) ZAb 106
    have TiSb:= R TDQb (R (R (R (R (R (R (R (R (R Zex (R Zol (R ZPl TQz 36) 12) 51) (R (R (R (R (R (R TDQb (R (R (R (R (R (R Trhb (R (R ZZp (R ZWp Ttm 36) 42) (R (R (R (R (R (R TmKb (R TDQb (R (R (R (R ZTp (R ZFp (R (R (R (R (R (R (R u27 ZGu 27) u25 25) u59 59) u155 155) (R TMv (R THM Zpd 10) 9) 19) TBb 11) TBg 15) 12) 42) Tqu 36) TQib 8) Zei 31) 95) 47) (R (R Zax ZEv 56) ZFv 36) 52) Zvo 100) ZNi 76) ZAb 106) Zle 44) 51) 56) ZNi 76) Zvo 100) ZAb 106) (R (R ZWp (R ZZp (R Tas ThKb 46) 42) 36) (R (R (R (R ZFp (R (R (R ZJl (R (R Trm (R (R Ztl TKd 20) Tsmb 84) 28) Theb 122) 96) Tdv 26) TRB 32) 12) (R (R TmKb (R (R (R TSf (R (R (R (R TSa Zdt 135) (R Twib (R (R (R (R (R (R (R ZZt u2 2) (R u7 (R u1 ZXt 1) 7) 3) Teb 8) TKu 12) TAu 20) TKe 35) (R ZBw ZOj 197) 132) 4) 198) (R u7 Zqu 7) 15) TQib 8) 11) ZFv 52) TKe 35) 47) Tzy 3) 36) THi 123) Zem 56) 51) 120) Zei 31) 95) Zvo 100) ZNi 76) ZAb 106) Zle 44) Zga 48) 50) ZNi 76) Zvo 100) (R (R (R Ztl (R Zjl (R ZKp TQz 51) 12) 36) (R (R (R TsN (R (R (R TRi (R ZVw (R ZFp (R TVl ZDv 52) 36) 51) 116) TKd 12) Zyh 92) 28) THi 123) TBi 122) 20) (R (R (R (R (R (R (R TBd (R (R TSl (R u43 (R u27 Zvm 27) 43) 15) (R u43 (R u27 Zum 27) 43) 9) 11) Zst 3) ZOw 8) (R (R ZRp Tlkb 51) TRB 32) 12) TlHb 28) TJv 96) TZlb 90) 84) 114) THi 123) ZNi 76) Zvo 100) Zei 31) 95
    have TTSb:= R TiSb (R TDQb (R (R (R (R (R (R (R THHb (R (R (R (R TXd (R (R TeNb TFPb 56) (R (R (R (R (R (R (R (R Zbj ZPv 116) ZYv 119) TJi 123) (R TBx (R (R TLn TMgb 98) Zfr 82) 99) 83) ZYv 119) TBi 122) ZKb 116) TOg 113) 120) 84) TSib 103) (R (R (R (R (R (R ThPb TFv 84) ZPd 87) THi 123) TBi 122) ZKb 116) TOg 113) 96) TOg 113) 92) TBi 122) THi 123) Zle 44) ZNi 76) Zvo 100) ZAb 106) 95) 115
    have TaTb:= R (R (R (R (R ZFp (R Znl (R Zol Tcs 50) 42) 36) Zle 44) ZNi 76) Zvo 100) ZAb 106
    have ToTb:= R TDQb (R (R (R (R TiSb (R TDQb (R (R (R TaTb (R (R Trm (R (R Zql THd 26) TKd 20) 28) (R (R Trm TlHb 28) TFv 96) 84) 12) ZNi 76) Zei 31) 95) 115) TTSb 114) (R Theb (R TaTb (R Tdv Zei 31) 12) 26) 122) TTSb 114) 95
    have TFUb:= R TiSb (R (R ToTb (R (R TDQb (R (R (R (R (R Znl (R Zul (R Trm TKd 28) 20) 12) (R TiSb (R TDQb (R (R (R (R (R (R (R TDQb (R (R TiSb (R ToTb (R (R (R (R (R Tsob (R TIjb (R TcNb Toj 56) 42) 32) (R (R Zml (R Zsl TKd 20) 12) (R (R Zjl TJd 12) TId 20) 32) 28) (R TiSb (R ToTb (R (R (R TDQb (R (R (R (R THHb (R (R (R (R ToNb (R (R Tlnb (R (R (R (R (R TLg (R ZZi (R (R TTh Tkf 102) (R ZIb (R ZZi TXc 118) 82) 86) 118) 110) Tec 80) TMgb 98) (R Tvv Tho 102) 104) TFHb 111) 79) TSib 103) 99) ZQh 96) TOg 113) ZKb 116) 92) THi 123) ZAb 106) Zvo 100) 95) TDi 122) TLtb 120) 90) 115) 114) Tkob 84) TLtb 120) 90) 115) Zei 31) 95) Zvo 100) ZNi 76) ZAb 106) Zle 44) THi 123) (R (R (R (R TOFb (R (R (R Tdj ZRb 119) TJi 123) (R (R ToTb (R (R (R (R (R THM Zle 44) (R (R Zrh (R (R (R Tzfb (R (R TLg TKr 110) ZQn 104) 102) (R (R Tqv TWb 78) Zen 96) 80) ZKd 30) 94) ZHc 74) 10) ZNi 76) TDi 122) ZQh 92) 90) (R u121 Zrj 121) 89) 125) 103) ZQd 79) TXGb 111) ZPd 87) 96) 95) 115) 42) ZNi 76) ZAb 106) Zei 31) 95) Tkob 84) 90) THi 123) 115
    have TLUb:= R (R (R (R (R Zol (R Tjob Tkn 96) 12) TNmb 76) TDi 122) TFUb 108) THi 123
    have TmVb:= R Tghb (R (R ZCl (R (R (R (R Tghb (R (R TIu (R (R (R Zex (R Zwl (R ZMl TOw 32) 20) 51) ZUv 84) Thu 115) 116) TFUb 108) 120) (R (R (R TJy (R (R (R Zol (R (R (R Zwl (R ZCl (R ZMl (R (R Zex TWU 51) TFd 28) 32) 26) 20) (R (R Tshb (R (R TYl ZYv 119) TFHb 111) 95) ZNv 116) 115) (R Tskb ZUv 116) 84) 76) ThH 12) (R (R Tej (R Tfj Tqf 111) 119) TSib 95) 103) 42) Toi 125) Tpi 113) 122) THi 123) TFUb 108) 26) TLUb 90) 120
    have TUVb:= R TmVb (R (R ZCl (R (R (R (R (R TOFb (R (R TmVb (R (R (R (R ZCl (R (R (R Tdj (R (R (R TSi (R TnI TKr 110) 92) Tde 30) Toi 122) 125) THi 123) TFUb 108) 26) TLUb 90) TXGb 111) ZPd 87) 96) (R Tzpb (R (R Zol Tdv 12) ZSa 76) 80) 119) 103) ZQd 79) ZPd 87) Zei 31) TFUb 108) 26) TLUb 90) 96
    have TxXb:= R (R (R TmVb (R (R (R THt (R Tej (R (R (R TSi (R (R (R (R Zol (R Zwl (R (R (R Zex TIs 51) (R (R ZPl THs 36) TdN 100) 115) TBb 11) 20) 12) ZUh 84) Zyh 28) TkI 76) 92) Toi 122) ZOi 47) 125) 111) (R (R TmVb (R (R (R TmVb (R (R (R TIu (R TSi (R (R (R Zwl (R (R Tzgb TpLb 115) (R TmVb (R (R (R TSi (R (R Zwl (R TIu (R (R (R (R Tzgb (R (R (R (R TEeb (R TOFb ZRa 79) 80) ZPe 87) TdN 100) Thu 120) 115) ZHj 111) (R (R TmVb (R (R (R (R (R TFKb (R Tfj (R (R (R (R Zfx (R Zex (R TSi (R (R Zwl TlG 20) ZUh 84) 92) 51) 56) Toi 122) ZRb 115) Zbw 120) 125) 119) ZHb 111) Tbb 87) THi 123) TFUb 108) 96) TUVb 95) 103) ZDv 52) 116) 20) ZUh 84) 92) TFUb 108) THi 123) 96) 125) 20) ZUh 84) ZDv 52) 92) 116) THi 123) TFUb 108) 96) TUVb 95) (R (R TJy (R Tim (R (R (R (R TXGb (R Zex (R (R (R Zfx (R (R (R TYi (R Zol (R Zwl (R (R (R Tye ZSa 80) Zan 92) ZKd 94) 84) 76) 30) TlG 20) Tks 12) 56) Tcd 88) (R (R (R Tej Zcw 119) ZPd 95) THi 123) 120) 51) 87) ZOi 47) Trg 46) TpLb 115) 111) 42) Toi 125) 122) 96) TUVb 95) 119) TUVb 95) 96) THi 123) TFUb 108
    have TAXb:= R (R (R (R TIu (R ZCl (R (R (R (R (R (R TXGb (R (R (R TTg (R (R (R ZYw (R ZCl (R ZAl (R ZMp Ttm 36) 42) 50) 56) (R ZIi (R Tko Ztf 46) 110) 106) ZTd 98) 34) Tpfb 105) (R Tieb ZPd 96) 95) 87) ZOi 47) Zop 3) Zvp 8) TdN 100) ZDv 52) 50) 116) Theb 122) TAV 114) TFUb 108
    have TBXb:= R TxXb TTo 50
    have TKXb:= R (R (R THt (R Tej (R (R TIu (R (R (R TAXb TBXb 26) ZDv 52) Thu 120) 116) Toi 122) 125) 111) THi 123) TFUb 108
    have ToZb:= R TxXb (R (R (R (R (R TIu (R TSi (R (R Zql (R (R (R TIu (R (R (R (R (R Ztl (R (R (R TSi (R (R TTg (R Zul (R (R (R (R (R (R Zjl (R Zsl ZId 96) 76) (R TYd Tae 30) 32) Trm 12) (R (R TFKb (R THt (R (R (R ZIi (R Tng Ztf 46) 110) ZOi 47) Tpfb 105) 111) 87) Zei 95) 31) Tjo 13) ZTd 98) 106) 34) Tlo 42) 92) THi 123) ZDv 52) 36) TdN 100) Zdl 8) ZRk 3) Zdj 84) 116) TFUb 108) Zyh 28) 26) Zdj 84) 92) 116) (R TxXb (R (R (R (R Tej (R Tdj (R TDcb (R (R (R (R Ztl (R Zul Tlo 42) 36) Zdj 84) ZJe 100) ZDv 52) 116) 111) 95) TCi 106) Toi 125) THi 123) 50) 122) (R (R (R TKXb (R (R TxXb (R (R (R (R (R TIu (R TSi (R (R (R ZYw (R (R (R TTg (R Tdj (R Zkl (R (R (R (R TDjb (R (R (R (R Ttqb ZIi 106) Ztf 110) Toi 122) Twi 105) 46) Toj 32) ZId 96) ZTd 98) 76) 125) 34) Trm 12) TAXb 111) 56) ZDv 52) Thu 120) 92) 116) Theb 122) (R TKXb (R (R (R TxXb (R (R TIu (R TTo ZDv 52) 116) TFUb 108) 50) (R (R Tdj (R TDcb (R TBXb ZDv 52) 116) 111) Toi 125) 122) THi 123) 95) 26) THi 123) TFUb 108) 50) Zei 31) 95) (R (R TIPb (R (R Zzl TfIb 96) TGd 26) 76) (R (R Zql TId 20) TFd 26) 32) 28) ZGg 84) 20) THi 123) TFUb 108) 50
    have TPZb:= R (R (R TIu (R (R (R TSi (R (R (R TxXb (R (R Tieb (R (R ZZw (R ZXw Tqx 20) 32) (R (R ZKp TYx 20) (R (R Zsl Toj 32) TIv 20) 51) 56) 26) (R (R (R ZYw (R Zql (R ZOp TlG 51) 20) 56) (R TUg (R (R (R ZKp (R Zjl (R (R Trm (R Tfh (R (R TMv Tle 15) (R Tsd ZRf 10) 9) 19) 31) Tde 30) 12) 51) Ztg 20) (R Zvp (R Zdl (R (R (R (R Zyd u148 148) Tgb 24) Teb 4) (R Zil Ztg 50) 18) 20) 26) 8) 18) 26) TkI 76) 96) 50) ZDv 52) Zyh 28) 92) THi 123) ZTv 120) 116) TFUb 108) TOKb 84
    have TQZb:= R TPZb ToZb 115
    have TXZb:= R THt (R TwHb TSib 103) 95
    have Twac:= R (R (R (R TSi (R (R TxXb (R (R (R (R (R TIu (R (R (R (R (R TIu (R (R (R ZMp (R ZPl (R ZJl (R Ztl Tqx 20) 32) 50) 26) TVl 36) ZDv 52) 116) TFUb 108) TQZb 100) (R (R (R Trhb (R Tlkb Toj 32) 56) TBHb 76) ZUv 120) 84) ToZb 115) 116) TFUb 108) THi 123) TQZb 100) (R (R (R (R ZMp (R Zql TEu 20) 36) (R (R Ztl TQw 20) (R (R (R Zjl TAu 20) TKu 12) TKe 35) 36) 26) ZUh 84) TkI 76) 96) 50) Zyh 28) 92) TFUb 108) THi 123) TQZb 100
    have TGac:= R (R (R ZOp (R (R TIu (R (R (R TSi (R TxXb (R (R ZKp TTo 20) ZUh 84) 50) 92) THi 123) ZDv 52) 116) TFUb 108) 26) Twac 51) ToZb 115
    have TQbc:= R (R (R (R (R (R (R (R ZWp (R (R TIu (R (R (R (R (R ZOp (R (R ZRp (R (R TxXb (R ZKp TPw 20) 50) Tae 30) 32) TGac 96) 26) Twac 51) ToZb 115) (R (R (R TXZb (R ZVw (R THs ZOi 47) 12) 111) TBHb 76) ZUv 120) 84) THi 123) 116) TFUb 108) 36) TQZb 100) TGac 96) Twac 51) ToZb 115) (R (R (R Theb (R Tej (R Tdj (R (R TXGb (R (R (R TxXb (R (R ZWp (R ZZp (R (R (R TEf TWf 44) ZWd 34) ThKb 46) 42) 36) (R (R (R Ztl (R ZWp (R ZJl TOw 32) 51) 20) (R ZJl (R (R ZFp (R ZTp Tks 42) 12) (R (R TgKb TMmb 120) Toj 56) 76) 32) 84) (R Ton (R (R (R (R Znl Tag 12) TWf 42) (R TMib (R ZKl (R (R Zbx Toj 56) TMmb 120) 32) 84) 76) TLw 42) 44) 36) 51) 50) (R (R (R (R TMib Tfsb 42) (R (R (R (R (R ZKl (R Zml Tks 12) 42) (R TIjb (R (R (R TnKb (R (R (R Tli Zcw 119) ZAu 88) Zav 104) 120) (R (R Tsd THd 28) Zrd 10) 12) Toj 56) 42) 32) Tclb 76) ZOo 116) Tde 30) 84) Tde 30) ZPd 96) 100) ZPd 96) 87) ZOi 47) 111) 95) 26) TCi 106) Toi 125) 122) ToZb 115) THi 123
    have TZbc:= R (R (R Zsl (R TAd (R ZRp TEc 51) 19) 20) (R (R ZXw (R Zhx TWU 51) 20) Toj 56) 32) (R (R ZRp Tke 32) (R (R ZZw Tke 32) (R THlb Tke 32) 56) 51) 31
    have Tbcc:= R TZbc Zyh 28
    have Tlcc:= R (R (R TQbc (R (R (R TIu (R TSi (R (R (R Tbcc ZJe 115) TeN 120) ZSh 84) 92) 116) TDi 122) Tkn 96) 90) TFUb 108) THi 123
    have Trcc:= R (R (R ZRp (R ZJl (R Zsl TEu 20) 36) 51) (R (R (R Zjl Trm 12) (R (R TsN Zxf 115) Tke 31) 20) Tke 31) 32) Zxf 115
    have TYcc:= R (R TQbc (R (R (R (R TSi (R (R (R (R (R (R TMjb (R (R TXZb (R (R (R ZJl (R Zml THs 12) 36) (R (R (R TQbc (R (R (R (R (R TSi (R (R (R (R TMjb (R (R (R TnKb Toj 56) Top 12) TLtb 120) 115) Trcc 51) Zyh 28) ZSh 84) 92) TNmb 76) TDi 122) Tkn 96) Tlcc 100) 90) THi 123) TFUb 108) 32) ZOi 47) 111) TLtb 120) 115) Trcc 51) Tkn 96) TNmb 76) Zyh 28) ZSh 84) 92) TDi 122) TFUb 108) THi 123) 90) Tlcc 100
    have Tgdc:= R (R (R Tfj (R (R TSi (R (R (R Tbcc TOKb 84) Tyx 115) TeN 120) 92) Toi 122) 125) THi 123) TFUb 108
    have Teec:= R TYcc (R (R (R (R (R (R (R (R (R TYcc (R Tgdc (R (R Tci Tfd 87) TSib 103) 95) 119) TeN 120) Tyx 115) TFUb 108) THi 123) (R (R (R TYcc (R Tgdc (R (R (R (R TYi (R (R Ttqb (R TKg (R TJg (R (R (R (R Tqob Zav 120) ZXu 103) Tec 79) Toj 56) 104) 80) 32) Ztf 110) 46) Tlhb 30) TFUb 108) Tfd 87) 95) 119) TDi 90) TCi 106) 122) (R (R (R TPZb Tyx 115) (R (R (R (R (R (R Tim (R (R (R (R TOFb (R (R Tzpb (R TJg (R (R (R (R Twg (R ZEn Tif 98) 102) Tffb 68) ZUq 78) (R TMg ZSa 80) 76) 110) 80) ZXu 104) 103) Tfd 87) (R TKv TVU 72) 99) Tqfb 79) 95) TCi 106) Toi 125) THi 123) TElb 84) TFUb 108) 122) Tkn 90) 96) THi 123) TFUb 108) 119
    have Tzec:= R TYcc (R Teec (R TXGb (R (R TxXb (R (R (R (R TYcc (R Teec (R TXGb (R (R (R (R TPZb Tkn 90) THi 123) TFUb 108) ZPe 115) 87) 111) 119) (R (R Theb (R (R TYi (R ThKb (R ToKb TIv 20) 51) 46) Tde 30) 26) TCi 106) 122) TElb 84) TFUb 108) 50) ZPe 115) 87) 111) 119
    have TVec:= R (R (R (R TSi (R (R (R (R TYcc (R Teec (R TXGb (R (R TZbc Zcw 120) ZPe 115) 87) 111) 119) Tzec 96) TOKb 84) Zyh 28) 92) (R (R TYcc (R Teec (R TXGb (R (R (R Theb (R (R TYi (R Tijb Trg 42) 46) Tde 30) 26) TCi 106) Zcw 120) 87) 111) 119) Tzec 96) 122) TFUb 108) THi 123
    have Tfgc:= R TYcc (R (R TIu (R (R Tim (R (R (R (R (R TSi (R TIu (R (R TYcc (R (R ZPo (R (R TwHb (R TyHb Tab 79) 103) ZUh 96) 84) TrKb 76) 119) TVec 100) 116) 92) TFUb 108) THi 123) (R (R (R TOFb (R TMg Tec 80) 79) Zgw 104) Zbw 103) 120) Tfd 87) 95) (R TYcc (R (R TXGb (R (R (R (R (R (R TxXb (R (R TZgb (R (R Zbx (R ZWw Tks 12) 42) (R (R ZFp Tks 12) Ttm 36) 56) 42) (R (R (R TSi (R TIu (R (R ZPo (R (R (R TxXb (R TTg (R (R ZIi (R (R (R (R (R (R (R (R TOFb (R (R Tka (R u71 ZKf 71) 67) TUM 66) 87) (R (R Tka (R u71 ZLf 71) 67) TUM 66) 103) (R (R Tka (R u71 ZJf 71) 67) TUM 66) 79) TBf 73) TAf 97) (R ZIc u85 85) 81) Tzi 89) Tyi 113) 105) ZTd 98) 34) 50) ZDv 52) Zzu 82) 84) TVec 100) 116) 92) TFUb 108) THi 123) 106) 50) TrKb 76) TVec 100) (R (R TYcc (R TXGb (R (R (R (R TSi (R TIu (R ZPo (R (R (R (R (R (R (R TWgb (R (R Zhx (R Zbx (R Zfx (R Zax Tsu 36) 50) 42) 51) Toj 56) 32) (R Tyeb (R (R ZXm u85 85) Tkt 94) 86) 106) (R (R (R Zej u117 117) u126 126) (R (R (R Zfj u117 117) u126 126) TPa 86) 102) 118) Ztf 46) Tcd 88) ZUh 96) Zzu 82) 84) 116) 92) TFUb 108) THi 123) Zcw 120) 87) 119) TVec 100) 110) Ted 83) Zcw 120) 87) ZOi 47) 119) 111) 116) TFUb 108) 119
    have Tmgc:= R TvHb Tab 103
    have TTgc:= R (R TYcc (R (R (R (R TYcc (R Tfgc (R (R Theb (R (R Tfgc (R Theb (R (R TYcc (R (R Tim (R (R (R (R TOFb (R (R TJg (R TBt Ztf 46) 110) Tnf 104) 103) Tmgc 79) (R TYcc (R (R (R (R (R TOFb (R (R TKg (R TDjb Ztf 46) 110) Tec 80) 79) (R (R (R TOFb (R (R (R (R (R (R Tdj (R (R Tmeb Toi 122) TOW 92) 125) ZYu 104) Zbw 119) THi 123) TFUb 108) TXGb 111) 103) ZQd 79) ZPd 87) 96) Zbw 103) TFUb 108) Tfd 87) 119) 120) Tfd 87) 95) TFUb 108) 119) TVec 100) 26) 122) (R TXGb (R (R (R TZgb Tfsb 42) Tde 30) Zcw 120) 87) 111) 26) TCi 106) 122) 119) TVec 100) (R (R (R (R TpLb (R (R TOFb Tmgc 79) TXGb 111) 95) ZRb 103) ZPe 87) ZYv 120) 115) TFUb 108) 119) TVec 100
    have TOhc:= R TYcc (R (R (R TTgc (R (R (R TIu (R (R (R (R (R TTgc (R (R TSi (R TIu (R TYcc (R (R (R (R ZPo (R (R (R (R (R TSi (R TIu (R ZPo (R (R (R TEeb (R Tqv ZUh 96) 80) TfHb 78) Tzmb 76) 84) 116) 92) THi 123) TyHb 103) ZUh 96) (R (R Tci Tab 103) TZa 87) 79) 84) TrKb 76) TVec 100) ZHj 111) 119) 116) 92) Toi 122) 125) TFUb 108) THi 123) (R (R (R TTgc (R (R TSi (R TIu (R TYcc (R (R (R (R (R (R (R TEeb (R TOFb (R (R TXd ZRa 96) Zlg 76) 79) 80) Zdj 84) ZRb 103) ZPe 87) ZYv 120) TVec 100) ZHj 111) 119) 116) 92) Toi 122) 125) TFUb 108) THi 123) 115) (R (R (R (R TOFb (R TMg (R (R (R TQi (R TSi TtL 92) 116) ZRa 96) Zlg 76) 80) 79) Zgw 104) Zbw 103) Zcw 87) 120) 116) ZHj 111) Toi 122) 125) THi 123) TFUb 108) 119
    have Tqic:= R Tcfb (R (R TJg (R ZIi Tff 98) 104) Tyeb 110) 102
    have TWic:= R (R (R TxXb (R TYcc (R (R TOhc (R (R (R (R TIu (R TSi (R (R (R (R TOhc (R (R (R (R TSi (R (R TIu (R (R (R TYcc (R ZPo (R (R (R (R TJg (R (R (R ZMl (R ZRp (R ZJl Tqu 36) 51) 50) TiKb 32) Ztf 46) 110) TXGb 111) Zgw 104) Zcw 87) 120) 119) TVec 100) Tkn 96) 116) ZSh 84) 92) TDi 122) TFUb 108) THi 123) 90) (R (R (R (R (R (R Tfj (R (R (R Tijb (R (R ZJl Tlo 36) (R (R (R ZWw Toj 56) (R TeNb TXf 44) 12) Toj 56) 32) 42) (R (R Tqic (R (R (R (R TYi (R (R Zml (R Zsl (R (R ZJl (R (R TdDb Tag 44) Zza 4) 36) TBb 11) 20) 12) Tbe 32) 30) Zyh 28) (R (R TJg Ztf 110) Tvv 104) 46) TPa 102) 86) TfHb 78) 106) Twi 105) 125) TwHb 95) TXGb 111) ZRb 103) ZPe 87) TLtb 120) 115) ZSh 84) ZDv 52) 92) 116) TNmb 76) Tkn 96) TDi 122) 90) TVec 100) 119) 50) THi 123) TFUb 108
    have TJjc:= R (R Zhx (R ZXw TMnb 20) 51) (R (R (R ZWp (R ZVw (R ZKp (R (R (R TJb TBb 11) Tag 44) Zza 4) 20) 12) 36) Tmjb 51) Zyh 28) 56
    have TLkc:= R (R (R TWic (R (R (R (R TSi (R TIu (R (R (R (R (R (R (R TWic (R (R (R (R ZRp (R Zhx Toj 56) 32) (R TWic (R (R (R TIu (R (R (R (R (R TWgb (R TWic (R (R (R TIu (R (R (R (R (R (R ZXw (R Ztl TTt 36) 56) TOw 20) Tmn 120) THi 123) ZRv 100) ZSv 84) 116) TBi 122) TFUb 108) 114) 32) Tmn 120) THi 123) TAV 115) ZRv 100) 116) TBi 122) TFUb 108) 114) 51) Tmn 120) TAV 115) 114) TFUb 108) THi 123) (R (R (R (R (R TWic (R (R (R TIu (R (R (R TSi (R (R (R (R (R TEeb (R (R THt (R (R TJjc (R (R (R (R ZKp TsN 20) (R (R TnKb (R (R Zax (R ZXw (R (R (R (R TSf (R Twib TAb 15) 11) TKe 35) Tag 44) Zza 4) 20) 36) ZMw 3) 12) Tmjb 56) 51) Zyh 28) Tfb 8) 16) Zei 31) 95) Tzpb 119) 103) Zga 48) TAV 115) ZDv 52) ZSv 84) 92) (R (R TWic (R (R (R TIu (R (R (R (R TSi (R (R (R TJjc Zjg 16) Tmn 120) TAV 115) 92) ZDv 52) ZRv 100) ZSv 84) 116) THi 123) TBi 122) 114) TFUb 108) 80) ZRv 100) 116) TBi 122) Tmn 120) 114) THi 123) TFUb 108) (R (R ZYw (R Zhx (R ZXw (R ZWw (R (R (R TCd THd 28) TBb 11) TEc 19) 12) 20) 51) 26) (R (R (R (R ZWp (R ZVw (R ZKp (R (R (R TdDb TBb 11) Tag 44) Zza 4) 20) 12) 36) Tmjb 51) Zyh 28) ZHb 103) 56) 111) Tkn 90) 96) ZSv 84) ZRv 100) ZDv 52) 116) 92) TBi 122) TAV 115) Tmn 120) 114) THi 123) TFUb 108
    have Telc:= R (R TWic (R (R TLkc (R (R TgKb (R (R TWic (R (R TLkc (R (R (R (R TgKb (R TSi (R (R TIu (R (R (R TSx THlb 51) ZWi 50) ZSv 84) 116) ZId 96) 92) 56) Tmn 120) THi 123) TFUb 108) 76) TBi 122) 114) Toj 32) 56) Tmn 120) 76) THi 123) 114) TFUb 108
    have Thlc:= R Tbhb (R TLgb Telc 112) 127
    have Tilc:= R (R (R Zsf u60 60) (R (R ZOl u60 60) Toj 32) 56) Thlc 124
    have Tplc:= R (R Tej (R Tdj TDcb 111) 95) Toi 125
    have Ttlc:= R Zgx (R Ttnb ZJe 100) 50
    have Tbmc:= R TGgb (R Thlc (R (R TYi (R (R (R Thlc (R Zix (R Zgx (R (R Ttnb (R (R (R ZLp (R (R ZPp TYx 26) TBub 90) 20) Zvo 108) Taub 84) 100) (R (R Zix (R (R Ziq (R Zgx (R ZXp Tsu 36) 50) 51) Ttlc 115) 56) (R (R Zix (R Tfhb Ttlc 115) 56) ZOo 84) 100) 116) 50) 56) 96) (R (R (R ZIp (R (R (R (R TFf (R ZPp (R (R TFV (R (R (R Zrh Tui 89) Tni 122) ZQh 92) 123) ZHc 74) 90) 10) (R Zaq (R ZIp Tfs 12) 42) 26) ZTc 106) TXf 44) 12) Tfkb 76) (R (R (R (R ZXp (R Ziq TVl 51) 36) ZRv 100) ZKb 115) ZDv 52) 116) 114) ZKd 94) 30) Trg 46) 96) 112
    have Tomc:= R Tilc Tkn 96
    have TDmc:= R (R Zaq (R Tkgb (R (R (R (R ZPp (R Tylb (R (R Tfhb ZSv 84) TAV 115) 116) 26) (R Tkgb (R (R Zaq (R (R Tomc (R (R Zaq (R (R Tkgb (R (R (R (R (R (R (R Tcfb (R ZIi ZBc 98) 102) Tyeb 110) (R Tbhb (R (R (R Zeb ZQh 92) Zcr 82) Zlb 94) 96) 86) Tui 89) Tti 105) TCi 122) ZAb 108) 112) (R (R (R (R (R (R (R ZIp (R TQkb (R (R (R (R (R (R (R (R Tlx (R (R (R (R TFw Tnd 81) Tod 73) (R (R ZLi (R Tkgb Tyeb 112) 110) Zui 98) 97) Tzi 105) 89) TGV 120) ZQh 92) Theb 122) Zkh 26) TNa 86) ZUf 74) TVob 123) 96) 12) (R TMob (R (R (R (R ZEj TBi 122) ZSv 116) ZVh 92) ZMi 108) 84) 76) TVob 123) (R (R (R (R (R (R (R (R ZIb (R Zco Tyi 105) 113) ZKu 98) ZRv 116) Zkv 108) TBi 122) (R TXw (R (R (R TFw TBf 73) TAf 97) Zbr 81) 105) 82) ZKu 98) Zkv 108) 100) Theb 122) Zkh 26) ZUf 74) 78) 106) Tbmc 42) 123) ZAb 108) 106) Tbmc 42) 112) 90) TCi 122) ZAb 108) 112) 106) Tbmc 42
    have Tenc:= R (R Zgx (R Zix (R (R Zaq (R Tkgb (R (R (R ZPp (R (R ZSp (R (R TSi (R (R ZLp TYx 20) ZUh 84) 92) (R (R Zaq (R Tkgb (R (R (R ZPp (R Tylb (R (R (R Ziq (R (R (R Zix (R ZLp TlG 20) 56) (R ZXp ZOo 100) 84) TVl 36) 51) TIi 115) ZDv 52) 116) 26) ZAb 108) TCi 122) 112) 106) Tbmc 42) 123) 96) Toj 32) 26) TCi 122) ZAb 108) 112) 106) Tbmc 42) 56) 50) TDmc 114
    have Tjnc:= R Tenc (R (R Zaq (R Tkgb (R Tomc ZAb 108) 112) 106) Tbmc 42) 90
    have TJnc:= R Zix (R (R Zgx (R Tjnc (R (R Ziq (R (R (R ZLp Twm 20) (R (R Zaq (R Tkgb (R (R Tenc (R Tjnc (R (R (R (R (R (R Tilc (R (R (R (R (R (R Tcfb (R (R Zeb TGi 122) Zxg 82) 86) Tzfb 94) Tlx 78) ZHd 92) (R (R (R ZXp (R Ziq (R ZIp (R (R TPf Tag 44) TKe 35) 12) 51) 36) (R (R Tqic ZOi 111) TPa 86) 47) (R (R Tvkb (R (R (R (R ZKi ZHa 74) TGi 122) ZBb 108) (R (R Tyeb (R (R (R (R (R (R ZKc Zow 92) Tui 89) (R Zrh TWc 94) 82) Zow 92) Tui 89) Tni 122) 86) ZHa 74) 110) 116) Tti 105) 76) 102) Taub 100) 96) TCi 122) Tui 89) TIi 115) (R (R (R ZKi Zzo 110) ZUf 74) TGi 122) 78) Tti 105) 123) 90) ZAb 108) 112) 106) Tbmc 42) 84) ZEv 52) 51) TIi 115) 123) 50) TDmc 114) 56
    have TYnc:= R (R (R (R (R Trzb (R ZVu (R (R (R (R Thv (R (R TQN (R (R (R TJg (R TMg Tmub 80) 110) Tnx 111) Tab 79) 103) TxKb 115) 106) (R (R (R Tmn (R (R TPy TXd 92) (R (R (R (R (R (R (R (R TPy (R TQN Tmfb 68) 92) Zav 104) Zvo 108) (R (R (R TPy ZRv 116) Zvo 108) (R (R (R (R TKfb (R ZHn Tpf 99) 119) Tmfb 68) ZQh 96) Tbb 87) 92) 103) Zav 104) ZRv 116) Zvo 108) TIi 115) 90) 123) Zvo 108) ZTv 116) 114) (R (R (R (R TNg (R TJg (R Tqv Tfc 79) 111) 80) Tif 110) ZZu 104) TOa 78) 102) Tze 97) 98) 99) Tffb 68) Zvo 108) ZTv 116) Zav 104
    have Thoc:= R TMg (R (R TKfb (R Tdi Tzpb 103) 119) (R (R TFg TZa 79) Tbb 103) 87) 111
    have TCoc:= R TYnc (R (R (R TPy (R (R (R TeN (R (R (R Zco (R TtB Znu 68) 74) (R (R (R TYnc (R (R TPy (R (R (R (R Trzb (R Thoc Zou 80) 68) (R TPz (R (R TKfb Tpf 119) Tbb 87) 103) 99) Telc 127) Zav 104) 92) Zvo 108) 76) TxKb 115) ZTv 116) 98) Tti 105) 123) TCi 122) Zav 104) 92) ZTv 116) Zvo 108) 76
    have Tipc:= R (R (R (R TPy (R TYnc (R TtB (R (R TNg (R (R (R (R (R TlW ZTv 116) Zav 104) (R (R (R (R TPy (R TYnc (R TtB (R (R TMg (R (R (R (R TFg (R (R TKfb Tdi 119) TZa 87) 79) Thu 115) Telc 127) Tof 103) 111) Zou 80) 68) 76) 92) ZTv 116) Zvo 108) Zav 104) 99) (R (R (R Twg (R (R Tpmb TvB 118) TNa 86) 78) TCoc 106) TBi 114) 122) (R (R Tpmb Tkf 118) TPa 86) 102) 110) Zou 80) 68) 76) 92) Zvo 108) Zav 104) ZTv 116
    have Tfqc:= R (R (R Tipc (R (R Tipc (R (R TYnc (R (R (R TPy (R (R (R (R TOz Zvo 108) (R TJg (R (R (R (R (R Trzb (R TOFb (R (R (R (R (R Tmi (R Tji Tcd 119) 88) Zav 104) ZTv 116) (R Thv (R (R (R (R TQa ZVv 102) ZWv 86) TUM 66) TVU 72) 114) 118) Tze 97) 87) 99) Tnx 103) Zuu 78) Zlg 79) Zou 68) 111) 80) (R (R (R (R TYnc (R (R (R (R (R Twg (R Thoc Zuu 80) 78) Thu 115) (R Tipc (R (R (R TPy (R TYnc (R (R (R (R (R Txhb (R (R Trzb (R (R TMg (R (R (R Zgx (R ZSp (R ZPp (R ZLp Tqx 20) 26) 32) 50) (R (R (R (R (R Zsw u61 61) u59 59) u55 55) u191 191) Trib 31) 63) ZOi 47) 111) Zou 80) 68) Tze 99) 97) TBi 114) Telc 127) Zav 104) Tvkb 90) 76) 92) ZTv 116) Zvo 108) 98) 122) Telc 127) Zav 104) 76) ZTv 116) Zvo 108) TCoc 106) 110) Zav 104) 92) ZTv 116) Zvo 108) 76) TCoc 106) 98) (R (R Tpmb Tjf 118) TPa 86) 102) 98) Zav 104) ZTv 116
    have Twqc:= R (R (R (R Tfqc (R (R (R Thu (R (R (R (R (R ZHn (R Tffb TElb 84) 68) Zvo 108) Tfkb 76) (R (R (R (R (R (R (R (R TeV (R ZEe Zxn 99) 103) (R (R TOFb ZZv 103) Zaw 87) 119) THpb 87) Zav 104) Tpi 113) Tni 123) (R (R ZVu (R (R TOz ZRa 80) Txhb 110) 98) Zvn 97) 79) Tffb 68) 99) Tmn 114) 122) Tllb 76) Zav 104) 96) Zvo 108) TIi 123) ZJe 116
    have TDqc:= R (R (R Ziq (R (R (R Tbhb Telc 127) Tfqc 120) (R (R ZIp (R ZLp (R (R (R TCd TKd 28) TBb 11) TEc 19) 20) 12) Tfkb 76) 96) 51) (R TJnc Twqc 120) 115) (R TJnc ZTv 120) 116
    have TEqc:= R TJnc Zem 120
    have TUqc:= R Ziq TQz 51
    have Tqrc:= R (R ZXp (R ZLp (R (R Zix (R (R (R Zix (R (R (R TUtb TDqc 100) (R (R (R Tanb TQtb 90) TDqc 100) TAV 114) 115) (R (R ZXp (R (R ZIp (R TUqc (R (R (R ZIp (R Zaq (R (R Zix (R (R (R (R Tanb (R (R (R ZPp (R TJGb (R (R ZIb (R Tnnb Ttc 81) 82) (R TgA ZTd 34) 98) 83) 26) TBi 122) TOg 113) 114) TQtb 90) ZNv 116) TIi 123) 120) TEqc 56) 42) 12) ZNi 76) TDqc 100) 115) 12) ZNi 76) 36) TDqc 100) 108) 120) TEqc 56) (R (R Ziq (R (R (R ZLp (R Ziq (R Tgh TEc 19) 51) 20) TKe 35) ZJv 52) 51) TxKb 115) 106) 120) TEqc 56) 20) 36) TDqc 100
    have Trrc:= R Thib Tqrc 112
    have Tzrc:= R Zgq (R ZXp (R (R Thib (R (R (R Zgq (R Zaq TXM 42) 48) Txob 34) (R (R Ziq (R Ton (R (R Zgq Tyg 48) TAg 63) 47) 51) (R (R (R (R TAV (R TRi (R Tlg ZId 76) 92) 108) ZKb 116) TIi 123) TBi 122) 115) 114) 96) TYf 44) 36) 48
    have TErc:= R (R (R Tzrc Tqrc 112) (R TJnc (R Thib (R (R (R (R (R TUtb Tleb 84) (R (R (R (R ZEj ZNv 116) TIi 123) ZMi 108) TCi 122) 115) Tllb 100) ZId 92) ZMi 108) 96) 120) 106) Tqrc 112
    have Txsc:= R Trrc (R (R (R ZPp (R ZXp (R (R Trrc (R ZIp (R TUqc (R (R TJnc TRtb 120) ZQh 92) 115) 12) 96) TErc 76) 36) 90) (R ZXp (R (R ZIp (R (R Zgq (R (R (R Zaq (R (R TFf (R Zaq Tpg 42) 46) Zrd 10) 42) (R ZLp (R (R Zgx (R TTo TOn 52) 50) (R TJnc (R (R (R ZLp (R (R ZIp (R (R (R ZXp (R (R (R Ziq (R TCd (R (R (R TJGb ZTa 83) TOg 113) TIi 123) 19) 115) TBb 11) TEu 51) 36) Zkh 90) ZFh 28) 12) TErc 76) 20) TCi 122) ZQv 116) 120) 114) 20) 106) TYf 44) 48) Tqrc 112) 12) TErc 76) 36) 26) (R (R TPhb Tqrc 112) (R TJnc Tllb 120) 76) 100) 96
    have THsc:= R (R (R ZDp (R ZAp Telc 112) 127) Tij 63) Tnj 48
    have TIsc:= R ZTw THsc 56
    have TMsc:= R (R ZDp (R (R ZAp Tpj 48) Telc 112) 127) Tkj 63
    have TPsc:= R Tzrc (R TPhb Zxo 76) 100
    have TYsc:= R TGgb (R Txsc (R (R Thib Tleb 96) (R Thib (R (R TPsc (R (R Zgq (R ZXp (R (R Ziq Tou 51) TYf 44) 36) 48) Zkv 100) 106) (R TPsc (R (R Txsc TFv 84) TCi 122) 106) 115) 96) 108) 84) 120
    have Tgtc:= R TJnc (R TYsc (R (R (R Txsc (R (R TQi (R TPy (R Txsc (R (R ZPp TzV 26) ZSh 90) 84) 92) 123) ZUv 116) 84) TCi 122) ZAb 108) 112) 120
    have Tytc:= R (R (R (R Zaq (R TYsc (R Txsc (R TJnc (R (R (R ZPp (R ZIp TgA 12) 26) THv 90) TMmb 76) 120) 84) 112) 42) Txob 34) (R Txsc (R (R (R Ziq (R TYsc (R Txsc (R TZhb (R (R Tbhb Tfkb 96) TMmb 120) 76) 84) 112) 51) TIi 115) (R TJnc ZUv 120) 116) 84) 123) Tgtc 106
    have TLuc:= R TKk (R (R Zvp (R (R ZPw (R (R (R (R ZTw (R (R (R (R ZAp (R (R ZDp (R (R (R Tqp (R (R ZOw TUL 12) ZId 76) 92) Tplc 122) ZYv 119) 127) Tjj 63) 48) (R (R (R (R (R (R (R ZOw (R Zxp (R ZQw (R (R (R ZLq u140 140) Zme 44) Zrd 10) 42) 36) 12) TxKb 106) Twqc 100) Tfkb 76) Tfb 16) Teb 4) ZNv 116) 112) TIi 123) ZNv 116) 120) THsc 56) TGd 28) ZGg 84) 96) TMsc 32) 26) (R TKk (R TIsc (R (R (R (R (R ZAp (R ZPw Tpj 32) 48) TFV 96) TLtb 112) ZNv 116) TIi 123) 120) 124) 90) 124
    have TOuc:= R (R (R (R ZAp (R ZDp Tjj 63) 48) (R (R THkb ZQh 92) TDi 122) 127) (R TBub Zvo 108) 112) ZTv 116
    have TJvc:= R TKk (R TIsc (R (R ZPw (R (R Zvp (R (R (R (R TQx (R (R (R (R (R (R (R TQx (R (R Zvp (R (R (R (R Zxp (R (R ZIg u148 148) ZJv 52) 36) Teb 4) Tgb 24) TGd 28) 26) TEc 19) 51) TLuc 115) TFa 14) TRa 15) (R (R ZOw Tdp 12) Tllb 76) 100) TEc 19) TGd 28) 51) TLuc 115) TFa 14) TRa 15) 26) (R (R ZPw (R (R (R Zxp (R (R (R (R ZPw (R (R Zxp (R (R (R (R TQx (R TDib ZJv 52) 51) TLuc 115) TFa 14) TRa 15) 36) TOuc 100) 96) TMsc 32) (R (R (R ZAp TYf 48) (R Tkn (R (R ZOw Tag 12) (R (R (R TGlb (R (R Tfkb (R (R (R TGlb (R (R TEeb Znw 108) Tab 103) 79) (R Tfkb (R (R (R (R (R (R (R Zbg (R TMg (R TVN (R (R Txe Ziw 88) (R u71 Zhg 71) 95) 79) 104) 75) ZNi 108) ZSa 80) ZId 92) Tax 68) ZUv 84) ZTv 100) 116) 120) ZSa 80) 116) (R Zbg Thc 75) 111) 79) ZSa 80) ZId 92) 76) 123) 112) Zle 108) 44) Tax 68) 36) TOuc 100) ZGg 84) 96) TMsc 32) 90) 96) TMsc 32) 120) 124
    have Thwc:= R TKk (R (R Zdl (R (R (R (R (R (R ZDp (R TKk (R (R ZAp (R (R Zdl (R (R (R ZPw (R (R (R TFv Tplc 122) TIi 123) (R TIsc ZYv 120) 119) 96) Tpj 32) Zdj 116) 84) TJvc 20) 48) Telc 112) 124) 127) (R ZAp Tjj 48) 63) (R (R (R ZPw (R ZTw (R (R (R (R (R (R Tleb (R (R ZVm (R ZLg (R (R (R Tgv (R Tye (R (R Tmi Zqv 104) TXc 118) 80) 86) (R Tgv TWc 86) 94) Ttc 81) 82) 83) ZCu 88) 108) ZUh 92) (R Tefb TDkb 76) 68) ZUv 116) Taub 100) TJv 114) 120) 96) THsc 56) TMsc 32) 112) Tfn 90) Zdj 116) TIi 123) 84) TJvc 20) 124
    have Tixc:= R (R (R (R TQx (R TKk (R (R Zdl (R (R (R ZPw (R ZTw (R (R (R (R ZAp (R (R ZDp (R THkb (R (R (R ZQw (R (R (R ZOw (R Zdl (R TKk (R Zxp Tclb 100) 124) 84) 76) TyB 12) TLw 36) 42) Tyg 47) TCi 106) 122) 127) Tjj 63) 48) (R TKk (R (R Zdl (R (R ZPw (R (R ZTw (R Tleb (R (R (R (R (R (R (R (R TQx (R (R (R (R ZOw (R Zxp (R (R ZQw (R ZLg (R (R (R Zil (R TFf (R (R Zvp Zrd 26) Zwd 90) 10) 114) Trg 46) Tqu 50) 82) 42) Tefb 68) 36) 12) (R TPy ZAb 108) 106) Taub 100) TDkb 76) 51) Thwc 115) TFa 14) TRa 15) ZUh 92) ZUv 116) ZCu 88) Zle 44) 108) 120) THsc 56) 96) TMsc 32) 84) TJvc 20) 124) 112) ZUv 116) ZUh 92) 120) 96) THsc 56) TMsc 32) 84) TJvc 20) 124) 51) Thwc 115) TFa 14) TRa 15
    have Tqxc:= R (R (R (R Ztc u60 60) (R (R (R (R (R u43 ZVr 43) u41 41) u59 59) u171 171) (R (R (R (R TYsc (R (R Tytc (R Txsc (R (R ZXp (R TYsc (R (R ZIp (R (R TUqc THHb 115) (R Tytc (R Txsc (R TYsc (R (R (R ZIp (R TQkb ZUh 96) 12) TDkb 76) ZSv 116) 112) 84) 114) 92) 12) TDkb 76) 112) 36) ZSv 116) 84) 114) (R (R (R Txsc (R (R Tbhb (R Txsc (R (R TPy (R (R ZPp (R Zaq (R (R ZIp (R (R ZSp (R Tpo ZEh 28) 32) ZUh 96) 12) ZVh 76) 42) 26) ZSh 90) 92) ZUv 116) 84) 120) Taub 96) 84) Tgtc 106) Zvo 108) 100) 112) (R Zpp Telc 112) 127) Tyg 48) TAg 63) 47) 124) Tta 35) Tra 11
    exact Cert123444.empty f (R (R (R (R (R Thp Tixc 8) Tqxc 3) (R (R (R (R (R Tko Tixc 8) Tqxc 3) (R TYd (R u64 (R u62 Zrw 62) 64) 30) 46) Tle 31) TBg 47) 15) (R (R Tjo Tixc 8) Tqxc 3) 13) (R (R TYi (R u62 (R u29 ZNd 29) 62) 30) (R u62 (R u45 Zwf 45) 62) 46) 14)
