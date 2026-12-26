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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Zaa:= m.pinC 0 0 (by decide)
  have Zba:= m.pinC 0 1 (by decide)
  have Zca:= m.pinC 5 0 (by decide)
  have Zda:= m.pinC 5 1 (by decide)
  have Zea:= m.pinC 6 0 (by decide)
  have Zfa:= m.pinC 6 1 (by decide)
  have Zga:= m.sepC 50 (by decide)
  have Zha:= m.sepC 52 (by decide)
  have Zia:= m.sepC 54 (by decide)
  have Zja:= m.pinC 56 0 (by decide)
  have Zka:= m.pinC 56 1 (by decide)
  have Zla:= m.upC 58 1 [59,56,62] (by decide)
  have Zma:= m.sepC 59 (by decide)
  have Zna:= m.upC 60 0 [61,56,52] (by decide)
  have Zoa:= m.sepC 61 (by decide)
  have Zpa:= m.sepC 62 (by decide)
  have Zqa:= m.unitC 4 0 (by decide)
  have Zra:= m.unitC 4 1 (by decide)
  have Zsa:= m.upC 0 0 [1,8] (by decide)
  have Zta:= m.upC 0 0 [1,16] (by decide)
  have Zua:= m.upC 0 0 [1,32] (by decide)
  have Zva:= m.upC 0 0 [8,32] (by decide)
  have Zwa:= m.lowC 0 0 [1,2,4,8,16,32] (by decide)
  have Zxa:= m.upC 0 1 [1,8] (by decide)
  have Zya:= m.upC 0 1 [1,16] (by decide)
  have Zza:= m.upC 0 1 [1,32] (by decide)
  have ZAa:= m.upC 0 1 [2,8] (by decide)
  have ZBa:= m.upC 0 1 [2,16] (by decide)
  have ZCa:= m.upC 0 1 [2,32] (by decide)
  have ZDa:= m.upC 0 1 [8,16] (by decide)
  have ZEa:= m.upC 0 1 [8,32] (by decide)
  have ZFa:= m.upC 0 1 [16,32] (by decide)
  have ZGa:= m.lowC 0 1 [1,2,4,8,16,32] (by decide)
  have ZHa:= m.sepC 1 (by decide)
  have ZIa:= m.upC 1 0 [0,3,5] (by decide)
  have ZJa:= m.upC 1 0 [0,5,9] (by decide)
  have ZKa:= m.upC 1 0 [0,5,17] (by decide)
  have ZLa:= m.upC 1 0 [0,5,33] (by decide)
  have ZMa:= m.upC 1 1 [0,3,5] (by decide)
  have ZNa:= m.upC 1 1 [0,5,9] (by decide)
  have ZOa:= m.upC 1 1 [0,5,17] (by decide)
  have ZPa:= m.upC 1 1 [0,5,33] (by decide)
  have ZQa:= m.sepC 2 (by decide)
  have ZRa:= m.upC 2 0 [3,0,6] (by decide)
  have ZSa:= m.upC 2 0 [0,6,10] (by decide)
  have ZTa:= m.upC 2 0 [0,6,18] (by decide)
  have ZUa:= m.upC 2 0 [0,6,34] (by decide)
  have ZVa:= m.upC 2 1 [3,0,6] (by decide)
  have ZWa:= m.upC 2 1 [0,6,10] (by decide)
  have ZXa:= m.upC 2 1 [0,6,18] (by decide)
  have ZYa:= m.upC 2 1 [0,6,34] (by decide)
  have ZZa:= m.upC 3 0 [11,19,35] (by decide)
  have Zab:= m.upC 3 1 [11,19,35] (by decide)
  have Zbb:= m.lowC 3 1 [2,1,7,11,19] (by decide)
  have Zcb:= m.lowC 3 1 [2,1,7,11,35] (by decide)
  have Zdb:= m.lowC 3 1 [2,1,7,19,35] (by decide)
  have Zeb:= m.upC 5 0 [1,13] (by decide)
  have Zfb:= m.upC 5 0 [1,21] (by decide)
  have Zgb:= m.lowC 5 0 [4,7,1,13,21,37] (by decide)
  have Zhb:= m.upC 5 1 [7,13] (by decide)
  have Zib:= m.upC 5 1 [7,21] (by decide)
  have Zjb:= m.upC 5 1 [7,37] (by decide)
  have Zkb:= m.upC 5 1 [1,13] (by decide)
  have Zlb:= m.upC 5 1 [1,21] (by decide)
  have Zmb:= m.upC 5 1 [1,37] (by decide)
  have Znb:= m.upC 5 1 [13,21] (by decide)
  have Zob:= m.upC 5 1 [13,37] (by decide)
  have Zpb:= m.upC 5 1 [21,37] (by decide)
  have Zqb:= m.lowC 5 1 [4,7,1,13,21,37] (by decide)
  have Zrb:= m.lowC 6 0 [7,4,2,14,22,38] (by decide)
  have Zsb:= m.upC 6 1 [7,14] (by decide)
  have Ztb:= m.upC 6 1 [7,22] (by decide)
  have Zub:= m.upC 6 1 [7,38] (by decide)
  have Zvb:= m.upC 6 1 [2,14] (by decide)
  have Zwb:= m.upC 6 1 [2,22] (by decide)
  have Zxb:= m.upC 6 1 [2,38] (by decide)
  have Zyb:= m.upC 6 1 [14,22] (by decide)
  have Zzb:= m.upC 6 1 [14,38] (by decide)
  have ZAb:= m.upC 6 1 [22,38] (by decide)
  have ZBb:= m.lowC 6 1 [7,4,2,14,22,38] (by decide)
  have ZCb:= m.sepC 7 (by decide)
  have ZDb:= m.upC 7 0 [6,5,15] (by decide)
  have ZEb:= m.upC 7 0 [6,5,23] (by decide)
  have ZFb:= m.upC 7 0 [6,5,39] (by decide)
  have ZGb:= m.upC 7 1 [6,5,3] (by decide)
  have ZHb:= m.upC 7 1 [6,5,15] (by decide)
  have ZIb:= m.upC 7 1 [6,5,23] (by decide)
  have ZJb:= m.upC 7 1 [6,5,39] (by decide)
  have ZKb:= m.sepC 8 (by decide)
  have ZLb:= m.upC 8 0 [9,10,0] (by decide)
  have ZMb:= m.upC 8 0 [9,12,0] (by decide)
  have ZNb:= m.upC 8 0 [9,0,24] (by decide)
  have ZOb:= m.upC 8 0 [12,0,24] (by decide)
  have ZPb:= m.lowC 8 0 [9,10,12,24,40] (by decide)
  have ZQb:= m.upC 8 1 [9,10,0] (by decide)
  have ZRb:= m.upC 8 1 [9,12,0] (by decide)
  have ZSb:= m.upC 8 1 [9,0,24] (by decide)
  have ZTb:= m.upC 8 1 [10,0,24] (by decide)
  have ZUb:= m.lowC 8 1 [9,10,12,24,40] (by decide)
  have ZVb:= m.sepC 9 (by decide)
  have ZWb:= m.upC 9 0 [8,11,25] (by decide)
  have ZXb:= m.upC 9 0 [8,11,41] (by decide)
  have ZYb:= m.upC 9 0 [8,25,41] (by decide)
  have ZZb:= m.upC 9 0 [11,13,25] (by decide)
  have Zac:= m.upC 9 0 [11,13,41] (by decide)
  have Zbc:= m.upC 9 0 [11,25,41] (by decide)
  have Zcc:= m.upC 9 0 [13,25,41] (by decide)
  have Zdc:= m.lowC 9 0 [8,11,13,1,25] (by decide)
  have Zec:= m.lowC 9 0 [8,13,1,25,41] (by decide)
  have Zfc:= m.upC 9 1 [8,11,25] (by decide)
  have Zgc:= m.upC 9 1 [8,11,41] (by decide)
  have Zhc:= m.upC 9 1 [8,13,25] (by decide)
  have Zic:= m.upC 9 1 [8,25,41] (by decide)
  have Zjc:= m.upC 9 1 [11,25,41] (by decide)
  have Zkc:= m.upC 9 1 [13,25,41] (by decide)
  have Zlc:= m.lowC 9 1 [8,11,13,1,25] (by decide)
  have Zmc:= m.lowC 9 1 [8,11,13,1,41] (by decide)
  have Znc:= m.lowC 9 1 [8,13,1,25,41] (by decide)
  have Zoc:= m.sepC 10 (by decide)
  have Zpc:= m.upC 10 0 [11,8,26] (by decide)
  have Zqc:= m.upC 10 0 [11,8,42] (by decide)
  have Zrc:= m.upC 10 0 [11,14,42] (by decide)
  have Zsc:= m.upC 10 0 [11,26,42] (by decide)
  have Ztc:= m.upC 10 0 [8,26,42] (by decide)
  have Zuc:= m.upC 10 0 [14,26,42] (by decide)
  have Zvc:= m.lowC 10 0 [11,8,14,2,26] (by decide)
  have Zwc:= m.lowC 10 0 [11,8,2,26,42] (by decide)
  have Zxc:= m.lowC 10 0 [8,14,2,26,42] (by decide)
  have Zyc:= m.upC 10 1 [11,8,14] (by decide)
  have Zzc:= m.upC 10 1 [11,8,42] (by decide)
  have ZAc:= m.upC 10 1 [11,14,42] (by decide)
  have ZBc:= m.upC 10 1 [11,26,42] (by decide)
  have ZCc:= m.upC 10 1 [8,14,26] (by decide)
  have ZDc:= m.upC 10 1 [8,26,42] (by decide)
  have ZEc:= m.upC 10 1 [14,26,42] (by decide)
  have ZFc:= m.lowC 10 1 [11,8,14,2,26] (by decide)
  have ZGc:= m.lowC 10 1 [11,8,14,2,42] (by decide)
  have ZHc:= m.lowC 10 1 [8,14,2,26,42] (by decide)
  have ZIc:= m.sepC 11 (by decide)
  have ZJc:= m.upC 11 0 [10,9,15] (by decide)
  have ZKc:= m.upC 11 0 [10,15,27] (by decide)
  have ZLc:= m.upC 11 0 [10,15,43] (by decide)
  have ZMc:= m.upC 11 0 [10,27,43] (by decide)
  have ZNc:= m.lowC 11 0 [10,9,15,27,43] (by decide)
  have ZOc:= m.lowC 11 0 [10,9,3,27,43] (by decide)
  have ZPc:= m.lowC 11 0 [10,15,3,27,43] (by decide)
  have ZQc:= m.lowC 11 0 [9,15,3,27,43] (by decide)
  have ZRc:= m.upC 11 1 [10,9,27] (by decide)
  have ZSc:= m.upC 11 1 [10,15,27] (by decide)
  have ZTc:= m.upC 11 1 [10,3,43] (by decide)
  have ZUc:= m.lowC 11 1 [10,9,15,3,27] (by decide)
  have ZVc:= m.lowC 11 1 [10,9,15,3,43] (by decide)
  have ZWc:= m.lowC 11 1 [10,9,15,27,43] (by decide)
  have ZXc:= m.lowC 11 1 [10,9,3,27,43] (by decide)
  have ZYc:= m.lowC 11 1 [10,15,3,27,43] (by decide)
  have ZZc:= m.lowC 11 1 [9,15,3,27,43] (by decide)
  have Zad:= m.sepC 12 (by decide)
  have Zbd:= m.upC 12 0 [13,28,44] (by decide)
  have Zcd:= m.upC 12 0 [14,28,44] (by decide)
  have Zdd:= m.upC 12 0 [8,28,44] (by decide)
  have Zed:= m.lowC 12 0 [13,14,8,4,28] (by decide)
  have Zfd:= m.lowC 12 0 [13,14,8,4,44] (by decide)
  have Zgd:= m.upC 13 0 [12,15,5] (by decide)
  have Zhd:= m.upC 13 0 [12,5,29] (by decide)
  have Zid:= m.upC 13 0 [15,9,5] (by decide)
  have Zjd:= m.upC 13 0 [15,5,29] (by decide)
  have Zkd:= m.upC 13 0 [15,5,45] (by decide)
  have Zld:= m.upC 13 0 [9,5,29] (by decide)
  have Zmd:= m.upC 13 0 [5,29,45] (by decide)
  have Znd:= m.upC 13 1 [12,9,5] (by decide)
  have Zod:= m.upC 13 1 [12,5,29] (by decide)
  have Zpd:= m.upC 13 1 [15,9,5] (by decide)
  have Zqd:= m.upC 13 1 [15,5,29] (by decide)
  have Zrd:= m.upC 13 1 [15,5,45] (by decide)
  have Zsd:= m.upC 13 1 [9,5,29] (by decide)
  have Ztd:= m.upC 13 1 [9,5,45] (by decide)
  have Zud:= m.upC 13 1 [5,29,45] (by decide)
  have Zvd:= m.sepC 14 (by decide)
  have Zwd:= m.upC 14 0 [15,12,6] (by decide)
  have Zxd:= m.upC 14 0 [15,6,46] (by decide)
  have Zyd:= m.upC 14 0 [12,10,6] (by decide)
  have Zzd:= m.upC 14 0 [12,6,30] (by decide)
  have ZAd:= m.upC 14 0 [6,30,46] (by decide)
  have ZBd:= m.upC 14 1 [15,10,6] (by decide)
  have ZCd:= m.upC 14 1 [15,6,30] (by decide)
  have ZDd:= m.upC 14 1 [15,6,46] (by decide)
  have ZEd:= m.upC 14 1 [10,6,30] (by decide)
  have ZFd:= m.upC 14 1 [10,6,46] (by decide)
  have ZGd:= m.upC 14 1 [6,30,46] (by decide)
  have ZHd:= m.lowC 14 1 [15,12,10,30,46] (by decide)
  have ZId:= m.sepC 15 (by decide)
  have ZJd:= m.upC 15 0 [14,11,31] (by decide)
  have ZKd:= m.upC 15 0 [14,11,47] (by decide)
  have ZLd:= m.upC 15 0 [14,31,47] (by decide)
  have ZMd:= m.upC 15 0 [13,11,31] (by decide)
  have ZNd:= m.upC 15 0 [13,11,47] (by decide)
  have ZOd:= m.upC 15 0 [13,31,47] (by decide)
  have ZPd:= m.upC 15 0 [11,31,47] (by decide)
  have ZQd:= m.lowC 15 0 [14,13,11,7,31] (by decide)
  have ZRd:= m.lowC 15 0 [14,13,7,31,47] (by decide)
  have ZSd:= m.upC 15 1 [11,31,47] (by decide)
  have ZTd:= m.lowC 15 1 [14,13,11,7,31] (by decide)
  have ZUd:= m.lowC 15 1 [14,13,7,31,47] (by decide)
  have ZVd:= m.lowC 15 1 [13,11,7,31,47] (by decide)
  have ZWd:= m.upC 16 0 [17,18,0] (by decide)
  have ZXd:= m.upC 16 0 [18,0,48] (by decide)
  have ZYd:= m.upC 16 0 [20,0,48] (by decide)
  have ZZd:= m.lowC 16 0 [17,18,20,24,48] (by decide)
  have Zae:= m.upC 16 1 [17,18,0] (by decide)
  have Zbe:= m.upC 16 1 [17,24,0] (by decide)
  have Zce:= m.upC 16 1 [17,0,48] (by decide)
  have Zde:= m.upC 16 1 [18,0,48] (by decide)
  have Zee:= m.sepC 17 (by decide)
  have Zfe:= m.upC 17 0 [16,19,25] (by decide)
  have Zge:= m.upC 17 0 [16,19,49] (by decide)
  have Zhe:= m.upC 17 0 [16,25,49] (by decide)
  have Zie:= m.upC 17 0 [19,21,25] (by decide)
  have Zje:= m.upC 17 0 [19,21,49] (by decide)
  have Zke:= m.upC 17 0 [19,25,49] (by decide)
  have Zle:= m.upC 17 0 [21,25,49] (by decide)
  have Zme:= m.lowC 17 0 [16,19,21,25,1] (by decide)
  have Zne:= m.lowC 17 0 [16,19,21,1,49] (by decide)
  have Zoe:= m.upC 17 1 [16,19,49] (by decide)
  have Zpe:= m.upC 17 1 [16,21,25] (by decide)
  have Zqe:= m.upC 17 1 [16,25,49] (by decide)
  have Zre:= m.upC 17 1 [19,25,49] (by decide)
  have Zse:= m.lowC 17 1 [16,19,21,25,1] (by decide)
  have Zte:= m.lowC 17 1 [16,19,21,1,49] (by decide)
  have Zue:= m.lowC 17 1 [16,21,25,1,49] (by decide)
  have Zve:= m.sepC 18 (by decide)
  have Zwe:= m.upC 18 0 [19,16,26] (by decide)
  have Zxe:= m.upC 18 0 [19,22,26] (by decide)
  have Zye:= m.lowC 18 0 [19,16,22,2,50] (by decide)
  have Zze:= m.lowC 18 0 [19,16,26,2,50] (by decide)
  have ZAe:= m.lowC 18 0 [16,22,26,2,50] (by decide)
  have ZBe:= m.upC 18 1 [19,16,26] (by decide)
  have ZCe:= m.upC 18 1 [19,16,50] (by decide)
  have ZDe:= m.upC 18 1 [19,22,26] (by decide)
  have ZEe:= m.upC 18 1 [19,22,50] (by decide)
  have ZFe:= m.upC 18 1 [19,26,50] (by decide)
  have ZGe:= m.upC 18 1 [16,22,50] (by decide)
  have ZHe:= m.upC 18 1 [16,26,50] (by decide)
  have ZIe:= m.upC 18 1 [22,26,50] (by decide)
  have ZJe:= m.lowC 18 1 [19,16,22,26,2] (by decide)
  have ZKe:= m.sepC 19 (by decide)
  have ZLe:= m.upC 19 0 [18,17,23] (by decide)
  have ZMe:= m.upC 19 0 [18,17,3] (by decide)
  have ZNe:= m.upC 19 0 [17,23,3] (by decide)
  have ZOe:= m.upC 19 0 [17,27,3] (by decide)
  have ZPe:= m.lowC 19 0 [18,17,23,27,3] (by decide)
  have ZQe:= m.lowC 19 0 [18,17,23,27,51] (by decide)
  have ZRe:= m.lowC 19 0 [18,17,23,3,51] (by decide)
  have ZSe:= m.lowC 19 0 [18,17,27,3,51] (by decide)
  have ZTe:= m.lowC 19 0 [18,23,27,3,51] (by decide)
  have ZUe:= m.lowC 19 0 [17,23,27,3,51] (by decide)
  have ZVe:= m.upC 19 1 [18,17,27] (by decide)
  have ZWe:= m.upC 19 1 [18,23,51] (by decide)
  have ZXe:= m.lowC 19 1 [18,17,23,27,3] (by decide)
  have ZYe:= m.lowC 19 1 [18,17,23,3,51] (by decide)
  have ZZe:= m.lowC 19 1 [18,17,27,3,51] (by decide)
  have Zaf:= m.lowC 19 1 [18,23,27,3,51] (by decide)
  have Zbf:= m.lowC 19 1 [17,23,27,3,51] (by decide)
  have Zcf:= m.upC 20 0 [21,28,52] (by decide)
  have Zdf:= m.upC 20 0 [22,28,52] (by decide)
  have Zef:= m.upC 20 0 [16,28,52] (by decide)
  have Zff:= m.lowC 20 0 [21,22,16,28,4] (by decide)
  have Zgf:= m.upC 21 0 [20,23,5] (by decide)
  have Zhf:= m.upC 21 0 [20,17,5] (by decide)
  have Zif:= m.upC 21 0 [23,17,5] (by decide)
  have Zjf:= m.upC 21 0 [23,5,53] (by decide)
  have Zkf:= m.upC 21 0 [17,29,5] (by decide)
  have Zlf:= m.upC 21 0 [29,5,53] (by decide)
  have Zmf:= m.lowC 21 0 [20,23,17,29,53] (by decide)
  have Znf:= m.upC 21 1 [23,17,5] (by decide)
  have Zof:= m.upC 21 1 [23,5,53] (by decide)
  have Zpf:= m.upC 21 1 [17,29,5] (by decide)
  have Zqf:= m.upC 21 1 [17,5,53] (by decide)
  have Zrf:= m.upC 21 1 [29,5,53] (by decide)
  have Zsf:= m.sepC 22 (by decide)
  have Ztf:= m.upC 22 0 [23,20,6] (by decide)
  have Zuf:= m.upC 22 0 [23,18,6] (by decide)
  have Zvf:= m.upC 22 0 [23,30,6] (by decide)
  have Zwf:= m.upC 22 0 [23,6,54] (by decide)
  have Zxf:= m.upC 22 0 [20,18,6] (by decide)
  have Zyf:= m.upC 22 0 [20,6,54] (by decide)
  have Zzf:= m.upC 22 0 [18,30,6] (by decide)
  have ZAf:= m.upC 22 0 [18,6,54] (by decide)
  have ZBf:= m.upC 22 0 [30,6,54] (by decide)
  have ZCf:= m.upC 22 1 [23,18,6] (by decide)
  have ZDf:= m.upC 22 1 [23,30,6] (by decide)
  have ZEf:= m.upC 22 1 [18,30,6] (by decide)
  have ZFf:= m.sepC 23 (by decide)
  have ZGf:= m.upC 23 0 [22,31,55] (by decide)
  have ZHf:= m.upC 23 0 [21,19,31] (by decide)
  have ZIf:= m.upC 23 0 [21,19,55] (by decide)
  have ZJf:= m.upC 23 0 [21,31,55] (by decide)
  have ZKf:= m.upC 23 0 [19,31,55] (by decide)
  have ZLf:= m.lowC 23 0 [22,21,19,31,7] (by decide)
  have ZMf:= m.lowC 23 0 [22,21,19,7,55] (by decide)
  have ZNf:= m.lowC 23 0 [22,21,31,7,55] (by decide)
  have ZOf:= m.upC 23 1 [22,19,31] (by decide)
  have ZPf:= m.lowC 23 1 [22,21,31,7,55] (by decide)
  have ZQf:= m.sepC 24 (by decide)
  have ZRf:= m.upC 24 0 [25,26,56] (by decide)
  have ZSf:= m.upC 24 0 [25,28,56] (by decide)
  have ZTf:= m.upC 24 0 [25,16,56] (by decide)
  have ZUf:= m.upC 24 0 [25,8,56] (by decide)
  have ZVf:= m.upC 24 0 [26,28,56] (by decide)
  have ZWf:= m.upC 24 0 [26,16,56] (by decide)
  have ZXf:= m.upC 24 0 [26,8,56] (by decide)
  have ZYf:= m.upC 24 1 [25,26,56] (by decide)
  have ZZf:= m.upC 24 1 [25,16,56] (by decide)
  have Zag:= m.upC 24 1 [25,8,56] (by decide)
  have Zbg:= m.upC 24 1 [26,16,56] (by decide)
  have Zcg:= m.upC 24 1 [26,8,56] (by decide)
  have Zdg:= m.lowC 24 1 [25,26,28,16,8] (by decide)
  have Zeg:= m.sepC 25 (by decide)
  have Zfg:= m.upC 25 0 [24,29,9] (by decide)
  have Zgg:= m.lowC 25 0 [24,27,29,17,9] (by decide)
  have Zhg:= m.lowC 25 0 [24,27,29,17,57] (by decide)
  have Zig:= m.lowC 25 0 [24,27,29,9,57] (by decide)
  have Zjg:= m.lowC 25 0 [24,27,17,9,57] (by decide)
  have Zkg:= m.lowC 25 0 [24,29,17,9,57] (by decide)
  have Zlg:= m.lowC 25 0 [27,29,17,9,57] (by decide)
  have Zmg:= m.upC 25 1 [27,29,9] (by decide)
  have Zng:= m.lowC 25 1 [24,27,29,17,9] (by decide)
  have Zog:= m.lowC 25 1 [24,27,29,17,57] (by decide)
  have Zpg:= m.lowC 25 1 [24,27,29,9,57] (by decide)
  have Zqg:= m.lowC 25 1 [24,27,17,9,57] (by decide)
  have Zrg:= m.lowC 25 1 [24,29,17,9,57] (by decide)
  have Zsg:= m.lowC 25 1 [27,29,17,9,57] (by decide)
  have Ztg:= m.sepC 26 (by decide)
  have Zug:= m.upC 26 0 [27,30,10] (by decide)
  have Zvg:= m.upC 26 0 [27,18,10] (by decide)
  have Zwg:= m.upC 26 0 [27,10,58] (by decide)
  have Zxg:= m.upC 26 0 [24,30,10] (by decide)
  have Zyg:= m.upC 26 0 [24,18,10] (by decide)
  have Zzg:= m.upC 26 0 [30,18,10] (by decide)
  have ZAg:= m.lowC 26 0 [27,24,30,18,10] (by decide)
  have ZBg:= m.lowC 26 0 [27,24,30,18,58] (by decide)
  have ZCg:= m.lowC 26 0 [27,24,30,10,58] (by decide)
  have ZDg:= m.lowC 26 0 [27,24,18,10,58] (by decide)
  have ZEg:= m.lowC 26 0 [27,30,18,10,58] (by decide)
  have ZFg:= m.upC 26 1 [27,30,18] (by decide)
  have ZGg:= m.upC 26 1 [27,30,10] (by decide)
  have ZHg:= m.upC 26 1 [27,18,10] (by decide)
  have ZIg:= m.upC 26 1 [24,30,10] (by decide)
  have ZJg:= m.upC 26 1 [24,18,10] (by decide)
  have ZKg:= m.upC 26 1 [30,18,10] (by decide)
  have ZLg:= m.lowC 26 1 [27,24,30,18,58] (by decide)
  have ZMg:= m.lowC 26 1 [27,24,30,10,58] (by decide)
  have ZNg:= m.lowC 26 1 [27,24,18,10,58] (by decide)
  have ZOg:= m.lowC 26 1 [27,30,18,10,58] (by decide)
  have ZPg:= m.lowC 26 1 [24,30,18,10,58] (by decide)
  have ZQg:= m.sepC 27 (by decide)
  have ZRg:= m.upC 27 0 [26,25,31] (by decide)
  have ZSg:= m.upC 27 0 [26,25,19] (by decide)
  have ZTg:= m.upC 27 0 [26,25,11] (by decide)
  have ZUg:= m.upC 27 0 [26,31,19] (by decide)
  have ZVg:= m.upC 27 0 [26,31,11] (by decide)
  have ZWg:= m.upC 27 0 [26,19,11] (by decide)
  have ZXg:= m.upC 27 0 [25,31,19] (by decide)
  have ZYg:= m.upC 27 0 [25,31,11] (by decide)
  have ZZg:= m.upC 27 0 [25,19,11] (by decide)
  have Zah:= m.upC 27 0 [31,19,11] (by decide)
  have Zbh:= m.lowC 27 0 [26,25,19,11,59] (by decide)
  have Zch:= m.upC 27 1 [26,25,31] (by decide)
  have Zdh:= m.upC 27 1 [26,25,19] (by decide)
  have Zeh:= m.upC 27 1 [26,25,11] (by decide)
  have Zfh:= m.upC 27 1 [26,25,59] (by decide)
  have Zgh:= m.upC 27 1 [26,31,59] (by decide)
  have Zhh:= m.upC 27 1 [26,19,59] (by decide)
  have Zih:= m.upC 27 1 [26,11,59] (by decide)
  have Zjh:= m.upC 27 1 [25,31,59] (by decide)
  have Zkh:= m.upC 27 1 [25,19,59] (by decide)
  have Zlh:= m.upC 27 1 [25,11,59] (by decide)
  have Zmh:= m.upC 27 1 [31,19,59] (by decide)
  have Znh:= m.upC 27 1 [31,11,59] (by decide)
  have Zoh:= m.upC 27 1 [19,11,59] (by decide)
  have Zph:= m.lowC 27 1 [26,25,31,19,11] (by decide)
  have Zqh:= m.upC 28 0 [29,30,12] (by decide)
  have Zrh:= m.upC 28 0 [29,24,12] (by decide)
  have Zsh:= m.upC 28 0 [29,20,12] (by decide)
  have Zth:= m.upC 28 0 [24,20,12] (by decide)
  have Zuh:= m.lowC 28 0 [29,30,24,20,60] (by decide)
  have Zvh:= m.lowC 28 0 [29,30,24,12,60] (by decide)
  have Zwh:= m.lowC 28 0 [29,24,20,12,60] (by decide)
  have Zxh:= m.sepC 29 (by decide)
  have Zyh:= m.upC 29 0 [28,31,25] (by decide)
  have Zzh:= m.upC 29 0 [28,31,21] (by decide)
  have ZAh:= m.upC 29 0 [28,31,61] (by decide)
  have ZBh:= m.upC 29 0 [28,25,21] (by decide)
  have ZCh:= m.upC 29 0 [28,25,13] (by decide)
  have ZDh:= m.upC 29 0 [28,25,61] (by decide)
  have ZEh:= m.upC 29 0 [28,21,61] (by decide)
  have ZFh:= m.upC 29 0 [28,13,61] (by decide)
  have ZGh:= m.upC 29 0 [31,25,21] (by decide)
  have ZHh:= m.upC 29 0 [31,25,13] (by decide)
  have ZIh:= m.upC 29 0 [31,25,61] (by decide)
  have ZJh:= m.upC 29 0 [31,21,61] (by decide)
  have ZKh:= m.upC 29 0 [31,13,61] (by decide)
  have ZLh:= m.upC 29 0 [25,21,61] (by decide)
  have ZMh:= m.upC 29 0 [25,13,61] (by decide)
  have ZNh:= m.lowC 29 0 [28,31,25,21,13] (by decide)
  have ZOh:= m.upC 29 1 [31,25,21] (by decide)
  have ZPh:= m.upC 29 1 [31,25,13] (by decide)
  have ZQh:= m.lowC 29 1 [28,31,25,21,13] (by decide)
  have ZRh:= m.lowC 29 1 [28,31,21,13,61] (by decide)
  have ZSh:= m.lowC 29 1 [28,25,21,13,61] (by decide)
  have ZTh:= m.sepC 30 (by decide)
  have ZUh:= m.upC 30 0 [31,28,26] (by decide)
  have ZVh:= m.upC 30 0 [31,28,22] (by decide)
  have ZWh:= m.upC 30 0 [31,26,22] (by decide)
  have ZXh:= m.upC 30 0 [31,26,14] (by decide)
  have ZYh:= m.upC 30 0 [28,26,22] (by decide)
  have ZZh:= m.upC 30 0 [28,26,14] (by decide)
  have Zai:= m.upC 30 1 [31,26,14] (by decide)
  have Zbi:= m.upC 30 1 [31,26,62] (by decide)
  have Zci:= m.upC 30 1 [31,22,62] (by decide)
  have Zdi:= m.upC 30 1 [31,14,62] (by decide)
  have Zei:= m.upC 30 1 [26,22,62] (by decide)
  have Zfi:= m.upC 30 1 [26,14,62] (by decide)
  have Zgi:= m.lowC 30 1 [31,28,26,22,14] (by decide)
  have Zhi:= m.sepC 31 (by decide)
  have Zii:= m.upC 31 0 [30,23,15] (by decide)
  have Zji:= m.upC 31 0 [29,23,15] (by decide)
  have Zki:= m.lowC 31 0 [30,29,27,23,15] (by decide)
  have Zli:= m.lowC 31 0 [30,29,27,23,63] (by decide)
  have Zmi:= m.lowC 31 0 [30,29,27,15,63] (by decide)
  have Zni:= m.lowC 31 0 [30,29,23,15,63] (by decide)
  have Zoi:= m.lowC 31 0 [30,27,23,15,63] (by decide)
  have Zpi:= m.lowC 31 0 [29,27,23,15,63] (by decide)
  have Zqi:= m.upC 31 1 [30,29,27] (by decide)
  have Zri:= m.upC 31 1 [30,29,15] (by decide)
  have Zsi:= m.upC 31 1 [30,29,63] (by decide)
  have Zti:= m.upC 31 1 [30,27,15] (by decide)
  have Zui:= m.upC 31 1 [30,27,63] (by decide)
  have Zvi:= m.upC 31 1 [30,23,63] (by decide)
  have Zwi:= m.upC 31 1 [29,27,63] (by decide)
  have Zxi:= m.upC 31 1 [29,15,63] (by decide)
  have Zyi:= m.lowC 31 1 [30,29,27,23,15] (by decide)
  have Zzi:= m.lowC 31 1 [30,29,27,23,63] (by decide)
  have ZAi:= m.lowC 31 1 [30,29,27,15,63] (by decide)
  have ZBi:= m.lowC 31 1 [30,29,23,15,63] (by decide)
  have ZCi:= m.lowC 31 1 [30,27,23,15,63] (by decide)
  have ZDi:= m.lowC 31 1 [29,27,23,15,63] (by decide)
  have ZEi:= m.sepC 32 (by decide)
  have ZFi:= m.upC 32 0 [33,34,0] (by decide)
  have ZGi:= m.upC 32 0 [33,40,0] (by decide)
  have ZHi:= m.upC 32 0 [34,36,0] (by decide)
  have ZIi:= m.upC 32 1 [33,34,0] (by decide)
  have ZJi:= m.upC 32 1 [33,36,0] (by decide)
  have ZKi:= m.upC 32 1 [33,48,0] (by decide)
  have ZLi:= m.upC 32 1 [34,48,0] (by decide)
  have ZMi:= m.lowC 32 1 [33,34,36,40,48] (by decide)
  have ZNi:= m.sepC 33 (by decide)
  have ZOi:= m.upC 33 0 [32,35,37] (by decide)
  have ZPi:= m.upC 33 0 [32,35,41] (by decide)
  have ZQi:= m.upC 33 0 [32,35,49] (by decide)
  have ZRi:= m.upC 33 0 [32,41,49] (by decide)
  have ZSi:= m.upC 33 0 [35,37,41] (by decide)
  have ZTi:= m.upC 33 0 [35,37,49] (by decide)
  have ZUi:= m.upC 33 0 [35,41,49] (by decide)
  have ZVi:= m.upC 33 0 [37,41,49] (by decide)
  have ZWi:= m.lowC 33 0 [32,35,37,41,1] (by decide)
  have ZXi:= m.lowC 33 0 [32,35,37,49,1] (by decide)
  have ZYi:= m.upC 33 1 [32,41,49] (by decide)
  have ZZi:= m.upC 33 1 [35,41,49] (by decide)
  have Zaj:= m.upC 33 1 [37,41,49] (by decide)
  have Zbj:= m.lowC 33 1 [32,35,37,41,1] (by decide)
  have Zcj:= m.lowC 33 1 [32,35,37,49,1] (by decide)
  have Zdj:= m.lowC 33 1 [32,37,41,49,1] (by decide)
  have Zej:= m.lowC 33 1 [35,37,41,49,1] (by decide)
  have Zfj:= m.sepC 34 (by decide)
  have Zgj:= m.upC 34 0 [35,32,42] (by decide)
  have Zhj:= m.upC 34 0 [35,38,42] (by decide)
  have Zij:= m.lowC 34 0 [35,32,38,50,2] (by decide)
  have Zjj:= m.lowC 34 0 [32,38,42,50,2] (by decide)
  have Zkj:= m.upC 34 1 [35,32,42] (by decide)
  have Zlj:= m.upC 34 1 [35,32,50] (by decide)
  have Zmj:= m.upC 34 1 [35,38,50] (by decide)
  have Znj:= m.upC 34 1 [35,42,50] (by decide)
  have Zoj:= m.upC 34 1 [32,38,42] (by decide)
  have Zpj:= m.upC 34 1 [32,38,50] (by decide)
  have Zqj:= m.upC 34 1 [32,42,50] (by decide)
  have Zrj:= m.upC 34 1 [38,42,50] (by decide)
  have Zsj:= m.lowC 34 1 [35,32,38,42,2] (by decide)
  have Ztj:= m.sepC 35 (by decide)
  have Zuj:= m.upC 35 0 [34,33,39] (by decide)
  have Zvj:= m.upC 35 0 [34,33,43] (by decide)
  have Zwj:= m.upC 35 0 [34,33,3] (by decide)
  have Zxj:= m.upC 35 0 [33,39,43] (by decide)
  have Zyj:= m.upC 35 0 [33,39,3] (by decide)
  have Zzj:= m.upC 35 0 [39,43,3] (by decide)
  have ZAj:= m.lowC 35 0 [34,33,39,43,51] (by decide)
  have ZBj:= m.lowC 35 0 [34,33,39,43,3] (by decide)
  have ZCj:= m.lowC 35 0 [34,33,43,51,3] (by decide)
  have ZDj:= m.lowC 35 0 [34,39,43,51,3] (by decide)
  have ZEj:= m.lowC 35 0 [33,39,43,51,3] (by decide)
  have ZFj:= m.upC 35 1 [34,33,51] (by decide)
  have ZGj:= m.upC 35 1 [33,39,51] (by decide)
  have ZHj:= m.lowC 35 1 [34,33,39,43,51] (by decide)
  have ZIj:= m.lowC 35 1 [34,33,39,43,3] (by decide)
  have ZJj:= m.lowC 35 1 [34,33,39,51,3] (by decide)
  have ZKj:= m.lowC 35 1 [34,33,43,51,3] (by decide)
  have ZLj:= m.lowC 35 1 [34,39,43,51,3] (by decide)
  have ZMj:= m.lowC 35 1 [33,39,43,51,3] (by decide)
  have ZNj:= m.upC 36 0 [37,44,52] (by decide)
  have ZOj:= m.upC 36 0 [38,44,52] (by decide)
  have ZPj:= m.upC 36 0 [32,44,52] (by decide)
  have ZQj:= m.lowC 36 1 [37,38,44,52,4] (by decide)
  have ZRj:= m.upC 37 0 [36,39,5] (by decide)
  have ZSj:= m.upC 37 0 [39,33,5] (by decide)
  have ZTj:= m.upC 37 0 [33,45,5] (by decide)
  have ZUj:= m.upC 37 0 [33,53,5] (by decide)
  have ZVj:= m.upC 37 0 [45,53,5] (by decide)
  have ZWj:= m.lowC 37 0 [36,39,33,45,53] (by decide)
  have ZXj:= m.upC 37 1 [36,39,5] (by decide)
  have ZYj:= m.upC 37 1 [36,33,5] (by decide)
  have ZZj:= m.upC 37 1 [36,45,5] (by decide)
  have Zak:= m.upC 37 1 [39,33,5] (by decide)
  have Zbk:= m.upC 37 1 [39,45,5] (by decide)
  have Zck:= m.upC 37 1 [39,53,5] (by decide)
  have Zdk:= m.upC 37 1 [33,45,5] (by decide)
  have Zek:= m.upC 37 1 [33,53,5] (by decide)
  have Zfk:= m.upC 37 1 [45,53,5] (by decide)
  have Zgk:= m.sepC 38 (by decide)
  have Zhk:= m.upC 38 0 [39,34,6] (by decide)
  have Zik:= m.upC 38 0 [39,54,6] (by decide)
  have Zjk:= m.upC 38 0 [36,34,6] (by decide)
  have Zkk:= m.upC 38 0 [34,46,6] (by decide)
  have Zlk:= m.upC 38 0 [34,54,6] (by decide)
  have Zmk:= m.upC 38 0 [46,54,6] (by decide)
  have Znk:= m.upC 38 1 [39,36,6] (by decide)
  have Zok:= m.upC 38 1 [39,34,6] (by decide)
  have Zpk:= m.upC 38 1 [39,46,6] (by decide)
  have Zqk:= m.upC 38 1 [34,46,6] (by decide)
  have Zrk:= m.lowC 38 1 [39,36,34,46,54] (by decide)
  have Zsk:= m.sepC 39 (by decide)
  have Ztk:= m.upC 39 0 [38,35,47] (by decide)
  have Zuk:= m.upC 39 0 [38,47,55] (by decide)
  have Zvk:= m.upC 39 0 [37,35,47] (by decide)
  have Zwk:= m.upC 39 0 [37,35,55] (by decide)
  have Zxk:= m.upC 39 0 [37,47,55] (by decide)
  have Zyk:= m.upC 39 0 [35,47,55] (by decide)
  have Zzk:= m.lowC 39 0 [38,37,35,47,7] (by decide)
  have ZAk:= m.upC 39 1 [38,37,47] (by decide)
  have ZBk:= m.lowC 39 1 [38,37,35,55,7] (by decide)
  have ZCk:= m.lowC 39 1 [38,37,47,55,7] (by decide)
  have ZDk:= m.sepC 40 (by decide)
  have ZEk:= m.upC 40 0 [41,42,56] (by decide)
  have ZFk:= m.upC 40 0 [41,44,56] (by decide)
  have ZGk:= m.upC 40 0 [41,32,56] (by decide)
  have ZHk:= m.upC 40 0 [41,56,8] (by decide)
  have ZIk:= m.upC 40 0 [42,44,56] (by decide)
  have ZJk:= m.upC 40 0 [42,32,56] (by decide)
  have ZKk:= m.upC 40 0 [42,56,8] (by decide)
  have ZLk:= m.upC 40 1 [41,42,56] (by decide)
  have ZMk:= m.upC 40 1 [41,32,56] (by decide)
  have ZNk:= m.upC 40 1 [41,56,8] (by decide)
  have ZOk:= m.upC 40 1 [42,32,56] (by decide)
  have ZPk:= m.upC 40 1 [42,56,8] (by decide)
  have ZQk:= m.sepC 41 (by decide)
  have ZRk:= m.lowC 41 0 [40,43,45,33,57] (by decide)
  have ZSk:= m.lowC 41 0 [40,43,45,33,9] (by decide)
  have ZTk:= m.lowC 41 0 [40,43,45,57,9] (by decide)
  have ZUk:= m.lowC 41 0 [40,43,33,57,9] (by decide)
  have ZVk:= m.lowC 41 0 [40,45,33,57,9] (by decide)
  have ZWk:= m.lowC 41 0 [43,45,33,57,9] (by decide)
  have ZXk:= m.upC 41 1 [40,45,9] (by decide)
  have ZYk:= m.upC 41 1 [43,33,9] (by decide)
  have ZZk:= m.lowC 41 1 [40,43,45,33,57] (by decide)
  have Zal:= m.lowC 41 1 [40,43,45,33,9] (by decide)
  have Zbl:= m.lowC 41 1 [40,43,45,57,9] (by decide)
  have Zcl:= m.lowC 41 1 [40,43,33,57,9] (by decide)
  have Zdl:= m.lowC 41 1 [40,45,33,57,9] (by decide)
  have Zel:= m.lowC 41 1 [43,45,33,57,9] (by decide)
  have Zfl:= m.sepC 42 (by decide)
  have Zgl:= m.upC 42 0 [46,34,10] (by decide)
  have Zhl:= m.upC 42 0 [34,58,10] (by decide)
  have Zil:= m.lowC 42 0 [43,40,46,34,58] (by decide)
  have Zjl:= m.lowC 42 0 [43,40,46,34,10] (by decide)
  have Zkl:= m.lowC 42 0 [43,40,46,58,10] (by decide)
  have Zll:= m.lowC 42 0 [43,40,34,58,10] (by decide)
  have Zml:= m.lowC 42 0 [43,46,34,58,10] (by decide)
  have Znl:= m.upC 42 1 [43,40,46] (by decide)
  have Zol:= m.upC 42 1 [43,40,34] (by decide)
  have Zpl:= m.upC 42 1 [43,40,10] (by decide)
  have Zql:= m.upC 42 1 [43,46,34] (by decide)
  have Zrl:= m.upC 42 1 [43,34,10] (by decide)
  have Zsl:= m.upC 42 1 [40,46,34] (by decide)
  have Ztl:= m.upC 42 1 [46,34,10] (by decide)
  have Zul:= m.lowC 42 1 [43,40,46,34,58] (by decide)
  have Zvl:= m.lowC 42 1 [43,40,46,58,10] (by decide)
  have Zwl:= m.lowC 42 1 [43,40,34,58,10] (by decide)
  have Zxl:= m.lowC 42 1 [43,46,34,58,10] (by decide)
  have Zyl:= m.lowC 42 1 [40,46,34,58,10] (by decide)
  have Zzl:= m.sepC 43 (by decide)
  have ZAl:= m.upC 43 0 [42,41,47] (by decide)
  have ZBl:= m.upC 43 0 [42,41,35] (by decide)
  have ZCl:= m.upC 43 0 [42,41,11] (by decide)
  have ZDl:= m.upC 43 0 [42,47,35] (by decide)
  have ZEl:= m.upC 43 0 [42,47,11] (by decide)
  have ZFl:= m.upC 43 0 [42,35,11] (by decide)
  have ZGl:= m.upC 43 0 [41,47,35] (by decide)
  have ZHl:= m.upC 43 0 [41,47,11] (by decide)
  have ZIl:= m.upC 43 0 [41,35,11] (by decide)
  have ZJl:= m.upC 43 0 [47,35,11] (by decide)
  have ZKl:= m.upC 43 1 [42,41,47] (by decide)
  have ZLl:= m.upC 43 1 [42,41,35] (by decide)
  have ZMl:= m.upC 43 1 [42,41,59] (by decide)
  have ZNl:= m.upC 43 1 [42,41,11] (by decide)
  have ZOl:= m.upC 43 1 [42,47,59] (by decide)
  have ZPl:= m.upC 43 1 [42,47,11] (by decide)
  have ZQl:= m.upC 43 1 [42,35,59] (by decide)
  have ZRl:= m.upC 43 1 [42,35,11] (by decide)
  have ZSl:= m.upC 43 1 [42,59,11] (by decide)
  have ZTl:= m.upC 43 1 [41,47,59] (by decide)
  have ZUl:= m.upC 43 1 [41,47,11] (by decide)
  have ZVl:= m.upC 43 1 [41,35,59] (by decide)
  have ZWl:= m.upC 43 1 [41,59,11] (by decide)
  have ZXl:= m.upC 43 1 [47,35,59] (by decide)
  have ZYl:= m.upC 43 1 [47,59,11] (by decide)
  have ZZl:= m.upC 43 1 [35,59,11] (by decide)
  have Zam:= m.lowC 43 1 [42,41,47,35,11] (by decide)
  have Zbm:= m.upC 44 0 [45,46,12] (by decide)
  have Zcm:= m.upC 44 0 [45,36,12] (by decide)
  have Zdm:= m.upC 44 0 [46,40,12] (by decide)
  have Zem:= m.lowC 44 0 [45,46,40,36,60] (by decide)
  have Zfm:= m.lowC 44 0 [45,46,40,60,12] (by decide)
  have Zgm:= m.lowC 44 0 [45,46,36,60,12] (by decide)
  have Zhm:= m.lowC 44 0 [45,40,36,60,12] (by decide)
  have Zim:= m.lowC 44 0 [46,40,36,60,12] (by decide)
  have Zjm:= m.sepC 45 (by decide)
  have Zkm:= m.upC 45 0 [44,47,41] (by decide)
  have Zlm:= m.upC 45 0 [44,47,37] (by decide)
  have Zmm:= m.upC 45 0 [44,47,61] (by decide)
  have Znm:= m.upC 45 0 [44,47,13] (by decide)
  have Zom:= m.upC 45 0 [44,41,37] (by decide)
  have Zpm:= m.upC 45 0 [44,41,61] (by decide)
  have Zqm:= m.upC 45 0 [44,37,61] (by decide)
  have Zrm:= m.upC 45 0 [44,61,13] (by decide)
  have Zsm:= m.upC 45 0 [47,41,61] (by decide)
  have Ztm:= m.upC 45 0 [47,41,13] (by decide)
  have Zum:= m.upC 45 0 [47,37,61] (by decide)
  have Zvm:= m.upC 45 0 [47,61,13] (by decide)
  have Zwm:= m.upC 45 0 [41,37,61] (by decide)
  have Zxm:= m.upC 45 0 [41,61,13] (by decide)
  have Zym:= m.upC 45 1 [47,41,13] (by decide)
  have Zzm:= m.lowC 45 1 [44,47,37,61,13] (by decide)
  have ZAm:= m.lowC 45 1 [44,41,37,61,13] (by decide)
  have ZBm:= m.sepC 46 (by decide)
  have ZCm:= m.upC 46 0 [47,44,42] (by decide)
  have ZDm:= m.upC 46 0 [47,44,38] (by decide)
  have ZEm:= m.upC 46 0 [47,44,14] (by decide)
  have ZFm:= m.upC 46 0 [47,42,38] (by decide)
  have ZGm:= m.upC 46 0 [47,42,14] (by decide)
  have ZHm:= m.upC 46 0 [44,42,38] (by decide)
  have ZIm:= m.upC 46 0 [44,42,14] (by decide)
  have ZJm:= m.upC 46 1 [47,42,38] (by decide)
  have ZKm:= m.upC 46 1 [47,42,62] (by decide)
  have ZLm:= m.upC 46 1 [47,38,62] (by decide)
  have ZMm:= m.upC 46 1 [47,62,14] (by decide)
  have ZNm:= m.upC 46 1 [42,38,62] (by decide)
  have ZOm:= m.upC 46 1 [42,62,14] (by decide)
  have ZPm:= m.lowC 46 1 [47,44,42,38,14] (by decide)
  have ZQm:= m.sepC 47 (by decide)
  have ZRm:= m.upC 47 0 [46,45,15] (by decide)
  have ZSm:= m.upC 47 0 [46,43,39] (by decide)
  have ZTm:= m.lowC 47 0 [46,45,43,39,63] (by decide)
  have ZUm:= m.lowC 47 0 [46,45,43,63,15] (by decide)
  have ZVm:= m.lowC 47 0 [46,45,39,63,15] (by decide)
  have ZWm:= m.lowC 47 0 [46,43,39,63,15] (by decide)
  have ZXm:= m.lowC 47 0 [45,43,39,63,15] (by decide)
  have ZYm:= m.upC 47 1 [46,45,63] (by decide)
  have ZZm:= m.upC 47 1 [46,39,63] (by decide)
  have Zan:= m.upC 47 1 [46,63,15] (by decide)
  have Zbn:= m.upC 47 1 [45,63,15] (by decide)
  have Zcn:= m.lowC 47 1 [46,45,43,39,63] (by decide)
  have Zdn:= m.lowC 47 1 [46,45,43,39,15] (by decide)
  have Zen:= m.lowC 47 1 [46,45,43,63,15] (by decide)
  have Zfn:= m.lowC 47 1 [46,45,39,63,15] (by decide)
  have Zgn:= m.lowC 47 1 [46,43,39,63,15] (by decide)
  have Zhn:= m.lowC 47 1 [45,43,39,63,15] (by decide)
  have Zin:= m.sepC 48 (by decide)
  have Zjn:= m.upC 48 0 [49,52,56] (by decide)
  have Zkn:= m.upC 48 0 [49,56,32] (by decide)
  have Zln:= m.upC 48 0 [49,56,16] (by decide)
  have Zmn:= m.upC 48 0 [52,56,32] (by decide)
  have Znn:= m.upC 48 0 [52,56,16] (by decide)
  have Zon:= m.upC 48 1 [49,50,56] (by decide)
  have Zpn:= m.upC 48 1 [49,56,16] (by decide)
  have Zqn:= m.upC 48 1 [50,56,32] (by decide)
  have Zrn:= m.upC 48 1 [50,56,16] (by decide)
  have Zsn:= m.sepC 49 (by decide)
  have Ztn:= m.upC 49 0 [48,53,33] (by decide)
  have Zun:= m.upC 49 0 [53,33,17] (by decide)
  have Zvn:= m.lowC 49 0 [48,51,53,57,33] (by decide)
  have Zwn:= m.lowC 49 0 [48,51,53,57,17] (by decide)
  have Zxn:= m.lowC 49 0 [48,51,53,33,17] (by decide)
  have Zyn:= m.lowC 49 0 [48,51,57,33,17] (by decide)
  have Zzn:= m.lowC 49 0 [51,53,57,33,17] (by decide)
  have ZAn:= m.lowC 49 1 [48,51,53,57,33] (by decide)
  have ZBn:= m.lowC 49 1 [48,51,53,57,17] (by decide)
  have ZCn:= m.lowC 49 1 [48,51,53,33,17] (by decide)
  have ZDn:= m.lowC 49 1 [48,51,57,33,17] (by decide)
  have ZEn:= m.lowC 49 1 [48,53,57,33,17] (by decide)
  have ZFn:= m.lowC 49 1 [51,53,57,33,17] (by decide)
  have ZGn:= m.upC 50 1 [51,48,34] (by decide)
  have ZHn:= m.upC 50 1 [51,48,18] (by decide)
  have ZIn:= m.upC 50 1 [51,34,18] (by decide)
  have ZJn:= m.upC 50 1 [48,34,18] (by decide)
  have ZKn:= m.lowC 50 1 [51,48,54,58,34] (by decide)
  have ZLn:= m.lowC 50 1 [51,48,54,58,18] (by decide)
  have ZMn:= m.lowC 50 1 [51,48,54,34,18] (by decide)
  have ZNn:= m.lowC 50 1 [51,54,58,34,18] (by decide)
  have ZOn:= m.lowC 50 1 [48,54,58,34,18] (by decide)
  have ZPn:= m.upC 51 1 [50,49,59] (by decide)
  have ZQn:= m.upC 51 1 [50,49,35] (by decide)
  have ZRn:= m.upC 51 1 [50,49,19] (by decide)
  have ZSn:= m.upC 51 1 [50,59,35] (by decide)
  have ZTn:= m.upC 51 1 [50,59,19] (by decide)
  have ZUn:= m.upC 51 1 [50,35,19] (by decide)
  have ZVn:= m.upC 51 1 [49,35,19] (by decide)
  have ZWn:= m.upC 52 0 [53,54,48] (by decide)
  have ZXn:= m.upC 52 0 [53,54,36] (by decide)
  have ZYn:= m.upC 52 0 [53,54,20] (by decide)
  have ZZn:= m.upC 52 0 [53,48,36] (by decide)
  have Zao:= m.upC 52 0 [54,48,36] (by decide)
  have Zbo:= m.upC 52 0 [54,48,20] (by decide)
  have Zco:= m.upC 52 0 [54,36,20] (by decide)
  have Zdo:= m.lowC 52 0 [53,48,60,36,20] (by decide)
  have Zeo:= m.sepC 53 (by decide)
  have Zfo:= m.upC 53 0 [52,55,49] (by decide)
  have Zgo:= m.upC 53 0 [52,55,61] (by decide)
  have Zho:= m.upC 53 0 [52,55,37] (by decide)
  have Zio:= m.upC 53 0 [52,55,21] (by decide)
  have Zjo:= m.upC 53 0 [52,49,61] (by decide)
  have Zko:= m.upC 53 0 [52,49,37] (by decide)
  have Zlo:= m.upC 53 0 [52,49,21] (by decide)
  have Zmo:= m.lowC 53 1 [52,55,61,37,21] (by decide)
  have Zno:= m.upC 54 0 [55,52,38] (by decide)
  have Zoo:= m.upC 54 0 [55,52,22] (by decide)
  have Zpo:= m.lowC 54 0 [55,50,62,38,22] (by decide)
  have Zqo:= m.upC 55 0 [54,53,23] (by decide)
  have Zro:= m.upC 55 0 [54,39,23] (by decide)
  have Zso:= m.upC 55 0 [53,39,23] (by decide)
  have Zto:= m.lowC 55 0 [53,51,63,39,23] (by decide)
  have Zuo:= m.upC 56 0 [58,48] (by decide)
  have Zvo:= m.upC 56 0 [58,40] (by decide)
  have Zwo:= m.upC 56 0 [58,24] (by decide)
  have Zxo:= m.upC 56 0 [48,40] (by decide)
  have Zyo:= m.upC 56 0 [48,24] (by decide)
  have Zzo:= m.upC 56 0 [40,24] (by decide)
  have ZAo:= m.lowC 56 0 [57,58,60,48,40,24] (by decide)
  have ZBo:= m.upC 56 1 [57,60] (by decide)
  have ZCo:= m.upC 56 1 [57,48] (by decide)
  have ZDo:= m.upC 56 1 [57,40] (by decide)
  have ZEo:= m.upC 56 1 [57,24] (by decide)
  have ZFo:= m.upC 56 1 [60,48] (by decide)
  have ZGo:= m.upC 56 1 [60,40] (by decide)
  have ZHo:= m.upC 56 1 [60,24] (by decide)
  have ZIo:= m.upC 56 1 [48,40] (by decide)
  have ZJo:= m.upC 56 1 [48,24] (by decide)
  have ZKo:= m.upC 56 1 [40,24] (by decide)
  have ZLo:= m.lowC 56 1 [57,58,60,48,40,24] (by decide)
  have ZMo:= m.upC 57 1 [56,59,49] (by decide)
  have ZNo:= m.upC 57 1 [56,59,41] (by decide)
  have ZOo:= m.upC 57 1 [56,59,25] (by decide)
  have ZPo:= m.upC 57 1 [56,49,41] (by decide)
  have ZQo:= m.upC 57 1 [56,49,25] (by decide)
  have ZRo:= m.upC 57 1 [56,41,25] (by decide)
  have ZSo:= m.upC 58 0 [56,42,26] (by decide)
  have ZTo:= m.upC 59 1 [57,63,51] (by decide)
  have ZUo:= m.upC 59 1 [57,63,43] (by decide)
  have ZVo:= m.upC 59 1 [57,63,27] (by decide)
  have ZWo:= m.upC 59 1 [57,51,43] (by decide)
  have ZXo:= m.upC 59 1 [57,43,27] (by decide)
  have ZYo:= m.upC 59 1 [63,51,43] (by decide)
  have ZZo:= m.upC 59 1 [63,51,27] (by decide)
  have Zap:= m.upC 59 1 [63,43,27] (by decide)
  have Zbp:= m.upC 59 1 [51,43,27] (by decide)
  have Zcp:= m.lowC 59 1 [58,57,63,51,43] (by decide)
  have Zdp:= m.lowC 59 1 [58,57,63,51,27] (by decide)
  have Zep:= m.lowC 59 1 [58,57,63,43,27] (by decide)
  have Zfp:= m.lowC 59 1 [58,57,51,43,27] (by decide)
  have Zgp:= m.lowC 59 1 [58,63,51,43,27] (by decide)
  have Zhp:= m.upC 61 0 [53,45,29] (by decide)
  have Zip:= m.lowC 61 0 [60,63,57,53,45] (by decide)
  have Zjp:= m.lowC 61 0 [60,63,57,53,29] (by decide)
  have Zkp:= m.lowC 61 0 [60,63,57,45,29] (by decide)
  have Zlp:= m.lowC 61 0 [60,63,53,45,29] (by decide)
  have Zmp:= m.upC 62 1 [63,60,46] (by decide)
  have Znp:= m.upC 62 1 [63,60,30] (by decide)
  have Zop:= m.upC 62 1 [63,46,30] (by decide)
  have Zpp:= m.lowC 62 1 [63,60,58,54,46] (by decide)
  have Zqp:= m.lowC 62 1 [63,60,58,54,30] (by decide)
  have Zrp:= m.lowC 62 1 [63,60,58,46,30] (by decide)
  have Zsp:= m.lowC 62 1 [63,58,54,46,30] (by decide)
  have Ztp:= m.lowC 62 1 [60,58,54,46,30] (by decide)
  have Zup:= m.upC 63 1 [62,59,47] (by decide)
  have Zvp:= m.upC 63 1 [62,59,31] (by decide)
  have Zwp:= m.upC 63 1 [62,47,31] (by decide)
  have Zxp:= m.bitC 0 0 (by decide)
  have Zyp:= m.conC 0 (by decide)
  have Zzp:= m.bitC 0 1 (by decide)
  have ZAp:= m.conC 1 (by decide)
  have ZBp:= m.bitC 0 2 (by decide)
  have ZCp:= m.conC 2 (by decide)
  have ZDp:= m.conC 3 (by decide)
  have ZEp:= m.conC 4 (by decide)
  have ZFp:= m.bitC 0 5 (by decide)
  have ZGp:= m.conC 5 (by decide)
  have ZHp:= m.conC 7 (by decide)
  have ZIp:= m.conC 8 (by decide)
  have ZJp:= m.conC 9 (by decide)
  have ZKp:= m.conC 10 (by decide)
  have ZLp:= m.conC 11 (by decide)
  have ZMp:= m.conC 6 (by decide)
  have ZNp:= m.bitC 5 0 (by decide)
  have ZOp:= m.bitC 5 1 (by decide)
  have ZPp:= m.bitC 5 2 (by decide)
  have ZQp:= m.bitC 5 3 (by decide)
  have ZRp:= m.bitC 5 4 (by decide)
  have ZSp:= m.bitC 5 5 (by decide)
  have ZTp:= m.bitC 6 0 (by decide)
  have ZUp:= m.bitC 6 1 (by decide)
  have ZVp:= m.bitC 6 2 (by decide)
  have ZWp:= m.bitC 6 3 (by decide)
  have ZXp:= m.bitC 6 4 (by decide)
  have ZYp:= m.bitC 6 5 (by decide)
  have ZZp:= m.bitC 8 4 (by decide)
  have Zaq:= m.bitC 9 2 (by decide)
  have Zbq:= m.bitC 9 3 (by decide)
  have Zcq:= m.bitC 10 0 (by decide)
  have Zdq:= m.bitC 10 1 (by decide)
  have Zeq:= m.bitC 10 3 (by decide)
  have Zfq:= m.bitC 11 0 (by decide)
  have Zgq:= m.bitC 11 1 (by decide)
  have Zhq:= m.bitC 11 2 (by decide)
  have Ziq:= m.bitC 11 3 (by decide)
  have Zjq:= m.bitC 11 4 (by decide)
  have Zkq:= m.bitC 11 5 (by decide)
  have Zlq:= m.bitC 12 0 (by decide)
  have Zmq:= m.bitC 12 1 (by decide)
  have Znq:= m.bitC 12 3 (by decide)
  have Zoq:= m.bitC 15 0 (by decide)
  have Zpq:= m.bitC 15 3 (by decide)
  have Zqq:= m.bitC 16 3 (by decide)
  have Zrq:= m.bitC 17 0 (by decide)
  have Zsq:= m.bitC 17 2 (by decide)
  have Ztq:= m.bitC 18 0 (by decide)
  have Zuq:= m.bitC 18 1 (by decide)
  have Zvq:= m.bitC 18 2 (by decide)
  have Zwq:= m.bitC 18 3 (by decide)
  have Zxq:= m.bitC 19 0 (by decide)
  have Zyq:= m.bitC 19 1 (by decide)
  have Zzq:= m.bitC 19 2 (by decide)
  have ZAq:= m.bitC 19 3 (by decide)
  have ZBq:= m.bitC 19 4 (by decide)
  have ZCq:= m.bitC 19 5 (by decide)
  have ZDq:= m.bitC 20 0 (by decide)
  have ZEq:= m.bitC 20 3 (by decide)
  have ZFq:= m.bitC 21 3 (by decide)
  have ZGq:= m.bitC 23 0 (by decide)
  have ZHq:= m.bitC 23 1 (by decide)
  have ZIq:= m.bitC 23 3 (by decide)
  have ZJq:= m.bitC 25 0 (by decide)
  have ZKq:= m.bitC 25 1 (by decide)
  have ZLq:= m.bitC 25 2 (by decide)
  have ZMq:= m.bitC 25 3 (by decide)
  have ZNq:= m.bitC 25 4 (by decide)
  have ZOq:= m.bitC 25 5 (by decide)
  have ZPq:= m.bitC 26 0 (by decide)
  have ZQq:= m.bitC 26 1 (by decide)
  have ZRq:= m.bitC 26 2 (by decide)
  have ZSq:= m.bitC 26 3 (by decide)
  have ZTq:= m.bitC 26 4 (by decide)
  have ZUq:= m.bitC 26 5 (by decide)
  have ZVq:= m.bitC 27 0 (by decide)
  have ZWq:= m.bitC 28 0 (by decide)
  have ZXq:= m.bitC 28 1 (by decide)
  have ZYq:= m.bitC 28 2 (by decide)
  have ZZq:= m.bitC 28 5 (by decide)
  have Zar:= m.bitC 29 3 (by decide)
  have Zbr:= m.bitC 31 0 (by decide)
  have Zcr:= m.bitC 31 1 (by decide)
  have Zdr:= m.bitC 31 2 (by decide)
  have Zer:= m.bitC 31 3 (by decide)
  have Zfr:= m.bitC 31 4 (by decide)
  have Zgr:= m.bitC 31 5 (by decide)
  have Zhr:= m.bitC 33 0 (by decide)
  have Zir:= m.bitC 33 1 (by decide)
  have Zjr:= m.bitC 33 5 (by decide)
  have Zkr:= m.bitC 34 2 (by decide)
  have Zlr:= m.bitC 34 5 (by decide)
  have Zmr:= m.bitC 35 0 (by decide)
  have Znr:= m.bitC 35 1 (by decide)
  have Zor:= m.bitC 35 2 (by decide)
  have Zpr:= m.bitC 35 3 (by decide)
  have Zqr:= m.bitC 35 4 (by decide)
  have Zrr:= m.bitC 35 5 (by decide)
  have Zsr:= m.bitC 37 1 (by decide)
  have Ztr:= m.bitC 37 3 (by decide)
  have Zur:= m.bitC 39 1 (by decide)
  have Zvr:= m.bitC 41 0 (by decide)
  have Zwr:= m.bitC 41 1 (by decide)
  have Zxr:= m.bitC 41 2 (by decide)
  have Zyr:= m.bitC 41 3 (by decide)
  have Zzr:= m.bitC 41 4 (by decide)
  have ZAr:= m.bitC 41 5 (by decide)
  have ZBr:= m.bitC 42 0 (by decide)
  have ZCr:= m.bitC 42 1 (by decide)
  have ZDr:= m.bitC 42 2 (by decide)
  have ZEr:= m.bitC 42 3 (by decide)
  have ZFr:= m.bitC 42 4 (by decide)
  have ZGr:= m.bitC 42 5 (by decide)
  have ZHr:= m.bitC 44 0 (by decide)
  have ZIr:= m.bitC 44 1 (by decide)
  have ZJr:= m.bitC 44 2 (by decide)
  have ZKr:= m.bitC 44 4 (by decide)
  have ZLr:= m.bitC 47 0 (by decide)
  have ZMr:= m.bitC 47 1 (by decide)
  have ZNr:= m.bitC 47 2 (by decide)
  have ZOr:= m.bitC 47 3 (by decide)
  have ZPr:= m.bitC 47 4 (by decide)
  have ZQr:= m.bitC 47 5 (by decide)
  have ZRr:= m.bitC 49 0 (by decide)
  have ZSr:= m.bitC 49 1 (by decide)
  have ZTr:= m.bitC 49 2 (by decide)
  have ZUr:= m.bitC 49 3 (by decide)
  have ZVr:= m.bitC 49 4 (by decide)
  have ZWr:= m.bitC 49 5 (by decide)
  have ZXr:= m.bitC 52 1 (by decide)
  have ZYr:= m.bitC 52 3 (by decide)
  have ZZr:= m.bitC 54 4 (by decide)
  have Zas:= m.bitC 55 1 (by decide)
  have Zbs:= m.bitC 55 2 (by decide)
  have Zcs:= m.bitC 55 3 (by decide)
  have Zds:= m.bitC 55 4 (by decide)
  have Zes:= m.bitC 55 5 (by decide)
  have Zfs:= m.bitC 56 0 (by decide)
  have Zgs:= m.bitC 56 1 (by decide)
  have Zhs:= m.bitC 56 2 (by decide)
  have Zis:= m.bitC 56 3 (by decide)
  have Zjs:= m.bitC 56 4 (by decide)
  have Zks:= m.bitC 56 5 (by decide)
  have Zls:= m.bitC 61 0 (by decide)
  have Zms:= m.bitC 61 1 (by decide)
  have Zns:= m.bitC 61 2 (by decide)
  have Zos:= m.bitC 61 3 (by decide)
  have Zps:= m.bitC 61 4 (by decide)
  have Zqs:= m.bitC 61 5 (by decide)
  have Zrs:= m.pairC 1 0 2 0 (by decide)
  have Zss:= m.pairC 1 0 2 1 (by decide)
  have Zts:= m.pairC 1 1 2 0 (by decide)
  have Zus:= m.pairC 1 1 2 1 (by decide)
  have Zvs:= m.pairC 1 0 7 0 (by decide)
  have Zws:= m.pairC 1 0 7 1 (by decide)
  have Zxs:= m.pairC 1 1 7 0 (by decide)
  have Zys:= m.pairC 1 1 7 1 (by decide)
  have Zzs:= m.pairC 1 0 11 0 (by decide)
  have ZAs:= m.pairC 1 1 11 0 (by decide)
  have ZBs:= m.pairC 1 0 19 0 (by decide)
  have ZCs:= m.pairC 1 1 19 0 (by decide)
  have ZDs:= m.pairC 1 0 25 0 (by decide)
  have ZEs:= m.pairC 1 1 25 0 (by decide)
  have ZFs:= m.pairC 1 0 26 0 (by decide)
  have ZGs:= m.pairC 1 1 26 0 (by decide)
  have ZHs:= m.pairC 1 0 28 0 (by decide)
  have ZIs:= m.pairC 1 1 28 0 (by decide)
  have ZJs:= m.pairC 1 0 31 0 (by decide)
  have ZKs:= m.pairC 1 1 31 0 (by decide)
  have ZLs:= m.pairC 1 0 35 0 (by decide)
  have ZMs:= m.pairC 1 1 35 0 (by decide)
  have ZNs:= m.pairC 1 0 41 0 (by decide)
  have ZOs:= m.pairC 1 1 41 0 (by decide)
  have ZPs:= m.pairC 1 0 42 0 (by decide)
  have ZQs:= m.pairC 1 1 42 0 (by decide)
  have ZRs:= m.pairC 1 0 44 0 (by decide)
  have ZSs:= m.pairC 1 1 44 0 (by decide)
  have ZTs:= m.pairC 1 0 47 0 (by decide)
  have ZUs:= m.pairC 1 1 47 0 (by decide)
  have ZVs:= m.pairC 1 0 49 0 (by decide)
  have ZWs:= m.pairC 1 1 49 0 (by decide)
  have ZXs:= m.pairC 1 0 55 0 (by decide)
  have ZYs:= m.pairC 1 1 55 0 (by decide)
  have ZZs:= m.pairC 2 0 7 1 (by decide)
  have Zat:= m.pairC 2 1 7 0 (by decide)
  have Zbt:= m.pairC 2 1 7 1 (by decide)
  have Zct:= m.pairC 2 0 11 0 (by decide)
  have Zdt:= m.pairC 2 1 11 0 (by decide)
  have Zet:= m.pairC 2 0 19 0 (by decide)
  have Zft:= m.pairC 2 1 19 0 (by decide)
  have Zgt:= m.pairC 2 0 25 0 (by decide)
  have Zht:= m.pairC 2 1 25 0 (by decide)
  have Zit:= m.pairC 2 0 26 0 (by decide)
  have Zjt:= m.pairC 2 1 26 0 (by decide)
  have Zkt:= m.pairC 2 0 28 0 (by decide)
  have Zlt:= m.pairC 2 1 28 0 (by decide)
  have Zmt:= m.pairC 2 0 31 0 (by decide)
  have Znt:= m.pairC 2 1 31 0 (by decide)
  have Zot:= m.pairC 2 0 35 0 (by decide)
  have Zpt:= m.pairC 2 1 35 0 (by decide)
  have Zqt:= m.pairC 2 1 41 0 (by decide)
  have Zrt:= m.pairC 2 0 42 0 (by decide)
  have Zst:= m.pairC 2 1 42 0 (by decide)
  have Ztt:= m.pairC 2 0 44 0 (by decide)
  have Zut:= m.pairC 2 1 44 0 (by decide)
  have Zvt:= m.pairC 2 0 47 0 (by decide)
  have Zwt:= m.pairC 2 1 47 0 (by decide)
  have Zxt:= m.pairC 2 0 49 0 (by decide)
  have Zyt:= m.pairC 2 1 49 0 (by decide)
  have Zzt:= m.pairC 2 0 55 0 (by decide)
  have ZAt:= m.pairC 2 1 55 0 (by decide)
  have ZBt:= m.pairC 7 0 11 0 (by decide)
  have ZCt:= m.pairC 7 1 11 0 (by decide)
  have ZDt:= m.pairC 7 0 19 0 (by decide)
  have ZEt:= m.pairC 7 1 19 0 (by decide)
  have ZFt:= m.pairC 7 0 25 0 (by decide)
  have ZGt:= m.pairC 7 1 25 0 (by decide)
  have ZHt:= m.pairC 7 0 26 0 (by decide)
  have ZIt:= m.pairC 7 1 26 0 (by decide)
  have ZJt:= m.pairC 7 0 28 0 (by decide)
  have ZKt:= m.pairC 7 1 28 0 (by decide)
  have ZLt:= m.pairC 7 0 31 0 (by decide)
  have ZMt:= m.pairC 7 1 31 0 (by decide)
  have ZNt:= m.pairC 7 0 35 0 (by decide)
  have ZOt:= m.pairC 7 1 35 0 (by decide)
  have ZPt:= m.pairC 7 1 41 0 (by decide)
  have ZQt:= m.pairC 7 0 42 0 (by decide)
  have ZRt:= m.pairC 7 1 42 0 (by decide)
  have ZSt:= m.pairC 7 0 44 0 (by decide)
  have ZTt:= m.pairC 7 1 44 0 (by decide)
  have ZUt:= m.pairC 7 0 47 0 (by decide)
  have ZVt:= m.pairC 7 1 47 0 (by decide)
  have ZWt:= m.pairC 7 0 49 0 (by decide)
  have ZXt:= m.pairC 7 1 49 0 (by decide)
  have ZYt:= m.pairC 7 0 55 0 (by decide)
  have ZZt:= m.pairC 7 1 55 0 (by decide)
  have Zau:= m.pairC 11 0 19 0 (by decide)
  have Zbu:= m.pairC 11 0 25 0 (by decide)
  have Zcu:= m.pairC 11 0 26 0 (by decide)
  have Zdu:= m.pairC 11 0 28 0 (by decide)
  have Zeu:= m.pairC 11 0 31 0 (by decide)
  have Zfu:= m.pairC 11 0 35 0 (by decide)
  have Zgu:= m.pairC 11 0 41 0 (by decide)
  have Zhu:= m.pairC 11 0 42 0 (by decide)
  have Ziu:= m.pairC 11 0 44 0 (by decide)
  have Zju:= m.pairC 11 0 47 0 (by decide)
  have Zku:= m.pairC 11 0 49 0 (by decide)
  have Zlu:= m.pairC 11 0 55 0 (by decide)
  have Zmu:= m.pairC 19 0 25 0 (by decide)
  have Znu:= m.pairC 19 0 26 0 (by decide)
  have Zou:= m.pairC 19 0 28 0 (by decide)
  have Zpu:= m.pairC 19 0 31 0 (by decide)
  have Zqu:= m.pairC 19 0 35 0 (by decide)
  have Zru:= m.pairC 19 0 41 0 (by decide)
  have Zsu:= m.pairC 19 0 42 0 (by decide)
  have Ztu:= m.pairC 19 0 44 0 (by decide)
  have Zuu:= m.pairC 19 0 47 0 (by decide)
  have Zvu:= m.pairC 19 0 49 0 (by decide)
  have Zwu:= m.pairC 19 0 55 0 (by decide)
  have Zxu:= m.pairC 25 0 26 0 (by decide)
  have Zyu:= m.pairC 25 0 28 0 (by decide)
  have Zzu:= m.pairC 25 0 31 0 (by decide)
  have ZAu:= m.pairC 25 0 35 0 (by decide)
  have ZBu:= m.pairC 25 0 41 0 (by decide)
  have ZCu:= m.pairC 25 0 42 0 (by decide)
  have ZDu:= m.pairC 25 0 44 0 (by decide)
  have ZEu:= m.pairC 25 0 47 0 (by decide)
  have ZFu:= m.pairC 25 0 49 0 (by decide)
  have ZGu:= m.pairC 25 0 55 0 (by decide)
  have ZHu:= m.pairC 26 0 28 0 (by decide)
  have ZIu:= m.pairC 26 0 31 0 (by decide)
  have ZJu:= m.pairC 26 0 35 0 (by decide)
  have ZKu:= m.pairC 26 0 41 0 (by decide)
  have ZLu:= m.pairC 26 0 42 0 (by decide)
  have ZMu:= m.pairC 26 0 44 0 (by decide)
  have ZNu:= m.pairC 26 0 47 0 (by decide)
  have ZOu:= m.pairC 26 0 49 0 (by decide)
  have ZPu:= m.pairC 26 0 55 0 (by decide)
  have ZQu:= m.pairC 28 0 31 0 (by decide)
  have ZRu:= m.pairC 28 0 35 0 (by decide)
  have ZSu:= m.pairC 28 0 41 0 (by decide)
  have ZTu:= m.pairC 28 0 42 0 (by decide)
  have ZUu:= m.pairC 28 0 44 0 (by decide)
  have ZVu:= m.pairC 28 0 47 0 (by decide)
  have ZWu:= m.pairC 28 0 49 0 (by decide)
  have ZXu:= m.pairC 28 0 55 0 (by decide)
  have ZYu:= m.pairC 31 0 35 0 (by decide)
  have ZZu:= m.pairC 31 0 41 0 (by decide)
  have Zav:= m.pairC 31 0 42 0 (by decide)
  have Zbv:= m.pairC 31 0 44 0 (by decide)
  have Zcv:= m.pairC 31 0 47 0 (by decide)
  have Zdv:= m.pairC 31 0 49 0 (by decide)
  have Zev:= m.pairC 31 0 55 0 (by decide)
  have Zfv:= m.pairC 35 0 41 0 (by decide)
  have Zgv:= m.pairC 35 0 42 0 (by decide)
  have Zhv:= m.pairC 35 0 44 0 (by decide)
  have Ziv:= m.pairC 35 0 47 0 (by decide)
  have Zjv:= m.pairC 35 0 49 0 (by decide)
  have Zkv:= m.pairC 35 0 55 0 (by decide)
  have Zlv:= m.pairC 41 0 42 0 (by decide)
  have Zmv:= m.pairC 41 0 44 0 (by decide)
  have Znv:= m.pairC 41 0 47 0 (by decide)
  have Zov:= m.pairC 41 0 49 0 (by decide)
  have Zpv:= m.pairC 41 0 55 0 (by decide)
  have Zqv:= m.pairC 42 0 44 0 (by decide)
  have Zrv:= m.pairC 42 0 47 0 (by decide)
  have Zsv:= m.pairC 42 0 49 0 (by decide)
  have Ztv:= m.pairC 42 0 55 0 (by decide)
  have Zuv:= m.pairC 44 0 47 0 (by decide)
  have Zvv:= m.pairC 44 0 49 0 (by decide)
  have Zwv:= m.pairC 44 0 55 0 (by decide)
  have Zxv:= m.pairC 47 0 49 0 (by decide)
  have Zyv:= m.pairC 47 0 55 0 (by decide)
  have Zzv:= m.pairC 49 0 55 0 (by decide)
  intro h109 h124 h52 h53 h55 h58 h62 h64 h93 h115 h120 h127
  have u109:= negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u124:= posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u52:= negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53:= posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u55:= posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u58:= negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62:= posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64:= negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93:= negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u115:= posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120:= negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127:= posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1:= Zaa
  have u65:= Zba
  have u6:= Zca
  have u70:= Zda
  have u7:= Zea
  have u71:= Zfa
  have u51:= (R u115 Zga 115)
  have u117:= (R u53 Zha 53)
  have u119:= (R u55 Zia 55)
  have u57:= Zja
  have u121:= Zka
  have u123:= (R u127 (R u121 (R u124 Zla 124) 121) 127)
  have u60:= (R u124 Zma 124)
  have u61:= (R u53 (R u57 (R u62 Zna 62) 57) 53)
  have u126:= (R u62 Zoa 62)
  have u63:= (R u127 Zpa 127)
  have u5:= Zqa
  have u69:= Zra
  have Taa:= R u1 Zsa 1
  have Tba:= R u1 Zta 1
  have Tca:= R u1 Zua 1
  have Tea:= R (R u1 Zwa 1) u5 5
  have Tfa:= R u65 Zxa 65
  have Tga:= R u65 Zya 65
  have Tha:= R u65 Zza 65
  have Tla:= R u65 ZDa 65
  have Tma:= R u65 ZEa 65
  have Tna:= R u65 ZFa 65
  have Toa:= R (R u65 ZGa 65) u69 69
  have Tqa:= R u6 (R u1 ZIa 1) 6
  have Tra:= R u6 (R u1 ZJa 1) 6
  have Tsa:= R u6 (R u1 ZKa 1) 6
  have Tta:= R u6 (R u1 ZLa 1) 6
  have Tua:= R u70 (R u65 ZMa 65) 70
  have Tva:= R u70 (R u65 ZNa 65) 70
  have Twa:= R u70 (R u65 ZOa 65) 70
  have Txa:= R u70 (R u65 ZPa 65) 70
  have TAa:= R u7 (R u1 ZSa 1) 7
  have TBa:= R u7 (R u1 ZTa 1) 7
  have TCa:= R u7 (R u1 ZUa 1) 7
  have TDa:= R u71 (R u65 ZVa 65) 71
  have TEa:= R u71 (R u65 ZWa 65) 71
  have TFa:= R u71 (R u65 ZXa 65) 71
  have TGa:= R u71 (R u65 ZYa 65) 71
  have TMa:= R u6 Zeb 6
  have TNa:= R u6 Zfb 6
  have TOa:= R (R u6 Zgb 6) u5 5
  have TPa:= R u70 Zhb 70
  have TQa:= R u70 Zib 70
  have TRa:= R u70 Zjb 70
  have TSa:= R u70 Zkb 70
  have TTa:= R u70 Zlb 70
  have TUa:= R u70 Zmb 70
  have TVa:= R u70 Znb 70
  have TWa:= R u70 Zob 70
  have TXa:= R u70 Zpb 70
  have TZa:= R (R u7 Zrb 7) u5 5
  have Tab:= R u71 Zsb 71
  have Tbb:= R u71 Ztb 71
  have Tcb:= R u71 Zub 71
  have Tgb:= R u71 Zyb 71
  have Thb:= R u71 Zzb 71
  have Tib:= R u71 ZAb 71
  have Tjb:= R (R u71 ZBb 71) u69 69
  have Tlb:= R u6 (R u7 ZDb 7) 6
  have Tmb:= R u6 (R u7 ZEb 7) 6
  have Tnb:= R u6 (R u7 ZFb 7) 6
  have Tob:= R u70 (R u71 ZGb 71) 70
  have Tpb:= R u70 (R u71 ZHb 71) 70
  have Tqb:= R u70 (R u71 ZIb 71) 70
  have Trb:= R u70 (R u71 ZJb 71) 70
  have Tub:= R u1 ZMb 1
  have Tvb:= R u1 ZNb 1
  have Tyb:= R u65 ZQb 65
  have TAb:= R u65 ZSb 65
  have TMc:= R Zed u5 5
  have TNc:= R Zfd u5 5
  have TQc:= R u6 Zid 6
  have TTc:= R u6 Zld 6
  have TXc:= R u70 Zpd 70
  have TYc:= R u70 Zqd 70
  have TZc:= R u70 Zrd 70
  have Tad:= R u70 Zsd 70
  have Ted:= R u7 Zwd 7
  have Tfd:= R u7 Zxd 7
  have Tgd:= R u7 Zyd 7
  have Tid:= R u7 ZAd 7
  have Tjd:= R u71 ZBd 71
  have Tkd:= R u71 ZCd 71
  have Tld:= R u71 ZDd 71
  have Tmd:= R u71 ZEd 71
  have Tnd:= R u71 ZFd 71
  have Tod:= R u71 ZGd 71
  have TEd:= R u1 ZWd 1
  have TId:= R u65 Zae 65
  have TLd:= R u65 Zde 65
  have Tie:= R ZAe u51 51
  have Tke:= R u115 ZCe 115
  have Tme:= R u115 ZEe 115
  have Tne:= R u115 ZFe 115
  have Toe:= R u115 ZGe 115
  have Tpe:= R u115 ZHe 115
  have Tqe:= R u115 ZIe 115
  have Tze:= R ZRe u52 52
  have TAe:= R ZSe u52 52
  have TBe:= R ZTe u52 52
  have TCe:= R ZUe u52 52
  have TKe:= R u53 Zcf 53
  have TMe:= R u53 Zef 53
  have TNe:= R Zff u5 5
  have TQe:= R u6 Zif 6
  have TSe:= R u6 Zkf 6
  have TTe:= R u6 Zlf 6
  have TVe:= R u70 Znf 70
  have TXe:= R u70 Zpf 70
  have TYe:= R u70 Zqf 70
  have Tcf:= R u7 Zuf 7
  have Tef:= R u55 (R u7 Zwf 7) 55
  have Tff:= R u7 Zxf 7
  have Tgf:= R u55 (R u7 Zyf 7) 55
  have Thf:= R u7 Zzf 7
  have Tjf:= R u55 (R u7 ZBf 7) 55
  have Tmf:= R u71 ZEf 71
  have Tzf:= R u57 ZRf 57
  have TAf:= R u57 ZSf 57
  have TBf:= R u57 ZTf 57
  have TCf:= R u57 ZUf 57
  have TDf:= R u57 ZVf 57
  have TEf:= R u57 ZWf 57
  have TFf:= R u57 ZXf 57
  have TGf:= R u121 ZYf 121
  have THf:= R u121 ZZf 121
  have TIf:= R u121 Zag 121
  have TJf:= R u121 Zbg 121
  have TKf:= R u121 Zcg 121
  have TLf:= R Zdg u93 93
  have TPf:= R Zhg u58 58
  have TQf:= R Zig u58 58
  have TRf:= R Zjg u58 58
  have TSf:= R Zkg u58 58
  have TTf:= R Zlg u58 58
  have Ttg:= R ZLg u123 123
  have Tug:= R ZMg u123 123
  have Tvg:= R ZNg u123 123
  have Twg:= R ZOg u123 123
  have Txg:= R ZPg u123 123
  have TNg:= R u124 Zfh 124
  have TOg:= R u124 Zgh 124
  have TPg:= R u124 Zhh 124
  have TQg:= R u124 Zih 124
  have TRg:= R u124 Zjh 124
  have TSg:= R u124 Zkh 124
  have TTg:= R u124 Zlh 124
  have TUg:= R u124 Zmh 124
  have TVg:= R u124 Znh 124
  have TWg:= R u124 Zoh 124
  have Tch:= R Zuh u61 61
  have Tdh:= R Zvh u61 61
  have Tih:= R u62 ZAh 62
  have Tlh:= R u62 ZDh 62
  have Tmh:= R u62 ZEh 62
  have Tnh:= R u62 ZFh 62
  have Tqh:= R u62 ZIh 62
  have Trh:= R u62 ZJh 62
  have Tsh:= R u62 ZKh 62
  have Tzh:= R (R ZRh u93 93) u126 126
  have TAh:= R (R ZSh u93 93) u126 126
  have TJh:= R u127 Zbi 127
  have TKh:= R u127 Zci 127
  have TLh:= R u127 Zdi 127
  have TMh:= R u127 Zei 127
  have TNh:= R u127 Zfi 127
  have TTh:= R Zli u64 64
  have TUh:= R Zmi u64 64
  have TVh:= R Zni u64 64
  have TWh:= R Zoi u64 64
  have TXh:= R Zpi u64 64
  have Tni:= R u1 ZFi 1
  have Tqi:= R u65 ZIi 65
  have Tsi:= R u65 ZKi 65
  have TRi:= R Zjj u51 51
  have TTi:= R u115 Zlj 115
  have TUi:= R u115 Zmj 115
  have TVi:= R u115 Znj 115
  have TYi:= R u115 Zqj 115
  have TZi:= R u115 Zrj 115
  have Tij:= R ZAj u52 52
  have Tkj:= R ZCj u52 52
  have Tlj:= R ZDj u52 52
  have Tmj:= R ZEj u52 52
  have Tvj:= R u53 ZNj 53
  have Twj:= R u53 ZOj 53
  have Txj:= R u53 ZPj 53
  have Tyj:= R (R (R ZQj u109 109) u117 117) u69 69
  have TAj:= R u6 ZSj 6
  have TBj:= R u6 ZTj 6
  have TFj:= R u70 ZXj 70
  have THj:= R u70 ZZj 70
  have TIj:= R u70 Zak 70
  have TJj:= R u70 Zbk 70
  have TKj:= R u70 Zck 70
  have TLj:= R u70 Zdk 70
  have TMj:= R u70 Zek 70
  have TNj:= R u70 Zfk 70
  have TQj:= R u7 (R u55 Zik 55) 7
  have TSj:= R u7 Zkk 7
  have TTj:= R u7 (R u55 Zlk 55) 7
  have TUj:= R u7 (R u55 Zmk 55) 7
  have TVj:= R u71 Znk 71
  have TWj:= R u71 Zok 71
  have TXj:= R u71 Zpk 71
  have TYj:= R u71 Zqk 71
  have Tjk:= R ZBk u120 120
  have Tmk:= R u57 ZEk 57
  have Tnk:= R u57 ZFk 57
  have Tqk:= R u57 ZIk 57
  have Trk:= R u57 ZJk 57
  have Tsk:= R u57 ZKk 57
  have Ttk:= R u121 ZLk 121
  have Tuk:= R u121 ZMk 121
  have Tvk:= R u121 ZNk 121
  have Twk:= R u121 ZOk 121
  have Txk:= R u121 ZPk 121
  have Tzk:= R ZRk u58 58
  have TBk:= R ZTk u58 58
  have TCk:= R ZUk u58 58
  have TEk:= R ZWk u58 58
  have Tcl:= R Zul u123 123
  have Tdl:= R Zvl u123 123
  have Tel:= R Zwl u123 123
  have Tfl:= R Zxl u123 123
  have Tgl:= R Zyl u123 123
  have Tul:= R u124 ZMl 124
  have Twl:= R u124 ZOl 124
  have Tyl:= R u124 ZQl 124
  have TAl:= R u124 ZSl 124
  have TBl:= R u124 ZTl 124
  have TDl:= R u124 ZVl 124
  have TEl:= R u124 ZWl 124
  have TFl:= R u124 ZXl 124
  have TGl:= R u124 ZYl 124
  have THl:= R u124 ZZl 124
  have TMl:= R Zem u61 61
  have TNl:= R Zfm u61 61
  have TOl:= R Zgm u61 61
  have TUl:= R u62 Zmm 62
  have TXl:= R u62 Zpm 62
  have TYl:= R u62 Zqm 62
  have TZl:= R u62 Zrm 62
  have Tam:= R u62 Zsm 62
  have Tcm:= R u62 Zum 62
  have Tdm:= R u62 Zvm 62
  have Tem:= R u62 Zwm 62
  have Thm:= R (R Zzm u109 109) u126 126
  have Tim:= R (R ZAm u109 109) u126 126
  have Tsm:= R u127 ZKm 127
  have Ttm:= R u127 ZLm 127
  have Tum:= R u127 ZMm 127
  have Tvm:= R u127 ZNm 127
  have Twm:= R u127 ZOm 127
  have Txm:= R ZPm u109 109
  have TBm:= R ZTm u64 64
  have TCm:= R ZUm u64 64
  have TEm:= R ZWm u64 64
  have TFm:= R ZXm u64 64
  have TRm:= R u57 (R u53 Zjn 53) 57
  have TSm:= R u57 Zkn 57
  have TTm:= R u57 Zln 57
  have TUm:= R u57 (R u53 Zmn 53) 57
  have TVm:= R u57 (R u53 Znn 53) 57
  have TWm:= R u121 (R u115 Zon 115) 121
  have TYm:= R u121 (R u115 Zqn 115) 121
  have TZm:= R u121 (R u115 Zrn 115) 121
  have Tdn:= R (R Zvn u52 52) u58 58
  have Ten:= R (R Zwn u52 52) u58 58
  have Tgn:= R (R Zyn u52 52) u58 58
  have Thn:= R (R Zzn u52 52) u58 58
  have Trn:= R u115 ZJn 115
  have Tsn:= R (R (R u115 ZKn 115) u119 119) u123 123
  have Ttn:= R (R (R u115 ZLn 115) u119 119) u123 123
  have Tun:= R (R u115 ZMn 115) u119 119
  have Tvn:= R (R (R u115 ZNn 115) u119 119) u123 123
  have Twn:= R (R (R u115 ZOn 115) u119 119) u123 123
  have Txn:= R u124 (R u115 ZPn 115) 124
  have Tyn:= R u115 ZQn 115
  have Tzn:= R u115 ZRn 115
  have TAn:= R u124 (R u115 ZSn 115) 124
  have TBn:= R u124 (R u115 ZTn 115) 124
  have TCn:= R u115 ZUn 115
  have TFn:= R u55 (R u53 ZXn 53) 55
  have TIn:= R u55 (R u53 Zao 53) 55
  have TKn:= R u55 (R u53 Zco 53) 55
  have TLn:= R (R u53 Zdo 53) u61 61
  have TNn:= R u53 Zfo 53
  have TOn:= R u62 (R u53 Zgo 53) 62
  have TPn:= R u53 Zho 53
  have TQn:= R u53 Zio 53
  have TRn:= R u62 (R u53 Zjo 53) 62
  have TSn:= R u53 Zko 53
  have TTn:= R u53 Zlo 53
  have TUn:= R (R (R Zmo u117 117) u120 120) u126 126
  have TVn:= R u53 (R u55 Zno 55) 53
  have TWn:= R u53 (R u55 Zoo 55) 53
  have TYn:= R u55 Zqo 55
  have Tbo:= R (R Zto u52 52) u64 64
  have Tco:= R u57 Zuo 57
  have Tdo:= R u57 Zvo 57
  have Teo:= R u57 Zwo 57
  have Tfo:= R u57 Zxo 57
  have Tgo:= R u57 Zyo 57
  have Tho:= R u57 Zzo 57
  have Tio:= R (R (R u57 ZAo 57) u58 58) u61 61
  have Tjo:= R u121 ZBo 121
  have Tko:= R u121 ZCo 121
  have Tlo:= R u121 ZDo 121
  have Tmo:= R u121 ZEo 121
  have Tno:= R u121 ZFo 121
  have Too:= R u121 ZGo 121
  have Tpo:= R u121 ZHo 121
  have Tqo:= R u121 ZIo 121
  have Tro:= R u121 ZJo 121
  have Tso:= R u121 ZKo 121
  have Tto:= R (R u121 ZLo 121) u123 123
  have Tuo:= R u124 (R u121 ZMo 121) 124
  have Tvo:= R u124 (R u121 ZNo 121) 124
  have Two:= R u124 (R u121 ZOo 121) 124
  have Txo:= R u121 ZPo 121
  have Tyo:= R u121 ZQo 121
  have Tzo:= R u121 ZRo 121
  have TAo:= R u57 ZSo 57
  have TBo:= R u124 ZTo 124
  have TCo:= R u124 ZUo 124
  have TDo:= R u124 ZVo 124
  have TEo:= R u124 ZWo 124
  have TGo:= R u124 ZYo 124
  have THo:= R u124 ZZo 124
  have TIo:= R u124 Zap 124
  have TJo:= R u124 Zbp 124
  have TKo:= R (R u124 Zcp 124) u123 123
  have TLo:= R (R u124 Zdp 124) u123 123
  have TMo:= R (R u124 Zep 124) u123 123
  have TNo:= R (R u124 Zfp 124) u123 123
  have TOo:= R (R u124 Zgp 124) u123 123
  have TQo:= R (R (R (R u62 Zip 62) u61 61) u64 64) u58 58
  have TRo:= R (R (R (R u62 Zjp 62) u61 61) u64 64) u58 58
  have TSo:= R (R (R (R u62 Zkp 62) u61 61) u64 64) u58 58
  have TTo:= R (R (R u62 Zlp 62) u61 61) u64 64
  have TUo:= R u127 Zmp 127
  have TVo:= R u127 Znp 127
  have TWo:= R u127 Zop 127
  have TXo:= R (R (R u127 Zpp 127) u123 123) u119 119
  have TYo:= R (R (R u127 Zqp 127) u123 123) u119 119
  have TZo:= R (R u127 Zrp 127) u123 123
  have Tap:= R (R (R u127 Zsp 127) u123 123) u119 119
  have Tbp:= R (R (R u127 Ztp 127) u123 123) u119 119
  have Tcp:= R u124 (R u127 Zup 127) 124
  have Tdp:= R u124 (R u127 Zvp 127) 124
  have Tep:= R u127 Zwp 127
  have Tps:= R ZHs u93 93
  have Tqs:= R ZIs u93 93
  have Tzs:= R ZRs u109 109
  have TAs:= R ZSs u109 109
  have TFs:= R ZXs u120 120
  have TGs:= R ZYs u120 120
  have TSs:= R Zkt u93 93
  have Tbt:= R Ztt u109 109
  have Tht:= R Zzt u120 120
  have Trt:= R ZJt u93 93
  have Tst:= R ZKt u93 93
  have TAt:= R ZSt u109 109
  have TBt:= R ZTt u109 109
  have TGt:= R ZYt u120 120
  have THt:= R ZZt u120 120
  have TLt:= R Zdu u93 93
  have TQt:= R Ziu u109 109
  have TTt:= R Zlu u120 120
  have TWt:= R Zou u93 93
  have Tbu:= R Ztu u109 109
  have Teu:= R Zwu u120 120
  have Tgu:= R Zyu u93 93
  have Tlu:= R ZDu u109 109
  have Tou:= R ZGu u120 120
  have Tpu:= R ZHu u93 93
  have Tuu:= R ZMu u109 109
  have Txu:= R ZPu u120 120
  have Tyu:= R ZQu u93 93
  have Tzu:= R ZRu u93 93
  have TAu:= R ZSu u93 93
  have TBu:= R ZTu u93 93
  have TCu:= R (R ZUu u93 93) u109 109
  have TDu:= R ZVu u93 93
  have TEu:= R ZWu u93 93
  have TFu:= R (R ZXu u93 93) u120 120
  have TJu:= R Zbv u109 109
  have TMu:= R Zev u120 120
  have TPu:= R Zhv u109 109
  have TSu:= R Zkv u120 120
  have TUu:= R Zmv u109 109
  have TXu:= R Zpv u120 120
  have TYu:= R Zqv u109 109
  have Tbv:= R Ztv u120 120
  have Tcv:= R Zuv u109 109
  have Tdv:= R Zvv u109 109
  have Tev:= R (R Zwv u109 109) u120 120
  have Tgv:= R Zyv u120 120
  have Thv:= R Zzv u120 120
  have Tjv:= R Tsn TVi 99
  have Tkv:= R Tel ZBc 75
  have Tnv:= R (R Toa Txk 73) Twk 97
  have Tov:= R Tvg Tne 83
  have Tpv:= R Zns ZIp 210
  have Tqv:= R TQo Tpv 190
  have Trv:= R TZa ZUp 135
  have Ttv:= R Tcl TVi 99
  have Tuv:= R TRo Tqh 30
  have Tvv:= R Tuv TNn 54
  have Twv:= R (R Tun Tne 83) Tro 113
  have Txv:= R ZPq ZMp 205
  have Tyv:= R ZNp Zyp 194
  have TAv:= R TOa (R Zxp Tyv 193) 134
  have TBv:= R Tea TAv 129
  have TDv:= R ZOp ZAp 195
  have TEv:= R TOa TDv 134
  have TLv:= R ZCg Zsc 11
  have TMv:= R ZUr ZJp 211
  have TXv:= R (R Tdl Tul 108) Ttk 105
  have Taw:= R (R TMo TGl 108) Tcp 128
  have Tbw:= R Tgn ZUi 34
  have Tdw:= R (R TPf Tlh 30) TAf 25
  have Tlw:= R (R (R (R (R TMc (R TNe (R Znq (R ZEq ZDp 199) 200) 149) 141) Taa 9) Tba 17) TMa 14) TNa 22
  have Tqw:= R (R (R (R Tun (R Tel Tqo 105) 113) Tyl 108) TAn 116) TVi 99
  have Tvw:= R (R (R ZNf TVn 56) Zvs 8) TNa 22
  have Tww:= R TFs ZKf 56
  have TAw:= R (R Tvg TNg 92) TGf 89
  have TJw:= R (R (R (R Zlq (R Zmq (R (R (R (R TZa (R (R Tvw Tww 32) ZGq 152) 39) ZUp 135) ZAp 196) Zyp 194) 195) 193) Zrs 3) Zvs 8) Tff 23
  have TKw:= R TBm TUl 46
  have Tcx:= R (R (R Tkj (R Tmj (R u7 Zhk 7) 40) 35) Tqa 4) Tta 34
  have Tnx:= R ZRd (R ZNf (R (R TKw (R (R (R (R (R (R (R ZNs ZSk 42) TXv 106) Zdm 41) ZRm 46) ZBm 111) Tra 10) Tta 34) 47) Zyk 40) 56) 48
  have Try:= R Ttn TWm 113
  have Tdz:= R (R ZDs TAw 90) Zgg 26
  have Txz:= R ZVp (R Zkr ZCp 197) 198
  have TOz:= R ZPs (R (R (R (R (R (R (R TCe (R ZBq (R (R (R (R ZLs (R (R Tkj (R TZa (R TRi Txz 163) 135) 35) Tcx 39) 36) Tqw 100) Zqr 164) ZKp 213) 214) 148) Zrs 3) Tca 33) Tqa 4) Tsa 18) Tta 34) Zvs 8) 107
  have TnA:= R (R (R (R Tlw (R (R (R (R (R (R (R ZFs (R (R (R (R TCe (R Zyq (R (R Tdz ZKq 154) ZHp 207) 208) 148) Tqa 4) Tra 10) Tsa 18) 91) (R (R (R (R (R TOz Zsc 43) Zoc 75) ZKc 28) ZLc 44) Zve 83) 27) Zoc 75) ZKc 28) Zve 83) Zth 25) Zsh 30) 29) Tff 23) Tgd 15) (R (R (R Tlw (R (R (R (R (R (R (R (R (R TNc (R (R (R ZPs (R (R ZFs (R (R (R (R (R (R (R (R Tie (R Zvq (R (R (R TZa (R (R (R ZDs (R Zgg (R ZJq (R ZKq (R ZMq (R (R (R (R (R (R (R (R (R ZLs Tcx 36) (R (R (R (R (R Zil (R (R Tun (R Tio Zin 49) 113) Zfj 99) 35) (R (R (R ZVs Try 114) Tgn 50) Tco 49) 59) TAn 116) Tsa 18) Tta 34) 100) ZUr 178) Znr 164) Zfs 185) ZBr 171) ZJp 211) ZHp 208) ZMp 205) 212) 207) 206) 154) 26) TAw 90) ZHm 47) 39) ZVp 135) ZCp 198) 197) 147) Zrs 3) Tba 17) Tra 10) Tsa 18) Zvs 8) Zve 83) Tff 23) 91) Tqk 41) 43) (R (R (R (R (R (R Zxc (R Zeq (R (R Tie Zwq 147) ZDp 199) 200) 139) Zfl 43) Zrs 3) Taa 9) Tba 17) Tff 23) 107) (R (R (R (R (R (R TNc (R (R (R (R (R ZPs (R (R (R (R (R (R (R (R (R ZLs (R (R TZa (R ZTp (R ZVp (R (R (R (R (R (R (R Tkj (R Znr (R Zor (R (R (R (R (R Tnx Tww 32) ZNr 176) Zwr 170) ZIp 210) ZHp 207) 209) 208) 164) TRi 35) Zkr 163) ZGq 152) Zoq 144) ZCp 197) Zyp 194) 198) 193) 135) (R (R (R (R (R (R Tvw (R ZIq (R (R (R ZRd (R (R (R Tmj (R Zor (R (R TKw ZNr 176) ZIp 210) 209) 164) ZDm 47) Ztk 40) 48) Zpq 144) ZDp 200) 199) 152) Tww 32) Tqa 4) Tta 34) Zvs 8) TMa 14) 39) 36) Tqw 100) Zrs 3) Tca 33) Tqa 4) Tta 34) Zvs 8) TMa 14) TNa 22) 107) Zsc 43) Zoc 75) ZLc 44) Zve 83) 45) TJw 141) Tff 23) Taa 9) Tgd 15) TMa 14) 27) 45) TJw 141) Taa 9) TMa 14) Zoc 75) ZKc 28) ZLc 44) Zth 25) Zsh 30) 29) Tff 23) Tgd 15) 24
  have ToA:= R Zqr ZKp 213
  have TpA:= R TKo Txn 116
  have TqA:= R ZDs TRf 26
  have TrA:= R TqA TRg 90
  have TgC:= R (R (R ZDs (R (R (R (R (R (R Tdz ZJq 154) Tra 10) Tsa 18) (R (R (R (R (R (R Tch (R (R (R ZJs (R (R ZDi Tdp 128) TOg 92) 96) Zji 32) Zxh 94) 30) ZWq 157) ZId 80) ZFf 88) (R (R (R Twg (R ZJs TOg 96) 92) Zii 32) ZTh 95) 31) ZMp 205) 206) Tlh 30) TAf 25) 26) TAw 90) Zve 83
  have ThC:= R TMo TOg 92
  have TjC:= R (R TRf Tra 10) Tsa 18
  have TkC:= R TjC TAf 25
  have TRC:= R ZWq ZMp 205
  have ToD:= R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R ZFs (R Zxc (R Zdq (R (R (R TMc (R (R ZDs (R TkC (R ZKq (R (R (R TCe TgC 24) Zyq 148) ZHp 208) 207) 154) 26) TAw 90) 29) Zmq 141) ZAp 195) 196) 139) 91) (R ZPs (R (R (R (R (R (R (R (R (R (R TOz (R (R ZLs (R ZPs (R (R (R (R (R (R (R (R (R (R TZa (R ZTp (R ZUp (R ZVp (R (R (R (R (R (R (R (R TMc (R TNc (R (R Tkj (R Zmr (R Znr (R Zor (R (R (R (R (R (R (R Tch (R Tnx Zji 32) 30) ZNr 176) Zwr 170) ZWq 157) ZIp 210) ZHp 207) ZMp 205) 209) 208) 206) 164) TRi 35) 45) 29) Zkr 163) Zmq 141) ZGq 152) Zoq 144) ZCp 197) ZAp 195) Zyp 194) 198) 196) 193) 135) (R Tcx (R Zmr (R Znr (R (R (R (R (R (R Tps Tch 29) (R (R (R (R (R (R (R ZJs (R (R ZDi TrA 92) Tdp 128) 96) Zji 32) Zxh 94) Tra 10) Tsa 18) ZId 80) ZFf 88) 30) ZKq 154) ZWq 157) ZHp 207) ZMp 205) 208) 206) 164) 39) Zrs 3) Taa 9) Tca 33) Tqa 4) Tta 34) Zvs 8) TMa 14) TNa 22) 107) 36) Tqw 100) 24) Zxe 23) Zzg 31) Zyg 25) Zoc 75) Tgd 15) ZKc 28) ZLc 44) Zve 83) TnA 21) 107) 27) Zrs 3) Taa 9) Tqa 4) Tsa 18) TMa 14) Zoc 75) Tgd 15) ZKc 28) Zve 83) TnA 21) (R (R ZFs (R (R TCe (R Zyq (R (R (R Tps (R (R ZDs TkC 26) TAw 90) 29) ZKq 154) ZHp 207) 208) 148) (R ZFs (R (R (R (R Tie (R (R (R Zuq (R (R (R TMc TgC 29) Zmq 141) ZAp 195) 196) Taa 9) TMa 14) 147) Zrs 3) Tba 17) Tcf 23) 91) 24) 91) Zsc 27) 43) Tqa 4) Tsa 18) Zoc 75) Tgd 15) ZKc 28) Zve 83) TnA 21
  have TtD:= R (R Toa TJf 81) TKf 73
  have TvD:= R (R TtD ZHa 66) Zss 67
  have TwD:= R TTf Tqh 30
  have TxD:= R TKo Tcp 128
  have TyD:= R TxD TBl 108
  have TzD:= R TSo TUl 46
  have TCD:= R Tdl Tsm 111
  have TED:= R (R TCD ZKl 108) Ttk 105
  have TFD:= R ZTs TED 112
  have THD:= R ZMq TMv 212
  have TJD:= R (R TNo TSg 92) Two 122
  have TYD:= R (R (R (R (R TRf (R ZKq (R ZMq (R (R (R (R (R Tkj (R Tgn (R (R Tun Zin 113) Zfj 99) 49) 35) ZUr 178) Znr 164) ZJp 211) ZHp 208) 212) 207) 154) Tqa 4) Tra 10) Tsa 18) Tta 34
  have TiE:= R TLo Tdp 128
  have TuE:= R Zwr ZHp 207
  have TaF:= R ZNq ZKp 214
  have TbF:= R Zzr TaF 213
  have TcF:= R TRf TbF 154
  have TfF:= R ZUr (R Zyr ZJp 212) 211
  have TgF:= R TCk TfF 170
  have ThF:= R Zzr ZKp 213
  have THF:= R ZOq ZLp 215
  have TIF:= R ZLs Tkj 36
  have TkG:= R (R (R (R (R (R (R (R (R (R (R (R Zxc (R Zeq (R (R (R Zze u51 51) Zwq 147) ZDp 199) 200) 139) (R ZPs (R (R ZBs (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R ZJs (R (R (R (R ZLs (R Zaf (R (R TFs (R (R ZVs (R (R ZDs (R TJD (R (R (R ZTs (R ZNs (R (R (R Tmj (R TEk (R Znr TuE 208) 170) 164) Tam 46) Zyk 40) 42) 48) Tul 106) Twl 112) 108) 90) TYD 26) 50) (R (R (R (R (R TNo (R TLo (R Tun (R (R (R (R Tjb ZHd 79) Zql 111) TZi 103) Zvi 95) 99) 128) 108) TWm 113) Tuo 122) Zss 67) Zws 72) 114) 56) ZOf 87) 88) 36) Zcb 68) Tqw 100) TUg 92) 96) (R (R ZTs (R (R (R ZLs (R (R ZVs (R (R ZDs TYD 26) TJD 90) 50) Try 114) 36) Tqw 100) Twl 108) 112) ZPd 48) 32) ZHa 66) Tqa 4) Tra 10) Tta 34) Zss 67) Zws 72) ZIc 76) ZId 80) TBn 116) Zyg 25) Zoc 75) Zad 77) ZKc 28) ZLc 44) Zve 83) 84) ToD 20) 107) 27) Zrs 3) Taa 9) Tba 17) Tgd 15) ToD 20) (R (R ZFs (R ZBs (R (R (R (R (R (R Tvg (R ZDs (R Tps (R (R TTf (R ZKq (R (R (R TvD (R (R (R (R Twv (R (R TIF TTi 100) Zfj 35) 99) TBn 116) Tqa 4) Tta 34) 97) Znr 164) ZHp 208) 207) 154) Tlh 30) 29) 26) 89) TAw 90) TPg 92) Tra 10) Tsa 18) Zve 83) 84) 91) Zsc 27) 43) ToD 20) ZLc 44) ZKc 28) Zoc 75
  have TxG:= R Twg TJh 95
  have TBG:= R (R Tug Zch 92) TGf 89
  have TDG:= R TEk Tam 46
  have TKG:= R (R (R TJD (R TLo (R (R (R ZJs (R ZTs ZPd 48) 32) Tdp 96) Twl 112) 128) 108) TSg 92) Two 122
  have TQG:= R (R (R (R TRf (R ZBg (R ZJq Txv 206) 155) 154) Tzf 25) Tra 10) Tsa 18
  have TUG:= R TLo TRg 92
  have TaH:= R (R (R ZBg (R Tps TDf 29) 25) ZPq 155) ZMp 205
  have TdH:= R TNo Txn 116
  have TMH:= R (R (R (R (R (R ZDs (R TRf (R ZNq (R (R (R (R ZNs (R (R (R (R TNo (R ZTs (R (R ZJs ZPd 32) TUg 96) 48) 92) TED 112) Tul 108) Tvo 122) 106) TCk 42) Zzr 170) ZKp 213) 214) 154) 26) TKG 90) TBn 116) Tra 10) Tsa 18) Tta 34
  have TVH:= R (R (R (R Zgn (R Tfl (R Zen (R (R (R Tjk TJj 102) TVi 100) TWj 103) 110) 99) 104) Tsm 111) Tcp 128) Twl 108
  have TXH:= R TKo Tul 108
  have TYH:= R TXH Tvo 122
  have TaI:= R ZDs (R TRf (R ZKq (R (R TAe Zyq 148) ZHp 208) 207) 154) 26
  have TsI:= R (R (R TCk Tnk 41) Tra 10) Tta 34
  have TDI:= R (R (R ZTs TVH 112) ZPd 48) Zws 72
  have TPI:= R (R TNo Tul 108) Tvo 122
  have TXI:= R ZBs TAe 20
  have TYI:= R TKo Tep 128
  have TZI:= R TYI Twl 108
  have TbJ:= R (R Tsn Txn 116) TWm 113
  have TcJ:= R Tps ZUh 29
  have TgJ:= R Zms ZHp 207
  have TJJ:= R ZNs TDG 42
  have TMJ:= R (R (R TJJ Tvo 106) Tra 10) Tta 34
  have TNJ:= R TLo TUg 92
  have TOJ:= R TNJ TBn 116
  have TNK:= R (R ZPs (R (R (R (R (R (R ZFs (R (R ZJs (R (R (R (R Tug (R Twg (R (R (R (R (R (R (R (R Tgl (R (R Tjb (R Tap TLh 95) 79) TZi 103) 99) Zss 67) Zws 72) (R (R Tjb Twm 79) Tvm 103) 111) Zss 67) Zws 72) Tqe 87) Tso 105) 83) 89) TJh 95) Tdp 128) TOg 92) 96) (R TDI ZId 80) 32) 91) (R (R (R (R (R (R (R (R ZBs (R (R (R TAe Tqa 4) Tsa 18) (R Zxq TaH 206) 148) 20) (R (R ZDs (R TKG TBn 116) 90) TQG 26) 84) (R (R (R (R (R ZBs (R (R ZTs (R (R ZJs (R TaI (R (R (R (R (R (R (R TAe (R Zyq (R (R (R (R (R (R ZNs (R ZVs (R TdH Tul 108) 114) 106) Tgn 50) TCk 42) ZSr 178) Zwr 170) ZHp 207) 208) 148) Tqa 4) Tra 10) Tsa 18) Tta 34) TRg 92) Two 122) 90) 96) ZPd 32) 48) TVH 112) 20) TMH 84) Teo 25) Tdo 41) Tco 49) 59) Tqa 4) Tra 10) Tsa 18) Zws 72) ZId 80) 27) Zoc 75) ZKc 28) ZLc 44) TkG 19) 107) (R (R ZPs (R (R (R (R (R (R (R (R (R (R (R (R (R ZJs (R (R ZFs (R Zxc (R (R (R Zdq (R Tug (R ZDs (R (R (R (R TvD (R TRf (R (R ZKq (R ZNq (R TNc (R (R (R (R (R (R ZNs (R (R Tel (R (R TIF Zkj 100) Zfj 35) 99) Tul 108) 106) TsI 42) Zzr 170) Znr 164) ZKp 213) ZHp 208) 45) 214) 207) Zmq 141) 154) 97) Tso 105) ZQf 25) ZAp 195) 26) 89) 196) TBG 90) TOg 92) 139) 91) (R ZJs (R (R (R (R (R (R (R (R (R Tzs (R (R ZBs (R TaI (R (R (R (R (R (R TMo (R (R TAe (R ZNs (R ZCq (R TsI (R ZAr ZLp 216) 170) 215) 42) 148) Tul 106) 108) TRg 92) Two 122) Tqa 4) Tsa 18) Tdp 128) 90) 20) (R (R TMH (R (R (R (R TLo (R ZNs Tvo 106) 122) Tnk 42) TUg 92) TBn 116) 41) Tdp 128) 84) 45) Tqa 4) Tra 10) Tsa 18) Zxg 25) Zoc 75) ZKc 28) ZLc 44) TkG 19) 96) 27) 96) (R ZPs (R (R TDI Zoc 75) ZId 80) 107) 32) Zrs 3) Taa 9) Tqa 4) Tra 10) Tsa 18) Tta 34) TMa 14) Zoc 75) Tgd 15) ZKc 28) ZLc 44) 107) ZTh 95) 31
  have TPK:= R TYo Tcp 128
  have TQK:= R ZAq ZJp 211
  have TRK:= R TSo Tih 30
  have TTK:= R (R Tug TNg 92) TGf 89
  have TXK:= R ZBs Tne 84
  have TYK:= R TXK TAe 20
  have TiL:= R (R (R TCk Tmk 41) Tra 10) Tta 34
  have TkL:= R Tps Tih 29
  have TlL:= R ZTs Tcp 112
  have TsL:= R (R (R (R (R TAw (R (R (R TMo (R (R ZNs (R (R TCk (R Zwr (R (R TYK Zyq 148) ZHp 208) 207) 170) Tmk 41) 42) TBl 106) 108) Two 122) TNg 92) 83) Tqa 4) Tra 10) Tsa 18) Tta 34
  have TwM:= R (R (R TNK (R (R (R ZJs (R ZFs (R (R ZJs (R ZFs (R (R (R (R (R Tug (R ZDs (R (R Tps (R (R TRf (R ZLq (R (R (R TRo (R TFs TOn 56) 54) Zns 190) ZIp 210) 209) 154) Tlh 30) 29) ZQf 25) 26) 89) TTK 90) TOg 92) Tra 10) Tsa 18) 91) 96) TJh 95) 91) 96) (R (R ZTs (R TNK (R (R ZFs (R (R (R (R (R (R (R (R (R ZDs (R TwD (R (R (R ZKq (R ZNq (R (R (R (R (R (R ZNs (R (R (R TMo (R TXI TPg 84) 92) TBl 108) Tvo 122) 106) TiL 42) Zzr 170) Zyq 148) ZKp 213) ZHp 208) 214) 207) Tqa 4) Tsa 18) 154) 26) TsL 90) TlL 128) Tra 10) Tsa 18) Zoc 75) ZKc 28) ZLc 44) TkG 19) 91) Zsc 27) 43) 112) ZPd 48) 32) Zsc 27) 43) ZKc 28) Zoc 75
  have TzM:= R (R (R TCe Tww 24) Tqa 4) Tsa 18
  have TAM:= R TUh TkL 30
  have TIM:= R Tzs Zkm 45
  have TQM:= R ZFs (R (R (R (R (R ZQc (R Zhq (R (R (R (R TUh TcJ 31) TkL 30) Zdr 160) ZIp 210) 209) 140) Tqa 4) Tra 10) TwM 16) ZVg 28) 27
  have TSM:= R TJD TCn 116
  have TxN:= R Zlq Zyp 193
  have TyN:= R Tqw Zve 83
  have TLN:= R ZPq (R Zbr ZMp 206) 205
  have TiO:= R TKo TAn 116
  have TlO:= R TXo Too 125
  have TnO:= R ZLs TAn 100
  have TtO:= R ZNs (R (R (R ZTs (R ZLs (R (R Tfl TVi 99) Tsm 111) 100) 112) ZIl 36) ZHl 48) 42
  have TGO:= R Tel TVi 99
  have THO:= R Zjq ZKp 213
  have TbP:= R ZSr ZHp 207
  have TtP:= R (R TtO (R (R (R (R Tel (R ZTs (R (R ZLs ZJl 36) TVi 100) 48) 99) TED 112) Ttk 105) Zzl 108) 106) Zzl 108
  have TvP:= R (R (R TMo Tul 108) TRg 92) Two 122
  have TQP:= R (R (R TqA Two 90) Tra 10) Tsa 18
  have TTP:= R Tmj (R TFs Zyk 56) 40
  have TVP:= R (R TTP Tqa 4) Tta 34
  have TwQ:= R Tzs TUl 45
  have TxQ:= R ZKq ZHp 207
  have TCQ:= R (R TMo TRg 92) Two 122
  have TFQ:= R (R (R TXI TCn 84) Tqa 4) Tsa 18
  have TLR:= R ZPs (R (R (R ZFs (R (R ZJs (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R ZQc (R Zfq TaH 206) 140) Tra 10) Tqa 4) (R (R (R ZBs (R ZDs (R TOJ Two 122) 90) 84) ZTg 26) ZWg 20) 28) (R (R (R (R (R (R (R TMo (R (R (R ZDs (R ZBs (R (R TAe (R ZBg (R Zxq Txv 206) 155) 148) Tzf 25) 20) 26) TUg 84) TRg 90) 92) (R (R ZDs TQG 26) Two 90) 122) Tqa 4) Tsa 18) ZMc 28) Zzl 108) Tdp 128) 44) TwM 16) Tdp 128) (R (R (R ZQc (R Ziq (R (R (R (R (R (R ZLs (R (R Tkj (R ZTs (R (R (R Tfl Twl 108) Tsm 111) Zfj 99) 112) 35) TVP 48) 36) TyN 100) Tqa 4) Tta 34) Zpr 164) ZJp 211) 212) 140) (R (R ZLs (R (R (R ZNs TFD 106) ZIl 42) ZJl 48) 36) TyN 100) 44) Zvg 28) 19) (R (R (R (R (R (R (R (R (R (R ZQc (R Zgq (R (R (R (R (R (R ZDs (R ZNs TvP 106) 90) TCk 42) TRf 26) Zwr 170) ZKq 154) ZHp 207) 208) 140) TtP 44) Zwg 28) Teo 25) Tdo 41) Tqa 4) Tra 10) Tsa 18) Tta 34) Zoc 75) 59) Tdp 128) Tqa 4) Tra 10) Zoc 75) TwM 16) (R (R (R (R (R ZJs (R (R (R (R (R (R ZQc (R Zgq (R Ziq (R (R (R (R (R (R (R (R (R (R (R TLo TrA 92) Tra 10) Tsa 18) TQP 122) (R (R (R ZLs (R ZBs (R Tmj (R (R TMo (R TFs (R (R ZTs Zyk 48) Twl 112) 56) 108) TUg 92) 40) 84) 36) TAe 20) TFQ 100) 116) TQP 122) Zpr 164) ZAq 148) ZKq 154) ZJp 211) ZHp 207) 212) 208) 140) (R ZJs (R (R (R (R (R ZDs (R (R (R (R (R (R ZLs (R (R ZNs (R (R TMo (R TXI TUg 84) 92) Tvo 122) 106) ZIl 42) 36) (R (R TKo (R TGO Tlo 105) 122) TFQ 116) 100) Tqa 4) Tsa 18) Zzl 108) (R Zyq (R (R TRf ZKq 154) ZHp 207) 208) 148) 26) TCQ 90) Zzl 108) Tra 10) Tsa 18) 96) 44) Tqa 4) Tra 10) Tsa 18) Tta 34) 96) Tdp 128) Zxg 25) Zzg 19) Zug 28) 31) 96) (R ZFs (R (R (R TQM (R (R (R (R ZFs (R (R ZPs (R (R TtO (R (R (R (R (R (R TKo (R ZTs (R (R ZLs (R (R TFs (R ZBs (R TAe (R (R ZAq (R TWh (R Zer ZJp 212) 160) 211) ZKf 24) 148) 20) 56) TCn 84) 100) ZJl 36) 48) 116) TED 112) Tvo 122) Tqa 4) Tsa 18) Zzl 108) 106) (R ZPs (R (R ZTs (R (R (R ZNs (R ZLs (R (R (R Tel ZLl 108) Ttk 105) TVi 99) 100) 106) ZHl 42) ZJl 36) 48) Tcp 112) 107) 128) 107) ZVg 28) 27) Zzl 108) TcJ 31) (R ZPs (R TQM (R ZFs (R (R (R (R (R (R (R (R (R (R TUh (R Zcr (R Zdr (R (R (R (R (R (R ZDs (R (R TMo (R (R ZBs TSg 84) TzM 20) 92) Two 122) 90) TTf 26) Zzq 148) ZKq 154) ZIp 209) ZHp 207) 210) 208) 160) TkL 30) Tra 10) Tsa 18) ZVg 28) Zzl 108) (R (R (R ZTs (R (R ZLs Tqw 100) ZJl 36) 48) Tcp 112) Zve 83) 128) Zzg 31) Zoc 75) TwM 16) 27) 44) 107) 19) 44) Zoc 75) TwM 16) 27) 32) 27) Zoc 75) TwM 16) 107
  have TMR:= R Zcr TxQ 208
  have TQR:= R (R ZDs (R TUh (R TkC TMR 154) 160) 26) Tih 30
  have TUR:= R TMo Two 122
  have TVR:= R TUR TNg 92
  have TUS:= R (R (R ZQc (R Zgq (R Zhq (R (R (R (R (R (R ZDs (R TTK (R (R ZJs (R TUh Tih 30) 32) TJh 96) 95) 90) TkC 26) Zdr 160) ZKq 154) ZIp 210) ZHp 207) 209) 208) 140) Tqa 4) Tra 10
  have TXS:= R Zzr (R TSo (R Zps ZKp 214) 190) 213
  have TsT:= R TEk (R (R Zxr (R TFm (R ZNr ZIp 210) 176) 209) Zyk 40) 170
  have TGT:= R Tjb Tmf 87
  have TOT:= R (R (R Tdl (R Tel (R Tvg (R Tug (R (R TGT TYj 103) Tod 79) 95) 83) 99) 111) Tmo 89) Tlo 105
  have TRT:= R (R (R TMo TOT 122) Zss 67) Zws 72
  have TOU:= R (R ZPs TtP 107) Zoc 75
  have TUU:= R (R (R (R ZQc (R TTf (R Zgq TxQ 208) 154) 140) Tqa 4) Tra 10) Tsa 18
  have TrV:= R (R (R (R (R TLR (R (R Zxc (R Zdq (R (R (R TMc (R ZPs (R (R (R (R (R (R (R (R TLR (R (R Zxc (R Zdq (R (R (R TNc (R TMc (R ZPs (R (R (R (R (R (R (R TUS (R (R (R (R ZJs (R TRT (R (R (R ZTs (R ZNs (R (R TEk (R Zzr (R (R (R (R (R Tug (R Twg (R ZDs (R (R (R (R TSf (R TLo (R ZBs (R (R Zzi ZWe 88) Zxh 94) 84) 116) 30) ZZg 20) Tmo 122) ZQf 25) 26) 83) 89) TTK 90) TJh 95) ZNq 154) ZKp 214) 213) 170) Zkm 46) 42) 48) Tul 106) Twl 112) 108) 96) (R (R (R (R ZDs (R TVR (R (R (R (R ZTs (R ZNs (R ZLs (R TFs (R TsT Zkm 46) 56) 36) 42) 48) Tyl 100) Tul 106) Twl 112) 108) 90) ZYg 26) Tra 10) Tta 34) 32) (R TUS (R (R (R (R ZJs (R (R ZDs (R TTK (R (R (R ZTs (R (R (R (R ZNs (R TEk TXS 170) 42) TUl 46) Tih 30) TXv 106) 48) TWo 111) Tcp 112) 95) 90) ZYg 26) 32) Tra 10) Tta 34) Tdp 96) 28) 128) ZQg 92) 28) (R (R (R (R (R TLR (R (R Zxc (R Zdq (R (R (R TMc (R ZPs (R (R (R (R (R (R (R (R (R ZPs (R ZJs (R (R TQR TVR 90) (R ZJs (R (R TQR TTK 90) (R (R (R Tdl (R (R (R ZNs (R ZTs ZHl 48) 42) Tcp 112) Ttk 106) 105) TWo 111) Zzl 108) 95) 32) 128) 32) 107) Zzl 108) (R (R (R TMo (R (R (R Tdl (R Tel (R Tvg (R Tug (R (R (R Tjb Zai 79) Tmf 87) TYj 103) 95) 83) 99) 111) Tmo 89) Tlo 105) 122) Tdp 128) TOg 92) 96) ZMc 28) Zzl 108) Zss 67) Zws 72) Zoc 75) TwM 16) 107) 29) Zmq 141) ZAp 195) 196) 139) Ztg 27) 91) Zrs 3) Taa 9) Tgd 15) TMa 14) 44) Tra 10) Tsa 18) Tta 34) Zoc 75) TwM 16) 107) 29) 45) Zmq 141) ZAp 195) 196) 139) Ztg 27) 91) Zrs 3) Taa 9) Tgd 15) TMa 14) (R (R (R (R ZDs (R (R TUU (R (R ZBs (R (R (R (R Tvg (R TvD (R Twv TYi 99) 97) 89) TBn 116) Tne 83) TPg 92) 84) ZZg 20) 28) TOU 44) 26) TTK 90) Zqh 30) ZTh 95) 31) Zoc 75) TwM 16) 107) 29) Zmq 141) ZAp 195) 196) 139) Ztg 27) 91) Zrs 3) Taa 9) Tgd 15) TMa 14
  have TvV:= R TXo Tvm 111
  have TwV:= R TBG TJh 95
  have TxV:= R ZJs TwV 96
  have TzV:= R TiO Tcp 128
  have THV:= R (R (R (R (R ZTs (R ZLs (R ZNs (R TzV Tvo 122) 106) 100) 112) ZCl 42) ZFl 36) ZEl 48) Zzl 108
  have TIV:= R ZJs Tdp 96
  have TuW:= R (R (R (R ZQc (R Zgq (R Zhq (R Ziq (R (R (R (R (R (R (R (R (R ZDs (R TUU (R (R (R ZJs (R Tps (R (R (R (R Zzi (R Twg (R (R (R (R TLo (R (R ZBs ZPe 20) ZWe 84) 116) Zve 19) ZFf 24) TQP 122) 83) 88) Zrh 25) TJh 95) TOg 92) 29) 96) TkL 32) Zxh 94) 30) 26) (R (R (R TAw (R TYK Zve 19) 83) Tqa 4) Tsa 18) 90) (R TIV TAM 32) 128) ZAq 148) Zdr 160) ZKq 154) ZJp 211) ZIp 210) ZHp 207) 212) 209) 208) 140) Tqa 4) Tra 10) Tsa 18
  have TvW:= R ZNs TiL 42
  have TxW:= R (R (R ZBs (R ZDs (R (R (R Tvg Zdh 92) TGf 89) Tne 83) 90) 84) Zah 20) ZYg 26
  have TbX:= R Zxr Tpv 209
  have TfX:= R (R ZJs TxW 32) Tdp 96
  have ThX:= R ZBs TBn 84
  have TAX:= R TUU Tqh 30
  have TCX:= R ZLq Tpv 209
  have TUX:= R (R TrV (R (R (R ZFs (R (R (R TrV (R (R ZFs (R (R (R (R TuW (R (R (R (R ZJs (R (R (R Tug (R ZDs (R (R (R TLo ThX 116) ZZg 20) Tmo 122) 26) 89) TTK 90) TJh 95) 96) TxW 32) (R TuW TfX 28) 128) ZQg 92) 28) Zoc 75) THV 44) TwM 16) 91) Zsc 27) 43) (R (R (R ZDs (R (R ZJs (R (R Twg (R Tps (R (R TUU (R TXK ZZg 20) 28) Zqh 30) 29) 83) TOg 92) 96) (R TAX ZYg 28) 32) 26) TTK 90) ZTh 95) 31) Zoc 75) 91) Zsc 27) THV 44) 43) TwM 16
  have TWX:= R TJD TBn 116
  have TXX:= R TSo TCX 190
  have TeY:= R Zzq ZIp 209
  have TfY:= R TRT TOg 92
  have TgY:= R ZCq ZLp 215
  have ThY:= R TOU THV 43
  have TrY:= R TCe ZKf 24
  have TOY:= R TIV (R ZPs (R (R (R (R (R (R (R ZTs (R (R ZQc (R Zgq (R Zhq (R (R (R (R (R (R TJJ TXv 106) (R (R TCm TwQ 46) ZBm 47) 111) ZNr 176) Zwr 170) ZIp 210) ZHp 207) 209) 208) 140) ZPd 16) 48) Tcp 112) Tqa 4) Tra 10) Tta 34) Zoc 75) ThY 44) 107) 32
  have TaZ:= R (R TKo (R (R Tel (R (R (R (R (R (R (R ZLs (R TFQ TyN 19) 100) Tkj 36) Zpr 164) ZAq 148) Tqa 4) Tta 34) Zfj 35) 99) Ttk 105) 116) Tvo 122
  have TlZ:= R (R Tdl TlO 105) Tsm 111
  have TYZ:= R Zwr (R (R TVP Znr 164) ZHp 208) 207
  have Tdab:= R ZTs (R (R (R (R TEk TYZ 170) Tam 46) Tra 10) Tta 34) 48
  have Tiab:= R (R ZLs (R (R ZNs (R Tdab Twl 112) 42) Tul 106) 36) Tyl 100
  have Tcbb:= R Zwr (R (R TTP Znr 164) ZHp 208) 207
  have Tjbb:= R ZPs (R (R (R (R ZPs (R (R (R (R ZPs (R (R (R (R ZJs (R (R ZDs (R (R ZFs (R (R (R (R (R ZNs (R TRf (R ZNq (R (R (R Tzs TsI 45) Zzr 170) ZKp 213) 214) 154) 42) (R (R ZDs (R (R ZFs (R (R TaZ (R (R (R (R (R (R TMo TrA 92) TQP 122) Tra 10) Tsa 18) ZMq 154) ZJp 212) 211) Tzf 25) 27) TfY 91) 26) TCQ 90) 106) Tra 10) Tsa 18) Tzf 25) 27) TfY 91) 26) TCQ 90) 96) (R (R ZPs (R (R (R (R ZNs (R (R ZTs (R (R (R (R (R ZQc (R Zgq (R (R (R TEk TIM 46) Zwr 170) ZHp 207) 208) 140) ZPd 16) Tqa 4) Tra 10) Tta 34) 48) TlZ 112) 42) (R (R (R TaZ (R (R (R ZQc (R TFD ZPd 48) 16) Ziq 140) ZJp 212) 211) Tqa 4) Tra 10) 106) Zoc 75) ThY 44) 107) TOY 128) 32) Zoc 75) ThY 44) 107) TOY 128) Tiab 108) ThY 44) 107) (R (R (R (R (R (R TMo (R ZFs (R (R ZDs ZTg 26) Two 90) 27) 122) TRT 91) ZQg 92) Tiab 108) (R (R TIV (R (R (R (R (R (R (R ZFs (R ZDs (R ZBs (R TTK (R TAw (R (R (R (R Tel (R Tdl (R (R Tjb Tod 79) TYj 103) 111) 99) Tnv 105) ZBe 81) ZDe 87) 83) 95) 84) 90) 91) Zah 20) ZYg 26) ZVg 27) ZHa 66) Zss 67) Zws 72) 32) (R (R ZTs (R (R ZNs (R (R ZLs (R (R (R TFs (R TsT Tam 46) 56) Tra 10) Tta 34) 36) Tyl 100) 42) Tul 106) 48) Twl 112) 108) 128) ZKc 16) 28) Zoc 75) ThY 44) 107
  have Tubb:= R (R (R ZQc (R Zhq (R (R (R (R (R ZDs TAX 26) TTK 90) (R TAM ZTh 31) 95) Zdr 160) ZIp 210) 209) 140) Tra 10) Tqa 4
  have Tybb:= R TlL (R ZFs (R (R TIV Tubb 32) (R TIV ZPd 32) 16) 91) 48
  have TMbb:= R TiL (R Zzr (R (R (R TTf ZNq 154) ZKp 214) Tqh 30) 213) 170
  have Tgcb:= R ZFs (R (R ZDs (R (R ZJs (R (R TMo (R Tps (R (R (R ZNs (R TQP (R TiL TbF 170) 154) 42) TAf 25) Tvo 106) 29) 122) TOg 92) 96) (R (R ZDs (R (R (R (R (R ZDs (R (R (R (R TMo (R (R ZBs (R (R TCe (R Zyq (R (R TwD ZKq 154) ZHp 207) 208) 148) Tww 24) 20) TPg 84) 92) Tqa 4) Tra 10) Tsa 18) 26) TVR 90) (R (R ZNs TMbb 42) Tvo 106) 122) Tra 10) Tsa 18) 26) TVR 90) 32) 26) TVR 90) 91
  have Tpcb:= R (R (R Tubb (R (R ZTs (R (R ZNs (R (R ZDs TMbb 26) (R TAw (R TsL Zve 19) 83) 90) 42) TBl 106) 112) ZPd 48) 16) Tra 10) Tsa 18
  have Tpdb:= R (R (R (R Tjbb (R (R ZFs (R (R (R Tgcb (R (R ZJs (R Tps (R (R (R (R ZDs (R (R (R ZTs (R (R ZNs (R (R TCk TcF 170) Tmk 41) 42) TBl 106) 112) (R (R Tps (R (R (R (R (R TRf (R ZJq (R ZKq (R ZNq (R (R (R (R (R (R (R Tdh (R (R (R (R (R TXI TOJ 84) TMJ 122) Tqa 4) Tsa 18) (R (R Twg Zve 83) ZTh 95) 19) 31) Zzr 170) Zyq 148) ZWq 157) ZKp 213) ZHp 208) ZMp 205) 214) 207) 206) 154) Tlh 30) Tra 10) Tsa 18) TAf 25) 29) TOg 92) 48) TAf 25) 26) (R Tjbb (R (R ZFs (R (R (R (R Tgcb (R TxV Tpcb 32) 108) Tybb 128) ThY 44) Zoc 75) 91) Zsc 27) 43) 90) Tsa 18) Tta 34) 29) 96) Tpcb 32) 108) Tybb 128) TUX 13) 91) Zsc 27) 43) Zoc 75) ThY 44) Tra 10
  have TSdb:= R Tjbb (R (R ZFs (R (R (R (R Tpdb (R (R (R (R ZJs (R (R (R (R (R ZDs (R (R ZBs (R TOJ (R TvW Tvo 106) 122) 84) ZZg 20) 26) (R (R (R (R (R (R (R TAw (R (R (R TLo (R (R ZBs (R Tze (R (R (R ZLs (R ZVs (R TFs (R Tmj (R Thn Zso 54) 40) 56) 50) 36) Txn 114) TAn 100) 24) 20) TOJ 84) 116) Zve 19) Two 122) 83) Tqa 4) Tsa 18) Tta 34) Zxq 148) Zmr 164) ZRr 178) 90) Zvr 170) ZQg 92) (R Tps (R (R (R (R ZDs (R (R (R ZBs (R TOJ (R (R Tug (R (R Tdh Tlh 30) ZTh 31) 95) Tmo 89) 122) 84) TAf 25) ZZg 20) 26) (R (R Tjbb (R (R ZFs (R Tpdb (R TxV TxW 32) 28) 91) Zsc 27) 43) Zoc 75) 90) ZWq 157) ZMp 205) 29) 206) 96) TxW 32) TfX 128) ZQg 92) 28) Zoc 75) TUX 13) ThY 44) 91) Zsc 27) 43
  have TUdb:= R TZa (R ZYp ZGp 203) 135
  have TXdb:= R TRo TOn 54
  have Tjeb:= R (R (R (R (R (R (R TXv (R ZWc (R Zbl (R (R ZUd TZc 78) Twm 79) 110) 80) 111) Ttk 105) Zjc 74) TAl 108) Taw 112) TTg 92) Two 122
  have Tzeb:= R TMo Tdp 128
  have Ttfb:= R ZPs (R (R Zzs (R (R (R (R TMo (R TIV (R (R ZPs (R (R (R Zzs (R (R (R TNo (R (R (R (R (R (R (R (R ZTs (R TFs (R ZNs (R (R (R (R TDG Tra 10) Tta 34) (R Zwr (R Zxr (R (R (R (R (R TQo (R (R ZVs (R (R ZBs TrY 20) Tzn 84) 114) TNn 50) 54) Zns 190) Zyq 148) ZIp 210) ZHp 208) 209) 207) 170) Tam 46) 42) 56) 48) Tjeb 106) Taw 112) Zhi 96) Tqa 4) Tsa 18) Zws 72) Zoc 75) 116) TAl 108) TTg 92) 76) TSdb 12) Two 122) 107) (R ZPs (R (R ZJs (R (R Zzs (R (R (R Tzeb TAl 108) Two 122) TTg 92) 76) TSdb 12) 96) (R ZPs (R (R (R (R Zzs (R (R (R TNo (R (R (R (R ZTs (R (R ZNs (R TnO ZGl 36) 42) Tjeb 106) 48) Taw 112) Zws 72) Zoc 75) 116) TAl 108) TTg 92) 76) TSdb 12) Two 122) Zhi 96) 107) 32) 107) 44) 32) 128) TAl 108) Two 122) TTg 92) 76) TSdb 12) 107
  have Tyfb:= R TUR TTg 92
  have TGfb:= R Ttfb (R (R Zzs (R (R (R (R (R TNo (R ZTs (R (R ZLs ZDl 36) TAn 100) 48) 116) Taw 112) Zzl 108) Two 122) TTg 92) 76) TSdb 12) 43
  have Tdgb:= R (R Zzs (R (R (R (R (R (R ZTs (R TFs (R TNo (R (R (R ZNs (R ZLs (R TiL (R (R (R Zwr (R (R (R (R ZBj (R TBm Zgl 47) 35) ZMr 176) Znr 164) ZHp 208) 207) Zyk 40) Tam 46) 170) 36) 42) THl 100) TEl 106) 108) 56) 48) Taw 112) Tqa 4) Tta 34) Two 122) TTg 92) 76) TSdb 12
  have TSgb:= R Ttfb (R (R Zzs (R (R (R (R (R (R ZTs (R TMo (R (R (R ZNs (R ZLs (R TiL TYZ 170) 36) 42) THl 100) TEl 106) 108) 48) Taw 112) (R (R Ttfb (R Tdgb (R (R TFs (R (R Zzs (R (R (R (R (R (R (R (R (R ZBs (R (R TCe (R Zyq (R (R (R (R ZNs (R (R ZXc (R Zdb TAn 100) 68) Zjc 74) 106) TiL 42) Zwr 170) ZHp 207) 208) 148) ZKf 24) 20) TBn 84) ZHa 66) Tqa 4) Tsa 18) Zss 67) Zws 72) Zoc 75) TTg 92) 76) TSdb 12) 56) TGo 108) 116) 43) TGfb 44) 128) TGfb 44) Two 122) TTg 92) 76) TSdb 12) 43
  have TTgb:= R TNo TAn 116
  have TVgb:= R ZBr ZMp 205
  have Tjhb:= R (R Zzs (R (R ZJs (R (R (R TCQ (R (R Zzs (R (R (R (R ZNs (R ZLs Tdab 36) 42) TGl 112) THl 100) TEl 106) 76) TSdb 12) 108) (R Tyfb Zzl 108) 44) (R TIV TSgb 32) 128) 96) TSgb 32) 76) TSdb 12
  have Tkhb:= R ZDr ZIp 209
  have Tlhb:= R TLo Txn 116
  have Twib:= R Thn (R TFs TNn 56) 54
  have Tcjb:= R (R ZVs (R (R Twib Tsa 18) Tta 34) 50) Tuo 114
  have Ttjb:= R (R (R Zzs (R (R ZDs (R (R ZPs (R (R (R (R (R (R TMo (R Tcjb (R ZUr (R (R (R Tps Tdw 29) ZMq 154) ZJp 212) 211) 178) 122) Tsa 18) (R (R (R (R (R (R TvW TEl 106) Zzl 44) (R ZLs (R ZTs Tcbb 48) 36) 170) TGl 112) THl 100) Zzl 44) 108) Tqa 4) Tta 34) (R (R (R (R (R (R ZFs (R ZJs (R ZBs (R (R TRf (R ZKq (R (R TzM Zyq 148) ZHp 208) 207) 154) Tzf 25) 20) 32) 27) TWg 84) TVg 96) TQg 91) Tra 10) Tsa 18) 92) 43) (R (R ZDs (R (R Zzs (R (R (R (R (R (R (R (R TMo (R ZFs (R (R (R ZVs (R TRf (R ZMq (R (R Twib ZUr 178) ZJp 211) 212) 154) 50) Tzf 25) Tuo 114) 27) 122) TRT 91) (R (R ZDs (R (R Zzs (R (R (R (R (R (R ZFs (R ZJs (R ZBs (R (R TRf (R ZKq (R (R (R (R (R (R TFs (R (R ZPe (R (R TTh Tqh 30) Zzg 31) 19) ZKf 24) 56) Tqa 4) Tsa 18) Zcr 160) Zyq 148) ZHp 208) 207) 154) Tzf 25) 20) 32) 27) TWg 84) TVg 96) TQg 91) Tra 10) Tsa 18) 76) TSdb 12) 26) Tjhb 90) 92) TAl 108) Tra 10) Tsa 18) Tta 34) Zoc 75) 76) TSdb 12) 26) Tjhb 90) 107) 26) Tjhb 90) 76) TSdb 12) (R TlL (R TIV (R (R ZDs (R (R (R (R (R TTf TXX 154) Tra 10) Tsa 18) TwQ 46) Tqh 30) 26) Tjhb 90) 32) 48) 128
  have TAjb:= R (R (R Zzs (R TNo (R (R (R ZPs Tdgb 43) TAl 107) Zzl 44) 108) 76) TSdb 12) Two 122
  have TBjb:= R ThX ZUg 20
  have TUlb:= R Tsn Zfj 99
  have Tdmb:= R (R (R Zzs (R TLo (R TOo (R (R (R ZTs (R TFs (R (R (R TMJ (R ZVs (R ZNs (R Zxr (R (R Tqv Tam 46) TNn 54) 209) 42) 50) 170) Tvo 106) Tuo 114) 56) 48) TGl 112) Zzl 44) 108) 122) 76) TSdb 12) ZQg 92
  have Tpmb:= R (R (R (R (R (R (R (R ZNs (R ZLs (R ZTs (R ZPs (R TiL Tcbb 170) 43) 48) 36) 42) TAl 107) TGl 112) THl 100) TEl 106) Zzl 44) Tqa 4) Tta 34
  have Tknb:= R (R TLo TTg 92) Two 122
  have Tmnb:= R TCm ZCm 47
  have Trnb:= R Zpr ZJp 211
  have Ttnb:= R TCm ZMr 176
  have Tynb:= R ZDn TWm 113
  have TAnb:= R Zxv (R Zsv Twl 107) 112
  have TEnb:= R Zaf Tne 83
  have TSnb:= R ZTr Tqv 209
  have TTnb:= R Tdn TSnb 178
  have TUnb:= R TQf Zbc 10
  have TVnb:= R TSo Tqh 30
  have TXnb:= R Tst Tlh 29
  have Taob:= R TQo TRn 54
  have Tcob:= R (R Tea Zxp 129) Zyp 193
  have Tdob:= R Tdn TgF 178
  have Teob:= R Tdob Zbc 10
  have Twob:= R Tdn ZUi 34
  have Txob:= R TBk Zbc 10
  have Tyob:= R Txob Tmk 41
  have TVob:= R (R ZPt Tvo 106) (R (R (R ZVt (R (R ZXt (R (R (R (R ZGt (R TQo (R Zns (R (R (R (R (R ZOt Twob 36) (R (R (R (R ZRt (R ZCt Tyob 12) 43) THl 76) Tyl 107) Zzl 44) 100) ZTr 178) Zxr 170) ZIp 209) 210) 190) 26) Two 90) TRn 54) TRm 49) 50) Tam 46) 48) (R (R (R (R (R (R (R (R ZPt (R ZGt (R ZXt (R ZRt (R ZOt (R ZCt (R (R (R (R Teob Tmk 41) ZUi 34) TRn 54) TRm 49) 12) 36) 43) 50) 26) 42) TGl 76) TFl 100) Twl 107) Tuo 114) Two 90) Tvo 106) Zzl 44) 112) Tuo 114) 42
  have TWob:= R THt TNn 56
  have TXob:= R TOa ZNp 134
  have Tapb:= R Tst ZUh 29
  have Thpb:= R TBt TUl 45
  have Tipb:= R TQo Thpb 46
  have Tmpb:= R (R TWh ZXh 31) ZLd 16
  have Ttpb:= R TZa (R ZUp TEv 196) 135
  have TJpb:= R (R (R ZOt (R ZPt ZUi 42) 36) Tul 106) Tyl 100
  have TFqb:= R (R (R (R (R (R (R (R (R (R (R ZYe (R Zbf (R (R (R (R (R (R (R ZIt (R ZMt (R ZGt (R ZCt (R (R (R (R THt (R (R (R Tdn ZSr 178) (R (R ZRt (R (R (R (R Tio TAo 59) (R ZDg (R (R (R (R ZPq (R ZPt (R Tea (R (R (R Zxp (R (R ZOt (R (R (R TXob ZTi 38) (R (R ZNc ZZb 10) ZMd 16) 14) Zyp 194) 36) Zfq 140) 193) TDl 100) ZMp 206) 129) 106) 205) Tsk 9) Tmk 42) (R u1 ZGi 1) 33) 155) 41) TAo 59) Zsc 11) 43) TJpb 107) 34) TNn 54) 56) Tzf 25) Zle 22) Zhe 17) 12) 26) 32) 27) TWg 76) TSg 90) TUg 96) ZQg 28) Tne 91) Zve 19) 92) 83) TBn 116) ZCb 8) Tob 68) Tqb 88) Zws 2) ZZs 3) Zzl 44) TRm 49) Zee 82) Zgs 185
  have TIrb:= R (R (R (R (R TBv Zac 14) ZXb 9) ZCb 8) Zws 2) ZZs 3
  have Thsb:= R TRo TRn 54
  have Tksb:= R (R (R (R Tdn TRn 54) (R (R ZEt (R (R (R (R (R (R ZRt (R (R ZOt (R (R (R (R ZPt (R ZVt (R ZCt (R (R (R (R (R TBk Tam 46) TIrb 10) Tmk 41) ZRi 33) ZVi 38) 12) 48) 42) THl 76) TFl 112) TDl 106) 100) (R THt (R (R ZEt (R (R ZPt (R (R ZCt (R (R (R ZVt (R (R ZRt (R (R (R ZGt (R (R (R (R (R (R (R (R (R (R ZIt (R (R (R Tio (R TRo (R (R Zog Zxh 94) ZQf 89) 30) 25) (R (R (R (R (R (R ZIt (R ZMt (R (R (R ZPc (R Tbo (R Zhq (R Zbs ZIp 210) 209) 184) 140) ZKf 24) Zsc 11) 32) 27) TRg 96) TNg 91) ZQg 28) (R ZMt ZPd 32) 16) TRg 96) 92) TAo 59) 27) (R (R (R Zog (R TRo Zxh 30) 94) TGf 89) TNg 92) 91) (R ZRt (R TBt Tqk 45) 43) 41) Zyk 40) Zzl 44) TVob 122) TRm 49) Zee 82) Zgs 185) Zms 190) 90) Zke 26) Zun 54) 43) TJpb 107) 48) TBl 112) ZZa 4) 12) TEl 76) 106) ZUi 42) 20) TFqb 84) 56) 36) 43) TJpb 107) Zzl 44) Zwr 170) Zje 22) Zge 17) 20) TFqb 84) 34) TRm 49) ZSr 178
  have TDsb:= R (R (R ZIt (R (R ZCg ZUh 31) Zsc 11) 27) TGf 91) ZQf 25
  have TJsb:= R (R Tdn ZTi 34) TSn 54
  have TNsb:= R Tbo Zyk 40
  have Titb:= R (R (R (R (R (R ZVt (R (R (R (R ZRt (R ZPt (R ZCt (R (R (R Tkj (R Tmj (R (R (R (R (R ZOc Zah 28) TIrb 10) Zwk 38) Zhl 11) (R (R Tkj Zgj 35) ZQi 34) 33) 40) 35) ZZa 4) ZUi 34) 12) 42) 43) TGl 76) TBl 106) Twl 107) 112) TNsb 48) Zzl 44) ZKf 24) Zge 17) Zje 22
  have Tjtb:= R ZEt TBn 84
  have TFtb:= R (R Zog TGf 89) TNg 92
  have Tqub:= R (R (R (R ZIt (R (R ZCi Tdp 128) TJh 95) 91) TAo 27) Tpb 80) Tqb 88
  have Trub:= R ZTr Tpv 209
  have TIub:= R Zbf TBn 116
  have TTub:= R (R (R (R (R (R ZMt (R (R ZGt (R (R ZEt (R TIub TUg 92) 84) Zke 20) 26) (R (R (R (R ZRt (R (R (R (R (R ZVt (R (R (R (R Zog (R Zsg (R Zmc TIf 73) 74) 89) Zys 66) TPa 78) (R ZPt (R (R (R (R Tdn (R TTo Trub 190) 178) Tam 46) TRn 54) Zxh 30) 42) 94) 48) TJpb 34) Tul 106) TAl 76) Twl 112) 107) Tqub 43) TRg 92) TRm 49) 90) 96) (R Tksb (R (R (R (R (R (R (R (R (R THt (R (R (R (R ZEt (R (R (R (R ZGt (R ZOt (R (R (R (R ZVt (R ZRt (R ZCt (R (R (R (R TXh (R ZIt (R TFtb Zxh 94) 91) 30) Zah 28) TAo 27) ZPd 16) 12) 43) 48) THl 76) Tyl 107) TFl 112) 100) 90) Titb 36) ZKf 24) Zke 26) 20) (R (R (R (R (R Zbf (R (R (R (R ZIt (R ZGt (R ZCt (R (R ZRt (R (R (R ZPt Teob 42) TJpb 34) Tul 106) 107) TAo 43) 12) 26) 27) TWg 76) TSg 90) (R (R (R ZYe Tne 83) Tob 68) Tqb 88) 91) 92) Tob 68) Tqb 88) Zzl 44) Tdo 41) 84) (R (R (R ZOt (R Tjtb Titb 20) 36) TAn 100) TNn 54) 116) TNn 54) 56) TVob 122) TRm 49) Zee 82) Zgq 140) Zcr 160) Znr 164) Zas 184) ZHp 208) 207) 32) Tob 68) Tqb 88) TVob 122) Zee 82
  have TVub:= R (R TIub Tob 68) Tqb 88
  have Tfvb:= R ZCt Zsc 12
  have TRvb:= R (R (R TiE (R (R Tksb (R (R (R (R ZEt (R Tst (R (R (R (R (R (R (R ZCi (R (R (R (R THt (R ZOt (R (R ZIt (R (R (R ZBg (R ZCg (R (R (R ZVt (R (R (R ZRt Tfvb 43) TGl 76) Twl 107) 112) TNsb 48) ZLe 24) 11) 19) (R (R (R (R ZCt (R (R (R ZPt (R ZVt (R (R Tmj Zyk 40) ZUi 34) 48) 42) TGl 112) TEl 106) 76) ZWg 12) ZOe 4) Zzl 44) 28) TDf 25) 27) TJh 91) 36) 56) TAn 100) TRn 54) ZTh 31) 95) TGo 128) Tpb 80) Tqb 88) ZQq 155) Znr 164) Zas 184) 29) 20) TVub 84) TTub 59) ZHp 208) 207) Zee 82) 116) TVob 122) (R (R (R ZEt (R ZGt Zke 26) 20) TRg 90) TUg 84) 92
  have Ttxb:= R (R (R (R Zqg (R Zsg (R (R (R (R ZIt (R (R (R ZCg (R ZBg (R (R (R (R Zki (R ZCt (R (R (R ZVt (R ZRt Twl 107) 112) TDsb 43) ZPd 48) 12) 16) ZUc 76) ZLe 24) Zoc 75) 19) 11) ZUh 31) ZUg 28) 27) Zxh 30) TGf 91) ZQf 25) 94) 89) Tob 68) Tpb 80) Zee 82
  have TDxb:= R (R (R (R (R ZVt (R ZOt (R ZCt (R (R (R ZQc Zah 28) ZZa 4) ZPd 16) 12) 36) 48) TAl 76) Tyl 100) Twl 112) Zzl 44
  have TExb:= R Zog Tzh 94
  have TCyb:= R (R Tksb (R (R (R (R (R (R (R (R (R (R (R ZEt (R (R ZGt (R ZMt (R (R (R (R Tst (R Ttxb (R (R (R ZRt (R (R ZCt (R (R (R ZPt (R ZOt (R (R (R TCk (R Zvr (R (R (R TExb (R (R (R Tio ZQf 25) (R ZIt TAo 27) 59) TGf 91) 89) Zfs 185) ZMp 205) 206) 170) ZUi 34) Tmk 41) 36) 42) THl 100) TEl 106) 76) (R ZMt (R ZEt (R Tst (R Ttxb (R (R (R ZRt (R (R (R (R (R TExb TDsb 89) Zah 28) TPa 78) TQa 86) Zee 82) 43) TDxb 107) ZVb 10) 74) 29) 20) 32) 12) 43) TDxb 107) ZVb 10) 74) 29) TPa 78) TQa 86) Zzl 44) 32) 90) Zke 26) 20) TVub 84) Zee 82) TRm 49) (R (R ZMt (R (R Tksb (R (R (R (R (R (R (R (R (R (R (R (R ZGt (R (R (R (R ZEt (R ZIt (R ZCt (R Tst (R (R (R ZCg (R ZBg (R (R (R (R (R ZRt (R (R (R (R ZVt (R ZOt (R Tkj (R (R (R Zki (R ZQc (R Tun (R (R (R Zrg Tro 89) ZVb 74) Zxh 94) 113) 10) 30) Zfj 99) ZPd 16) 35) 36) 48) TJpb 34) Tyl 100) Twl 112) 107) ZMe 4) ZLe 24) Zve 83) Zsc 43) 19) 11) TDf 25) ZUh 31) 29) 12) 27) 20) TTg 76) TNg 91) TSg 84) 90) (R (R (R (R (R (R (R ZEt (R (R ZYe (R ZIt (R (R (R ZBg Tapb 31) Tzf 25) Zve 19) 27) 83) TPg 91) 84) Zke 20) Tob 68) Tqb 88) Zee 82) ZQg 28) TJo 116) 26) TJo 116) ZQg 28) Zzl 44) TVob 122) Zee 82) Zgq 140) ZQq 155) Zcr 160) Znr 164) ZHp 208) 207) TTub 59) 32) TRvb 96) 92) TRvb 96) TTub 59) Zcr 160) ZQq 155) Zgq 140) ZHp 208) 207) TVob 122
  have TSyb:= R Zgr ZLp 215
  have TUyb:= R Twob (R TgF ZUi 34) 178
  have TVyb:= R Ten TRm 49
  have Tgzb:= R TBk Tmk 41
  have Tizb:= R (R (R (R (R ZVt (R Ten (R ZTr (R (R Tipb Zns 190) ZIp 210) 209) 178) 48) (R (R ZRt (R (R (R (R ZOt (R ZPt (R (R (R (R Zxn u52 52) TgF 178) ZUi 34) Tmk 41) 42) 36) TBl 106) TFl 100) Zzl 44) 43) Twl 107) 112) TCyb 18) TRm 49) TRn 54
  have Tjzb:= R Tizb ZVb 10
  have Trzb:= R Tzk Tmk 41
  have Tszb:= R Tzk ZUi 34
  have Twzb:= R (R Tim TPa 78) TRa 102
  have TEzb:= R TBe ZKf 24
  have TFzb:= R (R Zkl Zsc 11) TAo 59
  have TTzb:= R Zwr (R Ttnb ZHp 208) 207
  have TXzb:= R (R Tio Zfs 185) ZMp 205
  have TZzb:= R ZFr (R ZTq ZKp 214) 213
  have TcAb:= R (R (R Zse (R u65 Zbe 65) 81) Zys 66) TQa 86
  have TeAb:= R TNsb (R Zds ZKp 214) 184
  have TiAb:= R (R TPf (R Tbw THD 178) 154) Zke 18
  have TjAb:= R ZRq ZIp 209
  have TkAb:= R TBm Zyk 40
  have TlAb:= R TkAb ZGl 44
  have TmAb:= R TRf Zbc 10
  have TpAb:= R (R (R ZLj Tyl 108) TAn 116) TVi 99
  have TrAb:= R (R TpAb Tob 68) Trb 104
  have TtAb:= R Tyfb TAl 108
  have TxAb:= R (R (R Thm Tsm 112) TRa 102) TPa 78
  have TGAb:= R ZMr TgJ 208
  have TKAb:= R TQo TOn 54
  have TLAb:= R Tst Tih 29
  have TMAb:= R ZZc Zjc 74
  have TPAb:= R Zqs (R TPf THF 154) 216
  have TWAb:= R Txm TBl 112
  have TYAb:= R (R TQo Zms 190) ZHp 207
  have TiBb:= R TSo Tlh 30
  have TnBb:= R (R (R (R (R ZCi TOg 92) TJh 95) Tpb 80) Tqb 88) Tdp 128
  have TgCb:= R (R ZIt (R (R THt (R (R ZRt (R Twzb (R (R (R (R (R (R (R (R (R ZCi (R ZBi (R TAh TRg 90) 94) 92) TPa 78) TQa 86) Tpb 80) Tqb 88) Tdp 128) (R (R Tst (R (R (R (R TSo (R ZGt (R (R (R (R (R Zyi (R ZDi TWo 128) 95) Tpb 80) Tqb 88) TRg 92) Zxh 94) 90) 30) TiBb 26) (R (R Zls (R Zms (R (R (R (R (R (R TMo (R (R (R (R ZOt (R ZVt TkAb 48) 36) TBl 112) TDl 100) Zzl 44) 108) (R (R (R (R ZCg Tfvb 11) TVg 76) ZQg 28) TAo 59) 92) ZMr 176) ZPq 155) ZHp 208) ZMp 205) 207) 206) Tvo 122) 190) TDf 25) 29) ZTh 31) 95) Zjm 46) ZBm 47) 106) 43) TxAb 107) 56) Tdp 128) 27) TnBb 91
  have TiCb:= R (R TFzb (R ZBr (R (R TCm ZLr 176) ZMp 206) 205) 171) ZPd 16
  have TjCb:= R TPf TXX 154
  have TJCb:= R (R (R (R TMAb TEl 108) TTg 92) Tob 68) Tpb 80
  have TNCb:= R (R (R (R (R (R Twzb (R (R (R (R (R TKo TWAb 108) (R (R (R ZMt (R THt (R (R (R ZEt (R (R (R TSo (R Zms (R (R (R TTh Tapb 31) Zcr 160) ZHp 208) 207) 190) ZKf 24) ZUg 28) 20) TBn 84) TLAb 30) 56) 32) TgCb 96) Zjm 46) 116) Tab 79) Tcb 103) Tvo 122) 106) TxAb 107) (R Txm ZYm 112) 128) Tab 79) Tcb 103) TxAb 107
  have TUCb:= R (R TNo (R ZZc (R (R (R ZEt (R TQf ZXg 28) 20) ZVb 10) TCn 84) 74) 116) TQg 92
  have TUDb:= R ZGt (R Tst (R (R ZMt (R (R (R ZIt (R Twzb (R (R THt (R (R ZRt (R (R (R TRK (R (R Zms (R Zns (R (R (R (R (R (R (R ZVt (R (R (R TKo (R TMo (R (R (R (R ZCt (R ZEt (R (R (R ZOt (R ZXt (R THt (R (R TrY Zke 18) ZZa 4) 56) 50) 36) Txn 114) TAn 100) 20) 12) TPg 84) TQg 76) ZQg 28) 92) 116) ZYm 128) TBl 108) 112) (R (R (R (R (R TBm (R TCm (R (R (R ZOt (R ZCt (R TUCb TDl 108) 76) 100) ZPd 12) Zyk 36) 16) 40) (R (R (R (R (R (R ZCt (R ZOt TUCb 100) 76) ZDl 36) ZEl 12) Zzl 108) Tob 68) Tpb 80) 44) Tob 68) Tpb 80) Tvo 122) 48) ZLq 154) ZMr 176) Zyq 148) ZIp 209) ZHp 208) 210) 207) TAf 25) 190) Zjm 46) ZBm 47) 43) TxAb 107) 56) Tvo 122) 106) 91) TNCb 27) Tqh 30) 32) TgCb 96) 29) 26
  have TdEb:= R Zpg Tzh 94
  have TwEb:= R (R (R (R (R Twzb (R (R (R (R (R ZIt (R TUDb (R (R (R (R (R (R ZIt (R TUDb (R Twzb (R (R (R (R TVR TWAb 108) Tab 79) Tcb 103) TxAb 107) 106) 90) 91) TNCb 27) (R (R TTK (R ZGc (R TdEb Zic 74) 73) 75) TWo 95) 128) TJCb 76) TGf 89) TNg 92) 90) 91) TNCb 27) TgCb 96) Tvo 122) TxAb 107) 106) TPa 78) TQa 86) Zbt 67) Tab 79
  have TBEb:= R (R TKAb Zms 190) ZHp 207
  have TCEb:= R ZPr ZKp 213
  have TDEb:= R TZa ZVp 135
  have TLEb:= R Zzr (R TQf TaF 154) 213
  have TPEb:= R Tcl Ttk 105
  have TREb:= R Zcs ZJp 211
  have TeFb:= R (R (R (R (R (R (R Thm (R Zgn Tcp 128) 112) TRa 102) TPa 78) Tpb 80) (R (R (R Thm TRa 102) TPa 78) (R (R (R Tim TBl 106) TPa 78) TRa 102) 112) 108) Trb 104) TwEb 111
  have TfFb:= R Ttn Txn 116
  have TiFb:= R TkAb ZDl 44
  have TnFb:= R ZUq ZLp 215
  have TrFb:= R (R Ttv Ttk 105) ZLl 108
  have TsFb:= R Zor ZIp 209
  have TvFb:= R (R TVnb (R (R Zns (R ZCg TjAb 155) 210) ZRg 28) 190) Tzf 25
  have TwFb:= R Zhq ZIp 209
  have TxFb:= R ZTr ZIp 209
  have TAFb:= R Zxr Tqv 209
  have TBFb:= R Tzk TAFb 170
  have TDFb:= R Zxr ZIp 209
  have TEFb:= R (R TBFb ZUi 34) TNn 54
  have TFFb:= R (R (R (R (R ZMj ZZi 98) Tob 68) Trb 104) Tyn 116) TDl 108
  have TIFb:= R Tbo ZKf 24
  have TNFb:= R Tzk (R Tgn TfF 178) 170
  have TOFb:= R TPf TAf 25
  have TVFb:= R (R Zdl Txa 98) Tva 74
  have ThGb:= R (R (R Tio TDf 25) (R TFzb (R ZCr (R Zgs ZHp 207) 208) 171) 185) TAo 59
  have TkGb:= R (R (R Tio Tnk 41) (R Zis (R Tdn TMv 178) 212) 185) ZUi 34
  have TnGb:= R (R Tszb Tnk 41) ZGl 44
  have TpGb:= R (R Zcl Txa 98) Tva 74
  have TuGb:= R (R TBm Zuj 40) Zvj 44
  have TzGb:= R ZDn Txa 98
  have TAGb:= R (R ZDn (R ZBn (R Zbj TMj 102) 118) 98) TzGb 66
  have TEGb:= R Trzb ZAl 44
  have TLGb:= R Tpu (R TBu TAo 43) 27
  have TMGb:= R Ttg Tne 83
  have TVGb:= R TYo Tdp 128
  have TWGb:= R TOo TCn 116
  have TaHb:= R (R TLo Tzn 116) Tuo 122
  have TbHb:= R TNo Tuo 122
  have TfHb:= R ZCn (R ZFn Tko 122) 113
  have TgHb:= R Tsn Tko 113
  have TnHb:= R TQo TUl 46
  have TxHb:= R ZLf (R TOa (R ZHq TDv 196) 134) 152
  have TyHb:= R TKAb TUl 46
  have TzHb:= R Tea (R Zzp ZAp 195) 129
  have TAHb:= R TbHb Tzn 116
  have TOHb:= R Tap ZBm 111
  have TPHb:= R Tap Ttm 111
  have TQHb:= R TZa (R ZTp Zyp 193) 135
  have TTHb:= R ZLq ZIp 209
  have TWHb:= R ZYr ZJp 211
  have TYHb:= R (R TUh ZYg 28) ZPd 16
  have TiIb:= R Zse Twa 66
  have TjIb:= R Zte Twa 66
  have TkIb:= R Zue Twa 66
  have TlIb:= R Zej Txa 66
  have TmIb:= R Zcj Txa 66
  have TnIb:= R Zdj Txa 66
  have ToIb:= R ZUd Tpb 72
  have TpIb:= R (R ZPf u120 120) Tqb 72
  have TqIb:= R Zbj Txa 66
  have TrIb:= R ZHc TEa 67
  have TsIb:= R ZJe TFa 67
  have TtIb:= R ZGc TEa 67
  have TuIb:= R ZFc TEa 67
  have TzIb:= R ZTd Tpb 72
  have TAIb:= R Znc Tva 66
  have TBIb:= R Zmc Tva 66
  have TCIb:= R Zlc Tva 66
  have TDIb:= R Tjk Trb 72
  have TEIb:= R (R ZCk u120 120) Trb 72
  have TGIb:= R Zsj TGa 67
  have THIb:= R (R (R (R TEnb TPg 92) Tob 68) Tqb 88) TBn 116
  have TIIb:= R (R (R (R ZDn Tzn 116) Zre 82) TWm 113) Tyo 122
  have TJIb:= R (R (R Zbl Tul 108) Ttk 105) Tvo 122
  have TLIb:= R (R TbHb Tyl 108) Tyn 116
  have TMIb:= R Zdc Tra 2
  have TNIb:= R (R (R Tun TBn 116) Tke 83) TZm 113
  have TPIb:= R ZXi Tta 2
  have TQIb:= R (R Zij u51 51) TCa 3
  have TRIb:= R TRi TCa 3
  have TTIb:= R (R Zye u51 51) TBa 3
  have TVIb:= R Zec Tra 2
  have TbJb:= R (R (R Zll ZFl 44) Zsc 11) TAo 59
  have TcJb:= R (R TQo (R Zns (R (R Ten ZTr 178) ZIp 209) 210) 190) TNn 54
  have TdJb:= R TkGb TRm 49
  have ThJb:= R TOa ZPp 134
  have TsJb:= R Tio Zjs 185
  have TtJb:= R Tio Zks 185
  have TxJb:= R ZFr ZKp 213
  have TzJb:= R (R ZPb ZZp 137) ZKp 213
  have TAJb:= R Zkq ZLp 215
  have TBJb:= R ZZq ZLp 215
  have TCJb:= R ZHr ZMp 205
  have TEJb:= R ZIr ZHp 207
  have TGJb:= R (R Tio Zgs 185) ZHp 207
  have THJb:= R (R Tio Zhs 185) ZIp 209
  have TKJb:= R Zaq ZCp 197
  have TMJb:= R (R Tea ZBp 129) ZCp 197
  have TNJb:= R (R TOa ZQp 134) ZDp 199
  have TSJb:= R Toa TEa 67
  have TXJb:= R Toa TFa 67
  have TYJb:= R Toa TGa 67
  have TqKb:= R Tjb (R u65 ZAa 65) 67
  have TrKb:= R Tjb (R u65 ZBa 65) 67
  have TsKb:= R Tjb (R u65 ZCa 65) 67
  have TvKb:= R (R Zbb TDa 67) Tua 66
  have TxKb:= R (R Toa Zss 67) ZHa 66
  have TzKb:= R (R Toa TDa 67) Tua 66
  have TAKb:= R (R Toa Zat 67) Zxs 66
  have TBKb:= R (R Toa Zbt 67) Zys 66
  have TDKb:= R (R Toa (R Zut u109 109) 67) TAs 66
  have TEKb:= R (R Toa (R Zlt u93 93) 67) Tqs 66
  have TFKb:= R (R Toa Zft 67) ZCs 66
  have TGKb:= R (R Toa Zyt 67) ZWs 66
  have THKb:= R (R Toa Zdt 67) ZAs 66
  have TIKb:= R (R Toa Zht 67) ZEs 66
  have TJKb:= R (R Toa Zpt 67) ZMs 66
  have TKKb:= R (R Toa Zwt 67) ZUs 66
  have TLKb:= R (R Toa Zjt 67) ZGs 66
  have TMKb:= R (R Toa Znt 67) ZKs 66
  have TNKb:= R (R Toa Zqt 67) ZOs 66
  have TOKb:= R (R Toa Zst 67) ZQs 66
  have TPKb:= R (R Toa (R ZAt u120 120) 67) TGs 66
  have TQKb:= R (R Tsn TYi 99) TYm 113
  have TRKb:= R (R (R (R TBk (R TTo TbX 190) 170) Tam 46) Tmk 41) ZAl 44
  have TTKb:= R TCu TUl 45
  have TUKb:= R TDu TTKb 48
  have TWKb:= R (R TXh Zah 28) ZPd 16
  have TaLb:= R TPf Zke 18
  have TbLb:= R TaLb ZXg 28
  have TeLb:= R (R TTgb TDl 108) Tvo 122
  have TiLb:= R Zqg (R Zpg (R TjIb TXe 86) 94) 82
  have TmLb:= R Tdw Zke 18
  have ToLb:= R Zbu (R Zxu TQg 91) 76
  have TsLb:= R (R Zsg Tva 74) Twa 82
  have TwLb:= R (R (R TmLb (R TRo TCX 190) 154) TNn 54) Tlh 30
  have TELb:= R TDKb (R TKKb TUl 48) 45
  have TLLb:= R Zcl (R ZZk (R u70 Ztd 70) 110) 74
  have TPLb:= R TYu (R Zrv TUl 48) 45
  have TeMb:= R (R (R Zdb TDa 67) Tua 66) Tob 72
  have TfMb:= R Tsn TYm 113
  have TgMb:= R TrIb Tnd 79
  have TjMb:= R TzGb Twa 82
  have TlMb:= R (R Thv TRn 50) TOn 56
  have TmMb:= R Tdn TRm 49
  have TnMb:= R ZXt Tjzb 50
  have TqMb:= R (R Tel TSJb 75) TYJb 99
  have TtMb:= R (R (R TVFb Thm 110) TSa 78) TUa 102
  have TvMb:= R ZOu TRn 50
  have TAMb:= R (R TTh Tih 30) ZUh 31
  have TEMb:= R (R ZLj TYj 99) TXj 104
  have THMb:= R ZBg TDf 25
  have TIMb:= R (R TbLb TAf 25) Zyh 30
  have TKMb:= R Tlu (R ZCu ZCm 43) 45
  have TQMb:= R TMo TVg 92
  have TTMb:= R TiO THl 108
  have TXMb:= R (R (R (R TDKb TrKb 81) TqKb 73) TsKb 97) TBt 72
  have TZMb:= R Zxv (R Zsv (R Tdv ZCm 45) 43) 48
  have TgNb:= R (R TQMb TEl 108) Tvo 122
  have TiNb:= R TMo TQg 92
  have TsNb:= R TNsb ZKf 24
  have TCNb:= R (R TAGb TId 82) Tna 97
  have TINb:= R (R (R Tch (R (R (R TNl (R TMl (R (R (R (R TBv Tvj 38) Txj 33) Zdd 9) Zbd 14) 37) 13) TMe 17) TKe 22) 21) ZJr 173) ZYq 157
  have TMNb:= R TWKb ZKf 24
  have TSNb:= R Tug ZBc 75
  have TUNb:= R TiIb TYe 86
  have TWNb:= R ZDn (R ZAn TUNb 118) 82
  have TZNb:= R Tdl ZBc 75
  have TdOb:= R Txob ZHl 44
  have TfOb:= R (R TBm ZJl 44) Zyk 40
  have ThOb:= R TQMb TAl 108
  have TjOb:= R (R TdOb TcF 170) Zbc 10
  have TnOb:= R TiO Tyl 108
  have TpOb:= R (R (R TPf Zie 18) ZBh 30) TAf 25
  have TqOb:= R Thn Zke 18
  have TrOb:= R Tmj ZZa 4
  have TuOb:= R ZDn (R ZAn (R TUNb TId 81) 118) 82
  have TwOb:= R (R TXJb TqKb 73) TsKb 97
  have TDOb:= R (R TYHb (R TQf TMR 154) 160) Zbc 10
  have TJOb:= R ZQs (R ZAs ThOb 76) 107
  have TKOb:= R ZWs Txn 114
  have TMOb:= R (R Zcu TOg 91) TVg 76
  have TUOb:= R ZIt (R ZCt (R ZRt (R (R (R (R (R ZYc TQg 92) ZBc 75) Tob 68) Tpb 80) TAl 108) 107) 76) 91
  have ThPb:= R TOo TAn 116
  have TiPb:= R ThPb THl 108
  have TkPb:= R (R TBk ZYb 10) (R u57 ZHk 57) 41
  have ToPb:= R TBv Zfe 17
  have TqPb:= R TOFb (R ToPb TpOb 22) 18
  have TCPb:= R Zps (R TCm TCEb 176) 214
  have THPb:= R (R TiNb TEl 108) Tvo 122
  have TJPb:= R (R TUu TUl 45) Tam 42
  have TKPb:= R ZFu TRn 50
  have TLPb:= R Ttv Tyl 108
  have TPPb:= R (R (R (R TIKb TrKb 81) TsKb 97) TqKb 73) ZGt 72
  have TRPb:= R (R TUh ZPd 16) Tih 30
  have TUPb:= R (R (R TQf ZZb 10) ZCh 30) TAf 25
  have TXPb:= R (R Tjv Tyn 116) TWm 113
  have TlQb:= R (R (R TTh ZXg 28) ZKf 24) Zyh 30
  have TmQb:= R TTgb THl 108
  have TnQb:= R TmQb TQg 92
  have ToQb:= R Tjv TAn 116
  have TpQb:= R ZDn Txn 116
  have TrQb:= R (R TNo Tyn 116) Tuo 122
  have TsQb:= R (R (R TDOb Zyh 30) TAf 25) ZYg 28
  have TtQb:= R TbHb Txn 116
  have TuQb:= R (R (R Ttpb Zuk 39) Zxk 38) Tnb 8
  have TvQb:= R TQf TCX 154
  have TBQb:= R (R ZBn (R ZEn (R TqIb Tyn 100) 98) 116) Tuo 122
  have TDQb:= R ZQq TgJ 208
  have TEQb:= R TrQb THl 108
  have TNQb:= R (R (R (R (R ZDn (R Zcl Tqo 105) 113) ZZi 98) Tyn 116) TDl 108) Tuo 122
  have TOQb:= R TiBb TCPb 190
  have TTQb:= R (R TWh ZPd 16) Zah 28
  have TZQb:= R (R TRo TQn 54) Tmh 30
  have TdRb:= R (R TSo Tnh 30) Tdm 46
  have TjRb:= R (R (R Tlj (R Tmj (R TRIb Tni 33) 34) 35) ZZa 4) ZJl 44
  have TCRb:= R (R (R Zgn Trb 104) Tpb 80) (R (R (R Zhn TwEb 110) Trb 104) Tpb 80) 111
  have TDRb:= R (R (R Tdn TNn 54) TRm 49) ZUi 34
  have THRb:= R (R Tio Zis 185) TMv 212
  have TIRb:= R TiO TFl 108
  have TKRb:= R (R TVyb TNn 54) Zke 18
  have TMRb:= R ZMq (R TKRb TMv 178) 212
  have TORb:= R TpA Tuo 122
  have TQRb:= R TUnb ZYg 28
  have TSRb:= R Zqs TBJb 216
  have TURb:= R Zls (R TMl TCJb 173) 206
  have TcSb:= R TNl Tnk 41
  have TfSb:= R (R Zel Txa 98) Tva 74
  have TgSb:= R ZZc ZSd 80
  have TlSb:= R (R TQf TCf 25) ZWb 10
  have TrSb:= R ZCg (R ZDg Thf 19) 31
  have TtSb:= R (R Trv Tid 15) TSj 39
  have TuSb:= R ThOb Tdp 128
  have TySb:= R (R (R TQf (R TBk TbF 170) 154) TXl 46) Tlh 30
  have TASb:= R (R TtSb TEv 196) TCa 3
  have TKSb:= R Tdn THRb 178
  have TPSb:= R (R (R Ten (R TPf Tgo 25) 49) TTHb 154) TxFb 178
  have TUSb:= R (R TXh ZMd 16) Tsh 30
  have TYSb:= R (R TKRb THRb 178) TRm 49
  have TbTb:= R (R (R TPSb Zke 18) ZXg 28) Tqh 30
  have TdTb:= R (R ZBn Zre 82) Tyo 122
  have TeTb:= R Zel Tvo 122
  have TgTb:= R Tyob ZCl 44
  have TkTb:= R (R (R (R TCk TLEb 170) Zbc 10) ZCl 44) Tmk 41
  have ToTb:= R (R TdOb Zkm 46) Tnk 41
  have TqTb:= R Zll (R ZCr TGJb 208) 171
  have TwTb:= R ToIb Tld 79
  have TATb:= R (R (R TpGb Tul 108) Tmo 122) Tso 105
  have TBTb:= R TEKb ZUh 29
  have TLTb:= R Zls TXzb 206
  have ToUb:= R (R (R (R TEKb TRK 29) Tfa 73) Tga 81) Tha 97
  have TEUb:= R (R (R (R (R (R (R (R (R TBQb (R ZDn (R (R (R (R ZMs (R TNsb (R TFKb ZKf 20) 24) 36) Tzn 84) Zeo 54) Tyn 100) 116) 118) Twa 82) Tfa 73) TUa 102) Tga 81) Tha 97) Txa 98) Tro 113) Tmo 122
  have TFUb:= R ZWs TRm 50
  have TmVb:= R TNo TCn 116
  have TVVb:= R (R (R (R (R (R TPKb (R ZMs TEFb 36) 56) TCn 100) Tfa 73) Tga 81) Tha 97) Tam 46
  have TvWb:= R ZWs TpQb 114
  have TWWb:= R (R ZUs (R ZQs (R (R (R (R (R (R (R (R (R (R ZOs (R (R (R (R ZUs (R (R (R (R (R ZKs (R ZQs (R ZGs (R (R (R (R (R ZOs (R (R (R (R ToUb (R Zns (R Zos (R (R THJb (R TPKb (R TFUb TEUb 114) 56) 49) TREb 184) 212) 210) 190) ZQf 25) Tmk 41) Tam 46) 42) TVFb 106) Tso 105) Tmo 122) TAo 59) 27) 43) 32) (R (R ZQs (R (R (R (R ZOs (R ZUs (R (R (R (R (R (R (R TLf (R TsLb TRg 92) 90) Tfa 73) Tga 81) Tmo 122) (R (R (R ZEs (R (R TLo (R (R ZMs (R (R TSo Tam 46) (R Zns (R (R (R Tzk (R TKOb ZUi 50) 34) TDFb 170) Tmk 41) 210) 190) 36) TAn 100) 116) TRg 92) 90) (R (R (R TLf Zeg 90) Tfa 73) Tga 81) 26) Zxh 30) 94) ZAl 44) Tam 46) 48) 42) TVFb 106) Tso 105) Tmo 122) 43) Tdp 128) 96) Tha 97) Tga 81) Tfa 73) 48) (R (R TMKb (R TvWb (R (R (R (R (R (R TIKb (R (R (R (R (R (R (R TiE Tmo 122) TOg 92) (R (R TFKb (R (R (R ZAs (R (R ZMs (R (R Tzk (R Zyr (R (R TqOb (R TPKb TNn 56) 54) TMv 178) 212) 170) ZUi 34) 36) (R TmQb Tmo 122) 100) 76) (R TjOb ZZg 28) 12) Zke 18) 20) TVVb 84) 116) ZQf 25) Tmk 41) ZAl 44) Tam 46) 26) TGf 90) Tha 97) Tfa 73) Tga 81) TOg 92) 50) 96) (R Tqs (R (R (R (R (R TIKb (R ZOs (R (R (R TRK (R Zns (R Zos (R (R (R (R Tzk (R (R ZAs (R (R (R ZWs (R (R (R ZCs (R TJKb (R TmVb THl 108) 100) 84) ZUi 36) TIMb 20) 50) (R TGs TEUb 56) 114) TQg 92) 76) TdOb 12) 34) TREb 184) TTHb 154) TDFb 170) 212) 210) 190) Tmo 122) Tam 46) 42) 26) TGf 90) Tha 97) Tfa 73) Tga 81) 29) 32) 91) ZAl 44) Tmk 41) 42) TVFb 106) Twa 82) Tfa 73) Tga 81) Tha 97) Txa 98) Tro 113) Tmo 122) Tso 105) 43) 48) (R (R Thm TUa 102) TSa 78) 110
  have TcXb:= R TJKb TAn 100
  have TyXb:= R TLv TAo 59
  have TGXb:= R (R (R (R TFzb (R TQf (R ZJq TVgb 206) 154) 171) Zbc 10) ZCl 44) Tmk 41
  have TSXb:= R ZCs TBn 84
  have TqYb:= R (R (R (R TWWb (R (R (R (R (R (R ZEs (R (R TsLb (R ZGs (R Tzh (R (R TCQ (R (R THKb (R (R ZCs TOJ 84) ZWg 20) 12) TGl 76) 108) Tep 128) 96) 27) 94) TGf 91) 90) (R (R TWWb (R (R (R ZAs Taw 76) (R (R (R (R TWWb (R (R (R (R TMKb (R ZCs (R TOJ Tep 128) 84) 96) ZZg 20) ZYg 32) Tmo 122) 112) Tha 97) Tga 81) Tfa 73) 12) Tmo 122) 112) ZQg 92) 26) ZQg 92) TSa 78) TTa 86) Tmo 122) 112) Tha 97) Tga 81) Tfa 73
  have TrZb:= R (R (R (R (R (R (R (R (R (R (R TFKb (R TPKb (R (R TKSb (R (R (R (R Thn (R (R TCk (R Trzb (R (R (R TBv Tem 38) ZXb 9) Zac 14) 46) 10) Zje 22) 18) (R (R (R (R (R (R (R ZRr (R ZVr (R (R (R (R ZCg (R (R TFzb (R TbJb (R TCk (R TtSb (R TzHb ZXb 9) 196) 10) 35) 47) TrSb 23) 31) ThF 170) TVgb 171) Txv 155) 214) 206) ZHa 2) Zts 3) Zxs 8) TAo 59) Zsc 11) Tmk 41) 178) TTm 17) TSm 33) 49) TNn 54) 56) 20) TBn 84) ZUi 34) Tfa 73) ZHa 2) Tga 81) Tha 97) Zts 3) Zxs 8) TAo 59) Tmk 41
  have Tpac:= R TpGb TBl 108
  have Trac:= R (R Tpac Tmo 122) Tso 105
  have Tsac:= R (R (R TTh ZUg 28) ZUh 31) ZKf 24
  have TEac:= R TWWb (R (R (R (R ZAs (R (R (R (R (R (R (R TsLb Tzh 94) TTg 92) TSa 78) TTa 86) Tmo 122) (R TgSb TTg 92) 96) TGl 108) 76) (R TWWb (R (R ZOs (R (R (R ZQs (R (R ZGs (R (R (R (R Tqs (R (R (R ZGs (R (R TWWb (R ZQs (R (R (R TLo (R TMo (R (R (R (R ZOs (R ZMs (R (R (R (R TKOb TrZb 50) Zvr 170) (R (R ZGs (R (R (R (R (R (R (R ZCg (R TFzb (R (R TZo ZBm 111) ZTh 95) 47) 31) TVgb 171) Txv 155) ZQf 25) Tpo 125) TAo 59) Zsc 11) 27) TGf 91) 206) Tmk 41) 36) 42) TFl 100) TBl 106) Zzl 44) 108) 116) Tmo 122) ZQf 25) 43) 112) TqYb 28) 27) TGf 91) (R (R ZKs (R (R ZCg (R ZQq (R (R (R (R (R TtJb (R (R TKo (R TKOb (R (R (R (R (R TcXb TrZb 36) Tfa 73) Tga 81) Tha 97) ZCl 44) 50) 116) (R (R (R (R TFUb TjMb 114) TJo 116) Tro 113) Tmo 122) 108) 49) Tmk 41) Tmo 122) TnFb 216) TuE 170) 208) 155) ZUh 31) 32) TRg 96) 92) 29) TqYb 28) TAo 59) Zsc 11) 27) TGf 91) 43) ZQf 25) Tcp 128) 42) Trac 106) 112) 12) Tua 68) Tva 74) 112
  have TGac:= R TWWb (R Taw Tmo 122) 112
  have THac:= R TWWb Tcp 112
  have Txbc:= R (R (R (R TWWb (R (R (R (R (R TGac (R (R (R TPKb (R (R TWWb (R (R (R (R TKo (R TGac (R (R (R (R (R TIKb (R (R ZKs (R (R (R TFKb (R (R (R (R TXh (R Zdr (R (R TPf (R TKOb Zke 50) 18) TTHb 154) 210) 160) ZKf 24) ZQf 25) TqYb 28) 20) TWg 84) Tqh 30) 32) TVg 96) 26) TEac 90) Tha 97) Tfa 73) Tga 81) 92) 116) THac 128) Tmo 122) TGl 108) 112) (R (R ZVc (R (R TrIb (R TZo Tmd 95) 79) TgMb 111) 75) ZId 80) 16) 56) THac 128) TQg 91) 92) TGl 108) Tua 68) Tva 74) Tpo 125) 112) Tha 97) Tfa 73) Tga 81
  have TQbc:= R (R (R (R (R TIKb (R TWWb (R (R ZOs (R (R THKb (R ZQs (R (R (R (R (R (R (R TkTb (R TcXb ZUi 36) 34) Tfa 73) Tga 81) Tha 97) (R TEKb Tlh 29) 30) ZQf 25) TqYb 28) 43) 12) Txbc 76) 42) Trac 106) 112) 26) TEac 90) Tha 97) Tga 81) Tfa 73
  have Tucc:= R TxD TFl 108
  have TQcc:= R (R ZWs (R TGs (R (R (R (R (R TIKb (R TWWb (R (R ZOs (R (R THKb (R (R ZQs (R (R (R (R (R TkTb (R (R TJKb Tucc 100) ZUi 36) 34) (R (R (R (R (R (R (R TIKb (R TWWb (R (R ZOs (R (R THKb (R (R (R (R (R (R TMKb (R (R (R TKo (R TFKb (R (R (R ZMs (R TRf (R (R ZMq (R TqOb TMv 178) 212) ZUi 34) 154) 36) Zke 18) TFl 100) 20) 108) TOJ 84) Tep 128) 96) Tqh 32) Tmo 122) ZQf 25) TqYb 28) Zbc 10) 12) Txbc 76) 42) Trac 106) 112) 26) TEac 90) TNn 54) Tha 97) Tga 81) Tfa 73) TQbc 116) 30) TQbc 116) Tmo 122) ZQf 25) 43) TqYb 28) 12) Txbc 76) 42) Trac 106) 112) 26) TEac 90) Tha 97) Tfa 73) Tga 81) 56) 50) (R (R (R (R TpQb Twa 82) Txa 98) Tro 113) Tmo 122) 114
  have TPdc:= R (R (R (R ZWs (R TQcc (R (R ZOs (R (R (R (R (R (R (R (R (R ZWs (R TQcc (R (R ZOs (R (R (R (R (R (R (R (R TQf (R TRf (R (R (R TMKb (R ZCs (R (R (R Zbf (R ZUs (R (R (R (R TPKb (R TEk (R (R Zzr TeAb 213) TNn 54) 170) 56) ZGl 44) Tam 46) ZFf 24) 48) 88) TUg 92) TZI 112) 84) 96) Zke 20) Tqh 32) 18) 30) Twa 82) Tfa 73) Tga 81) Tha 97) Tua 68) ZQf 25) ZUi 34) 42) TATb 106) 107) 50) TjMb 114) Tro 113) Tmo 122) (R (R ZAs (R (R TNo (R (R (R ZKs (R TFKb (R TaLb Tqh 30) 20) 32) TWg 84) TVg 96) 92) TAl 108) 76) Zbc 12) 10) Tfa 73) Tga 81) Tha 97) ZQf 25) 42) TATb 106) 107) 50) TjMb 114) Tro 113) Tmo 122
  have TNec:= R TDKb TXl 45
  have Tcgc:= R TQcc (R (R ZOs (R (R (R (R (R (R (R (R ZWs (R (R TQcc (R (R (R (R (R (R (R ZWs (R TQcc (R (R ZOs (R ZMs (R (R TPdc (R ZMq (R ZNq (R (R (R (R (R ZCs (R (R TNo (R (R (R TEk (R ZUs (R TAs Zkm 45) 48) 46) Twl 112) Zzl 44) 108) (R TQcc (R (R ZOs (R (R (R (R (R THKb (R (R TEk TNec 46) ZIl 44) 12) TWg 76) Tfa 73) Tga 81) Tha 97) 42) TATb 106) 107) 92) 84) (R (R (R (R ZWs (R TQcc (R (R ZOs (R ZMs (R (R TqOb TRn 54) ZUi 34) 36) 42) TATb 106) 107) 50) TjMb 114) Tro 113) Tmo 122) 20) (R ZMs (R TPdc (R (R (R ZMq (R (R (R (R (R ZWs (R TQcc (R (R ZOs (R (R (R (R (R (R (R (R (R (R (R (R ZAs (R (R TNo (R (R (R ZKs (R TFKb (R (R ToUb (R TqOb (R TiAb (R (R (R (R TBv TTm 17) TSm 33) TTn 22) Tem 38) 49) 54) 46) Tqh 30) 20) 32) TWg 84) TVg 96) 92) TAl 108) 76) Zcc 14) ZYb 9) Zbc 12) Tfa 73) ZHa 2) Tga 81) Tha 97) Zts 3) Zxs 8) ZQf 25) ZUi 34) 42) TATb 106) 107) 50) TjMb 114) Tro 113) Tmo 122) TMv 178) 212) Zns 190) TTHb 210) 154) 36) 10) ThF 170) TMv 178) 214) 212) 154) ZUi 34) 36) 42) TATb 106) 107) 50) TjMb 114) Tro 113) Tmo 122) (R (R ZKj TVi 99) Tyl 108) 100) Tua 68) Txa 98) 107) (R (R TNo (R (R (R (R (R ZMs (R THKb (R ZUs (R (R (R (R TEk (R (R Tqs (R TPKb (R (R (R TQo (R ZFu TNn 50) 54) TiBb 26) Zns 190) 56) 29) TDFb 210) 170) Tam 46) Zbc 10) ZUi 34) 48) 12) 36) Twl 112) TAl 76) Tyl 100) Zzl 44) 108) ZQg 92) 28) 50) TjMb 114) Tfa 73) Tga 81) Tha 97) Tro 113) Tmo 122) Zeg 90) 42) TATb 106) 107
  have Tqgc:= R (R (R ZXc ZBc 75) Tua 68) Tva 74
  have TEgc:= R (R (R TQcc (R (R (R (R (R TMo (R (R ZAs (R (R ZGs (R (R TMKb TuSb 96) ZRg 32) 27) Tqgc 91) 76) (R (R (R (R (R TMKb Tdp 96) ZYg 32) Tfa 73) Tga 81) Tha 97) 12) 128) Tfa 73) Tga 81) Tha 97) Tmo 122) 107) ZQg 92) (R Tcgc (R TQcc (R (R (R (R (R THKb (R TSXb ZZg 20) 12) TAl 76) Tfa 73) Tga 81) Tha 97) 107) 116) 108
  have TKgc:= R (R TEk (R ZAr (R (R TRf (R TSXb Zke 20) 18) THF 154) 216) 170) ZUi 34
  have Tdhc:= R (R Tcgc (R TQcc (R (R ZOs (R (R (R (R (R (R (R (R (R ZMs (R THKb (R ZUs (R (R (R TKOb TKgc 50) Tam 46) Zbc 10) 48) 12) 36) Twl 112) TAl 76) Tyl 100) Zzl 44) Tfa 73) Tga 81) Tha 97) ZQf 25) 42) TATb 106) 107) 116) TEgc 28
  have Tehc:= R Tcgc Txn 116
  have TDic:= R (R (R (R Tcgc (R TcXb (R (R (R Tcgc (R TQcc (R (R ZOs (R (R (R (R (R (R ZWs (R (R TQcc (R (R ZOs (R (R ZWs (R (R (R (R Tcgc (R (R (R (R (R (R (R TMo (R (R TQcc (R (R ZOs (R (R ZWs (R (R (R Tcgc (R (R (R (R (R TPKb (R (R (R TFKb (R (R TqOb (R TPf THD 154) 178) Zke 18) 20) TBn 84) TNn 54) 56) Tfa 73) Tga 81) Tha 97) ZQf 25) 116) TEgc 28) ZUi 34) 50) Tehc 114) 42) TATb 106) 107) (R (R TMKb (R TJOb (R (R (R (R TFKb (R TKgc (R (R (R Thn (R TRf THD 154) 178) (R u62 Zhp 62) 54) Zke 18) 46) 20) ZIl 44) Zbc 10) TUg 84) 12) 96) Tqh 32) 30) 92) Tfa 73) Tga 81) Tha 97) Tmo 122) ZQf 25) Zfl 43) 116) TEgc 28) Tdhc 108) ZUi 34) 50) Tehc 114) 42) TATb 106) 107) (R (R (R ZUs (R (R (R TKgc (R (R ZAs (R ZZc (R ZXc (R (R ToIb Tdp 96) Tjd 79) 75) 80) 76) Zbc 12) 10) ZGl 44) Tam 46) 48) Tcp 112) THo 92) 128) 50) Tehc 114) Tua 68) Tva 74) TSa 78) ZQf 25) 42) TATb 106) 107) 116) TEgc 28) Tdhc 108) 36) 116) Tfa 73) Tga 81) Tha 97
  have TEic:= R TMo TWg 92
  have TMic:= R ZZe (R Zbf (R TpIb (R u71 ZCf 71) 87) 88) 83
  have TTkc:= R (R ZEs (R (R ZGs (R Tqs (R TQcc (R (R ZOs (R (R (R (R (R (R (R (R (R THKb (R TFKb (R ZKs (R (R (R (R (R TKo (R (R TQcc (R (R ZOs (R (R (R (R ZWs (R (R ZEs (R (R ZGs (R Tqs (R (R ZKs (R (R (R (R (R (R TFKb (R (R THKb (R ZUs (R (R (R (R (R TPKb (R (R (R ZMs (R TTQb (R (R (R (R Zdr (R Tmj TsFb 164) 210) ZUi 34) ZZa 4) Zyk 40) 160) 36) ZKf 24) (R (R (R (R ZKj (R ZMj (R TEIb TWj 103) 104) 99) TUa 102) Tua 68) Txa 98) 100) 56) Tfa 73) Tga 81) Tha 97) ZHl 44) 48) 12) TTg 76) 20) TSg 84) Tfa 73) Tga 81) Tha 97) ZUh 31) 32) TRg 96) 29) 27) TGf 91) 90) TDic 26) 50) TjMb 114) Tro 113) Tmo 122) 42) TATb 106) 107) Tcp 112) 128) Tmo 122) (R (R (R ZEs (R (R ZGs (R Tqs (R (R ZKs (R (R (R (R (R TFKb (R (R (R TPKb (R (R (R TAMb (R Zcr (R (R (R ZWs (R TRo TNn 54) 50) TgJ 190) TpA 114) 208) 160) ZKf 24) Tih 30) 56) Tmo 122) ZQg 28) 20) TSg 84) Tfa 73) Tga 81) Tha 97) 32) TRg 96) 29) 27) TGf 91) 90) TDic 26) THo 128) 116) (R (R (R (R (R ZMs (R ZUs (R (R ZWs (R (R TPKb (R (R (R TTQb (R TrOb (R Zfr ToA 214) 164) 160) Zyk 40) ZKf 24) 56) ZUi 34) 50) TjMb 114) 48) 36) TJo 116) Twl 112) Tyl 100) Zzl 44) 108) ZUh 31) 32) 20) 12) TRg 96) TSg 84) TTg 76) Tfa 73) Tga 81) Tha 97) Tro 113) Tmo 122) 42) TATb 106) 107) 29) 27) TGf 91) 90) TDic 26
  have Tclc:= R TCQ Tep 128
  have Tdlc:= R Tclc Twl 108
  have TElc:= R (R ZEs (R (R (R TsLb (R (R TQcc (R (R ZOs (R (R (R (R (R TPKb (R (R TMKb (R (R ZUs (R (R TSo (R Zps (R (R (R TMo (R (R ZMs (R TlAb (R TXo ZBm 111) 47) 36) Tyl 100) 108) Tdp 128) TCEb 176) 214) 190) Tam 46) 48) Tdlc 112) 96) (R (R ZEs (R (R (R TsLb (R (R (R Tzh Zhi 96) TTa 86) TSa 78) 94) TTkc 92) Tmo 122) 90) TDic 26) 32) 56) Tfa 73) Tga 81) Tha 97) Tpo 125) 42) TATb 106) 107) Zxh 30) 94) TTkc 92) Tmo 122) 90) TDic 26
  have TMlc:= R (R TQo (R (R TGJb (R Tzk Ztn 34) 49) TuE 170) 54) TgJ 190
  have TOlc:= R TiFb ZCm 47
  have Thmc:= R (R (R (R Zqg TRg 92) Twa 82) Tva 74) TElc 89
  have Timc:= R TySb Zbc 10
  have Tjmc:= R TKAb Tam 46
  have TGmc:= R (R (R (R (R (R (R (R Zqg (R Zrg (R (R Tap Zqi 95) (R (R (R (R Zqg (R Zrg Zwi 94) 92) Twa 82) Tva 74) TElc 89) 128) 94) 92) Twa 82) Tva 74) TElc 89) (R (R Tbp (R TXo (R (R Zng Zui 92) Zsi 94) 128) 95) Tjo 125) 122) Twa 82) Tva 74) TElc 89
  have THmc:= R (R TXo Tdp 128) Tjo 125
  have TQmc:= R (R TJOb ZHl 12) ZAl 43
  have Txnc:= R (R (R (R ZAs (R TJOb (R ZCs (R TMo (R TLo (R (R (R (R ZOs (R ZWs (R TVVb Tmk 41) 50) 42) Zzl 44) (R TOJ Tuo 122) 114) TgNb 106) 116) 108) 84) 43) 76) ZSg 20) ZTg 12) ZQg 92
  have TGnc:= R (R (R (R (R (R (R (R TIKb (R (R (R (R Tqs (R (R (R (R (R (R TIKb (R (R TDKb (R (R ZOs (R (R (R TySb (R (R (R TySb (R (R ZAs (R (R TLo (R (R (R (R (R (R ZWs (R TPKb (R TFKb TYSb 20) 56) 50) TBn 84) Txn 114) Tfa 73) Tga 81) Tha 97) 116) TVg 92) 76) Zbc 12) 10) Tnk 41) (R (R TJOb TAo 43) Zbc 12) 59) 10) TQmc 44) Tnk 41) 42) TtMb 106) 45) Tzf 25) 26) TGmc 90) Tha 97) Tfa 73) Tga 81) THmc 122) 29) Tdp 128) ZQm 112) Txnc 28) 26) TGmc 90) Tha 97) Tfa 73) Tga 81) THmc 122) TlO 105) Tdp 128
  have THnc:= R Taw TVg 92
  have TNnc:= R Zen Zti 80
  have Teoc:= R Timc Tnk 41
  have Tuoc:= R (R ZAs THnc 76) ZTg 12
  have TEoc:= R ZGs (R (R (R (R (R (R TIKb (R (R ZUs (R (R (R ZUs (R (R (R Tap (R (R (R (R (R (R TIKb (R (R (R (R (R TDKb (R Tqs (R (R THKb (R (R (R (R (R (R (R TMo (R TNnc Tim 110) 92) Zcl 106) TUa 102) Tva 74) Txa 98) TSa 78) (R (R (R (R ZQs (R ZOs (R Timc Tqk 41) 42) 43) TBl 106) Twl 107) Zzl 44) 108) 12) THnc 76) 29) 45) Tga 81) Tha 97) Tfa 73) Tzf 25) 26) TGmc 90) Tha 97) Tfa 73) Tga 81) THmc 122) 95) TlO 105) Tdp 128) 112) TGnc 48) Tuoc 28) 112) TGnc 48) 26) TGmc 90) Tha 97) Tfa 73) Tga 81) THmc 122) 27
  have TGoc:= R (R ZUs Txnc 48) Tuoc 112
  have TKqc:= R ZGs (R (R (R (R (R (R (R TEoc (R (R (R ZGs (R TEoc (R (R (R (R (R (R (R (R (R TYo (R TIKb (R Tqs (R (R (R (R (R (R (R (R (R (R TDKb (R (R TIKb (R ZUs (R (R (R ZOs (R (R (R ZAs (R (R ZAi (R TOQb ZId 16) 80) TVg 92) 76) Teoc 12) TQmc 44) 42) TELb 46) TtMb 106) 48) 26) Thmc 90) 45) Tga 81) Tha 97) Tfa 73) (R (R (R ZQs (R THKb (R (R TNKb Tpac 106) TGXb 42) 12) 43) THnc 76) Tsm 107) 112) TGoc 28) Tlh 30) Tzf 25) Too 105) TAh 94) 29) 26) 125) Thmc 90) Tdp 128) TSa 78) TTa 86) ZBm 47) Tha 97) Tga 81) Tfa 73) 111) 27) (R TVGb Tjo 125) 122) (R (R (R (R (R (R (R Tjb Zus 67) Zys 72) (R (R (R TDKb (R (R (R (R ZEs (R Zqg (R Zrg Zqi 94) 92) 90) (R (R (R (R TDKb (R (R ZQs (R (R (R (R (R (R Tqs (R (R (R (R (R (R (R (R TINb (R (R THJb (R ZBg (R (R Twn Zve 83) Zin 113) 19) 49) TjAb 155) 210) ZHa 2) Zts 3) Zxs 8) TDf 25) Tlh 30) TGoc 28) ZBm 47) 29) TYj 99) TELb 46) Ttm 112) TAo 59) Tqk 41) 43) Tvm 107) 45) Tga 81) Tha 97) Tfa 73) 26) (R ZQs (R (R (R (R (R (R Tqs (R (R (R (R (R (R (R (R TIKb (R ZWs (R (R (R TINb THJb 210) TRm 49) Tlh 30) 50) 26) Tuo 114) Two 90) ZHa 2) Zts 3) Zxs 8) ZBm 47) TDf 25) 29) Tha 97) Tga 81) Tfa 73) TAo 59) Tqk 41) 43) 122) TELb 46) 45) Ttm 112) Tvm 107) 103) TLh 79) TKh 87) TWo 128) ZTh 31) 95) 111) Twa 82) Tfa 73) Tga 81) Tha 97) Tva 74) TElc 89) 27
  have TLqc:= R TNo TBn 116
  have TNqc:= R (R TgSb Tua 68) Tva 74
  have TUqc:= R TRo TvQb 190
  have TYqc:= R (R (R TfSb Thm 110) TUa 102) TSa 78
  have TArc:= R (R (R (R Zcl Ttk 105) Tvo 122) Tva 74) Txa 98
  have THrc:= R (R (R ZOs (R (R (R ZKs (R (R (R (R ZGs (R (R (R (R TQf (R (R (R (R ZWs (R (R (R (R (R TMo (R TKo (R Zph TBn 84) 116) 92) Zeg 90) TKqc 96) Tcp 128) Tuo 122) 114) (R TGs (R TTo TNn 54) 56) 50) Zns 190) TTHb 210) 154) Zbc 10) ZRg 28) Tzf 25) 27) ZIc 76) Twl 108) Tqh 30) 32) TKqc 96) (R (R (R TNec Tfa 73) Tga 81) Tha 97) 46) 42) TArc 106) Twl 108
  have TSsc:= R ZGs (R (R ZQs (R (R (R (R (R ZKs (R (R (R (R (R ZKs (R (R (R (R ZGs (R (R ZQs (R (R (R (R (R ZKs (R (R ZGs (R (R ZQs (R (R (R (R (R (R (R ZOs (R (R (R TGXb (R TQf (R (R ZNq (R (R ZNc (R (R Zen Tcp 128) ZId 80) 16) THO 140) 214) ZBm 111) 154) 47) ZCl 44) Zbc 10) 42) TeTb 106) Tva 74) Txa 98) ZRg 28) Tzf 25) Zsc 11) 43) THrc 107) 27) Tqh 30) 32) TKqc 96) (R (R TvFb TBTb 31) Zjm 46) 110) TAo 59) Zsc 11) 43) THrc 107) 27) Tha 97) Tga 81) Tfa 73) 32) TKqc 96) (R (R (R (R ZOs (R ZMs (R (R (R TkTb (R TQf (R ZJq (R ZNq (R (R (R Zll (R ZOc Zwj 4) 35) THO 140) TVgb 171) 214) 206) 154) 34) Tmk 41) Zbc 10) 36) 42) TFl 100) TBl 106) Zzl 44) 108) Tqh 30) ZRg 28) 32) TKqc 96) Tzf 25) TAo 59) Zsc 11) 43) THrc 107) 27
  have TTsc:= R TArc Tul 108
  have TWsc:= R (R ZKs (R ZGs (R Tqs ZUh 29) 27) 32) TKqc 96
  have Tduc:= R TVnb Zns 190
  have Tiuc:= R (R (R (R TQf (R Tduc TTHb 210) 154) Tam 46) Zbc 10) Tqh 30
  have Tuuc:= R ZGs (R (R (R ZKs (R (R (R (R (R (R ZUs (R (R TNKb (R ZGs (R (R ZKs (R (R (R ZKs (R (R (R (R (R (R ZUs (R (R ZGs (R (R (R (R TUh (R TNKb (R Zdr (R (R (R ZQs TyXb 43) TjAb 155) TTsc 107) 210) 106) 160) TDOb 42) ZRg 28) Tzf 25) 27) ZPd 16) 48) TSsc 112) Tqh 30) Tha 97) Tga 81) Tfa 73) 32) TKqc 96) (R (R (R (R (R ZUs (R (R (R TYqc (R (R (R (R ZQs (R ZMs (R (R (R TVnb (R (R (R TELb Tfa 73) Tga 81) Tha 97) 46) Zns 190) (R (R (R (R (R (R (R (R (R (R (R TPf (R ZDg (R (R (R (R (R Trv (R (R Zml Zsc 11) Zhj 35) 39) (R (R Trv ZFm 39) Tid 15) 47) TzHb 196) TEd 17) (R (R Zll Zgj 35) Trk 41) 33) 19) 18) TlSb 9) Tkhb 171) TjAb 155) TTHb 154) ZHa 2) Zts 3) Zxs 8) Tzf 25) TAo 59) Zsc 11) 210) 36) 43) TDl 100) Zzl 44) TTsc 107) 108) Tvo 122) ZRg 28) 48) TSsc 112) Tqh 30) ZWh 23) ZXh 15) 31) 32) TKqc 96) 27) 106) Tiuc 42) 48) TSsc 112) Tfa 73) Tga 81) Tha 97) ZRg 28) 32) TKqc 96) Tzf 25) 27
  have Twuc:= R (R (R TfSb (R Zal Tlo 105) 122) Tva 74) Txa 98
  have Txuc:= R TLqc TWg 92
  have Tyuc:= R TrIb Tjd 79
  have TDuc:= R (R (R (R ZXc (R ZZc Tyuc 80) 75) Tfa 73) Tua 68) Tva 74
  have TGvc:= R (R (R (R (R Zdr (R Zcr (R (R THJb (R (R TPf (R (R Tuv (R (R (R ZWs TBQb 114) Zeo 118) Zke 50) 54) Zin 113) 18) TgJ 190) 49) TTHb 154) 208) 210) Twa 82) TUa 102) Tha 97) Tqh 30
  have Tmwc:= R (R (R ZKs (R (R (R (R (R (R (R ZAs (R (R (R TDuc (R (R TFKb (R (R ZOs (R (R ZGs (R (R (R (R (R (R (R TUh (R (R ZVc (R (R (R TvFb (R Zen Zjm 110) 46) TgMb 111) Zoc 11) 75) ZId 80) 16) TGvc 160) Tua 68) Tva 74) ZRg 28) Tzf 25) TAo 59) 27) Tmk 41) 42) (R (R ZAs (R (R (R TpGb Tvo 122) (R (R ZAs (R (R TDuc (R Twuc (R (R (R ZKs (R (R ZGs (R (R (R (R (R (R (R (R (R (R (R TPf (R (R TFKb (R TvWb Zke 50) 20) TWg 84) 18) TXX 154) Tlo 122) Tqo 113) Twa 82) Tfa 73) Tga 81) Tha 97) Txa 98) ZRg 28) Tzf 25) 27) Tqh 30) 32) TKqc 96) Zjm 46) 110) 92) Zfl 107) 76) Tuuc 12) 105) ZUl 108) 76) Tuuc 12) 106) 20) TWg 84) 92) TGl 108) Zfl 107) 76) Tuuc 12) Tfa 73) Tga 81) Tha 97) Tcp 128) Tqh 30) 32) TKqc 96) TWsc 31
  have Tnwc:= R Zcr (R (R TVnb Zms 190) ZHp 207) 208
  have Tgxc:= R (R (R (R (R (R TOKb (R (R (R ZAs (R (R (R (R (R ZAs (R (R (R (R (R TOKb (R (R ZKs (R ZGs (R (R (R (R (R (R (R (R (R (R ZVc (R (R (R ZOs (R TDKb (R TUh (R Tnwc TXl 46) 160) 45) 42) ZId 16) TED 106) 80) Tfa 73) Tga 81) Tha 97) Tua 68) Tva 74) ZPl 108) Tqh 30) TBTb 31) ZRg 28) 27) 32) TKqc 96) 107) Tmwc 43) Tga 81) Tha 97) Tfa 73) 76) Tuuc 12) (R (R (R TXo (R (R Taw (R (R Zen ZSc 80) Tim 110) 92) Tjo 122) 125) Tcp 128) TTsc 106) 75) TUa 102) ZPl 108) 76) Tuuc 12) Tsm 111) 107) Tmwc 43) Tga 81) Tha 97) Tfa 73) TSa 78
  have Tpxc:= R (R (R Zns (R Zqs (R (R (R (R TPf (R ZAg (R TTh ZLe 24) 19) 18) TSyb 160) TjAb 155) TTHb 154) 216) 210) ZRg 28) Tzf 25
  have Tnyc:= R (R ZAs (R (R (R (R (R (R (R (R ZAs (R (R (R (R (R (R ZAs (R (R (R (R (R (R (R ZZc (R ZXc (R ToIb ZAc 79) 75) 80) Tua 68) Tva 74) TSa 78) (R ZVc (R (R (R ZKs (R (R (R ZUs (R (R ZAs (R ZGs (R (R (R (R (R (R ZOs (R TFKb (R (R TVnb Tpxc 190) Tam 46) 20) 42) TWg 84) TTsc 106) Tfa 73) Tga 81) Tha 97) 27) 76) Tuuc 12) 48) Tgxc 112) Tqh 30) 32) TKqc 96) Zoc 11) 75) 92) Tua 68) Tva 74) 76) Tuuc 12) Tgxc 112) TKqc 96) TAl 108) TWsc 31) 76) Tuuc 12) ToIb 80) TSa 78) Tgxc 112) TKqc 96) (R (R ZAs (R (R (R (R ZVc (R (R (R (R (R (R Tbp (R Tdl Too 105) 125) TwTb 111) Tgxc 112) TKqc 96) TSa 78) Tkd 95) 80) Tva 74) Tua 68) ZAc 75) 76) Tuuc 12) 79) TAl 108) 76) Tuuc 12
  have Tqyc:= R TBv (R u6 Zhf 6) 22
  have TMzc:= R ZGs (R (R ZKs (R (R (R ZQs (R (R (R ZUs (R (R ZAs (R (R (R (R (R (R (R (R (R (R (R TDuc (R (R TFKb (R (R TvFb (R (R (R (R (R (R TUh Zyh 30) ZUh 31) ZRg 28) (R ZVc ZId 80) 16) Zoc 75) TGvc 160) 11) Tam 46) 20) TWg 84) 92) (R (R ZUs (R (R (R ZAs (R (R ZQs (R (R ZKs (R (R ZUs (R (R ZMs (R ZGs (R (R (R (R (R THMb (R ZCg (R (R (R (R (R (R (R (R (R TiBb (R Zns (R Zls (R Zqs (R (R (R THJb (R (R (R (R Trzb (R TOFb (R (R Tch (R (R Tqyc ZPi 33) ZSi 38) 21) (R u1 ZXd 1) 17) 18) 34) (R (R TUh (R (R Tgzb TQc 10) (R u6 Zkd 6) 46) 16) (R (R Tgzb TTc 10) (R u6 Zmd 6) 46) 30) 14) TSyb 160) TRC 157) 49) TTHb 154) TDFb 170) 216) 206) 210) 190) Tam 46) ZHa 2) Zts 3) Zxs 8) Zyh 30) Tmk 41) ZAl 44) Ztc 9) 11) 19) ZRg 28) Tzf 25) TAo 59) ZUh 31) 27) 36) THl 100) 48) Tgxc 112) 32) TKqc 96) 43) Tnyc 107) 76) Tuuc 12) (R ZQq (R (R TiBb Tam 46) TgJ 190) 208) 155) 48) Tgxc 112) 108) Tmk 41) ZQk 106) Tfa 73) Tga 81) Tha 97) Tua 68) Tva 74) ZRg 28) Tzf 25) 76) Tuuc 12) 48) Tgxc 112) TAo 59) 43) Tnyc 107) ZUh 31) 32) TKqc 96) 27
  have TkAc:= R (R TBk TXl 46) Tnk 41
  have TlAc:= R TSo TXl 46
  have TxAc:= R (R ZEs (R (R (R (R (R Zrg (R (R (R Tzh TSa 78) TTa 86) TKqc 96) 94) Two 122) Twa 82) Tva 74) TElc 89) 90) (R (R (R (R TEKb (R (R ZAs (R (R (R (R (R TNKb (R (R (R (R (R (R TNKb (R (R TYqc Tvo 122) Tgxc 112) 106) TMzc 42) Tga 81) Tha 97) Tfa 73) TEl 108) 106) TMzc 42) Tfa 73) Tga 81) Tha 97) 76) Tuuc 12) 29) Tga 81) Tha 97) Tfa 73) 26
  have TFAc:= R Zcr TgJ 208
  have TKAc:= R (R (R (R (R (R TfHb TUn 118) Twa 82) TUa 102) Txa 98) TTa 86) Txn 116
  have TLAc:= R TpIb (R u71 ZDf 71) 87
  have TOAc:= R (R (R ZZe TPg 92) Tne 83) TBn 116
  have TRAc:= R TxAc (R (R TOAc Twa 82) Tua 68) 91
  have TSAc:= R (R (R (R Zqg Tva 74) Twa 82) Two 122) TElc 89
  have TJBc:= R ZCs TRAc 84
  have TMBc:= R THKb (R TJBc ZZg 20) 12
  have TqCc:= R TxAc (R Tqgc TAl 108) 91
  have TICc:= R (R TxAc (R (R (R THPb (R (R ZZc (R Twuc (R TYqc Zbn 112) 110) 80) TEl 108) 128) Tua 68) Tva 74) 91) Tvo 122
  have TWCc:= R (R Zkl ZCm 47) Tqk 41
  have TZCc:= R (R (R TMo Tcp 128) TBl 108) Tvo 122
  have TxDc:= R (R (R (R (R (R TIKb (R (R ZWs (R Tqs (R TPKb (R TJBc TwLb 20) 56) 29) 50) TKAc 114) 26) TSAc 90) Tha 97) Tfa 73) Tga 81) (R (R (R (R (R TNKb (R (R (R (R (R (R TIKb (R TMBc TICc 76) 26) TSAc 90) Tfa 73) Tga 81) Tha 97) ZQg 92) 106) (R (R (R (R (R (R (R TIKb (R (R ZWs (R Tqs (R Thsb Tlh 30) 29) 50) TKAc 114) 26) TSAc 90) ZQg 92) Tha 97) Tfa 73) Tga 81) (R Zns (R (R (R (R (R (R (R (R (R TIKb TMBc 26) TSAc 90) ZQg 92) Tha 97) Tfa 73) Tga 81) (R (R (R ZCs (R (R (R TxAc TMGb 91) ZQg 92) TElc 89) 84) (R (R (R TxAc (R Tug (R (R (R (R (R (R TIKb (R (R ZWs (R (R (R (R (R TMKb (R ZAs (R (R (R ZUs (R ZQs (R (R (R (R Zkl Tmk 41) (R (R TYo (R (R (R ZGs (R ZAs (R ZMs (R (R TMo (R (R Zeu TQg 76) TOg 96) 92) THl 108) 100) 76) 91) Tbw 36) Tjo 122) 125) Tco 49) 59) (R TAs ZCm 45) 47) Tdp 128) 43) 48) ZBc 107) (R (R TNqc TVg 92) TGl 108) 112) 76) 96) Zke 18) ZZg 12) ZXg 32) Ztg 27) 50) TKAc 114) 26) TSAc 90) Tha 97) Tfa 73) Tga 81) Zoc 11) 75) 91) TElc 89) ZQg 92) 20) (R TxAc (R (R (R (R (R (R (R TIKb (R TxAc (R (R (R (R ZKs (R (R ZCs (R (R (R (R (R (R ZXe TLAc 88) Twa 82) Tua 68) TTa 86) (R (R ZUc (R ZXc (R ToIb TGl 112) 108) 80) ZKg 75) 83) TNh 79) 84) ZXg 20) 32) Tua 68) Tva 74) TSa 78) 91) 26) TSAc 90) ZQg 92) Tha 97) Tfa 73) Tga 81) TJh 96) 91) 95) 76) Tkhb 171) TxFb 178) 210) 190) 42) Tga 81) Tha 97) Tfa 73) 28
  have TDDc:= R (R (R (R (R Tbw (R TRf (R (R TCk TbF 170) Tfo 41) 154) 49) ZUi 34) Zke 18) (R Tbw Tgo 49) 25) Zke 18
  have TFDc:= R TEKb TAf 29
  have TXDc:= R (R TRo Trh 30) TTn 54
  have TYDc:= R Tdw (R TiBb TCX 190) 154
  have TgEc:= R (R TxAc (R (R (R (R (R (R ZAs (R TOKb Tqgc 107) 76) ZBl 43) ZIl 12) Tfa 73) Tga 81) Tha 97) 91) Zzl 108
  have TuEc:= R TxAc (R (R (R (R (R (R ZAs (R TOKb (R TqCc TQg 92) 107) 76) ZAl 43) ZHl 12) Tfa 73) Tga 81) Tha 97) 91
  have TNEc:= R (R (R (R TMo Tvo 122) TOg 92) TBl 108) Tep 128
  have TtFc:= R (R TxAc (R TxDc (R (R ZEs TNg 90) (R (R (R (R (R TxDc (R TxAc (R TMKb TOg 96) 91) 92) Tfa 73) Tga 81) Tha 97) (R TGs (R (R ZWs (R (R (R (R (R Tvv (R Zns (R (R TFKb TbTb 20) TRAc 84) 210) 190) TNn 54) Tfa 73) Tga 81) Tha 97) 50) TKAc 114) 56) 32) 26) 92) 91) (R (R (R (R (R (R TJBc (R (R ZWs (R (R (R (R TPKb (R TEKb TwLb 29) 56) Tfa 73) Tga 81) Tha 97) 50) TKAc 114) 20) (R (R (R ZAs (R (R ZOs (R (R (R TJKb (R ZUs (R (R ZKs (R (R ZCs (R (R (R (R TMic Twa 82) Tua 68) TTa 86) TCn 116) 84) ZXg 20) 32) TNqc 96) 112) 100) TuEc 48) TgEc 36) 42) TICc 106) 76) (R (R ZQs (R TxAc (R (R (R (R (R (R (R TMKb (R TNKb (R ZUs TNEc 112) 106) 96) ZEl 48) ZCl 42) ZYg 32) Tfa 73) Tga 81) Tha 97) 91) 43) (R (R (R (R (R (R (R (R ZOs (R THKb (R (R (R (R (R TJKb (R ZUs (R ZCs (R TMKb (R TWGb Tep 128) 96) 84) 112) 100) ZYg 32) ZZg 20) TuEc 48) TgEc 36) 12) 42) TqCc 76) TTsc 106) Tfa 73) Tga 81) Tha 97) Zzl 108) ZQg 92) 107) 12) ZQg 92) 28) Tfa 73) Tga 81) Tha 97) Zzl 108) 44
  have TyFc:= R TxAc (R (R ZEs (R (R (R ZEs TSAc 90) TtFc 26) TNg 92) 90) TtFc 26) 91
  have TEFc:= R (R TBv Zge 17) Zje 22
  have TFFc:= R (R (R Twn TXJb 83) TYJb 99) TyFc 66
  have TKFc:= R Zll (R Zkl TSj 47) 35
  have TNFc:= R TTo Tqh 30
  have TQFc:= R Zpg (R Zrg (R TjIb TSg 84) 82) 92
  have TUFc:= R (R (R u70 Zqb 70) u69 69) TyFc 66
  have TVFc:= R (R Zqg (R Zog (R Zmc Tad 78) 94) 74) TyFc 66
  have TXFc:= R TYJb TyFc 66
  have TYFc:= R TqMb TyFc 66
  have TZFc:= R TXJb TyFc 66
  have TbGc:= R TSJb TyFc 66
  have TcGc:= R (R Toa (R u71 Zvb 71) 67) TyFc 66
  have TgGc:= R (R (R TSJb TsKb 97) TrKb 81) TyFc 66
  have TjGc:= R (R TCm Ztm 46) ZOd 16
  have TpGc:= R (R (R (R THKb TqKb 73) TsKb 97) TrKb 81) ZCt 72
  have TrGc:= R (R Thn Tsa 18) Tta 34
  have TtGc:= R (R Zpg Tzo 122) Zjc 74
  have TxGc:= R (R (R (R TLKb TsKb 97) TqKb 73) TrKb 81) ZIt 72
  have TyGc:= R TOJ Tdp 128
  have TCGc:= R TYo TKh 95
  have THGc:= R (R (R ZZk Tul 108) Tvo 122) Ttk 105
  have TQGc:= R (R TIMb (R Ten THD 178) 154) Zke 18
  have TVGc:= R (R Zbl Zjc 74) Tzo 122
  have TEHc:= R TmIb Tsi 97
  have TTJc:= R (R (R (R (R (R (R (R (R (R (R (R (R ZPt (R ZZk (R Zbl (R (R (R THt (R (R ZXt (R TmIb (R (R (R (R (R (R Toa TZm 81) TYm 97) Zys 66) Zbt 67) (R (R TeLb (R (R ZLj (R (R TPPb (R (R (R (R (R ZEt (R TKRb (R (R TTf THD 154) Zke 18) 178) 20) ZYe 84) TXnb 30) Trn 83) TkIb 82) 26) ZQg 28) 99) Zic 90) 92) TAn 116) 73) TZm 81) 100) 50) TWm 114) 56) ZVb 10) Tsi 97) 74) 98) 106) (R THt (R (R ZXt (R (R (R (R ZOt (R (R Tdn (R (R (R (R ZVt Tjmc 48) (R (R THt (R (R (R (R ZVt (R (R TMo (R (R TKo (R (R ZGt (R (R (R (R ZMt (R ZEt (R ZCt (R (R (R (R ZEt (R ZXt (R (R (R (R (R ZOt (R (R (R TNsb (R (R Zbs (R TQFc (R (R ZQc ZVb 10) TwFb 140) 74) 210) TZm 81) 184) ZZa 4) ZJl 44) 36) TQa 86) Tko 122) Tro 89) TNn 54) 50) 20) TAn 100) ZPd 16) ZKf 24) 12) 20) 32) TTg 76) TSg 84) TRg 96) 90) (R ZXt (R (R ZVt (R (R TMo (R (R TKo (R (R (R (R (R ZEt (R (R (R (R (R ZIt (R ZMt (R ZCt (R (R (R ZPt (R ZZk TEHc 98) 106) Tiuc 42) Tzf 25) 12) 32) 27) TCn 100) TWg 76) TUg 96) TPg 91) 84) (R Tst TwLb 29) 20) TRa 102) Tqo 105) TeFb 110) 116) ZQg 28) 92) Tko 122) 48) TCRb 112) 50) 26) 116) ZQg 28) 92) Tko 122) 48) TCRb 112) (R (R TYo (R (R ZVt (R (R TMo (R (R (R (R (R (R (R ZMt (R (R ZQh u93 93) (R (R (R (R ZEt (R ZCt (R (R (R ZPt (R TTQb (R (R Zcr TBEb 208) Tam 46) 160) 42) ZKf 24) Zbl 106) 12) 20) Zmg 74) TTg 76) TSg 84) 90) 32) Zqi 96) ZTh 31) TPa 78) TQa 86) Tqo 105) TeFb 110) 92) Tko 122) 48) TCRb 112) 95) Tno 125) 94) TWm 114) 56) Tcp 128) 112) Zos 190) TMv 212) 178) ZUi 34) 36) (R (R (R (R (R (R (R ZMj (R ZIj (R u115 ZGn 115) 99) 116) Tob 68) Trb 104) (R TnIb Tsi 97) 98) TWm 114) ZQk 106) TRa 102) 100) (R (R ZXt TNn 50) TWm 114) 54) Zin 49) 50) TWm 114) 56) 42) TRa 102) Tcb 103) TQa 86) Tab 79) Tbb 87) Tob 68) Tqb 88) Trb 104) Tko 122) Tqo 105) TeFb 110
  have TVJc:= R (R TTJc TnMb 108) Zsn 114
  have TZJc:= R (R (R (R Zdl TEHc 98) TDl 100) Tko 122) Tqo 105
  have TaKc:= R TXMb Tnk 45
  have TbLc:= R (R Ten TNn 54) TCyb 18
  have TwLc:= R (R ZXt TWm 114) (R THt (R (R ZGt (R (R TTJc (R (R (R (R (R (R (R TbLc (R TQFc (R (R (R Thsb Zos 190) Zxh 30) TMv 212) 94) 178) TnMb 74) TZm 81) TQa 86) Zin 49) Tko 122) Tro 89) 108) Zsn 114) 90) (R TTJc (R (R TbLc (R (R TTJc (R (R (R (R ZVr (R (R (R (R ZPt (R (R ZOt (R (R (R (R ZRt (R ZCt (R ZVt (R Tyob Tam 46) 48) 12) 43) TFl 112) THl 76) Tyl 107) 100) (R (R (R TTJc (R (R (R (R ZPt (R ZVr (R (R (R (R (R ZCt (R (R (R ZRt (R ZVt (R Trzb Tam 46) 48) 43) TGl 112) TAl 107) 76) (R (R (R TTJc (R (R (R (R ZPt (R (R ZVr (R (R (R (R (R (R (R TCk TaKc 41) Zbc 10) Tcb 103) Tab 79) Tbb 87) Zzl 44) ThF 170) 214) ZUi 34) 42) TZJc 106) TVJc 74) Zsn 114) 108) TeFb 110) TRa 102) 12) ZUi 34) Zzl 44) ThF 170) 214) 42) TZJc 106) TVJc 74) Zsn 114) 108) TeFb 110) TRa 102) 36) 42) TZJc 106) TVJc 74) ThF 170) 214) TRa 102) TeFb 110) Zzl 44) 108) Zsn 114) 178) Zin 49) 108) 26) 56) 50
  have TxLc:= R TBFb TOn 54
  have TyLc:= R TTnb TNn 54
  have TCLc:= R TRo Tih 30
  have TKLc:= R (R TrY Zah 28) ZZa 4
  have TeMc:= R (R Tlhb TNg 92) Two 122
  have TJMc:= R (R Ttpb ZJf 22) ZGf 23
  have TPMc:= R (R (R (R ZZc (R ZYc (R TAIb Tyb 73) 75) 74) TPa 78) Tob 68) Tpb 80
  have TRMc:= R (R Tzk ZSi 34) Tem 46
  have TXMc:= R (R (R ZPt (R TCRb TBl 108) 106) (R (R (R (R TCRb (R (R ZRt (R (R (R (R (R Zfn TeFb 110) Trb 104) Tpb 80) Tsm 111) Tcp 128) 107) (R (R ZCt (R (R (R (R (R (R Zfn (R ZOt (R (R (R (R (R (R ZIt (R (R (R ZMt (R TSo TLAb 30) 32) TnBb 96) (R Zns (R (R Tzk (R (R (R ZGt (R ZXt TeMc 114) 90) ZUi 50) Tyob 26) 34) TDFb 170) 210) 190) 91) TFzb 27) ZCr 171) (R (R (R (R (R (R Tzk (R (R TQo (R (R (R ZGt (R (R ZXt (R (R ZAn Txn 116) Two 122) 114) Zeo 118) 90) ZUi 50) ZNi 98) 54) Tyob 26) 34) TgJ 190) TuE 170) TwLc 113) ZCl 44) Tmk 41) 208) (R TBt TXl 45) 46) ZBm 47) 36) 111) TFl 100) TeFb 110) Tpb 80) Trb 104) ZCl 44) 12) Tmk 41) 43) 108) Tcp 128) (R TCRb TGl 108) 76) Tcp 128) 42) Tcp 128
  have TYMc:= R Tuv TOn 54
  have TtNc:= R ZRt TrAb 107
  have TBNc:= R (R (R Thsb (R Ten (R (R Zog Zee 82) Zxh 94) 18) 30) TRm 49) TRn 54
  have TTNc:= R (R (R (R (R (R TEm (R ZNr (R ZOr (R (R (R (R TCe (R TrOb (R TNsb Zun 54) 34) 18) TREb 184) TsFb 164) TeY 148) 212) 210) 176) Zyk 40) ZKf 24) ZPd 16) Zah 28) ZZa 4
  have TaOc:= R TtNc TAo 43
  have TbOc:= R (R (R Ttn TAn 116) TwLc 113) Zve 83
  have TiOc:= R (R (R (R ZMt (R ZGt (R ZEt (R TyGc Two 122) 84) 90) 96) ZWg 20) ZTg 26) ZVg 32
  have TlOc:= R (R (R ZRt Zll 43) TVi 107) Zfj 35
  have TXOc:= R THt (R (R (R (R ZOt (R (R (R Twn (R (R Ttn (R (R ZEt (R (R ZVt (R THt (R (R (R (R Tlj (R Znr (R (R (R (R Tbo (R Ten ZLe 18) 24) TNn 54) TRm 49) TbP 178) 208) 164) ZZa 4) ZJl 44) Zyk 40) 56) 48) TXMc 112) 20) TBn 84) 116) Zfj 35) 99) TwLc 113) Zve 83) 36) TbOc 100) Zbs 184) (R (R ZVt (R (R ZOt (R (R (R (R Twn (R (R Ttn (R (R (R Tlj (R Tjtb ZZa 20) 4) TsFb 164) ZJl 44) 116) Zfj 35) 99) TwLc 113) Zve 83) Zyk 40) 36) TbOc 100) 48) TXMc 112) 210) 56
  have TSPc:= R (R (R (R (R (R (R TyGc (R (R Zbf (R TkIb Two 90) 82) (R (R (R Zbf (R Zaf TId 83) 82) Tob 68) Tqb 88) 81) 122) TUg 92) TBn 116) TQa 86) Tob 68) Tqb 88) Zsn 114
  have TqRc:= R (R TyLc Tam 46) ZUi 34
  have TORc:= R (R (R (R (R ZVt (R (R (R THt (R (R ZMt (R (R ZEt (R (R (R (R (R ZPt (R (R (R Tsn (R (R TGIb (R (R (R ZZk (R Zdl TnMb 74) 108) Tqi 98) Tuk 105) 97) Tcb 103) 99) Tvo 122) (R (R (R (R THGc (R (R (R TJIb (R TmIb (R (R Tel (R TLqc (R (R (R (R ZFc Tyb 73) ZRc 76) Zbt 67) Tab 79) 92) 75) Tqi 99) 97) 74) Tul 108) Ttk 105) 98) TRa 102) TeFb 110) Tvo 122) 107) 106) TqRc 42) TRm 49) THIb 91) TBn 116) 84) (R (R ZVt (R (R (R (R (R (R (R (R (R TTNc (R TBe (R ZBq (R (R (R (R (R (R (R ZQc (R TrOb (R Tlj (R TWKb (R TTQb (R Tbo (R (R (R (R TASb Tjf 23) TTe 22) ZTi 38) TTc 14) 54) 31) 30) 35) 34) 10) Zbs 184) Zer 160) ToA 164) THO 140) TeY 210) TQK 212) 214) 148) 47) ZKf 24) ZZa 4) Zah 28) Zws 2) ZCb 8) ZJl 44) Zyk 40) ZPd 16) 48) TXMc 112) 20) 32) (R THt (R (R (R ZIt (R (R (R ZEt (R (R (R (R ZEt (R (R (R (R (R (R (R ZCi (R (R TPPb (R (R TKRb (R TAe (R Zyq TbP 208) 148) 178) Zke 18) 26) TRg 90) 92) Tcb 103) Tab 79) Tbb 87) Tpb 80) Tqb 88) Tdp 128) 20) TSPc 84) (R (R (R ZEt (R (R ZIt (R (R (R (R THt (R (R (R (R (R Tst (R (R (R ZGt (R (R ZDi (R (R TRo (R Zns (R (R Tst (R (R ZIt (R (R (R (R (R (R TAe (R ZGt (R TCQ TCyb 108) 90) 18) TmLb 26) ZZa 4) TXOc 19) Tdp 128) TiOc 28) 27) TnBb 91) 29) TeY 148) 210) 190) Zxh 30) 94) TRg 92) 90) TmLb 26) (R (R ZVt (R (R (R (R (R ZMq (R ZJq (R (R (R (R (R (R TNsb (R THMb (R ZAg (R TQo (R (R (R (R (R (R (R (R (R TxHb TZQb 22) Tcm 38) TdRb 14) (R Ten (R Tdn (R TEFc ZQi 33) 34) 18) 20) Tcm 38) Zpc 9) Tco 49) Tef 23) TdRb 14) 46) 11) 59) 24) Zns 190) Txv 155) TREb 184) TMv 178) TTHb 210) 206) 212) Zws 2) ZCb 8) ZZs 3) TDf 25) 48) TXMc 112) 154) 29) ZTh 31) Tpb 80) Tqb 88) TXOc 19) 56) Zhi 32) Tdp 128) TiOc 28) 27) TnBb 91) 20) TSPc 84) TWob 54) 95) ZZa 4) 20) TSPc 84) TiOc 28) 27) TnBb 91) TXOc 19) 56) 96) 56) Ztj 100) TwLc 113) 48) TXMc 112) TeFb 110) Zsn 114) TXOc 19
  have TeSc:= R (R ZOt (R (R (R (R (R ZMj (R (R THt (R (R ZVt (R (R (R (R (R TyLc (R TXMb TUl 45) 46) TRm 49) Tcb 103) Tab 79) Tbb 87) 48) TXMc 112) 56) ZNi 34) 98) Tob 68) Trb 104) TDl 108) TAn 116) 100) TORc 36
  have TfSc:= R ZDg Tzf 25
  have TBTc:= R (R ZPt (R (R ZOt (R (R ZRt (R (R (R (R ZGt (R (R ZVt (R (R (R (R (R (R (R (R Tsn (R (R (R ZMj (R (R (R ZIt (R (R (R TlOc (R (R (R (R ZDg (R ZIt (R Tst TDf 29) 27) 25) ZTq 155) TiOc 28) TxJb 214) 171) Zsc 11) TaOc 59) 27) (R (R (R Tsn (R (R (R Ttn (R (R (R (R (R TiLb Tjzb 74) TNg 92) Tpe 81) Zsn 114) Two 122) 83) (R (R (R (R Toa TIf 73) THf 81) Zbt 67) Zys 66) 89) TTi 97) 99) TwLc 113) TAn 116) 91) (R (R (R ZPt (R (R ZOt (R (R ZRt (R (R (R ZVt (R (R (R ZIt (R (R (R TlOc (R ZCr (R TYAb Tam 46) 208) 171) Zsc 11) TaOc 59) 27) THIb 91) ZHl 44) 48) TXMc 112) Tmk 41) 43) TrAb 107) 100) TORc 36) 42) TeSc 106) TWob 54) 84) 108) TnIb 98) TTi 97) 99) TRa 102) Tob 68) Trb 104) TwLc 113) Zsn 114) TXOc 19) ZHl 44) 48) TXMc 112) 90) (R (R ZPt (R (R (R ZOt (R (R (R (R (R (R (R ZMj (R ZLj (R TnIb Tqi 97) 99) 98) Tizb 108) TAn 116) TRa 102) Tob 68) Trb 104) Zsn 114) 100) TORc 36) Zbc 10) 42) TeSc 106) 26) TAn 116) Tmk 41) 43) TrAb 107) 100) TORc 36) 42) TeSc 106
  have TGTc:= R TLo TBn 116
  have TSTc:= R (R (R TRo Zns 190) TbTb 210) Tqh 30
  have TTTc:= R TQo (R (R ZVt Thpb 48) TXMc 112) 46
  have TaUc:= R TIFb TREb 184
  have TEUc:= R (R (R ZCt (R (R ZVt (R (R Tknb (R Tyfb (R ZPt (R (R (R (R (R ZRt (R ZOt (R (R (R (R Tzk (R (R (R (R Zyr (R THt (R ZEt (R (R TNsb (R (R (R Thn ZUi 34) (R Tmj ZNe 4) 18) Zyk 40) 24) TMv 178) 20) 56) 212) Zas 184) Znr 164) TBn 84) 170) (R (R (R Tzk (R Tdn Tfo 49) 41) TbP 178) TuE 170) 208) ZUi 34) Tmk 41) 36) 43) Tam 46) THl 100) TAl 107) Zzl 44) 42) 108) 116) TJCb 106) 48) TXMc 112) 76) TBTc 12) TWob 54
  have TRUc:= R (R ZCt (R (R ZVt (R (R (R (R (R ZPt (R ZRt (R ZOt (R (R TEFb Tmk 41) Tam 46) 36) 43) 42) THl 100) TAl 107) TEl 106) Zzl 44) 48) TXMc 112) 76) TBTc 12
  have TLVc:= R (R (R (R (R TPPb (R (R (R (R ZCt (R THt (R (R (R THt (R (R (R (R (R (R TPPb (R (R (R ZCt (R (R ZVt (R ZPt (R TPMc (R (R (R (R (R ZMt (R ZEt (R (R TNFc (R (R Zns TPSb 210) Zke 18) 190) Tqh 30) 20) 32) TWg 84) TVg 96) ZQg 28) Tam 46) 92) 42) 48) TXMc 112) 76) TBTc 12) TWob 54) 26) TEUc 90) Tab 79) Tbb 87) Tcb 103) TRUc 108) 56) (R (R (R (R TMo (R ZIt (R (R (R (R (R Zbl (R ZVc (R (R TrIb Ttk 107) Tvk 73) 75) 105) Tab 79) Tob 68) Tpb 80) (R ZMt (R (R (R (R TUqc Tqh 30) ZVb 10) Tzf 25) ZQg 28) 32) 74) 27) 92) TgNb 96) THPb 91) Tvo 122) 106) TRUc 108) 56) 76) TBTc 12) TeFb 110) TWob 54) 26) TEUc 90) Tab 79) Tbb 87) Tcb 103
  have TMVc:= R ZEt TbTb 20
  have TgWc:= R TLVc (R (R ZVt (R ZPt (R (R THt (R (R (R ZMt (R (R (R ZCt (R (R (R (R TPPb (R TPMc (R TNFc (R (R Zns TMVc 210) TWg 84) 190) 92) 26) Tcb 103) Tab 79) Tbb 87) 76) TBTc 12) TWob 54) 32) Tdp 96) TRUc 108) 56) Tam 46) 42) 48) TXMc 112) 128
  have TKWc:= R THt (R (R (R ZCt (R TgWc (R (R (R TNo (R Tjtb (R TgWc (R (R ZVt (R ZPt (R (R (R (R TLVc (R (R ZMt (R THt (R (R (R (R (R ZCt (R (R TNo (R (R (R ZVt (R (R ZOt TNsb 36) TAn 100) 48) TXMc 112) TWob 54) 116) TTg 92) 76) TBTc 12) TRUc 108) Two 122) ZKf 24) 56) 32) Tdp 96) 128) (R Zas TYAb 208) 184) TWob 54) Tam 46) 42) 48) TXMc 112) 90) 20) 116) TTg 92) Two 122) 90) 76) TBTc 12) TRUc 108) 56
  have TfXc:= R (R (R (R (R ZCt (R (R TLVc (R (R ZMt (R TKWc (R (R TPPb (R (R (R ZVt (R Tipb TRn 54) 48) TXMc 112) (R Zns (R TMVc (R TKWc (R (R THt (R (R (R ZCt Txuc 76) TBTc 12) TRUc 108) 56) Tvo 122) 106) 84) 210) 190) 26) TJCb 90) 106) 32) Tdp 96) 128) TWob 54) 76) TBTc 12) Tcb 103) Tab 79) Tbb 87
  have TiXc:= R TIFb (R Zas (R Tuv TgJ 190) 208) 184
  have TjXc:= R TgNb Tdp 128
  have TyXc:= R THt (R (R (R (R (R TPPb (R (R ZXt (R (R ZOt (R (R ZVt (R (R (R ZMt TjXc 96) TiXc 32) Zyk 40) 48) TXMc 112) 36) TFFb 100) 114) TfXc 50) 26) TJCb 90) Tab 79) Tbb 87) Tcb 103) 56
  have TfZc:= R (R ZXt (R (R (R (R THt (R ZEt (R (R (R ZXt (R (R TdH (R (R ZXt (R (R (R (R ZVt (R (R ZXt (R (R ZOt (R ZEt (R (R ZCt (R (R (R (R (R THt (R (R (R ZMt (R (R (R TIFb (R Zbs (R Zds (R Zes (R (R (R (R (R TBe (R TCe (R TrOb (R Tlj (R TFm (R TEm (R TXh (R TWh (R (R (R (R TASb TBj 38) TSe 22) Thf 23) TUSb 14) 31) 30) 47) 46) 35) 34) 18) 19) TSyb 160) TCEb 176) TsFb 164) TeY 148) 216) 214) 210) 184) ZKf 24) ZPd 16) 32) (R (R ZXt (R (R TKo Tdp 128) Txo 122) 114) TfXc 50) 96) Zyk 40) 56) Zws 2) ZCb 8) ZZa 4) ZJl 44) 12) TyXc 76) 20) 36) TFFb 100) 114) TfXc 50) 48) TXMc 112) ZQg 28) Txn 116) 114) TfXc 50) 92) Txo 122) 114) TfXc 50) (R (R ZXt (R (R (R (R ZVt (R (R ZOt (R (R ZCt (R (R (R (R (R (R (R Tlj (R (R (R (R ZMt (R TbJ (R Ttn (R TGIb (R (R TsIb TnBb 91) Tna 81) 97) 83) 99) 96) TIFb 32) Zbs 184) TsFb 210) 164) Zyk 40) Tcb 103) Tbb 87) TwLc 113) ZZa 4) ZJl 44) 12) TyXc 76) 36) TFFb 100) 48) TXMc 112) Tul 107) Txn 116) 114) TfXc 50) 108) 20) 56) TUlb 35) TwLc 113) Txn 116) 114) TfXc 50
  have ThZc:= R (R ZXt TFFb 114) TfXc 50
  have TiZc:= R TNo TWg 92
  have TKZc:= R TRo Tlh 30
  have TJad:= R TfZc (R (R ZXt (R (R (R (R TfZc (R (R ZXt (R (R (R (R (R Tsn TGIb 99) (R TfZc (R (R (R TBKb (R (R (R ZXt (R (R (R (R (R (R TJIb (R TXv Tyb 75) 74) (R TXH (R TJIb (R (R Tto TAb 89) TUo 125) 74) 128) 111) TeFb 110) TwLc 113) Txo 122) Tzn 116) 114) TfXc 50) (R (R ZXt (R (R (R (R (R (R TBKb (R (R Tun Tke 83) TGIb 99) 81) Ttk 107) Tvk 73) Tcb 103) TwLc 113) Tzn 116) 114) TfXc 50) 105) 73) (R (R ZXt (R (R (R (R (R ZYe Tke 83) Zoe 82) Tob 68) Tqb 88) Tzn 116) 114) TfXc 50) 81) ThZc 100) 84) 107) Tcb 103) TwLc 113) Tzn 116) 114) TfXc 50) 84) ThZc 100) (R (R (R (R (R (R (R ZXt (R (R (R (R (R Zdl (R (R TBKb (R TNIb TGIb 99) 81) ZYi 97) 98) (R (R ZXt (R (R (R (R (R ZXt (R (R (R TdH (R (R TCIb TWg 76) TJD 90) 92) TPa 78) Tzn 116) 114) TfXc 50) (R (R (R TCIb TIIb 90) ZYk 98) TEl 76) 108) TPa 78) Txo 122) 114) TfXc 50) 74) TeFb 110) Tcb 103) Txo 122) 114) TfXc 50) THGc 107) TeFb 110) Tuk 105) ZYi 98) Tma 73) 97) ThZc 100) 114) TfXc 50) 84
  have TOad:= R (R ZXt (R (R (R (R (R Zbf TSg 92) Zre 82) Tob 68) Tqb 88) Tzn 116) 114) TfXc 50
  have TQad:= R TPMc (R ZUc (R TrIb TAl 107) 75) 108
  have Tbbd:= R ZUc ZJg 75
  have Tqcd:= R (R ZPt (R (R ZVt (R (R (R (R ZXt (R (R (R (R (R (R (R (R (R TPPb (R (R (R ZMt (R (R Zbf (R Zaf (R (R TQo (R Zns (R (R (R ZCt (R (R (R (R (R (R (R (R TQad TWg 92) Tab 79) Tob 68) Tpb 80) TAIb 74) TOad 90) TPa 78) Tbbd 91) 76) (R (R (R TSf TXnb 30) Zbc 10) ZQf 25) 12) TTHb 154) 210) 190) Zee 18) 83) 82) TUg 92) 96) (R (R (R (R (R TPPb (R (R ZXt (R (R (R (R ZPt (R (R ZVt (R (R Tuv (R Zns (R (R (R (R (R (R (R Zbf (R Zaf (R (R TSf (R TPf (R (R (R ZCt (R ZIt Tbbd 91) 76) ZRg 27) Zbc 12) 28) 10) Zee 18) 83) 82) Tob 68) Tpb 80) Tqb 88) ZQf 25) (R (R (R ZCt Tiuc 12) TWg 76) ZQg 28) 92) TTHb 154) 210) 190) Tqh 30) 48) TXMc 112) 42) TJad 106) ZQf 25) Tzn 116) 114) TfXc 50) 26) TOad 90) Tab 79) Tbb 87) Tcb 103) 32) TAIb 74) 26) TOad 90) Tzn 116) Tcb 103) Tab 79) Tbb 87) Tob 68) Tpb 80) Tqb 88) 114) TfXc 50) TPa 78) Tam 46) 48) TXMc 112) 42) TJad 106
  have Tidd:= R (R (R (R (R TQad Tab 79) Tob 68) Tpb 80) TAIb 74) TPa 78
  have Tped:= R (R (R (R TPPb (R (R ZPt (R (R ZVt (R (R (R ZMt (R TNFc (R Zns (R (R (R (R (R (R (R (R (R (R (R TPPb (R ZEt (R ZPt (R (R ZVt (R (R (R ZXt (R (R (R (R (R Tidd (R (R ZMt (R (R TNFc (R (R ZVc (R (R (R ZRt (R ZDn (R TEGb ZNi 34) 98) 43) TJo 116) TAl 107) 108) (R ZIt (R (R Tpxc Tapb 31) Zoc 11) 27) 75) 190) Tqh 30) 32) TVg 96) 92) (R (R (R (R (R TPPb (R (R ZVt (R (R (R ZXt (R (R (R (R (R (R (R (R (R (R (R (R TtD Zbt 67) Zys 66) (R (R TUOb (R (R ZUc (R (R Tst (R (R (R (R Tgzb (R (R ZOt (R (R (R (R (R (R TqPb (R ZMt ZXg 32) 28) TRMc 38) Zyi 96) Zcc 14) TkPb 9) Tlh 30) 36) ZIg 95) 10) ZAl 44) Tmk 41) TAh 94) 29) TEQb 100) 75) ZEi 33) 43) TQg 92) 97) Ztg 27) Zws 2) TPa 78) TQa 86) ZCb 8) Tob 68) Tpb 80) Tqb 88) ZZs 3) 114) TfXc 50) Tam 46) 48) TXMc 112) 26) Tab 79) Tbb 87) Tcb 103) ZIc 12) 91) Tob 68) Tpb 80) TwLc 113) 114) TfXc 50) Tam 46) 48) TXMc 112) 42) 20) 26) Tab 79) Tbb 87) Tcb 103) TcAb 82) Tqcd 84) TAIb 74) TPa 78) TJad 106) TTHb 154) TDFb 170) 210) 190) 32) (R (R (R (R (R (R (R (R ZUc (R Tidd (R (R Zyi TAh 94) ZIg 95) 91) 75) TVg 92) TQa 86) Tob 68) Tpb 80) Tqb 88) TAIb 74) TPa 78) 96) Tam 46) 48) TXMc 112) 42) TJad 106) 26) Tab 79) Tbb 87) Tcb 103
  have TZed:= R Tsac Tih 30
  have THfd:= R (R TQf ZTg 28) Zbc 10
  have Tggd:= R (R (R ZPt (R (R ZVt (R (R (R (R (R (R (R ZXt (R (R (R ZVt (R (R ZPt (R (R (R (R (R ZVt (R (R ZPt (R (R (R ZXt (R (R (R (R (R TPPb (R (R (R ZCt (R (R (R (R ZDn (R (R (R (R ZEt (R (R ZCt (R (R ZPt (R (R (R (R TPPb (R (R (R TUnb ZZg 28) TXnb 30) ZQf 25) 26) Tab 79) Tbb 87) Tcb 103) 42) TJad 106) 12) Tped 76) 20) Tqcd 84) (R TEk TbF 170) 154) ZNi 34) 98) (R (R ZXt Txn 114) TfXc 50) 116) Zbc 10) ZHl 44) 12) Tped 76) TcAb 82) 26) Tcb 103) Tab 79) Tbb 87) TwLc 113) 114) TfXc 50) Tam 46) 42) TJad 106) 48) TXMc 112) Tqcd 84) (R Tst (R TQo (R Zqs (R (R (R ZIt (R (R ZEt (R THt (R (R ZMt (R TUG Tdp 128) 96) TZed 32) 56) 20) Tqcd 84) 27) TGf 91) TSyb 160) 216) 190) 29) 90) Tam 46) 42) TJad 106) 48) TXMc 112) Txn 116) 114) TfXc 50) (R (R (R (R (R (R (R Tst (R TPPb (R ZIt (R (R TTo (R Zns (R (R (R ZCt THfd 12) (R (R ZXt (R (R (R (R (R ZUc (R ZVc (R (R (R (R TAGb TiIb 82) THl 100) TJo 116) TWg 84) 108) 92) TQa 86) Tob 68) Tpb 80) TwLc 113) 114) TfXc 50) 76) TTHb 154) 210) 190) Tlh 30) 27) 26) 29) TKf 91) TIf 90) (R u65 ZTb 65) 75) TAb 74) Tma 97) Tla 81) 73) Tcb 103) Tab 79) Tbb 87) Tam 46) 48) TXMc 112) 42) TJad 106) ZQf 25
  have Tqhd:= R (R (R (R TPPb (R (R Tst (R (R (R (R TPPb (R (R ZPt (R (R ZVt (R (R (R TTo (R Zns (R (R (R (R (R (R (R TQf (R (R Tdw (R (R (R (R ZVt (R (R (R ZXt (R (R (R (R (R Tzk (R (R ZDn (R (R (R ZOt (R ZEt (R (R TqPb ZPi 33) TRMc 38) 20) 36) Tzn 84) Tyn 100) 116) ZNi 98) 34) Zws 2) ZCb 8) ZZs 3) TwLc 113) 114) TfXc 50) Tam 46) 48) TXMc 112) (R (R (R TQf Zcc 10) ZCh 30) TAf 25) 14) Zee 82) 18) ZYb 9) 10) Tlh 30) TAf 25) TaKc 41) (R (R ZVt (R (R (R ZOt TtNc 100) ZAl 43) ZGl 36) 48) TXMc 112) 44) TTHb 154) TDFb 170) 210) 190) Tlh 30) Tam 46) 48) TXMc 112) 42) TJad 106) 26) Tab 79) Tbb 87) Tcb 103) 29) (R (R ZMt (R (R (R ZIt (R ZEt THIb 84) 91) ZXg 20) ZRg 27) 32) (R (R (R (R TPPb (R (R ZIt (R (R ZEt (R (R (R (R (R (R (R (R ZDi TAh 94) TPa 78) TQa 86) Tpb 80) Tqb 88) TUg 92) Tdp 128) TOad 90) 84) ZSg 20) 27) TnBb 91) 26) Tab 79) Tbb 87) Tcb 103) 96) 28) 26) Tcb 103) Tab 79) Tbb 87
  have Tthd:= R (R Tgzb (R TdEb ZVb 74) 10) ZAl 44
  have TKid:= R TTTc (R Zns (R (R (R (R (R ZVt (R Tqhd (R (R (R ZPt (R (R (R (R (R ZIt (R (R (R ZRt Tthd 43) (R ZIt (R (R (R ZEt (R ZMt (R (R ZXt (R (R ZVt (R (R (R (R (R TUOb (R ZOt (R (R (R (R ZQc (R (R (R (R ZGt Zpg 90) Zbc 26) ZVb 74) Tzh 94) 10) ZZa 4) ZPd 16) ZHl 44) 36) 12) TLIb 100) Zfl 43) TPa 78) TQa 86) 48) TXMc 112) 114) TfXc 50) 32) 20) TOad 84) TNg 92) 91) 107) TNg 92) 91) (R Tqhd (R ZMt (R TTTc (R Zqs (R (R (R ZEt (R Tst (R THt TZed 56) 29) 20) TOad 84) TSyb 160) 216) 190) 32) 90) 27) TPa 78) TQa 86) Tam 46) 42) TJad 106) Tggd 89) 90) 48) TXMc 112) (R (R ZVt (R Tqhd (R (R (R ZPt (R (R TQo (R Zns (R (R (R ZMt (R (R ZVt (R (R (R (R ZEt (R (R (R TUOb Tthd 43) ZUg 27) Zah 12) 20) TOad 84) TPa 78) TQa 86) 48) TXMc 112) 32) ZQg 92) TDFb 170) 210) 190) Tam 46) 42) TJad 106) Tggd 89) 90) 48) TXMc 112) 28) TDFb 170) TwFb 140) 210) 190
  have Tyld:= R (R (R ZXt (R (R THt (R (R ZOt (R (R ZVt (R (R ZPt (R (R (R TQo Zns 190) (R (R ZVt (R (R Tqhd (R (R ZEt (R (R ZRt (R TKid (R (R (R (R ZPt (R (R (R (R (R (R (R (R (R (R TBk (R (R (R Zpg (R (R TTo (R Zos (R Zps (R (R (R TNsb (R TiFb (R TFm (R (R (R (R (R Ttpb TQc 14) ZGm 15) (R (R Zil TTj 35) TUj 47) 39) Tef 23) ZIf 22) 16) 47) 24) TCEb 176) TREb 184) 214) 212) 190) Zxh 30) 94) ZVb 74) TRMc 38) 10) Tkhb 171) TDFb 170) Zws 2) ZCb 8) ZZs 3) Tam 46) Tggd 89) Tmk 41) ZAl 44) 42) TJad 106) Tqub 59) TRg 92) 96) 43) (R TKid (R Tqhd (R (R (R ZVt (R (R ZPt (R (R (R ZXt (R (R (R (R (R (R (R ZEt (R (R ZOt (R (R (R Zqg (R (R (R TTTc (R Zns (R Zos (R Zps (R (R (R (R THt (R (R TNsb (R TlAb (R TFm (R (R (R (R (R (R Trv (R (R (R ZVt (R (R (R (R Tlj (R Tmj (R (R (R TEv (R Tcl (R (R ZCt TAl 76) ZNd 12) 108) 14) ZSi 38) Zfj 99) 34) 35) Zws 2) ZCb 8) ZGl 44) 48) TXMc 112) (R (R ZCt (R ZZc TAl 108) 76) ZZa 12) 4) 196) Tfd 15) TUj 39) ZBm 111) Tef 23) ZIf 22) 16) 47) 24) Zyk 40) 56) TCEb 176) TREb 184) TsFb 164) 214) 212) 210) 190) (R (R TBKb Twk 97) Txk 73) 105) Zqe 81) 82) (R (R ZPt (R (R ZVt (R (R ZXt (R Tqhd (R TKid (R (R (R ZOt (R (R (R (R (R (R TTTc (R Zns (R (R TXMb TkAc 45) TDFb 170) 210) 190) ZVb 10) Tcb 103) Tab 79) Tbb 87) ZGl 44) 36) TLIb 100) TRg 92) 96) 90) 114) TfXc 50) 48) TXMc 112) 42) TJad 106) 74) ZGl 44) 36) TLIb 100) 20) TRg 92) TOad 84) ZCb 8) Tob 68) Tpb 80) ZZs 3) 114) TfXc 50) Tam 46) 42) TJad 106) 48) TXMc 112) Tggd 89) 90) 96) 107) 20) TOad 84) 90) Zyk 40) 48) TXMc 112) 210) Tam 46) 42) TJad 106) 48) TXMc 112) 36) (R TKid (R Tqhd (R (R (R ZXt (R TiE Tyn 116) 114) TfXc 50) TRg 92) 90) 96) 100) 56) Tuo 122) 114) TfXc 50) (R THt TOn 56) 54
  have Tzld:= R (R TPf Tzf 25) ZRg 28
  have TIld:= R TEGb Tam 46
  have TKld:= R TEQb TQg 92
  have TMld:= R (R TGT TFa 67) Tyld 72
  have TQld:= R (R (R (R TFFc TrKb 81) TsKb 97) TqKb 73) Tyld 72
  have TRld:= R TIMb TMRb 154
  have TSld:= R (R Ttn Tne 83) TBn 116
  have TTld:= R TQld (R Tsn TUi 99) 103
  have TXld:= R (R (R (R TMKb TsKb 97) TqKb 73) TrKb 81) Tyld 72
  have TWmd:= R Zuu TqRc 48
  have Tvnd:= R (R (R (R Zov Tuo 114) Tvo 106) (R Zru (R TAu (R TXu TRld 56) 29) 20) 50) Tvo 106
  have TAnd:= R Thv (R TlQb (R Zcr (R (R Tuv TlMb 54) TgJ 190) 208) 160) 56
  have TCod:= R ZJu TEFb 36
  have TXpd:= R (R (R (R Zxu (R (R ZKu (R (R ZOu (R (R (R (R (R (R (R (R (R TQld (R (R (R Ttn (R ZIu (R (R (R (R Znu (R ZJu (R TiAb ZXg 28) 36) 20) Tqh 30) TAn 100) TBn 84) 32) 116) TKh 96) TMld 83) 87) Tco 49) Teo 25) (R (R (R (R (R ZIu (R TLGb (R TXo (R (R (R (R (R Txu (R ZNu (R (R (R TRKb (R Zcu (R ZWc ZVb 74) 76) 10) TsQb 12) TNn 54) 48) 56) TCo 108) TDo 92) Tcp 112) Tqh 30) 128) 29) 32) Tmd 75) Tod 111) Tkd 80) TLh 96) 79) (R (R (R ZKu (R (R ZOu (R (R (R (R Txu (R (R TXo (R (R (R ZNu (R Tsn (R (R (R TCod TUi 100) ZAl 44) Tam 46) 99) 48) TBo 116) Tcp 112) 128) (R (R ZKu (R (R (R (R ZNu (R Tsn (R (R (R TCod TAn 100) ZAl 44) TJPb 46) 116) 48) TYj 99) Ttm 112) Tdo 41) 42) TAo 27) 111) 56) Tdo 41) Tko 113) Tjo 125) 50) Tuo 114) 42) TAo 27) Tvo 106) 103) Zfl 107) Tko 113) Tjo 125) ZTh 31) 50) Tuo 114) 42) Tvo 106) 26) (R (R (R (R (R (R (R (R (R Zzu (R (R (R (R (R (R ZZu (R Zdv (R Zpu (R (R TXld (R (R Tsn (R (R (R TXo (R ZYu (R (R TMu (R Zcv TqRc 48) 56) Tcp 112) 36) 128) TUi 100) TYj 111) 99) (R (R Zdv (R (R ZZu (R (R (R (R (R (R TXo (R ZYu (R (R (R (R Zcv (R TNFb TJPb 46) 48) ZBl 44) ZUi 34) Ttm 112) 36) 111) TAn 100) TBo 128) Tco 49) Tdo 41) Tjo 125) 42) Tvo 106) 50) Tuo 114) 116) 103) Zke 18) 20) 50) 42) Tco 49) Tko 113) Tjo 125) Tuo 114) Tvo 106) 26) (R (R TQld (R (R (R (R (R (R (R (R ZBu (R Tou (R Zmu (R (R (R (R ZFu (R Tgu (R (R (R (R TCLc (R Zns (R Zls (R Zqs (R (R (R (R Tdn (R Ten (R Tdh (R Tch (R TVh (R (R (R (R (R Ttpb Ted 15) (R u6 Zgd 6) 14) Tgf 23) Zje 22) ZVi 38) 16) 21) 13) 18) 34) TSyb 160) TRC 157) TxFb 178) 216) 206) 210) 190) Tih 30) ZKf 24) TNn 54) 29) 50) ZFt 8) Zgt 3) ZDs 2) 20) 56) 42) (R (R (R TQld (R Tvnd (R (R Zvu (R TEu TAnd 29) 20) (R (R (R (R (R (R Tsn (R (R (R TXo (R Zqu (R (R Teu TWmd 56) Tcp 112) 36) 128) TUi 100) TYj 111) 99) (R (R (R (R (R Teu (R TXo (R Zqu (R TWmd Ttm 112) 36) 111) 56) TAn 100) TBo 128) Tco 49) Tjo 125) 116) (R (R (R (R (R (R (R (R TPf (R (R (R (R (R Tsn (R TSu TAn 100) 116) (R TSu TUi 100) 99) Tvv 56) Zns 190) TTHb 210) 154) TiAb 36) ZXg 28) Zke 18) Tco 49) Teo 25) Tko 113) Tqh 30) 20) Tco 49) Tko 113) Tjo 125) 50) 42) 103) Tko 113) Tuo 114) 26) Tco 49) Teo 25) Tuo 114) Tvo 106) Two 90) Zgk 39) 103) Tko 113) 32) TSld 84) TMh 87) TJh 96) TNh 79) Tko 113) Two 90) ZTh 31) 91) TAo 27) Two 90
  have TYpd:= R (R Twn Toe 83) TZm 113
  have Tbqd:= R (R (R (R TQIb (R Zlr (R (R Tea ZFp 129) ZGp 203) 204) 163) (R u7 Zjk 7) 39) TCa 3) (R u1 ZHi 1) 33
  have Thqd:= R Teoc TAf 25
  have Tkqd:= R TEFc Tsa 2
  have Tpqd:= R (R TVyb Zle 18) TTn 54
  have Trqd:= R (R (R (R (R TbJ (R TAGb TYi 97) 99) TWm 113) Tuo 122) TXPb 100) Txn 116
  have Tsqd:= R (R TySb TAf 25) Tnk 41
  have Ttqd:= R TQo TJPb 46
  have TCqd:= R (R (R TwOb TyFc 66) TrKb 81) Tyld 72
  have TQqd:= R (R (R TXo Tsm 111) Tjo 125) Tcp 128
  have TTqd:= R ZKj (R ZLj (R TnIb TIj 102) 104) 98
  have TVqd:= R TYo TMh 95
  have Tcrd:= R (R Znv (R Tcv TXl 45) 42) TJPb 48
  have Tfrd:= R (R TgGc TqKb 73) Tyld 72
  have Tjrd:= R (R TRPb ZUh 31) ZVg 28
  have Tnrd:= R Zzu (R Zxu (R Zbu (R Tgu Tjrd 29) 12) 27) 32
  have Tprd:= R TFu (R TEu TNn 50) 56
  have Tvrd:= R TQo TLTb 190
  have Tasd:= R (R TBm ZCm 47) ZAl 44
  have TKsd:= R Ttn TMld 83
  have TCtd:= R (R (R Ttn (R Tsn (R TMld TYj 103) 99) 83) Tko 113) Tod 79
  have TTtd:= R (R Tou (R (R (R (R ZFu (R (R (R (R ZBu (R (R (R TXo (R Tbp (R (R (R (R (R (R ZEu (R Zzu (R Tsn (R (R ZAu (R (R (R ZBu (R (R (R (R ZFu (R (R Ttn (R (R (R (R TCqd (R ZCu (R (R (R (R (R (R (R Tgu (R Zxu (R (R (R TRKb (R (R (R (R Tnrd ZWc 76) Zcr 160) ZVb 74) TMlc 208) 10) Tih 30) TDf 25) 27) 29) ZAl 44) Tmk 41) TXpd 59) TNh 91) Tkd 80) Tmd 75) 43) 79) Tmf 87) TVi 107) TUi 103) 83) Tko 113) 50) Tuo 114) Zhi 96) Tam 46) 42) Two 90) Tvo 106) 100) TqRc 36) 99) 32) 48) TCo 108) TDo 92) TBo 116) Tdp 96) Tcp 112) 95) 128) Tko 113) Tjo 125) 42) Tvo 106) TRm 49) TRn 54) 50) Tuo 114) Two 90) (R (R (R ZFu (R (R (R ZBu (R (R (R TYo (R TCtd (R (R ZAu (R (R TyLc (R Tlu TXl 45) 46) ZUi 34) 36) TAn 100) 116) 95) (R (R (R ZFu (R (R (R ZBu (R (R (R (R ZEu (R Tsn (R (R (R Taob (R ZAu (R Zps (R (R (R (R (R ZFu (R (R ZBu (R (R ZCu (R (R TEGb (R (R ZAu (R (R (R TBk (R (R (R (R TCm (R Zjl (R (R (R TCm (R Zil (R Zjl (R (R (R (R (R Zbu (R ZWc ToLb 92) 76) Zoc 75) TAo 27) ZJc 12) ZId 80) 11) 59) 16) ZVb 74) (R (R Zbu THl 76) ZJc 12) 108) 11) 16) (R Tlu ZCm 45) 47) Zfj 35) TxJb 171) 10) Tmk 41) ZAl 44) 100) ZUi 36) 34) ThF 170) 43) Tam 46) 42) Tvo 106) 50) Tuo 114) Two 90) TCEb 176) ToQb 107) 214) 100) 190) TqRc 36) Tam 46) 99) 48) TBo 116) Tcp 112) Tko 113) 42) Tvo 106) TRm 49) 50) Two 90) Tuo 114) 128) Tjo 125) 42) Tvo 106) TRm 49) 50) Two 90) Tuo 114) 111) 56) Two 90
  have TUtd:= R Ttn Tqe 83
  have TXtd:= R (R TTnb Tam 46) TRm 49
  have Teud:= R (R TEFb ZBl 44) Tmk 41
  have Tpud:= R TtIb Tma 73
  have Ttud:= R Txg ZDc 75
  have Tuud:= R Ttn TBn 116
  have TCud:= R (R (R (R (R ZZk ZZi 98) Txo 122) (R ZAn (R ZDn (R (R (R TUFc TYe 86) TNj 102) TLLb 78) 82) 118) 110) ZZi 98) Tyld 72
  have TKud:= R TCD Twl 108
  have TRud:= R (R (R ZJj (R ZHj (R TvKb THl 76) 108) 68) TAn 116) Tyld 72
  have TYud:= R Zen (R Zgn (R TDIb TJj 102) 104) 110
  have Tevd:= R (R (R (R TdTb (R ZDn (R (R Zqg (R Zog (R (R TUFc (R u70 Zrf 70) 86) Tad 78) 94) 74) TMj 102) 98) 118) Tyo 122) Zre 82) Tyld 72
  have Tgvd:= R (R Ten TRn 54) TRm 49
  have Tovd:= R (R Zcl ZNl 108) Ttk 105
  have Tvvd:= R Tvn TUi 99
  have Txvd:= R TUFc Tyld 72
  have Tyvd:= R (R (R Zcb TDa 67) Tua 66) Tyld 72
  have Tzvd:= R TvKb Tyld 72
  have TAvd:= R TsKb Tyld 72
  have TBvd:= R TqKb Tyld 72
  have TCvd:= R TrKb Tyld 72
  have TDvd:= R (R (R (R TwOb TZi 103) Tpe 81) TyFc 66) Tyld 72
  have TEvd:= R (R (R TvKb TTg 76) TSg 84) Tyld 72
  have THvd:= R TYo Too 125
  have TTvd:= R Zhn (R Zcn (R TzIb Tld 79) 111) 80
  have Tjwd:= R (R Txvd ZOh 86) ZPh 78
  have Tnwd:= R (R Ttg TMh 95) Tqe 83
  have Tswd:= R (R TbGc TYm 97) TZm 81
  have Tvwd:= R Zaf (R ZZe (R TpIb TVe 86) 82) 88
  have Tywd:= R (R TRPb (R Zcr (R (R (R TSo Zms 190) ZHp 207) TUl 46) 208) 160) Tih 30
  have TAwd:= R (R Tgl TDvd 99) Tqe 87
  have TIwd:= R (R (R TOKb TCvd 81) TBvd 73) TAvd 97
  have TOwd:= R (R TMGb Zdh 92) TGf 89
  have TZwd:= R TXFc TYi 97
  have Tixd:= R Tdh TSRb 157
  have TJxd:= R (R TCqd Tvm 103) Twm 79
  have TLxd:= R (R TBv Zdd 9) Zbd 14
  have TQxd:= R (R Tovd Zjc 74) Tzo 122
  have TZxd:= R Txu TOn 56
  have Tcyd:= R (R Tzk (R TYu Tnk 45) 41) Trzb 43
  have Teyd:= R (R Trv ZZh 15) ZYh 23
  have Tnyd:= R (R Zrv (R Zlv (R Zhu ZHl 12) 42) 48) (R (R Zgu (R Znv ZEl 48) 12) (R (R Zju ZCl 12) ZAl 48) 42) 43
  have Ttyd:= R TXu (R Tbv Tmk 43) 42
  have Twyd:= R ZXc (R ZYc (R TAIb TXc 78) 80) 74
  have Tyyd:= R (R TCvd TMh 87) TNh 79
  have TEyd:= R (R Tzh TXa 86) TWa 78
  have TKyd:= R (R Twn TsIb 83) TBn 84
  have TMyd:= R TGIb Tqi 97
  have TPyd:= R Tgu (R TEu (R TWt Zke 20) 50) 26
  have TQyd:= R Zqg TGf 89
  have TTyd:= R (R Tdh Zyh 30) TAf 25
  have Tczd:= R (R Zzu Tih 32) Tlh 26
  have Tfzd:= R TQyd Zeh 92
  have Tjzd:= R TBu (R TLt Zsc 12) 43
  have Tozd:= R TCQ Tdp 128
  have Trzd:= R ZEu Tnrd 48
  have Tszd:= R (R TEu (R Zdv TRK 32) 29) Taob 50
  have Tzzd:= R (R Tgu (R Zxu TDf 27) 29) (R (R Tpu TAf 29) Tzf 27) 26
  have TDzd:= R TyLc TRm 49
  have TEzd:= R TbGc Tyb 73
  have TJzd:= R TMu (R Txu ZUh 27) 32
  have TLzd:= R Tyu Tqh 32
  have TQzd:= R TDu (R TAu Tam 42) 48
  have TUzd:= R TQo (R (R TFu (R TMu TRK 32) 29) TOn 56) 54
  have TWzd:= R (R Tgu TLzd 26) Tczd 29
  have TXzd:= R TSo TWzd 30
  have TYzd:= R TUzd TgJ 190
  have TcAd:= R (R Zgv (R Zlv (R Zrv ZGl 48) 42) 36) (R (R Znv (R Ziv ZBl 36) 42) (R (R Zfv ZDl 36) ZAl 42) 48) 43
  have TeAd:= R TiLb (R u65 Zce 65) 81
  have TjAd:= R TwLb ZZg 28
  have TBAd:= R Znv (R Zfv Zyk 36) 48
  have TEAd:= R (R Tch TAf 25) Tlh 30
  have TFAd:= R Tgvd Zke 18
  have TIAd:= R (R (R (R TFKb TrKb 81) TsKb 97) Tyld 72) TBvd 73
  have TOAd:= R (R TFm Tlb 16) Tnb 40
  have TUAd:= R (R (R (R TKKb TqKb 73) TrKb 81) ZVt 72) TAvd 97
  have TBBd:= R ZNu (R ZKu (R Zxu (R Zcu TdOb 12) 26) 42) 48
  have TFBd:= R (R (R Zgi u93 93) Tib 87) Thb 79
  have TOBd:= R TiNb TGl 108
  have TVBd:= R (R (R (R ZZc (R (R ZXc Tyuc 75) (R (R (R (R TiLb Zic 74) TIf 89) Tla 81) Tzo 122) 73) 80) TEl 108) TTg 92) Zjc 74
  have TWBd:= R (R (R TGKb TAvd 97) TCvd 81) TBvd 73
  have TZBd:= R (R (R (R TVFc Zqe 82) Tla 73) Tyo 122) THf 89
  have TeCd:= R TiZc TAl 108
  have TnCd:= R TqRc (R TEFb Tfo 41) 49
  have TwCd:= R (R Zeu ZTg 12) ZRg 32
  have TACd:= R (R (R TyXb ZUh 31) ZVg 28) TDf 25
  have TCCd:= R (R TLo TNg 92) Two 122
  have TLCd:= R TUG Two 122
  have TOCd:= R (R (R TOo TVg 92) TGl 108) Tep 128
  have TZCd:= R TiBb (R TgTb TbX 170) 190
  have TaDd:= R (R TLo TOg 92) Tdp 128
  have TdDd:= R TNo TAl 108
  have ThDd:= R Zlv (R ZZu (R Zgu (R ZKu TACd 27) 12) 32) 43
  have TmDd:= R (R TGIb Zql 107) TYj 103
  have ToDd:= R TDvd Tqe 87
  have TqDd:= R (R Ttn Tyn 116) TWm 113
  have TsDd:= R (R (R TZo TLh 95) Tep 128) Tum 111
  have TtDd:= R (R TUqc Tlh 30) TAf 25
  have TuDd:= R Tasd Zkm 46
  have TvDd:= R (R (R (R (R TDDc TgF 178) ZUi 34) Zbc 10) ZZg 28) ZIl 44
  have TwDd:= R (R TLo TSg 92) Two 122
  have TxDd:= R (R (R (R (R (R (R TxGc (R (R Txg TbGc 75) TZFc 83) 91) TqKb 73) TrKb 81) (R (R TsKb Twm 79) Tvm 103) 97) Twm 79) Tyld 72) Tvm 103
  have TADd:= R (R (R (R TQyd (R Tto TeAd 113) 82) TNg 92) TGf 89) Two 122
  have TTDd:= R (R (R TJKb TCvd 81) TAvd 97) TBvd 73
  have TZDd:= R TFzb (R TACd TZzb 155) 171
  have TgEd:= R (R (R (R TIld (R TQo (R (R ZAn Zeo 118) ZNi 98) 54) 34) TgJ 190) TuE 170) Tam 46
  have TiEd:= R TiZc TCn 116
  have TjEd:= R TiEd THl 108
  have TmEd:= R THJb Tzf 25
  have TsEd:= R (R TUn TVa 86) TWa 102
  have TwEd:= R TSo TvQb 190
  have TGEd:= R TAw (R TTK TMld 95) 83
  have TOEd:= R (R (R TNo TTg 92) TAl 108) Two 122
  have TREd:= R ZLj (R ZKj (R TEIb TIj 102) 98) 104
  have TWEd:= R (R Zfv (R Zfu ZHl 12) 42) (R (R Zgu ZJl 12) ZGl 42) 36
  have TZEd:= R (R (R TSNb (R Tvg TMld 83) 95) TQg 92) ZBc 75
  have TbFd:= R TAHb TWg 92
  have TdFd:= R (R TwEd ZRg 28) Tzf 25
  have ToFd:= R TpGc (R TIAd (R TWBd (R TIwd (R TTDd (R (R (R (R TNKb TCvd 81) TAvd 97) TBvd 73) (R TPPb (R TvDd Tmk 41) 26) 42) 36) 43) 50) 20) 12
  have TqFd:= R Taw TTg 92
  have TwFd:= R TmQb TVg 92
  have TxFd:= R TWNb Tuo 122
  have TAFd:= R (R Tcl Twl 108) TZi 99
  have TKFd:= R Zsv (R ZOu (R Zku (R (R (R TLv Tzf 25) TAo 59) ZTg 28) 12) 27) 43
  have TNFd:= R Tbv (R Zil Ttyd 41) 43
  have TWFd:= R TmQb TTg 92
  have TXFd:= R TiLb (R TVFc (R TBIb (R TjIb TVa 86) 78) 82) 74
  have TYFd:= R (R TNo TNg 92) Two 122
  have TdGd:= R (R TAGb (R TxFd (R TiIb (R TqIb TXa 102) 86) 98) 82) Tuo 122
  have ToGd:= R Tjrd (R TACd TLN 155) 160
  have TpGd:= R TSM TDl 108
  have TMGd:= R TdFd Tqh 30
  have TlHd:= R Znv (R Zxv (R Tgv (R Ziv TDRb 36) 56) 50) 42
  have TqHd:= R TSu (R TNFd TuGb 35) 36
  have TtHd:= R Zxv (R ZEu (R Zuu TKRb 20) 26) 50
  have TvHd:= R TCLc TNn 54
  have TAHd:= R (R Tnwd TGf 89) TNg 92
  have TRHd:= R Tzu (R TEu TDRb 50) 36
  have TTHd:= R ZYu (R Zdv TDRb 50) 36
  have TaId:= R Znv (R Zxv (R Ziv ZUi 36) 50) 42
  have TbId:= R (R (R Ttn Tzn 116) TWm 113) Tne 83
  have TqId:= R (R TyXb (R ZQq (R TGJb TRm 49) 208) 155) TAo 59
  have TsId:= R TwDd TBn 116
  have TvId:= R (R TZed (R TTo TFAc 190) 160) Tih 30
  have TzId:= R TAu (R ZKu (R TXu (R Zru TvId 20) 56) 27) 29
  have TFId:= R (R TcAd TiO 100) Zzl 108
  have TGId:= R Tbv (R Txu TAo 27) 43
  have TJId:= R (R TQo Tem 46) TPn 54
  have TQId:= R (R (R TmMb (R (R Tgvd Tkqd 18) ZRi 33) 34) (R (R (R Tdn ZVi 34) TSn 54) TRm 49) 38) TOn 54
  have TdJd:= R (R (R (R (R (R Tyob TLEb 170) ZCl 44) Zbc 10) TXl 46) Tqh 30) ZYg 28
  have TfJd:= R (R TCu TzD 45) Tqh 30
  have TiJd:= R (R (R TTh Tnwc 160) ZKf 24) Tqh 30
  have TjJd:= R TCu TXl 45
  have TnJd:= R (R (R (R ZZc (R (R (R (R (R TtGc (R Zbl Tso 105) 89) TZc 110) TYc 94) Tzo 122) Zjc 74) 80) TEl 108) TTg 92) Zkc 74
  have TpJd:= R (R TWFd TTtd 122) Zeg 26
  have TrJd:= R (R TYu Tmk 43) Tnk 45
  have TtJd:= R (R TBk Tcrd 46) TrJd 41
  have TzJd:= R Txm Tnd 79
  have TGJd:= R (R (R (R TSu (R TXu (R (R Tcyd Zkm 46) ZUi 34) 42) 36) TEl 106) THl 100) Zzl 44
  have TkLd:= R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R TSu (R (R TWCc (R Zil (R (R (R (R (R (R (R (R TSu (R (R TWCc (R (R TTK (R ZYc (R (R ToIb (R (R Zpg TYc 94) TXc 74) 78) (R (R ZYc Tmd 75) Tkd 80) 79) 80) 95) Zoc 75) 11) ZDl 44) 36) TeMb 68) ZQm 112) TGf 89) TNg 92) (R TBm (R (R (R (R TXu TBAd 56) TXtd 42) TEl 106) TuGb 34) 40) 108) TwV 96) Zoc 75) 35) 11) ZDl 44) 36) ZQm 112) ZCm 47) Tqk 41) Two 122) ZMr 176) TlMb 54) TUl 46) (R (R (R (R (R TSu (R (R TWCc (R Tov Zoc 75) 11) ZDl 44) 36) TjEd 100) TQg 92) Two 122) TGf 89) 84) ZCr 171) Zsn 114) TWFd 100) Two 122) (R (R (R (R (R (R (R (R (R TSu (R (R (R (R (R TnHb (R TCm (R Zns (R (R (R (R (R TXu TMAb 106) TGJd 108) (R Tszb Tdo 41) 42) TDFb 170) ZId 80) 210) 16) 190) Zfl 107) ZCm 47) TUl 46) ZDl 44) 36) TWFd 100) Two 122) TeMb 68) TQg 92) TWFd 100) Two 122) (R (R TLqc (R (R Tov (R (R Tvwd ZTc 68) TBn 116) 75) Tne 83) 108) TyGc 96) 84) TAHd 87) 59) TlMb 54) Zsn 114) TQg 92) Two 122) TGf 89) ZMr 176) (R (R (R (R (R TBNc TbP 178) TQg 92) Two 122) TGf 89) TgJ 190) 208
  have TlLd:= R TSld Tko 113
  have TqLd:= R (R Ziv (R Zju ZIl 12) 36) TWEd 48
  have TzLd:= R (R (R TWCc ZEl 44) TAo 59) Zsc 11
  have TALd:= R TJu TUl 45
  have TDLd:= R TTo Tih 30
  have TELd:= R ZZu TXl 42
  have TILd:= R (R TUu Tqk 45) TrJd 42
  have TOLd:= R TYu (R TQt (R Tuu Zsc 27) 12) 43
  have TRLd:= R (R Zlv TrJd 42) TILd 43
  have TSLd:= R (R TYu (R (R Tdv (R TUu (R TPu (R (R Tdob TRm 49) ZUi 34) 36) 42) 50) TILd 41) 43) (R Tdv TRn 50) 54
  have TWLd:= R Znv (R (R Tzk TqLd 44) TaId 34) 42
  have TaMd:= R TiLb (R TXFd Tyb 73) 74
  have TdMd:= R Zcv (R ZNu (R Zju (R TDu TACd 29) 12) 27) 32
  have TmMd:= R TbJ (R (R (R (R (R Trqd (R (R TdGd ZVe 84) TId 81) 82) Txn 116) TWm 113) TXPb 100) TYi 97) 99
  have TuMd:= R (R (R (R TQxd (R TVGc (R Thm TLj 102) 110) 98) TnJd 78) TEl 108) Ttk 105
  have TwMd:= R (R TXh (R u6 Zhd 6) 30) ZOd 16
  have TFMd:= R (R (R Tcob (R (R TGJb TVm 49) TBf 25) 17) TkPb 9) TuE 170
  have TnNd:= R TAMb (R TCLc TFAc 190) 160
  have TBNd:= R (R (R (R (R (R Ttg TNg 92) TGf 89) (R TBG (R TaMd Tpe 81) 75) 83) Two 122) TRg 92) TGf 89
  have TMNd:= R TYFc Ttk 105
  have TWNd:= R (R (R (R TUAd (R (R TTDd Tqw 100) ZGl 36) 48) (R (R (R (R (R (R (R Tfl TbGc 75) TXFc 99) Tsm 111) TCvd 81) TBvd 73) Zzl 108) TAvd 97) 112) TCqd 83) Tfrd 75
  have TrOd:= R (R (R (R TNKb (R (R TIwd (R (R TTDd (R (R (R (R (R TNKb (R (R TIwd (R (R (R (R (R TTDd (R TTqd TbJ 114) 100) ZBl 36) Zzl 108) TXFc 99) TzKb 68) 43) TWNd 107) 42) TBvd 73) TAvd 97) TCvd 81) TAn 116) 100) ZBl 36) 43) TWNd 107) 42) TAvd 97) TBvd 73) TCvd 81
  have TtOd:= R TYSb Tqk 41
  have TFOd:= R (R (R (R (R (R (R (R TrOd TeLb 106) (R (R (R TrOd (R TiO Tvo 122) 106) Zzl 108) (R (R TREd Tcp 112) THo 116) 128) 92) TzKb 68) TXFc 99) TBvd 73) TAvd 97) TCvd 81) Zzl 108
  have TDPd:= R (R (R (R TPKb TBvd 73) TCvd 81) TAvd 97) (R (R (R (R (R TrOd (R (R TIwd (R (R TTDd (R (R (R TUAd TZCc 112) ZDl 48) (R (R TrOd (R (R TTDd (R (R (R (R (R (R TIwd (R (R TpGc (R (R TXld (R (R TIAd (R (R TPPb (R (R (R TUAd (R (R (R (R TGKb (R (R (R (R (R (R (R (R TTh Zdr 160) TPSb 210) ZKf 24) Zke 18) ZXg 28) Tqh 30) TNn 54) (R (R (R (R (R TEKb TsKb 97) TqKb 73) TrKb 81) Tyld 72) (R TXld (R TxGc ZUh 27) 32) 29) 31) 50) TbJ 114) TXFc 99) TOBd 91) 112) ZDl 48) Tvo 122) 26) TTg 90) 20) TWg 84) 32) TgNb 96) 76) ZFl 12) 43) TMNd 107) Zzl 108) TAvd 97) TCvd 81) TBvd 73) 36) TFOd 100) 106) (R (R TTDd (R TrOd (R (R (R (R (R (R TIwd (R (R TUAd Tcp 112) ZDl 48) 43) TMNd 107) TBvd 73) TCvd 81) TAvd 97) Zzl 108) 106) 36) TFOd 100) 128) 92) 36) TFOd 100) 43) TMNd 107) 106) Zzl 108) TAvd 97) TCvd 81) TBvd 73) 56
  have TEPd:= R TMNd Tul 108
  have TFPd:= R TxG TOg 92
  have THPd:= R TiCb ZCm 47
  have TmQd:= R (R (R (R TYFc (R TXMb (R (R TNKb (R (R (R Tfl (R (R TUAd (R (R (R (R (R (R (R Tzeb (R (R TKo (R TpGc (R TPPb (R (R (R TxGc (R (R TjOb (R TIAd (R (R TWBd Txn 114) Zke 50) 20) 18) Tzf 25) 27) TUg 84) ZQg 28) 26) 12) 116) ThC 91) 92) TCQ 90) ThOb 76) Tdp 128) Tlo 122) ZDk 41) Zkm 46) 48) Tsm 112) 111) Tfrd 75) TXFc 99) 42) TEPd 106) 45) 105) TCvd 81) TBvd 73) TAvd 97
  have TpTd:= R (R (R (R TPKb (R (R (R TNKb (R (R (R (R (R (R TNKb (R (R (R (R TYFc (R Tfl (R (R (R TUAd (R (R TXld (R (R (R (R (R (R (R Tfl (R (R TUAd (R (R TXld (R TYFc (R TXMb (R (R TNKb (R (R (R (R (R (R (R (R TCm (R (R (R TpGc ZYc 76) ZPd 12) ZId 80) 16) (R (R (R ZNr (R ZMr (R (R (R TkAc (R TlAc (R (R (R (R TPPb Zpg 90) Zxh 94) ZVb 74) TVnb 26) 30) 10) TgJ 190) TDFb 170) 208) 210) TDPd 44) Zkm 46) 176) TzKb 68) TDPd 44) Tlo 122) Tso 89) ZBm 47) Zkm 46) 42) TEPd 106) 45) 105) 32) TmQd 96) 48) Tsm 112) 111) Tfrd 75) TXFc 99) TBvd 73) TAvd 97) TCvd 81) (R (R TLKb (R TxDd (R (R (R (R TEKb (R TPPb (R TpGc TsQb 12) 26) 29) ZTh 31) TZEd 76) TAw 90) 95) 91) (R (R (R (R (R (R (R (R (R (R (R (R (R Tfl (R (R TUAd (R (R TXld (R TYFc (R TXMb (R (R TNKb (R (R (R (R (R (R (R TIAd (R (R TXld (R (R (R (R TPKb (R (R TYFc (R (R (R Tfl (R (R TUAd (R TXMb (R (R TNKb (R (R (R (R (R (R (R (R TPPb (R (R TpGc (R (R TCm (R ZNr (R ZMr (R ZQr (R (R (R (R (R TkAc (R TnHb (R (R (R (R TcSb (R (R (R (R TXob (R TMc TxN 141) 194) (R (R TXh TTe 30) (R u6 Zjf 6) 24) 22) ZXb 9) Tmpb 15) 13) TRK 29) (R (R TSo (R u62 Zxm 62) 46) Tsh 30) 14) TJId 38) 54) 10) TSyb 160) TEJb 173) TgJ 190) TDFb 170) 216) 208) 210) 176) ZPd 16) 12) TtAb 76) 90) (R TiJd (R TYo ZTh 95) 31) 26) TxKb 2) TAKb 8) TDPd 44) Too 125) ZBm 47) Zkm 46) 42) TEPd 106) 45) 48) Tsm 112) 111) Tfrd 75) TXFc 99) 105) ZKf 24) 56) TAvd 97) TBvd 73) TCvd 81) 32) TmQd 96) 20) ZQg 28) (R (R (R TpGc (R TPPb (R (R (R TdOb TTzb 170) ZPd 16) ZHl 44) 26) 12) TSg 90) TEic 76) 84) Tlo 122) ZDk 41) ZBm 47) Zkm 46) 42) TEPd 106) 45) 105) 32) TmQd 96) 48) Tsm 112) 111) Tfrd 75) TXFc 99) TBvd 73) TAvd 97) TCvd 81) (R (R Tun (R (R (R TqMb (R Tel (R u65 ZLi 65) 99) 97) TyFc 66) Tqo 105) 113) THo 116) 128) TCqd 83) Tfrd 75) TXFc 99) TBvd 73) TAvd 97) TCvd 81) 27) 92) 32) TmQd 96) 48) Tsm 112) Tso 89) 111) 105) TCqd 83) Tfrd 75) TXFc 99) 42) TEPd 106) TBvd 73) TAvd 97) TCvd 81) (R (R (R (R TTDd (R TpGc (R TUAd (R (R (R (R (R (R (R Tvn TXFc 99) TrKb 81) TsKb 97) TqKb 73) TCqd 83) Tyld 72) (R (R (R TGKb (R TIAd (R (R (R (R TDRb (R TrOb (R Znr TbP 208) 164) 178) Zyk 40) ZHl 44) ZUi 34) 20) 50) TBn 84) TbJ 114) 116) 48) 12) 36) Twl 112) TAl 76) Tyl 100) 108) 42) TEPd 106) TXFc 99) 56) TAvd 97) TBvd 73) TCvd 81
  have TTTd:= R (R (R TIwd (R (R (R (R (R (R (R TGKb (R TPKb (R TXMb TtOd 45) 56) 50) TbJ 114) TXFc 99) TBvd 73) TCvd 81) TAvd 97) TAo 59) 43) TpTd 107) Tzf 25
  have TtVd:= R (R (R (R (R TTDd (R (R (R Tvn TZFc 83) TXFc 99) TAn 116) 100) (R (R (R (R (R (R (R TFKb (R Tvn TBn 116) 84) (R (R (R (R TPKb (R (R (R TGKb (R (R (R TIwd (R (R (R (R (R (R (R (R (R (R TNKb (R TpGc (R (R (R (R (R (R (R (R TPPb (R TGKb (R TPKb (R (R TXld (R TEKb TRld 29) 32) TjXc 96) 56) 50) 26) (R (R (R (R (R (R (R TVBd TGEd 91) Tfrd 75) TzKb 68) TBvd 73) TCvd 81) TAvd 97) TpTd 107) 90) ZKe 84) TbJ 114) TXFc 99) TBvd 73) TAvd 97) TCvd 81) 76) 106) (R (R (R (R TPKb (R (R (R TGKb (R (R (R TIwd (R TDKb (R (R (R (R (R Tasd (R Tzk (R Zwr (R ZMr ZHp 208) 207) 170) 176) ZUi 34) Zkm 46) Tmk 41) ZAl 44) 45) 43) TpTd 107) Zyk 40) 50) TbJ 114) TXFc 99) 56) TAvd 97) TBvd 73) TCvd 81) 42) TBvd 73) TAvd 97) TCvd 81) (R TXMb (R (R (R (R TXld (R TEKb (R (R (R (R (R (R TEm (R (R (R (R (R Ttpb TVn 39) ZKd 15) TWn 23) (R (R Tbo ZIf 24) TQn 54) 22) (R (R TBm Zvk 40) Zlm 46) 38) 16) (R (R TNl Zbd 13) Znm 46) 14) Zbs 184) ZNr 176) ZJr 173) (R TXMb (R (R TIwd (R (R (R (R TPKb (R (R (R (R (R (R TPPb (R TLKb TwV 91) 90) TzLd 27) TKRb 26) Tkhb 171) TxFb 178) Tfrd 75) 56) TAvd 97) TBvd 73) TCvd 81) 43) TpTd 107) 45) 210) 29) 96) (R TTNc ZJl 44) 32) ZCm 47) Tqk 41) 45) 12) (R (R Toa ZQa 67) Zts 66) 3) TxKb 2) TAKb 8) TDPd 44) 43) TpTd 107) Zyk 40) 50) TbJ 114) TXFc 99) 56) TAvd 97) TBvd 73) TCvd 81) 20) TCqd 83) TXFc 99) TAvd 97) TBvd 73) TCvd 81) 36) TAvd 97) TCvd 81) TBvd 73
  have TiXd:= R (R TUAd (R (R (R (R (R (R (R (R TPPb (R (R (R (R (R (R (R (R (R (R TOo (R TKo (R (R (R (R ToFd TTqd 100) Tvo 106) Tuo 114) TUg 84) 122) 92) TOCd 76) TzKb 68) TXFc 99) TBvd 73) TAvd 97) TCvd 81) TpTd 107) Tep 128) (R (R TIAd (R (R TLKb TFPd 91) TTTd 27) 20) TBn 84) 116) 26) Tozd 90) (R (R (R (R (R (R TUAd (R (R TNKb (R (R (R (R (R (R (R TIwd (R TxGc (R (R TTDd (R (R (R (R (R TPPb (R (R TXMb (R (R (R (R TPKb (R (R (R (R Tun (R TGKb (R (R TkGb TNn 54) Zin 49) 50) 113) TbJ 114) TCqd 83) TXFc 99) 56) TAvd 97) TBvd 73) TCvd 81) 45) TFDc 25) 26) TLCd 90) TBvd 73) TCvd 81) TAvd 97) 36) TAo 59) 27) 43) TpTd 107) TFPd 91) TCqd 83) Tfrd 75) Tep 128) TFl 100) 42) TBl 106) 112) TtVd 48) TBvd 73) TAvd 97) TCvd 81) (R (R (R (R TIwd (R (R TUAd (R (R (R (R (R (R (R TxGc (R (R TXMb (R TTDd (R (R (R (R TNKb (R (R TPKb (R (R (R (R TGKb (R ToFd (R (R TXFd (R TdJb ZQf 25) 89) TNn 54) 90) 50) TBn 84) TbJ 114) TXFc 99) 56) TpTd 107) 42) TBvd 73) TAvd 97) TCvd 81) 36) 45) TAo 59) 27) TxG 91) TCqd 83) Tfrd 75) TGl 76) TFl 100) TBl 106) 112) TtVd 48) 43) TpTd 107) TJo 92) TEo 122) 116) 108) TBvd 73) TCqd 83) TCvd 81) TAvd 97) Tfrd 75) 112) TtVd 48
  have TIXd:= R (R (R ZPc (R Zkl (R (R TYud ZBm 111) ZId 80) 47) 16) TxJb 171) THO 140
  have TnYd:= R (R (R (R (R (R TlSb (R ZNq TzJb 214) 154) ZWb 10) Zqc 11) Zdd 13) Tqk 41) TAf 25
  have TZYd:= R (R TUAd (R (R (R (R (R (R (R TFKb (R (R TPPb (R (R TMo TSg 92) TTtd 122) 90) (R (R (R (R (R (R (R (R TpGc (R (R Twyd (R (R TEic TEl 108) Tvo 122) 106) TWg 92) 76) (R (R (R (R (R TXMb (R TXld (R (R TKo TBn 116) (R (R TIwd (R (R (R (R (R TNKb TdJd 42) Tvo 106) TBvd 73) TCvd 81) TAvd 97) 43) TpTd 107) 122) 32) 45) TFDc 25) TBvd 73) TCvd 81) TAvd 97) 12) Zeg 90) Tfrd 75) TzKb 68) TBvd 73) TCvd 81) TAvd 97) 26) 84) (R (R TXld (R (R (R (R (R TIwd (R TXMb (R (R (R TUAd (R (R (R (R (R (R (R (R (R TGKb (R (R TPKb (R (R TLKb (R (R TEKb (R TPPb TRld 26) 29) TAw 90) 91) Tfrd 75) 56) TCqd 83) 50) TbJ 114) TXFc 99) TBvd 73) TCvd 81) TAvd 97) (R (R (R TPPb (R (R (R (R TpGc (R TTDd (R (R TEKb (R (R TACd (R TZDd (R ZTq (R (R (R TYud (R ZPc ZId 16) 80) THO 140) ZBm 111) 214) 47) 155) Zsc 11) 29) ZZa 4) 36) 12) TiO 100) TqFd 76) TTtd 122) 90) TTTd 26) ZUg 28) 27) TDPd 44) Tcp 128) 112) TtVd 48) Tqk 41) 45) 43) TpTd 107) TAvd 97) TBvd 73) TCvd 81) 32) TiXd 96) 20) TBvd 73) TCvd 81) TAvd 97) TiXd 96) Tcp 128) 112) TtVd 48
  have TOZd:= R (R TXld (R (R TUAd (R (R TIwd (R (R (R (R TXMb (R TZYd (R (R (R TNKb (R TpGc (R (R (R TUAd (R TZYd (R (R TTDd (R (R (R (R (R TNKb (R (R TIwd (R TXMb (R TPKb (R (R (R TPPb (R (R TxGc (R (R (R TGKb (R (R TdJb (R TEKb TDf 29) 25) TNn 54) 50) TbJ 114) TAo 59) 27) TGEd 91) 90) Tfrd 75) TXFc 99) 56) 45) 43) TpTd 107) 42) TBl 106) TBvd 73) TAvd 97) TCvd 81) 36) TFl 100) 108) 112) TtVd 48) (R TdJd TFDc 25) 26) 12) 42) TGl 76) TBl 106) 108) 45) TBvd 73) TCvd 81) TAvd 97) 43) TpTd 107) 112) TtVd 48) 32) TiXd 96
  have TRZd:= R (R TFm ZJl 44) ZPd 16
  have TTZd:= R TnHb TNn 54
  have Tdae:= R Zku (R Zhu (R Zgu (R Zcu (R TLt (R (R (R TKSb TDf 25) ZUi 34) TAo 59) 29) 27) 42) 43) 50
  have Teae:= R TREd TEMb 103
  have Tiae:= R (R (R (R TrFb Teae 111) TAn 116) TVi 99) Tul 108
  have Tlae:= R (R (R TOZd TcGc 79) (R (R Toa (R u71 Zwb 71) 67) TyFc 66) 87) (R (R Toa (R u71 Zxb 71) 67) TyFc 66) 103
  have TMae:= R (R TOZd Tvm 103) Twm 79
  have TQae:= R TsIb TId 81
  have Tybe:= R (R (R TQo TUKb 46) (R TQo (R TRo (R (R ZEu (R Tlu TUl 45) 48) Tlh 26) 30) 46) 29) TlMb 54
  have TIbe:= R (R (R TFFc TIf 73) THf 81) Tro 113
  have TPbe:= R TLCd Tdp 128
  have TSbe:= R (R (R Zbl Zym 110) Zkc 74) Tzo 122
  have Tbce:= R (R TnHb TURb 190) TUl 46
  have Tjce:= R Ttg TVo 95
  have Tkce:= R (R TmAb ZTg 28) Tzf 25
  have Tlce:= R TRZd Zyk 40
  have Tqce:= R Tou (R Zbu (R ZEu (R Zzu (R ZAu Tlce 36) 32) 48) 12) 56
  have Tsce:= R TSu (R Thv TnGb 50) 36
  have Tyce:= R (R (R Tcv (R Tev (R TPu (R Tdv TqRc 50) 36) 56) 48) Tnk 45) Tfo 49
  have TBce:= R (R (R ZXc Zjc 74) TTg 92) TEl 108
  have TDce:= R (R Tlae Twk 97) Txk 73
  have TNce:= R ZPc (R ZQc (R TVIb (R u1 ZLb 1) 9) 10) 11
  have TQce:= R (R TOZd Tnd 79) TYj 103
  have TTce:= R TeCd TBn 116
  have Tdde:= R Zgu (R ZZu (R Znv (R (R (R Znv (R TXu (R Zgu (R Zru (R ZZu TMNb 32) 20) 12) 56) 48) (R Zfr (R (R TUu (R Tmnb Tcrd 46) 45) TCEb 176) 214) 160) ZPd 16) 48) 32) 12
  have Tmde:= R (R TOZd Tum 79) Ttm 103
  have Tqde:= R TNl Zjm 46
  have Txde:= R (R TREd (R Tcl (R Tfl (R (R TuIb Txk 73) Thb 79) 75) 105) 103) Teae 111
  have TEde:= R (R (R (R (R TdTb Tzn 116) (R Zbf (R (R TMic Zre 82) (R u70 Zof 70) 86) 88) 118) Zre 82) TSg 92) TWm 113
  have TQde:= R Tlce (R ZPr TeAb 213) 176
  have TTde:= R (R TZo TJh 95) (R (R TOZd Ttm 103) TsDd 79) 111
  have TVde:= R Tap Tmde 111
  have Tmee:= R TKud (R (R TlO Tsm 111) Tcp 128) 105
  have Tree:= R ZFu TRm 50
  have Tsee:= R Tyu (R ZIu (R Zdv (R Zeu (R (R Zav TqId 43) TDf 25) 12) 50) 27) 29
  have Tvee:= R Tlae ZUb 73
  have TGee:= R Tuu (R Tdv (R TPu (R Tbu (R Tlu (R TQt (R TUu (R (R (R (R (R (R TmAb (R TDDc THD 178) 154) Tzf 25) ZSg 28) Zke 18) ZIl 44) Zbc 10) 42) 12) 26) 20) 36) 50) 27
  have TZee:= R Zku (R Zau (R Zeu (R Zbu TIMb 26) 32) 20) 50
  have Tbfe:= R TLt (R TDu ZJl 48) 12
  have Tcfe:= R (R Ttpb Tvj 38) Twj 39
  have Tofe:= R TCu (R TAu (R TLt (R Tgu ToTb 26) 12) 42) 45
  have Tqfe:= R (R Zzu TwCd 26) (R (R (R Zbu ZVg 12) TwCd 26) Zhi 96) 32
  have Twfe:= R (R (R Tsce (R Zku (R Zfu TDRb 36) 50) 56) ToTb 12) Zkm 46
  have Tyfe:= R Tou (R ZFu (R ZBu (R ZAu TDRb 36) 42) 50) 56
  have TAfe:= R (R (R (R (R TYo (R TOZd TLh 79) 95) TvV 103) TCGc 87) Tdp 128) Too 125
  have TEge:= R (R (R (R Tbp (R (R (R (R (R (R TQld (R TFFc TYpd 81) 87) Twm 79) Zsl 99) Tqo 113) Twk 97) Txk 73) 111) (R Tbp Tvm 111) 103) (R TDce (R (R (R (R (R (R TDce (R (R (R (R (R (R (R TMo (R TlO Znl 111) 108) Zph 92) (R TDce (R (R (R TNIb (R TKo Zol 108) 99) TBn 116) Tlo 122) 81) 84) Tyyd 91) TvV 103) Tlo 122) Too 125) 81) TAfe 96) (R (R (R (R (R (R (R (R (R TGee (R TXzd (R Zns (R Zps (R (R (R (R TBBd (R TWLd (R Tqce (R (R (R Tofe (R (R TAu (R Zov (R ZBu (R TXu (R Zru TwLb 20) 56) 26) 50) 29) (R TZee Thqd 12) 42) 29) TWEd 44) Tqfe 28) 26) 48) 27) TCEb 176) TTHb 154) TDFb 170) 214) 210) 190) 45) TtQb 114) Zph 92) ZDk 41) TAfe 96) Tcrd 46) Ttk 106) Tcp 112) (R (R (R Tsn Zol 99) TGo 116) Tqo 113) 108) 128) (R (R Ttn Tke 83) TBn 116) 84) (R Tyyd (R (R (R Twn TZm 113) Tpe 83) TZi 99) 103) 91) Tqo 113) 81) 95) Too 125
  have TOge:= R (R Tlu (R ZBu (R Tqce (R (R TlAc TGAb 190) (R Tgu Tczd 29) 30) 176) 42) 45) Tcrd 46
  have TSge:= R ZZu (R Zeu (R ZYu (R (R ZZu (R Zeu (R Zzu (R TJu (R (R Tyu Tsqd 29) Zbc 10) 45) 26) 12) 42) ZIl 44) 36) 12) 42
  have Tghe:= R (R Zeu (R Zbu (R Zau ZXg 20) 26) 32) (R (R Zzu (R Zmu Zah 20) 32) (R (R Zpu ZYg 32) ZZg 20) 26) 12
  have Tihe:= R (R TYud (R TzIb (R TYud (R (R (R Zcn TDIb 104) TZc 110) TWa 102) 80) 78) 80) (R TYud Tkd 80) 79
  have Tohe:= R Tev (R TSu (R TTt (R Tou (R TFu (R Thqd ZIl 44) 29) 26) 12) 36) 45
  have Tthe:= R (R TVnb (R TkAc TbX 170) 190) Tcrd 46
  have TDhe:= R (R Tvv (R (R Zns (R (R TPSb TNn 54) Zke 18) 210) Tqh 30) 190) ZXg 28
  have Tjie:= R TYud ZSc 80
  have TAie:= R TEge (R (R (R TEge (R (R (R TEge (R (R (R (R (R ZEu (R Zuu (R Zcv (R (R ZEu (R Zcv (R TEge (R (R (R Tgv (R Zxv TDhe 50) 56) TtQb 114) TAl 108) 76) 32) 26) (R (R ZNu (R (R (R Tgv (R (R (R (R TVnb (R Zxv (R Zns (R (R (R TAGb (R TPf Zee 18) 82) TTHb 154) Txn 116) 210) 114) 190) TDhe 50) ZXg 28) Tqh 30) 56) Tcrd 46) Tzf 25) 27) TQg 91) 92) 32) 20) 26) Tqo 113) Tlo 122) Twk 97) Ttk 106) 76) (R TEge (R TuSb Tlo 122) 76) 96) (R (R (R (R (R (R Taw (R Tmee (R Tjie TvV 103) 75) 92) Tcp 128) Tsm 111) Too 125) TAl 108) Tlo 122) 112) 76) TTce 84) Tlo 122) 76
  have THie:= R ZOu (R Zxu (R Znu (R ZKu (R Zcu (R ZJu TvDd 36) 12) 42) 20) 26) 50
  have TIie:= R TLqc TPg 92
  have TXie:= R (R Txuc TEl 108) Tvo 122
  have Tdje:= R (R Zcu (R Zxu (R ZIu ZYg 32) 26) 12) Tqfe 27
  have TEke:= R (R (R (R (R Tdn (R Tzk TfF 170) 178) ZGl 44) Tnk 41) ZUi 34) Zkm 46
  have Tele:= R TDce (R Tvg Tpe 83) 81
  have Tile:= R (R (R (R (R (R TZNb (R Tkv (R (R (R (R TZwd (R (R (R Txg Tpe 83) TJf 89) Ztl 75) 81) (R (R Tug ZDc 75) TKf 89) 73) (R (R (R (R Tkv (R (R TZNb (R (R TZEd (R (R (R (R Twn (R TMld (R (R Tgl Tmd 75) Tod 111) 79) 83) TZwd 99) TKf 73) TJf 81) 89) Tod 79) 111) TZi 103) 99) TAl 108) (R TZEd Tro 89) 113) Tod 79) 95) TZi 103) 99) 111) TAl 108) TQg 92) (R Tele Tso 89) 105) ZBc 75) TQg 92
  have TNle:= R TVnb (R TPAb Tqh 30) 190
  have Tmme:= R (R Txu (R (R (R (R (R (R (R (R (R (R TXu (R (R (R (R TMo (R TSu (R Thv (R (R Thv (R TXu (R (R (R Tgv TXtd 48) TlMb 54) Tcp 112) 42) 50) ZUi 34) 50) 36) 128) TtQb 114) TmQb 100) TAl 108) 42) Ttk 106) Tlo 122) (R (R (R (R Tou (R (R (R Tou (R Teu (R (R TXu (R Tev (R (R (R Thv (R (R (R TSu (R TAie (R (R (R (R TNFb TRm 49) ZGl 44) Zkm 46) ZUi 34) 48) 36) ToQb 100) Zke 18) 50) Tqo 113) ZDk 41) 45) 42) Ttk 106) 20) 26) (R TORb (R (R TMu (R Tou (R TXu (R (R (R TAGb (R (R TNle Zee 18) (R Tgv Tam 48) 46) 82) Tcp 112) ToQb 100) 42) 26) 32) Txn 116) 128) 114) Tzf 25) 26) TVg 96) TTg 90) ZQg 28) 92) TTce 84) Twk 97) Ttk 106) Tlo 122) Tqo 113) TAl 108) 27) Tile 91
  have Tnme:= R TbJ TYi 99
  have Txme:= R (R (R TGO ZRl 108) (R Tjv (R Tswd Zzc 73) 113) 75) TAn 116
  have Taoe:= R (R (R TSu (R (R (R (R TKo (R (R Thv (R (R (R TXu (R Tgv (R TXtd ZUi 34) 48) 42) TQqd 112) TlMb 54) 50) TYH 106) 122) TORb 114) (R (R Tou (R (R (R Tev (R (R (R (R TMu (R Tgv (R (R TVnb (R Zns (R (R (R (R Tou (R (R Txu (R (R (R (R Tev (R (R TMu (R (R (R Tgv (R (R (R TjCb (R (R TdFd (R (R (R (R Teu (R (R Thv (R (R (R ZBn (R TAGb (R (R (R (R TJIb (R Zcl (R Thm Zaj 102) 98) 110) Tuo 122) Ttk 105) TsEd 78) 106) 118) Tnme 97) Tuo 122) 114) Zke 50) 20) TAl 108) (R (R Txu (R (R Tou (R (R Tev (R (R (R (R (R TNo (R (R (R Thv (R Teu (R (R TMu (R Tgv (R (R TNle TUl 46) Zke 18) 48) 32) ZQg 28) 20) 50) TxD 112) TuSb 96) 92) TTce 84) TWm 114) Tko 122) TAl 108) 45) Tzf 25) 26) TOEd 90) 27) Tile 91) 113) ZVb 74) 10) Zee 82) 18) Tqh 30) TUl 46) 48) Tcp 112) ZRg 28) 32) Tdp 96) 45) Txme 100) Tmme 105) Tzf 25) 27) Tile 91) 26) TOEd 90) (R (R (R (R TXu Tsce 42) (R TeCd Tvo 122) 106) TAHb 114) TWg 92) 84) TDFb 170) 210) 190) TUl 46) 48) 32) Tcp 112) Tdp 96) TAl 108) 45) Txme 100) Tmme 105) 26) TOEd 90) 128) TAl 108) 36) Txme 100) Tmme 105
  have TOoe:= R (R (R Tev (R Taoe (R (R (R Thv (R Teu (R (R (R Taoe (R (R Teu (R (R Thv (R (R Txu (R (R (R Tou (R (R (R TFAd (R ZWr (R (R TFu Tdw 29) THF 154) 216) 178) Zke 18) ZSg 28) 26) Tyfb 90) TAl 108) 27) Tile 91) 50) Txn 114) 20) TBn 84) 116) (R (R (R TMu (R Tgv (R (R TFu (R (R TQo (R TSo (R Tprd (R (R TMu Tih 32) TNn 56) 29) 30) 54) (R Zns (R (R (R (R (R TXu (R Tou TuMd 90) 106) TIMb 26) Tsce 42) TTHb 154) TDFb 170) 210) 190) 29) TUl 46) 48) 32) Tcp 112) Tdp 96) 128) TeMb 68) 20) 50) TBn 84) Txn 114) 116) 45) Txme 100) Tmme 105
  have Tnpe:= R (R (R Tbv (R (R (R Tou (R (R (R (R TSu (R (R (R (R Thv (R TSo (R (R Zns (R Zps (R (R (R (R (R (R (R TXu TEGb 42) TqHd 34) TCEb 176) Tkhb 171) TDFb 170) TVBd 106) TGId 59) 214) 210) TkLd 91) 190) 50) ZDl 44) TtQb 114) TeMb 68) 36) TTg 92) TWX 84) TWFd 100) 90) TTtd 122) ZCm 47) 43) TOoe 107) TUl 46
  have Tere:= R Tev (R (R Tgv (R (R (R Tbv (R (R (R TMu (R (R TFu (R (R (R TMu (R TFu (R (R Tev (R (R Tgv (R (R (R Tnpe (R (R TVnb (R Zns (R Zqs (R (R (R (R (R Thv (R TtQb (R (R (R (R Teu (R TYDc (R (R Txu (R (R (R (R (R ZBg ZRg 28) Tzf 25) (R (R (R TTh (R TPf (R (R (R TTIb (R (R Zne Tsa 2) (R Zrq (R Ztq Zyp 193) 194) 146) 147) ZLe 20) (R (R TPf (R TTh TQe 24) 18) ZGh 30) 22) 18) 24) (R (R TTh Tcf 24) Thf 31) 23) Tqh 30) 19) Zfe 17) TJzd 31) 27) TGId 59) 18) 20) TQg 91) ZQg 28) TbFd 84) 92) 114) (R Tev (R (R TMu (R (R Tgv (R (R TFu (R (R Tnpe (R TVnb (R Zns (R (R (R (R (R (R Tbv (R (R (R Teu (R (R (R TLqc (R TXu (R (R (R TEGb (R (R (R TSu (R (R (R (R (R (R Tev (R (R TnHb (R Zns (R Zos (R Zqs (R (R (R (R (R (R Tev (R TSu (R TnHb (R Zns (R (R (R (R TNo (R (R (R (R Thv (R TXu (R (R (R Txu (R (R (R Tbv Tjv 107) (R (R (R Tvrd Tmk 41) Tam 46) TAo 59) 43) Tzf 25) 27) TlLd 91) TRm 49) 42) 50) Tvo 106) Tko 113) TAHb 114) 122) TCn 116) (R (R (R TTt (R TXu ToTb 42) 12) TDl 106) THl 76) 108) TDFb 170) 210) 190) 100) 45) (R (R (R (R (R TTt (R TMu (R Txu (R (R Txu (R Tou TMGd 26) 27) (R (R (R (R (R Tzld (R (R (R (R TXu (R (R TUh Tqh 30) (R TXh (R (R (R (R (R (R ZMf Tmb 8) (R (R (R ZGq (R Thv (R (R (R (R TLn (R (R TNe (R u7 Ztf 7) 23) (R u6 Zgf 6) 22) 21) Zhe 17) (R (R Tcob TTm 17) TSm 33) 49) (R ZDq Zyp 193) 149) 50) 194) Tcfe 37) TNQb 114) 152) ZWh 23) ZXh 15) (R (R TXh TQe 24) TSe 30) 22) Zee 82) 24) 31) 106) ZWb 9) ZZb 14) ZVb 74) 18) Tjrd 29) Tqh 30) ZPd 16) ToTb 42) 10) 27) 32) 12) TPg 91) TUg 96) TWg 76) ZQg 28) 92) TSyb 160) TWHb 181) TTHb 154) TDFb 170) 216) 212) 210) 190) TUl 46) 45) Zeg 90) ZKe 20) TFs 2) Tht 3) TGt 8) 100) (R (R TXzd TLTb 190) Ztn 49) 54) TGId 59) 34) TnGb 36) TlLd 91) 42) 122) TXie 106) TWg 92) 84) TIMb 20) Tqk 41) 43) TOoe 107) Zeg 90) TAf 25) TDFb 170) TTHb 154) 210) 190) 26) Tih 30) 29) TUl 46) 48) Tcp 112) 32) Tdp 96) 45) 50) TSyb 160) TjAb 155) TTHb 154) 216) 210) 190) TAf 25) 26) TOoe 107) TUl 46) 48) Tcp 112) 45) Tih 30) 29) 32) Tdp 96) (R (R (R (R (R TSu (R TXu (R TRK (R Zns (R Zps (R (R (R (R Trzb (R TtJd (R Tsce (R TCm (R TqHd (R (R (R (R TGId (R Zjl (R (R (R Zam (R ZUc TeMb 68) 76) Zoc 75) TbId 84) 11) 91) ZId 80) ZVb 74) TuGb 35) 59) 16) 114) 10) 34) TCEb 176) Tkhb 171) TDFb 170) 214) 210) 190) 42) 36) TEl 106) TIo 92) THl 100) Zzl 44) 108) 29) Tqk 41) 32) Tdp 96) ZCm 47) 43) TOoe 107) TUl 46) 48) Tcp 112) 45
  have Tgse:= R (R (R TSo (R TPAb Zke 18) 190) Tzf 25) Tqh 30
  have Tuse:= R Tlhb Tuo 122
  have TKse:= R Tev (R (R (R (R Tbv (R (R (R TXu (R (R (R (R TXu (R (R Tev (R (R (R (R TOo (R Tou (R (R TVnb (R Tsce TbX 170) 190) TAn 100) 26) 116) TORb 114) Tyfb 90) TUl 46) 45) TQg 92) 42) THPb 106) Tere 128) (R (R (R Thv (R Tsce (R (R (R Tou Tduc 26) TDFb 210) TkLd 90) 170) 50) Tuse 114) THl 100) 108) 42) THPb 106) TQg 92) 43) TOoe 107) Tere 128) TUl 46) 45
  have Ttte:= R TORb (R (R (R (R (R (R (R (R (R (R TxFd (R TLo (R Zph (R (R TbJ (R TdGd (R TMyd (R u115 Zpj 115) 103) 97) 99) TTMb 100) 76) 92) 98) TWm 113) (R Ttn TCNb 83) 81) Tknb 90) TEl 106) (R (R (R TKo Tyn 116) THl 108) Tuo 122) 100) TWm 113) Txn 116) Tuo 122) (R TaHb TWg 92) 84) 108
  have Tcue:= R (R (R THnc (R TOCd (R (R (R (R (R (R (R (R (R ZZc (R ZYc (R TrIb Tyb 73) 75) 74) TTde 91) TeMb 68) TsDd 79) TCGc 87) TBn 84) TAn 100) Tjo 125) ZSd 80) 116) 122) TVg 92) TGl 108
  have Tzue:= R Tev (R (R (R Tbv (R (R (R (R Tev (R (R Tgv (R (R (R TMu (R (R (R (R TXu (R Thv (R Taob (R Zns (R (R (R Tsce ThPb 100) TGJd 108) TDFb 170) 210) 190) 50) 42) Tuse 114) TjXc 106) TVg 92) 96) (R Tgv (R (R (R (R (R (R Tgv (R (R Txu (R Tev (R (R Thv (R (R Tgv (R (R (R (R TXu (R (R Tev (R Tgv (R (R (R Tsce (R (R Txu (R (R (R Tev (R Tgv (R (R Tbv (R (R (R (R (R (R TXu (R (R (R (R (R TWCc (R TNFd (R (R (R TCm (R TBm (R (R (R (R (R (R (R Trzb (R (R TqHd (R TRud (R (R (R ZYc THl 108) Zab 68) TWg 92) 84) 100) ZNi 98) 34) (R Zvr (R (R (R (R TMl (R TNl (R TlAc (R (R TMc (R (R TXob TxN 194) Trh 22) 141) (R u6 ZRj 6) 38) 30) 13) 37) Zns 190) TCJb 173) TDFb 210) 206) 170) Zsk 104) ZId 80) Zfj 99) Ztc 9) Zoc 75) 40) 16) TjGc 14) (R (R Zkl Zuc 11) ZGm 47) 15) 35) 11) ZMr 176) ZCr 171) (R TXu (R Tev (R Tgv (R (R (R (R (R (R TtJd (R (R (R (R TlAc (R TQo (R Tzk (R (R (R (R TXob (R (R (R (R (R (R (R TMIb (R (R TFMd (R TGJb TUm 49) 33) Zfg 25) 26) (R (R (R TPIb TMlc 50) Tvb 25) (R u1 Zva 1) 33) 9) (R (R (R Tzk (R (R (R (R TMIb (R (R (R TGJb (R (R (R (R Zhm u61 61) TXl 46) Tnk 41) (R u53 ZZn 53) 37) 49) Tub 13) Tvb 25) 9) TFMd 26) ZPi 33) TEJb 173) 34) Tnk 41) TuE 170) 36) Zjr 162) Zbq 138) (R (R TOa ZSp 134) ZGp 203) 204) TNJb 200) 194) (R u6 ZUj 6) 38) TTc 14) TTe 22) 34) 54) 30) Tnk 41) TuE 170) TgJ 190) 10) TuE 170) TFs 2) Tht 3) TGt 8) TUl 46) 48) 45) 42) 208) ZAl 44) 42) TFs 2) TGt 8) ZIc 12) Tqk 41) ZCm 47) 43) TUl 46) 48) 45) TGId 59) TOoe 107) 27) (R TRK TbX 190) 29) 170) ZQk 106) TUl 46) 48) 45) TiPb 100) 42) (R (R TMo TEl 108) Tvo 122) 106) Tere 128) TKse 91) 48) (R (R (R (R Teu (R Tou Tgse 26) 20) TTg 90) TWg 84) ZQg 28) 92) 50) TUl 46) 45) 27) TKse 91) 48) Ttte 114) TKse 91) Zhi 96) TOoe 107) Tere 128) 48) 32) TUl 46) 48) TOoe 107) 45) Tere 128) (R (R (R (R (R Tou (R Thv (R (R (R TMu (R Tuv (R Zns (R (R (R (R Txu TmEd 27) TGId 59) (R TOBd (R (R Teu TFAd 20) TlLd 84) 122) 91) TxFb 178) 210) 190) 32) Tcue 96) TRm 49) 50) 26) TlMb 54) TORb 114) Tyfb 90) TGl 108) 112) Tqk 41) 43) TOoe 107) Tere 128) 45
  have TDue:= R (R (R (R Ten ZRr 178) TXzb 206) Zke 18) Tzf 25
  have TGue:= R Tgse ZUg 28
  have THue:= R (R TNo Tvo 122) TEl 108
  have Tive:= R (R (R (R (R (R (R TMAb (R TBce (R (R (R TBce (R (R (R TMAb (R (R (R TrIb TQxd 107) (R (R (R (R Zcl Zgc 74) Tvk 105) Tvo 122) TEl 108) 73) Tjd 79) 80) TEl 108) TTg 92) 75) (R (R TrIb (R TVBd (R (R (R TtGc (R Zqg (R Txvd TXe 86) 82) 94) Zaj 102) TIf 89) 114) 73) (R (R TtAb (R (R (R TVGc (R TuMd (R TMAb Zbn 80) 112) 110) TAl 108) TTg 92) 128) Ttk 105) 107) 98) Tjd 79) 75) 80) TnJd 78) TeMb 68) Tvo 122) TEl 108) TTg 92) Zjc 74
  have Tlve:= R Tzu Tbfe 36
  have Tove:= R Tzu (R ZYu (R ZJu (R Zqu Tsac 20) 27) 32) 29
  have Tsve:= R TnNd ZKf 24
  have Tyve:= R Tgv (R TFu (R TTt (R TMu (R (R Tev Tywd 45) TJzd 31) 32) 12) 29) 48
  have TCve:= R (R Zeu (R Zpu (R ZIu ZWg 27) 20) 12) (R (R Znu (R Zau ZVg 12) 27) (R (R Zcu ZUg 27) Zah 12) 20) 32
  have TDve:= R THPd ZEl 44
  have TJve:= R Ziv (R TPu (R Zfu (R ZJu (R ZYu (R TDve TUl 46) 32) 27) 12) 45) 48
  have TKve:= R TMu (R Tev (R Tbv (R Tou (R TTt (R Tgv (R (R (R (R (R (R TCm (R TSo TGAb 190) 176) Tqh 30) TUl 46) ZPd 16) ZCm 47) ZEl 44) 48) 12) 26) 43) 45) 32
  have TMve:= R TNsb (R Zas TgJ 208) 184
  have TNve:= R TMve ZKf 24
  have TPve:= R Znu (R ZJu TsNb 36) 20
  have TXve:= R (R Znv TqLd 42) TWEd 48
  have TZve:= R TTt Tzue 76
  have Tnwe:= R TCu (R (R TLt (R (R THPd Tqk 41) TUl 46) 12) Tlve 44) 45
  have Tqwe:= R TOlc TUl 46
  have TBwe:= R (R Tele (R (R TDce (R (R (R (R (R TEge (R TDce (R (R (R (R (R (R (R (R Twyd ZBc 75) TQg 92) Txk 73) Ttk 106) TAl 108) (R TeMb (R (R Tvg ZBe 83) ZBc 75) 84) 68) TQg 92) Tso 89) 81) 76) TrQb 100) TZBd 90) ZBc 76) Ttk 106) 81) Zpl 108) 75) Tso 89
  have TMwe:= R TJu TELd 45
  have Tixe:= R TtIb Tla 73
  have Tkxe:= R Tlae ZKb 73
  have Tpxe:= R Tlae Zic 73
  have Tqxe:= R (R Tlae TKf 73) TJf 81
  have Trxe:= R (R Tlae Tvk 73) Tuk 97
  have Txxe:= R (R TDu (R Znv (R Zcv (R Zju (R ZEu (R TQRb Zyh 30) 26) 12) 32) 42) 29) (R TDu (R ZEu TAf 26) 29) 25
  have TAxe:= R (R (R Zns (R Zqs (R (R (R Trzd (R TPf Tqh 30) 26) TSyb 160) TTHb 154) 216) 210) Tzzd 25) Tdje 28
  have TBxe:= R (R TYu (R Zlv (R TnHb (R Zps (R TBk ThF 170) 214) 190) 42) 45) TRLd 41
  have TExe:= R (R Zuu Tlce 48) TKLc 20
  have THxe:= R (R (R Tto Trxe 105) Tpe 81) (R u115 ZHn 115) 113
  have TYxe:= R (R TxD Twl 108) TQqd 122
  have TCye:= R TTtd (R (R (R (R (R (R TEu (R (R (R (R (R (R Tug (R TYo TDo 128) 92) (R TCu (R (R Tofe (R (R (R TFu TTZd 56) Zns 190) TDFb 210) 170) ZBc 76) 45) 75) Tjo 125) Tmo 89) Two 90) Tvo 106) 50) Tuo 114) (R (R (R (R (R (R (R (R (R (R (R (R TYFc (R (R Tvg (R u124 ZXo 124) 92) TgGc 75) 108) TqKb 73) TsKb 97) TrKb 81) TMld 83) TMh 87) TNh 79) Tlo 105) Tmo 89) Tyld 72) (R Tyu (R (R TVnb (R Zns (R (R Tofe (R TZNb TAl 108) 76) TDFb 170) 210) 190) Tvm 111) 32) 103) TJh 96) 95) Tlo 105) Two 90) Tvo 106) 26
  have TAze:= R Tpu (R (R (R (R TAu (R (R TEu (R TTtd (R TDu (R Tpu (R (R (R TBu (R (R (R TDu (R TCu (R (R TAu (R (R (R (R Tyu (R TVnb (R Tthe (R Zns (R Zls (R (R (R (R (R (R (R (R Zil Tmk 41) (R TMl Tbqd 37) 35) TnGb 36) TCJb 173) (R (R THJb TBf 25) TTm 49) 17) Tkhb 171) TDFb 170) ZYb 9) 206) 210) 10) 190) 32) Tps 2) TQzd 46) Tnk 41) 42) ZCm 47) 45) 48) (R (R TYo TJh 95) Tdp 128) 96) (R TDu (R TBu ZAl 43) 48) 44) 43) TCye 107) Tjo 125) 91) 48) 26) 50) Tuo 114) 42) TQzd 46) Tvo 106) (R (R (R TDu (R (R TBu TCye 107) (R (R TEu (R TTtd (R (R (R (R TCu (R TWt (R (R Tyu TVGb 96) (R (R (R TVnb (R (R TbLb Teo 25) TCX 154) 190) Tqh 30) TUl 46) 32) 20) 45) TlLd 84) TXpd 95) Tjo 125) 26) 50) Tuo 114) 43) 48) TQzd 46) Tvo 106) 59) 91
  have TiAe:= R (R (R (R TnOb (R TpAb (R (R (R (R Txde (R (R (R TTqd TfMb 97) TVi 99) (R (R TPEb ZKl 108) ZZm 111) 106) 112) TYFd 91) TVi 99) TAn 116) 104) 128) Tzvd 68) TSM 84) Tyl 108
  have TrBe:= R (R (R (R TLt (R TBu (R Tmnb ZPd 16) 43) 12) Tyl 107) THl 76) Zzl 44
  have TGBe:= R (R TlAb (R ZMr (R (R (R (R (R TMl (R TQo TFn 54) 37) Zkm 46) Tnk 41) TEJb 173) TgJ 190) 208) 176) Zkm 46
  have TNBe:= R (R (R (R (R (R (R (R TEzb (R Tkj (R (R Tun Zfj 99) Zve 83) 35) 19) Trnb 164) TQK 148) (R TKLc (R (R Tynb Zee 82) ZNi 98) 18) 34) TQK 148) TWm 113) ZZa 4) Zah 28
  have TPBe:= R (R TiO TDl 108) Tvo 122
  have TEDe:= R TUKb (R (R Tpu (R (R TAu (R (R TUKb (R (R TFu (R (R (R TKo (R (R TMo (R Tzu (R (R (R TWt (R (R (R TAu (R TUKb (R (R (R TKo (R (R TWt (R TMo (R (R (R TEu (R TFu (R (R Tgu (R (R (R (R (R Tgu (R (R TAu (R TUKb (R (R (R TKo (R (R TWt (R (R TEu (R TFu (R TBu (R (R TCu TtOd 45) TLGb 59) 43) 56) 50) TORb 114) 20) TBn 84) 116) Tvo 122) TBl 108) 112) 106) TjJd 42) 26) Tzzd 25) (R (R (R Zbl Ttk 105) ZKl 108) (R (R TRf TMRb 154) ZVb 10) 74) 107) TPyd 18) Tzzd 25) 26) Zjm 110) 56) 50) TORb 114) ZQg 28) 92) 20) TBn 84) 116) Tvo 122) TBl 108) 112) 106) TjJd 42) (R (R (R TLt (R Tyu (R (R (R TBu (R (R (R (R TeTb (R (R (R ZOc (R TTvd (R Ziq (R (R TaUc Tprd 54) Zsk 40) 212) 104) 140) Zkc 78) ZVb 10) 74) (R (R (R (R (R Zbl (R TTvd (R (R (R ZOc (R TrOb (R Ziq Trnb 212) 164) 140) Zsk 40) ZVb 10) 104) 74) TSbe 78) ZZa 4) (R (R TmIb (R (R TTvd TIj 104) TWa 78) 102) Tuk 97) 105) ZNi 34) 98) ZFl 44) Tjzd 11) 43) (R (R (R (R THGc (R (R TTvd (R (R TDIb (R (R TPEb ZJm 111) TWj 99) 103) TIj 102) 104) TSbe 78) 98) Ttk 105) Tclc 96) TBl 108) 107) ZZa 4) 32) 12) Tclc 96) Tive 76) 90) 20) ZQg 28) TBn 84) 36) 92) TORb 114) 116) TIRb 100) Zjm 110) 56) TBl 108) 112) Tvo 122) 106) TjJd 42) 27) Tcp 128) 112
  have TgEe:= R TUKb (R (R TAu (R (R TEDe (R (R (R TAu (R (R TUKb (R (R TEDe (R (R TWt (R (R TAu (R TUKb (R TEDe (R (R (R (R Tgu (R Tyu (R TFu (R (R TEu (R TxD Txn 116) 114) TDhe 50) 56) 32) 26) TBl 108) Tvo 122) TNEc 96) 91) 112) 106) TjJd 42) 20) TIie 84) 91) TBl 108) 112) Tvo 122) 106) TjJd 42) (R TVR Tcp 128) 90) 91) TBl 108) 106) TjJd 42) 112
  have TjEe:= R Ttg (R TAw (R Tixe Tmd 79) 75) 95
  have TsEe:= R TYFd (R (R (R (R (R ZZk (R (R Trxe (R TjEe THxe 83) 81) Too 125) 105) THGc 107) Tvo 122) TGf 89) TNg 92) 116
  have TBEe:= R (R (R Trxe (R (R (R Zpg (R TQyd (R (R (R Tzh (R u70 Zud 70) 78) Zpe 86) (R (R Ttg Zsi 95) Zwi 92) 96) 82) 94) THxe 83) ZXk 74) 81) Too 125) TGf 89
  have TGEe:= R (R (R (R Tto (R Tpxe TYm 97) 113) (R (R Tto TZm 113) TJf 89) 81) Tvo 122) TGf 89
  have TKEe:= R TEzb Zah 28
  have TEFe:= R (R (R TjEe Tpe 83) TGf 89) TNg 92
  have TcGe:= R (R (R (R (R (R Tzu (R TFu (R (R TLt (R (R (R (R (R TYFd (R TVR (R TsEe (R (R Zcl (R TGEe (R (R Tpxe (R Tjce Tpe 83) 81) (R (R (R TVR (R TsEe (R (R TYFd (R (R Zcl (R TGEe (R (R (R TQo (R Zns (R (R (R (R TLt (R (R Tzu (R (R TWt (R (R TFu (R (R TVR (R (R Tjce TGf 89) TNg 92) 128) (R (R (R ZMi (R (R Thm (R (R Tyu TKEe 32) TNEc 96) 112) THj 102) 101) (R u115 ZIn 115) 99) Zve 19) 83) 56) ZZa 4) 20) TWX 84) 36) TeLb 100) 12) TLLb 78) Tno 113) TeY 148) 210) 190) Tprd 54) TgEe 46) 125) 74) TBEe 105) 116) Tvo 122) 110) 128) TtQb 114) TNg 92) 97) 125) 74) TBEe 105) 110) 128) 116) Tvo 122) TGf 89) TNg 92) (R (R (R TDu (R TBu (R TCu (R (R (R TfOb (R TQo TGAb 190) 176) TOn 54) ZCm 47) 45) 43) 48) Tul 107) TBl 112) 108) 12) TgEe 46) 56) 36) TeLb 100) TNg 92) (R (R THPb (R (R TYFd (R TeTb (R Zcl TBEe 105) 110) 116) Zjc 74) 128) TEl 108) 76) Tvo 122) TNg 92
  have TBHe:= R (R (R TFu (R TcGe (R (R (R (R (R (R (R TLt (R TcGe (R (R (R (R Zpg (R TQyd (R (R (R (R (R TQyd (R (R Zpg (R (R (R (R (R TjIb (R (R TEFe (R TmIb (R TJIb TLj 110) 102) 107) Tna 97) 81) TtQb 114) TWX 84) TeLb 100) TXe 86) 94) TGf 89) 82) Tvo 122) TNg 92) (R (R (R (R (R (R Tzu (R TFu (R TDu (R (R (R (R (R TWt (R TjIb (R TrOb (R (R Zrr (R (R (R (R (R Tyu TExe 32) ZOr 176) TgY 148) Tjwd 96) Trnb 212) 216) Zaj 102) 164) 114) 20) ZNi 34) TXe 86) Zee 18) Zyk 40) 48) 56) 36) (R (R TsId (R TOwd (R TEnb (R TLAc (R TEnb (R TOwd Zvi 95) 88) 96) 88) 95) 128) TBn 116) 84) TEFe 81) Tul 107) TBl 112) Zzl 44) 108) TXe 86) 82) 94) TgEe 46) Tvo 122) TGf 89) 98) 12) Tyvd 68) (R (R (R (R (R (R (R THPb (R (R Tfzd Zjc 74) (R (R (R (R Zpg Zjc 74) TTg 92) Tzo 122) (R (R (R (R TMAb (R Txvd (R TEyd Zxi 96) 102) 80) TnJd 78) TXe 86) TeMb 68) 94) 82) 128) TEl 108) TXie 84) Tvo 122) TGf 89) TeLb 100) TNg 92) 76) TeLb 100) TNg 92) (R (R (R TEu TDzd 50) TtQb 114) ZYk 108) 74) ZNi 34) 98) 56) TNg 92) TgEe 46
  have TTHe:= R TDve Tqk 41
  have TvIe:= R TCu TTHe 45
  have TyIe:= R TLt (R (R (R (R (R Tpu (R TMo (R (R TBu (R (R TEu (R TDu (R TFu (R TCu (R TzLd (R ZCr (R TTZd TgJ 190) 208) 171) 45) 56) 48) 50) Tuse 114) 43) Tul 107) 108) 27) TBHe 91) Tvo 122) (R (R TDu (R TLt (R (R Tpu (R (R (R TWt (R TWX (R (R TBu (R (R (R TCu (R Tyu TTHe 32) 45) TyGc 96) TgEe 46) 43) Tul 107) 108) 84) (R (R (R TDu (R Tzu (R TFu (R TLt (R (R Tpu (R (R (R Tyu (R (R (R TBu (R TQde (R (R Tprd TtQb 114) Tul 108) 54) 107) ZKf 24) Tnwe 43) 32) Tdp 96) TgEe 46) 27) TBHe 91) 12) 56) 36) 48) TZCc 112) TeLb 100) 20) Tvo 122) 27) TBHe 91) 12) 48) TZCc 112) 128) TZCc 112) 12
  have TyKe:= R (R TyD Txn 116) Tvo 122
  have TLKe:= R (R (R (R (R TyIe (R (R (R (R (R (R TyIe (R (R Tyu (R (R (R (R (R Tpu (R TFu (R TLt (R TDu (R (R TWt (R (R (R (R TBu (R (R Tzu (R (R (R Tlce (R ZNr (R ZQr (R (R (R (R ZPc (R TEzb (R TWh Zzg 31) 19) 11) TSyb 160) TeY 148) TwFb 140) 216) 210) 176) ZZa 4) Tlve 44) 36) Tiae 100) 107) TvIe 43) ZKf 24) TgEe 46) 20) ZPd 16) 48) 12) 56) 27) TBHe 91) ZQg 28) TEvd 68) TSg 84) 32) TRg 96) 92) (R (R TWt (R Tyu (R TFu (R (R (R (R TLt (R Tpu (R (R (R (R (R (R (R TEu (R (R Tszd (R Zns (R Zos (R Zps (R Zqs (R (R (R (R (R (R TIFb (R (R (R (R (R (R (R (R (R (R (R Zzk Tnb 8) (R Zur (R (R TEv (R (R Ten (R Thn (R ZWi TSm 33) 34) 49) Zje 18) 22) (R Zir ZAp 195) 162) 196) 168) Tnb 8) TrGc 2) (R (R (R Trv (R TEzb Zxe 19) 23) ZZa 4) TEv 196) 36) (R (R (R (R (R Tzu (R TyLc (R (R (R (R ZCg Tjzd 11) Tgo 25) Tco 59) TpAb 107) 49) 100) TAj 34) Zwk 36) TgEe 46) Zsk 104) 38) (R (R TTh Trh 30) ZHf 24) 22) (R TLt (R Tpu (R (R (R Tap (R TCu (R (R (R (R TmMb (R Tzu (R TBu (R (R (R (R (R TIXd Tqk 41) Zyj 4) Zxj 44) Tjzd 11) TLGb 59) 43) 36) 34) Ttm 103) Tsm 107) TIRb 100) 45) 111) Tcp 128) ZTh 95) 27) 12) 31) (R (R TWh ZJd 16) ZXh 31) 15) TQj 39) TUSb 14) 40) TSyb 160) TREb 184) TjAb 155) TeY 148) TxFb 178) 216) 214) 212) 210) 190) Tprd 54) 50) TSs 3) Trt 8) Tps 2) TgEe 46) ZQk 42) Tvo 122) 27) 12) ZQm 48) TBl 108) ZKf 24) 56) 32) 20) TyKe 114) 112) TRg 96) TSg 84) TEvd 68) ZQg 28) 92) TBHe 91) (R (R Tive TWFd 100) TXie 84) 76) TBHe 91) Tvo 122
  have TPKe:= R (R (R TEu (R TORb Tcp 128) 114) TGue 50) TgEe 46
  have TaMe:= R (R (R (R (R (R TWt (R (R Tgu (R (R (R Tpu (R (R (R (R (R Tzu (R (R TWt (R (R Tgu (R Tpu (R (R (R (R (R Tyu (R (R TDu (R (R (R TjCb (R TVnb (R TEu (R (R Zos (R (R (R ZBn (R (R TFu (R (R TIFb Zeo 54) Zyk 40) 56) TREb 184) 118) TWm 113) Txn 116) 212) Zee 82) 114) 190) 18) TWzd 30) TGue 50) 48) (R Tyu (R Tpu (R (R TWt (R (R (R Tgu TPKe 26) TLKe 90) TEl 108) 20) TXie 84) 27) 32) 112) 32) TgEe 46) Tvo 122) Tzzd 25) ZSg 28) 27) 26) TLKe 90) 20) TXie 84) 36) TjXc 96) (R (R Tyu (R (R TMGd (R (R TEu (R (R TjCb (R TNQb Zee 82) 18) ZVb 74) 114) TWzd 30) 10) TGue 50) 32) TwFd 96) 100) ZSg 28) Tzzd 25) 27) TgEe 46) Tvo 122) 26) TLKe 90) 20) TXie 84) (R (R (R (R Tgu (R TEu (R TFu (R TWt (R Tyu TDhe 32) 20) 56) 50) 26) TjXc 96) TtQb 114) TQg 92) 91) TEl 108) TXie 84) TLKe 90
  have ThMe:= R TFu (R (R (R (R (R TEu (R (R TcJb TRm 49) TgEe 46) 50) TPyd 18) TLKe 90) TyGc 84) Tvo 122) 56
  have TiMe:= R TzLd (R ZLr TVgb 206) 171
  have TBMe:= R (R (R (R ZMj (R ZKj (R (R (R (R TEIb (R (R (R ZAn Txo 122) ZZi 98) (R TfHb (R (R TiIb (R u121 Zpn 121) 81) TXa 86) 82) 113) 102) (R TEIb TKj 102) 118) ZZi 98) TWj 103) 99) 104) ZZi 98) TDl 108) Txn 116
  have TMMe:= R (R (R ThMe (R (R (R (R (R (R (R (R (R Tzu (R Tpu (R TFu (R ThMe (R (R (R TLt (R (R TDu (R (R TCu (R (R TBu (R TOlc TiMe 176) 43) TYH 107) 45) Tdp 128) 48) TgEe 46) 12) TaMe 76) Txn 116) 114) 56) 27) 36) TaDd 91) TBMe 100) Tzvd 68) Tvo 122) TLKe 90) TaMe 76) (R (R TYI TBl 108) Tvo 122) 112) Txn 116) 114) TyGc 84) Tvo 122
  have TbNe:= R TWt (R TEu (R (R Tgu (R (R Tyu (R TFu TDhe 56) 32) TMMe 96) 26) TLKe 90) 50) 20
  have TUNe:= R (R TbNe (R (R (R (R (R (R TbNe (R Tgu (R TEu (R (R TLt (R Tyu (R (R (R (R (R TDu (R TfJd (R Zns (R Zps (R Zqs (R (R (R (R (R TDu (R TLt (R Tyu (R TXh ZPd 16) 32) 12) 48) (R TYHb (R (R (R TEu (R (R Tzu (R Tgu (R Tuv (R Zns (R Zps (R (R (R (R (R (R (R TFu (R (R Tsn (R (R (R TFu (R TAu (R TDu (R TEu (R Tzu (R (R (R Tij Zyk 40) ZGl 44) ZUi 34) 36) 50) 48) 42) 56) (R (R TLt (R TRZd TTKb 46) 12) TXie 76) 106) Zfj 35) 99) Zyk 40) 56) (R Tzu (R Zns (R Zps (R (R (R Tgu (R (R (R (R (R TCu (R (R (R TAu (R (R TLt (R (R (R (R Tyve (R (R (R TOAc (R TEnb (R TkIb TVe 86) 88) 82) TPg 92) TBn 116) 91) Tlce 56) ZYg 28) Tyvd 68) 12) TXie 76) 106) TnGb 42) TUl 46) 45) TZm 81) Zsn 114) ZQm 112) Zhi 96) 26) TDFb 170) TCEb 176) 214) 210) 36) 113) TBn 116) Zsn 114) ZQm 112) TsFb 164) TCEb 176) 214) 210) 190) 26) 36) Tprd 54) 50) (R (R Tpu (R (R TAxe (R (R (R (R TCu (R TFu (R (R (R TBu (R (R (R ZVm u64 64) ZPd 16) (R TrFb ZBm 111) 47) 107) TuQb 40) TTHe 43) 56) 45) Zle 22) (R (R TQf (R u62 ZMh 62) 30) ZZb 10) 14) ZXh 15) 18) Tzzd 25) 27) (R (R (R (R TNo TPg 92) TDl 108) TCn 116) Tvo 122) 91) 100) (R u7 Zvf 7) 23) 31) 24) TSyb 160) TCEb 176) TTHb 154) 216) 214) 210) 190) 48) TSs 3) Tps 2) TgEe 46) ZYg 28) 32) 12) TaMe 76) 50) 26) 84) TWzd 30) TLKe 90) TMMe 96) TyD 112) TBn 116) 84) Tvo 122
  have TNOe:= R TUNe (R (R (R TDu (R TyD Tvo 122) 112) (R TFu (R (R (R (R TWt (R TUNe (R (R (R Tyu (R TLt (R (R (R (R (R (R Tzu (R (R Tlce (R ZOr TNBe 212) 176) Tlve 44) 36) TBMe 100) ZQm 112) TgEe 46) Tvo 122) TLKe 90) 12) 32) TMMe 96) Txn 116) 114) 20) Tzvd 68) (R TFu (R (R (R Tyu (R (R Tgu (R (R TDu (R TfJd (R Zps (R (R TUNe (R (R (R (R TLt (R (R (R Tzu (R (R TCud Txo 122) (R (R (R Tlae (R (R (R (R (R ZDn Zoe 82) ZVn 116) ZZi 98) Tqo 113) Tlo 122) 81) Tuk 97) Tvk 73) 105) 100) Tlce 36) (R (R Tyu (R (R TLt (R (R (R (R TDu (R Tzu Tlce 36) 48) TDl 100) TBl 112) TgEe 46) 12) TaMe 76) 32) TMMe 96) 108) 12) TaMe 76) Txn 116) TWm 113) 114) TCEb 176) 214) 190) 48) (R TUNe TyKe 114) 112) 26) TLKe 90) 32) TMMe 96) TgEe 46) 56) 84) TaMe 76) 56) 48) Txn 116) 114
  have TQPe:= R (R (R (R (R (R (R (R TAu (R (R Tyu (R (R (R TSo (R TjCb (R Zns (R (R (R ZDn (R ZBn (R (R (R (R (R (R (R (R TSo (R Zqs (R (R Zos (R (R TAu (R Tyu (R TMGd (R (R (R (R TjCb (R TFu (R (R (R (R TWt (R (R (R (R (R TiJd ZXg 28) (R TDu (R (R (R TIFb TuQb 40) ZWh 23) Tmpb 15) 48) 31) ZKf 24) TPKe 112) Zie 22) 20) TbFd 84) TSs 3) Tps 2) 56) 18) ZRg 28) Tzf 25) Zcc 14) 10) 32) 42) TREb 184) 212) TSyb 160) 216) 190) TWzd 30) Zeg 90) TgEe 46) TNOe 106) (R (R (R TBu Trzb 43) TAl 107) Zzl 44) 108) Zeo 54) ZNi 34) 118) 98) TDFb 170) Zee 82) 210) 18) 190) ZRg 28) TWzd 30) 32) TgEe 46) 42) TNOe 106) Zeg 90) Tzf 25) TWm 113) Tuo 122) (R TiE TVg 92) 96) Tuo 122
  have TjQe:= R TnCd ZGl 44
  have TnRe:= R TDu (R TFu (R (R TAu (R TCu (R TGBe ZCm 47) 45) 42) TNOe 106) 56) 48
  have TxRe:= R (R Tgu (R (R (R (R (R TBu (R TNo (R Tzu (R TnRe TGl 112) 36) 108) 43) TWFd 100) TTg 92) TOEd 107) TTtd 122) 90) (R (R (R TFu (R (R TAu (R (R (R (R (R TEu (R (R (R Tyu (R (R (R Tvv (R (R (R (R TNFc (R (R TvQb ZRg 28) Tzf 25) 190) Tqh 30) (R TjCb (R Zns (R TWt (R (R (R (R (R (R TBu (R (R (R TDu (R Tzu (R (R (R (R TOo (R (R (R (R Tpu (R TAu (R TLt (R Tgu (R THfd Tzf 25) 26) 12) 42) 27) TPg 91) (R (R (R TKo TCn 116) TDl 108) Tvo 122) 106) (R (R (R TOo THl 108) TCn 116) TWg 92) 76) 92) TFl 108) Tcp 128) TCn 116) 100) 112) Teud 36) TIld 48) 43) (R (R TFu (R (R TAu (R (R TRHd Txme 100) (R TDce (R (R TNIb (R TLqc Zol 108) 99) Tlo 122) 81) 105) 42) TNOe 106) 56) TWg 92) 107) TTHb 154) TDFb 170) TxFb 178) (R (R (R (R (R (R (R Tea (R TAv Zle 22) 129) Zhe 17) ZRi 33) ZVi 38) Tsa 2) ZYb 9) Zcc 14) 34) 84) 210) 18) 10) TDhe 20) 190) ZRg 28) TWzd 30) 32) (R (R TEu (R TFu (R (R TAu (R (R (R TDu (R (R TFu (R (R (R TAu (R (R (R (R Tzu (R TBu Teud 43) 36) TdDd 107) TwFd 100) TgEe 46) 42) TNOe 106) TVg 92) 56) (R (R (R (R TFu (R (R TAu (R (R TBu (R (R Tzu (R TiPb Tdp 128) 100) Teud 36) 43) TgEe 46) 42) TVg 92) 56) TNOe 106) (R (R Tzu TjQe 36) Txme 100) 107) Tlo 105) 122) 48) TOCd 112) TgEe 46) 42) TNOe 106) 56) 50) TQPe 114) 96) Tprd 54) 50) TQPe 114) TSs 3) Trt 8) TgEe 46) 42) TNOe 106) 56) Zeg 90) Tzf 25) 26
  have TWRe:= R Tyu (R (R TLt (R (R TFu (R (R TAu (R (R TBu (R (R (R TDu (R (R TCu (R TUzd (R (R Tgu (R TdJd Tzzd 25) 26) (R Zns (R Zos (R (R (R (R (R TWt (R TRHd (R Tzu TNBe 36) 114) 20) TIRb 100) TxFb 178) TsId 84) Two 122) 212) 210) 90) 190) 45) Tcp 128) 112) ZCl 44) TvIe 48) 43) TgEe 46) 42) TNOe 106) 56) Ztg 91) 12) TxRe 76) 32
  have TESe:= R TWRe (R Tyu (R (R TLt (R TFu (R (R TAu (R (R (R TCu (R TDu (R (R (R (R TEu (R (R (R (R Tzu (R Tgu (R TiAe TTtd 122) 90) 100) (R (R (R (R (R TNFc TvQb 190) Tqh 30) Tzf 25) Zbc 10) ZVg 28) 26) TEFb 36) Tprd 54) 50) (R TWRe (R (R (R TLt (R TDu (R Tyu (R TFu (R (R TUzd (R Zps (R (R (R Tzu TXPb 100) Tlce 36) TCEb 176) 214) 190) TgEe 46) 56) 32) 48) 12) TxRe 76) TYxe 112) 107) 114) ZHl 44) Tnk 41) 48) 45) TYxe 112) TgEe 46) 42) TNOe 106) 56) 12) TxRe 76) 32) 107
  have TnUe:= R (R (R (R (R TnOb TgHb 122) TAn 116) TVi 99) (R (R (R Txde (R Tzvd (R (R TLqc (R Tjv Tko 113) 122) TUg 92) 84) 68) Tep 112) TVi 99) 128) Tyl 108
  have TnVe:= R (R TAu (R (R TESe (R (R (R TAu (R (R TLt (R (R TBu (R (R (R (R (R (R (R (R (R Tgu (R (R (R (R TgTb (R Zvr (R ZAr (R (R (R (R (R TfSc (R (R (R ZOc (R (R Tkce (R (R TDEb (R (R TTIb (R Zvq ZCp 197) 147) ZMe 20) 198) TEd 17) 18) (R (R Zkl (R ZNc Tfd 16) 47) Zrc 11) 15) 4) TKFc 39) TrSb 23) 19) THF 154) TAJb 140) TVgb 171) Txv 155) 216) 206) 170) ZTg 28) Zbc 10) Tzzd 25) 26) TSs 3) Trt 8) TgEe 46) (R TBu (R TAu Tmk 42) 43) 41) TLGb 59) Ztg 91) Tjzd 11) ZCl 44) 43) (R TESe (R (R (R (R (R TEu (R TESe (R (R TLt (R TFu (R (R TAu (R (R Tzu (R (R (R Tgu (R (R (R (R TEk ZUi 34) ZIl 44) (R Zyr (R TRHd TMv 178) 212) 170) Zbc 10) 26) (R TFu (R (R TAu (R (R (R TDu TnCd 48) Tdlc 112) TgEe 46) 42) TNOe 106) 56) 90) ZIl 44) 36) TgEe 46) 42) TNOe 106) 56) 12) TxRe 76) 96) 50) (R TESe (R (R TESe (R (R (R TDu (R TFu (R (R (R Tzu (R (R (R TAu (R TLt (R (R (R (R (R (R TWt (R (R (R (R (R (R (R TAGb (R (R (R TLt (R Tzu (R TWt (R (R TAu (R Tgu (R TdGd (R Tkce (R (R ZMq (R Tun (R (R Tlj Zfj 35) Trnb 164) 99) 212) TId 83) 154) 81) 26) 42) ZZa 4) 20) 36) 12) TxRe 76) Zee 18) 82) TNOe 106) TWm 113) Tuo 122) (R (R TbJ (R (R Tlj (R Znr (R (R (R (R (R TSo (R TQo (R TFm (R (R (R (R ZNh Zar 158) TNJb 200) TTe 22) ZNd 14) 16) 54) 30) TJId 38) ZOr 176) TgJ 190) Trnb 212) 208) 164) Zfj 35) 99) Zeg 26) 90) ZZa 4) Tnme 97) 20) Trt 8) Tps 2) TgEe 46) Zhi 32) ZHl 44) 12) 42) TNOe 106) Zyk 40) 36) TXPb 100) TxRe 76) 56) 48) TZI 112) Tuo 122) 96) (R TyGc Tuo 122) 84) 96) 114) TnUe 100) Ztg 91) TxRe 76) 96) 107) 12) TxRe 76) 42) TNOe 106) (R TLCd (R TESe Tdp 96) 128) 90) 96) (R (R Tzu (R (R TEu (R (R TFu (R TDzd TgEe 46) 56) ZUi 34) 50) Txn 114) 36) TAn 100) 116) 42) TNOe 106
  have TJVe:= R (R Tpu (R (R (R (R Tyu (R (R TFu (R (R (R (R (R TLt (R (R TDu (R Tlce (R ZNr (R ZOr (R (R (R Tofe (R TWt (R (R Tevd TGf 89) TSg 92) 84) 90) TNBe 20) TDFb 170) 212) 210) 176) 48) Tbfe 44) 12) TYxe 112) Tile 76) TgEe 46) TNOe 106) 56) Zin 113) 32) TaDd 96) Tuo 122) Txn 116) 91) TnVe 27
  have TKVe:= R TnRe Tcp 112
  have TlWe:= R (R Tpu (R (R (R (R Tzu (R (R TBu (R (R (R (R Tpu (R (R (R (R Tzu (R (R TBu (R (R (R Tgu (R Tyu (R TCu (R (R (R TAu (R TLt TdJd 12) 42) TNOe 106) Tgo 25) 45) 32) 26) TCCd 90) TKVe 128) 43) TJVe 107) 36) TaDd 96) Tuo 122) Txn 116) 91) TnVe 27) (R (R Ttte (R TLo TQg 92) 91) Txn 116) 76) TKVe 128) 43) TJVe 107) 36) TaDd 96) Tuo 122) Txn 116) 91) TnVe 27
  have TWWe:= R (R TEu TRm 50) (R (R TlWe (R (R TBu ToQb 107) (R (R Tpu (R TlWe (R (R TLt (R (R (R (R Tyu (R TCu (R (R (R TAu (R (R (R (R (R Tpu (R (R TAu (R (R (R (R Tgu (R TDu (R (R (R (R Tyob TTzb 170) ZPd 16) ZAl 44) ZCm 47) 48) 26) TIRb 112) TCCd 90) TgEe 46) 42) TNOe 106) 91) TnVe 27) (R (R TDu (R (R (R Ttnb TgEd 208) ZCm 47) ZPd 16) 48) Tcp 112) 128) ZCl 44) TgEe 46) 42) TNOe 106) Zin 113) 45) 32) TaDd 96) Tuo 122) Txn 116) 12) TKld 76) 100) 91) TnVe 27) 43) 100) Zin 113) 114
  have TyXe:= R (R (R (R (R TMo Twl 108) Tcp 128) (R Tap (R TKud ZGg 75) 95) 92) Tsm 111) Tcp 128
  have TWXe:= R Tzu (R (R Tpu (R TFu (R (R TAu (R (R (R TCu (R Tzu (R (R (R Tpu (R TFu (R (R TAu (R (R TDu (R (R TGBe (R (R (R TEu (R TBu (R (R (R (R TLt (R Tyu (R Tlce (R ZMr TYzd 208) 176) 32) 12) TaDd 96) Tile 76) Txn 116) 107) 114) ZCm 43) TqRc 50) 47) TAze 122) 48) TgEe 46) 42) TNOe 106) 56) 91) TnVe 27) TWWe 49) 36) 45) (R (R (R (R TXo Tmde 111) TVqd 87) (R (R (R (R TLt (R (R (R TBu (R (R TEu (R (R (R (R TWt (R Tyu (R (R TUzd Zos 190) TNBe 212) 32) 20) TaDd 96) (R TaHb TPg 92) 84) Txn 116) 114) (R (R Tzu (R TRHd (R (R (R ZVr (R Trzb ThF 170) 214) ZBl 44) ZUi 34) 178) 36) Zsn 114) 50) 43) TyXe 107) ZIl 44) 12) TOBd 76) Too 105) Tjo 122) 125) Tcp 128) 112) TgEe 46) 42) TNOe 106) 56) 91) TnVe 27) 36
  have TEYe:= R TWXe (R (R TWXe (R (R (R Tpu (R (R Tyu (R TCu (R (R TLt (R (R TAu (R TDu (R (R (R (R Tgu (R Tthe Zbc 10) 26) TYFd 90) (R TWXe (R (R (R Tpu (R (R Tyu (R TCu (R (R (R TAu (R (R (R TrBe (R TBu (R ZMr TgEd 208) 43) 176) Tyl 107) TgEe 46) 42) TNOe 106) TWm 113) 45) 32) TaDd 96) 91) TnVe 27) TAn 116) 100) 108) ZHl 44) 48) 42) TNOe 106) 12) TKld 76) 45) 32) TaDd 96) 91) TnVe 27) TAn 116) 100) (R Tucc TAn 116) 112) 100
  have TVZe:= R (R TWXe (R (R (R TWXe (R (R (R Tpu (R (R (R (R TQo (R Zps (R (R TCu (R (R TDu (R (R (R TNo (R Tyu TrBe 32) 108) TaDd 96) (R (R TAu (R (R Tpu (R TWXe (R (R TLt (R (R (R (R TEu (R (R (R (R (R (R (R (R (R (R Tgu (R (R Tofe (R Tyu (R (R TNFb (R ZAr (R (R (R TRf (R (R TTf (R (R (R (R TBv ZRi 33) ZVi 38) ZHh 14) TCf 9) 30) (R (R TRf TBf 25) Zhe 18) 17) 25) (R (R TTf Zle 18) ZGh 30) 22) THF 154) 216) 34) Zbc 10) 32) 170) TPyd 18) 26) TPg 84) TOg 96) TNg 90) ZQg 28) TSs 3) Trt 8) Tps 2) TgEe 46) TWWe 49) 50) TEYe 114) Tnk 41) ZHl 44) 12) TnQb 76) 100) 91) TnVe 27) 42) TNOe 106) 92) 48) (R (R (R (R (R TQo (R Zns (R (R (R Tpu (R TWXe (R (R TLt (R (R TAu (R (R TIRb (R (R (R (R Tyu (R Tgu (R (R (R TwD Zbc 10) ZYg 28) TPyd 18) 26) 32) TYFd 90) (R TmVb TPg 92) 84) Tep 96) 128) TFl 108) 42) TAn 116) 12) TnQb 76) 100) 91) TnVe 27) TTHb 154) 210) 190) Tprd 54) TEYe 114) TgEe 46) TNOe 106) 112) 45) TCEb 176) 214) 190) Tprd 54) TEYe 114) TgEe 46) 91) TnVe 27) TAn 116) 100) (R (R (R TBu Tjv 107) (R TAze (R Tpu (R (R (R TTtd (R TEu (R TAu (R (R TCu (R (R (R Tyu (R TFu (R (R (R TWt (R Tzu (R (R TWGb TFl 108) TPg 92) 100) 84) Teud 36) TDhe 20) 56) 32) (R (R (R TTde TVqd 87) Tjo 125) Tcp 128) 96) TXl 46) 45) Tcp 128) 42) 50) 26) Tvo 106) Tuo 114) 91) 112) 43) Tko 113) 122) TAn 116) 100) TnVe 27
  have TZZe:= R TSo (R TUh TFAc 160) 190
  have Tdaf:= R (R (R Zkl Zrc 11) ZIm 47) Tqk 41
  have Thaf:= R Zjv (R Zqu (R ZYu (R ZAu TSTc 26) 32) 20) 50
  have Tmaf:= R (R (R (R Znu (R ToLb TSTc 26) 20) TTg 90) TWg 84) ZIc 12
  have Tvaf:= R (R (R Tbce (R Tvrd TIn 49) 37) Tqk 41) TUl 46
  have TAaf:= R Tou (R (R (R Zzu (R Zxu Tsve 27) 32) TMh 91) TKh 96) 56
  have TXbf:= R TVZe (R (R (R Zhu (R (R Zlv (R TYu (R (R Zgv (R (R (R (R Tuse (R (R (R (R ZCu (R (R (R (R Tbv (R Zsu (R Zav (R ZLu (R (R TZed Zer 160) TNBe 212) 27) 32) 20) 56) TNg 91) TRg 96) TsId 84) 90) Thqd 26) ZQg 28) Txn 116) 92) Tuo 122) Tcp 128) Zzl 44) 36) TFl 100) 45) 42) TBl 106) 12) Twl 107) TGl 76) 29
  have Tncf:= R (R (R Zlv (R TYu (R (R Zgv (R (R (R (R (R TAnb (R (R Tcyd (R Zyr (R (R Tbv TDRb 56) TMv 178) 212) 170) ZUi 34) 50) TXbf 114) TXl 46) ZQm 48) Zzl 44) 36) TFl 100) 45) 42) TBl 106) Twl 107
  have Tzcf:= R (R (R Tcyd (R TmMb TfF 178) 170) TRn 54) ZUi 34
  have TScf:= R Tev (R (R TSu (R Thv Tzcf 50) 36) TXl 46) 45
  have Tkdf:= R TSu (R TTt (R TXu (R TVZe (R TScf (R (R Tuse (R (R (R TTt (R TXu (R TVZe (R (R Tuse (R (R (R Tohe (R (R Txu (R (R Tsn (R (R (R TqTb Zfj 35) Zsc 11) TDf 25) 99) TGId 59) 27) TCCd 91) 90) ZQg 28) Txn 116) 92) TWm 113) 29) 42) 12) (R (R (R Tohe (R (R (R Txu (R (R Tsn (R TyXb (R (R ZTq (R TbJb TxJb 171) 214) Zfj 35) 155) 99) TJzd 31) 27) TRg 96) TCCd 91) 90) Tgo 25) ZQg 28) 49) Txn 116) 92) TWm 113) 114) 29) 42) 12) 36
  have Tsdf:= R Tncf (R (R (R (R (R (R (R Tkdf Tcp 128) Zzl 44) TGl 76) TFl 100) TRLd 41) TBl 106) Twl 107) 43
  have Tkef:= R Tsdf (R TVZe (R Tncf (R (R (R (R (R (R (R (R Zfv (R TPu (R Zfu (R (R (R (R ZJu (R TVde TAHd 87) 91) (R (R Zqu (R (R (R (R (R (R (R Zll (R (R ZYu (R (R (R (R (R (R Zjv (R TQIb (R (R TKSb ZRi 34) TRm 49) 33) 50) Zlr 163) Tuse 114) TUdb 204) TRg 92) TrSb 23) 96) TKFc 39) 35) ZWg 28) TACd 32) Zsc 11) TDf 25) (R (R Zll TAa 11) TCa 35) 3) ZNt 8) 20) TsId 84) 27) Tdaf 15) TOn 54) 12) 45) 42) Tcp 128) Zzl 44) TGl 76) TFl 100) TRLd 41) TBl 106) Twl 107) 43) 29) 56
  have Tnef:= R TTK (R (R Zkl TOHb 47) Zoc 11) 75
  have Toef:= R Tzcf TXl 46
  have TEef:= R (R (R (R (R (R (R Tncf (R (R (R Tap (R (R Zkl (R (R TOLd (R ZKu (R ZOu Toef 50) 42) 45) TFzb 27) 11) ZBm 47) 111) Txn 114) Tnef 91) 43) TRLd 41) Twl 107) TGl 76) TBl 106) Zzl 44) Tcp 128
  have Tsff:= R Tuse TRg 92
  have TQff:= R (R (R (R (R (R (R Tncf (R (R Tsdf (R TVZe (R (R (R Tkef (R (R Zcu (R TQt (R Zgu (R (R (R Zau (R (R (R Zeu (R Zku Tsff 114) 96) Tzcf 50) TZed 32) 20) TXl 46) TsId 84) 42) 45) 27) (R (R Tkef (R (R (R (R (R (R (R Tncf (R (R (R Tsdf (R TVZe (R (R TPK (R (R (R (R (R ThDd (R (R (R ZOu (R Zdv TACd 32) 27) (R (R (R Tzcf (R TKSb (R (R Tuu TDf 27) TXl 45) 25) 46) ZUi 34) TRm 49) 50) (R Tsn (R (R (R Tuu (R Znu (R (R ZIu (R (R (R TTo Zos 190) TNBe 212) TXl 46) 32) (R ZIu (R Tpu Tih 29) 32) 30) 20) 45) TbJb 27) Zfj 35) 99) 114) 42) TLCd 96) TEef 116) Tno 113) TsId 84) 125) TOn 54) 29) 56) Two 122) Tnef 91) 43) TRLd 41) Twl 107) TGl 76) TBl 106) Zzl 44) Tcp 128) 36) ZQq 155) 12) 36) Zcr 160) ZQq 155) 29) 56) Tnef 91) 43) TRLd 41) Twl 107) TGl 76) TBl 106) Zzl 44) Tcp 128
  have TWff:= R (R TLCd (R (R (R (R Zku Tuse 114) TEef 12) TGl 76) TRg 92) 116) Tcp 128
  have Tohf:= R (R TkAc (R (R TTo (R (R (R (R Zpg Tpo 89) Tjo 122) Zxh 94) ZVb 74) 30) TRg 92) 10) TXl 46
  have TAjf:= R TPu (R ZAu (R Zfv (R Zfu Thqd 12) 42) 26) 45
  have TKjf:= R (R (R ZFu (R Zku Thqd 12) 26) Tzcf 50) TXl 46
  have TQjf:= R TAjf (R (R TGee (R (R Zov (R ZBu TwLb 26) 50) TKjf 42) 45) ZKe 84) 36
  have Takf:= R Zmu (R Tbu (R Zru (R Zau Thqd 12) 42) 45) 26
  have TMkf:= R (R TVZe (R (R (R (R (R TAjf (R (R (R Zcu (R Tuu (R ZKu (R Znu (R (R Zxu TwDd 90) Thqd 26) 84) 42) 45) 12) (R Takf (R (R (R TSge (R (R ThDd (R TXdb TDQb 190) 155) (R (R Zbu (R (R Tou TXdb 56) (R TACd TDQb 155) 190) 12) (R (R (R (R (R (R TQt (R (R Zgu (R TQt TlAc 45) 42) (R (R TQt (R Zbu (R TLt (R TYDc TXl 46) 29) 26) 45) (R (R (R Tsqd (R Zns (R (R TKZc (R TEAd TSRb 157) 190) (R Tvrd (R TxLc (R (R (R (R (R (R (R TCLc (R Zls (R (R (R (R (R (R (R TCLc (R Tixd ZUh 31) 190) Tih 30) TDf 25) (R Tch (R Tqyc Tub 9) 21) 13) ZUh 31) Tih 30) TRC 157) 206) 190) TDf 25) Tsa 2) ZSi 38) (R u1 ZYd 1) 17) (R (R THJb TUm 49) (R u57 ZGk 57) 41) 33) Zcc 14) 34) 49) 21) 210) 10) TXl 46) TOn 54) 18) 190) 45) Zct 3) ZBt 8) (R (R (R (R TyXb (R ZQq (R (R TQf ZKq 154) ZHp 207) 208) 155) ZTg 28) Zbc 10) Tzf 25) 12) TAo 59) ZUh 31) 26) 42) 32) TWzd 30) TOJ 96) 84) 27) (R (R TQjf (R Ttn (R (R Ttn (R TsIb TCNb 81) 83) (R (R (R Tsn (R TWNb TMyd 98) 99) Toe 81) Tib 103) 87) 83) 114) ZKe 84) 20) 36) TJo 116) ZQg 28) Zzl 44) TRLd 41) 29) Tzzd 25
  have TQkf:= R (R Zbu (R Zxu ZWg 27) 12) (R (R Zcu ZZg 12) ZSg 27) 26
  have Tnlf:= R (R Tsdf (R TVZe (R Tncf (R (R (R (R (R (R (R TPK (R (R (R (R (R (R (R (R Takf TQjf 20) (R (R Zqu (R Zvu (R (R Zru Tzcf 42) (R Tbu (R Zru TXl 42) 45) 46) 50) 36) TQkf 20) 28) TGTc 84) Tuse 114) TMkf 92) (R TPK (R (R (R (R TPK (R (R (R TVde Tnwd 87) Tcp 128) Tpo 89) 125) (R (R TVde TUtd 87) TJo 116) 92) Tcp 128) Tno 113) 125) 91) Tjo 122) Tno 113) 125) Tcp 128) Zzl 44) Twl 107) TGl 76) TFl 100) TBl 106) 43) 29) 56) (R Tncf (R (R (R TVZe (R Tsdf (R (R TQff (R (R (R (R (R (R (R (R Tncf (R (R Tsdf (R TVZe (R (R (R (R (R ZJu (R ZKu (R ZIu (R TWff TDRb 50) 96) 42) 36) (R (R (R (R (R (R (R Tncf (R Tsdf (R TQff (R TVZe (R (R (R (R (R TGJb (R (R (R (R ZYu (R Zeu (R (R TbJb TUlb 35) (R Zdv Txn 114) 116) 12) 36) (R (R (R Zjv Tuse 114) TWff 36) TRg 92) 96) TRm 50) Zin 113) 49) TDf 25) TCLc 32) TOn 54) TgJ 190) 29) 208) 56) 43) TRLd 41) Twl 107) TFl 100) TGl 76) TBl 106) Tcp 128) 27) TCLc 32) TOn 54) TFl 100) 29) 56) Tnef 91) 43) TRLd 41) Twl 107) TBl 106) Zzl 44) Tcp 128) TbP 178) TgJ 190) 208) (R ZCr (R (R (R (R (R (R Tncf (R (R (R (R (R (R TPK (R (R Zfv (R TPu (R ZYu Tohf 96) 45) 42) (R (R (R (R (R (R (R (R (R (R (R Zov (R ZZu Tsff 96) 114) (R (R (R (R (R Tdv (R TTHd Tohf 96) 45) (R (R Tuse (R (R (R (R Tsn (R Zeu (R TJu (R (R (R ZIu (R (R (R TTo (R (R (R TqTb (R (R (R (R (R (R TkAc (R Tzk (R (R (R (R TBv ZPi 33) ZXb 9) Zac 14) TRMc 38) 34) 10) ZIl 44) Tnk 41) TXl 46) TVm 17) Tmh 22) 49) Zsc 11) TDf 25) 30) Zfj 35) Zmt 3) 27) TMwe 46) ZLt 8) 45) 12) 99) TRg 96) TNg 91) Txn 116) 92) TiL 2) 114) TCLc 32) TOn 54) Tno 113) 42) TCLc 32) TOn 54) (R (R (R (R TGJb (R ZZu (R (R ZKu TBNd 91) TDf 27) 96) 25) TDRb 42) TRm 49) Zsn 114) 50) TbP 178) TuE 170) TCLc 32) TOn 54) TgJ 190) TsId 84) 36) 125) TRLd 41) Twl 107) TuE 170) TCLc 32) TOn 54) 43) TFl 100) TGl 76) Zzl 44) Tcp 128) TgJ 190) 208) 171) 56) 29) TBl 106) (R (R Tsdf (R TVZe (R (R (R (R (R (R (R (R TPK (R (R (R (R (R (R (R (R (R (R ThDd (R ZJu (R Tuu (R Zcu (R Znu (R ZIu (R (R (R (R TEzb (R ZOu (R TfFb Zve 83) 114) 19) Tzcf 50) ZZa 4) TXl 46) 32) 20) 12) 45) 36) 42) TCve 28) (R (R TCCd (R (R TTK (R (R TaMd Txn 114) TEFe 81) 75) TNg 92) 116) Two 122) 91) (R (R (R (R (R ZOu (R ZKu (R ZJu (R Tuu Toef 45) 36) 42) 50) TBNd 91) Tuse 114) TRg 92) TsId 84) 96) ZQq 155) Zyq 148) (R (R (R (R (R (R ZZu (R TTHd (R ZIu TeMc 91) 114) 42) (R (R (R (R (R ZOu (R TmMb TvMb 54) 50) (R ZOu (R ZKu (R ZJu ZUi 36) 42) 50) 34) TBNd 91) Tuse 114) TRg 92) 96) TCLc 32) TgJ 190) TbP 178) TsId 84) 208) Tpo 89) Tno 113) TsId 84) 125) TOn 54) Tcp 128) Zzl 44) Twl 107) TGl 76) TFl 100) TBl 106) 29) 56) TAo 27) 59) 43) 90
  have Trlf:= R (R (R (R ZZu TTHd 42) TCLc 32) TbP 178) TgJ 190
  have TZlf:= R (R (R (R (R (R (R (R (R Tuse (R (R TXbf (R Tkdf TMkf 56) 43) TWm 113) 92) Tuo 122) Tcp 128) Zzl 44) TGl 76) TFl 100) TRLd 41) TBl 106) Twl 107
  have Tfmf:= R Tbv (R TTt (R Txu (R Thv (R (R (R (R TtJb (R TqTb (R (R (R Tun (R ZDg Zve 19) 83) Zfj 99) TnFb 155) 35) 216) TAo 59) TRm 49) Zsc 11) 50) 27) 12) 43
  have Txmf:= R (R (R (R (R (R Zfu (R Zku (R (R Tdae TNn 54) TRm 49) 50) 36) TGl 76) TFl 100) TRLd 41) TBl 106) Twl 107
  have Tanf:= R (R (R TLv ZQq 155) TGJb 208) TAo 59
  have Tynf:= R (R (R ZCu (R Zhu (R Zsu (R Zgv (R Zlv (R Zsv TvDd 50) 42) 36) 20) 12) 26) (R (R TyXb (R Tanf (R ZQq (R ZTq (R Tree (R (R (R (R (R (R Zov (R (R (R Zvu (R TgTb (R (R Tkce (R (R (R ToPb Zie 22) Zom 38) (R (R (R (R TzJb Zdd 13) ZYb 10) TAf 25) Tnk 41) 9) 18) TUPb 14) 46) 20) Zxt 3) ZWt 8) 42) (R (R (R (R TjC (R Zzs (R ZNq (R ZOc THO 140) 214) 12) 154) (R Ttjb (R (R (R Zzs (R Tdmb (R (R (R TMo (R (R Tcjb (R ZNs (R ZUr (R (R (R (R ZPs (R TiL (R TnO ZBl 36) 44) 43) (R (R Tdmb (R (R Zzs (R (R (R TMo (R (R ZTs TlZ 112) (R Tcjb (R ZUr (R (R (R (R ZDs (R (R ZNs (R (R TMJ (R (R (R ZPs (R ZLs (R (R (R ZFs (R ZBs ZSg 20) 27) TCn 84) TRT 91) 100) 107) ZGl 36) ZAl 43) 44) ZQg 92) 42) Tvo 106) 26) Two 90) Zyr 170) ZJp 212) 211) 178) 48) 122) ZQg 92) Tpmb 108) 76) TSdb 12) 116) Zoc 75) 107) Zyr 170) ZJp 212) 211) 42) 178) Tvo 106) 122) ZQg 92) Tpmb 108) 116) 76) TSdb 12) (R Ttjb (R (R ZDs (R Ttjb (R (R TIV (R ZPs (R Ttjb (R (R ZDs (R TAjb (R (R (R (R Zzs (R (R (R (R (R (R (R (R (R (R (R ZFs (R Zwc (R TTK (R TAw (R (R Zcq (R (R (R (R (R (R Zbh u60 60) (R (R TFs (R (R Tze (R Zyq (R Zzq (R (R (R (R (R (R (R ZYc (R (R (R ZTs (R TVh (R (R (R Tdl (R Zog (R Tnv TId 81) 82) 105) Zxh 94) Zan 111) 30) 112) ZId 16) (R (R Zzs (R (R (R (R (R (R (R Tdl (R ZNs (R (R (R ZVk u58 58) TIM 46) ZDk 41) 42) 105) TWo 111) Tjeb 106) Tra 10) Tta 34) Zws 72) Zoc 75) 76) TSdb 12) 48) 80) Zdb 68) TAn 100) Zdr 160) Zwr 170) ZIp 210) ZHp 207) 209) 208) 148) ZKf 24) 56) ZKe 84) 20) ZVq 156) Zyp 194) Zve 19) ZTh 31) 193) TGf 89) 83) 95) 139) 91) TBjb 27) Zhi 96) Zrs 3) Taa 9) ZHa 66) Tqa 4) Tsa 18) Zss 67) Zws 72) Zoc 75) 76) TSdb 12) Two 122) TGo 108) 116) 90) ZQg 92) 28) 107) 32) (R TIV (R (R TAjb (R (R (R Zzs (R (R (R (R (R (R (R (R ZFs (R TAw (R (R TFs (R (R ZBs (R (R Tze (R Zyq (R (R (R (R ZLs (R (R ZXc (R (R ZNs (R TiL ZBl 44) 42) Zjc 106) 74) Zdb 68) 36) TAn 100) Zwr 170) ZHp 207) 208) 148) ZKf 24) 20) TBn 84) 56) Zve 19) 83) 91) TBjb 27) ZHa 66) Tqa 4) Tsa 18) Zss 67) Zws 72) Zoc 75) 76) TSdb 12) TGo 108) 116) ZQg 92) 32) 43) 28) 90) (R (R TIV (R (R (R Zzs (R (R (R (R ZFs (R ZBs (R (R ZPs (R (R TNo (R (R (R (R ZNs (R ZTs (R (R (R TiL TXS 170) Tam 46) Tqh 30) 48) 42) TGl 112) TEl 106) Zzl 44) 108) (R Tov Tmo 89) 122) 43) (R (R Zzs (R (R (R (R (R TNo TOT 122) TAl 108) Zss 67) Zws 72) Zoc 75) 76) TSdb 12) 107) 84) 91) ZXg 20) ZRg 27) Zoc 75) 76) TSdb 12) ZQg 92) 32) (R TIV (R ThX ZXg 20) 32) 116) 26) 28) 128) 28) 11) Tqa 4) Tra 10) 2) TxQ 154) TuE 170) TUm 33) TRm 50) 26) 214) 208) 49) 155) Zsc 11) 43) (R (R Zmu ZTg 26) ZWg 20) 28
  have TTnf:= R (R TTt Txmf 56) TGl 76
  have TJpf:= R TVZe (R Tnlf (R (R (R (R (R (R (R (R Tnlf (R (R (R (R (R (R (R (R (R (R TVZe (R Tnlf (R (R (R (R (R (R (R (R (R (R (R (R TVZe (R Tnlf (R (R (R (R (R (R (R (R (R (R (R (R Tou (R TXu (R (R Thv (R TTt (R Teu (R TSu TvDd 36) 20) 12) 50) Ttyd 41) 42) 26) (R TGee (R Txmf (R THie Tynf 27) 12) 45) 56) TGTc 84) (R (R (R (R (R (R (R (R (R (R (R (R (R Tfmf (R Txmf (R (R Zgv (R Zlv (R ZCu (R TAnb (R (R (R TUyb TNn 54) Zbc 10) (R Zsv TRm 50) 49) 50) 26) 42) 36) (R (R (R (R (R (R Tfmf TMkf 56) TJo 116) ZQg 28) Tzzd 25) TRLd 41) Zzl 44) 43) 12) 56) TJo 116) ZQg 28) ZQm 48) Tcp 128) Zzl 44) TGl 76) TFl 100) TRLd 41) TBl 106) Twl 107) Tzzd 25) TZlf 114) 92) Tcp 128) Zzl 44) TGl 76) TFl 100) TRLd 41) TBl 106) Twl 107) ZTh 31) 95) 29) Tzzd 25) TZlf 114) (R (R TTnf (R (R ZLu (R ZKu (R ZJu (R Zxu (R ZOu (R THie (R (R (R (R Tsee (R TkTb Zyh 30) 32) Tdje 28) TOJ 96) ZUi 34) 84) 50) 26) 36) 42) 43) (R (R TVZe (R (R TGee Tynf 45) (R (R (R Tsee (R (R Zgv (R TYu (R Zlv (R (R (R (R ZCu (R (R (R (R TQRb (R ZJq (R ZNq (R (R (R (R TTyd (R Tch (R TBk (R TCk (R (R (R (R (R (R (R (R Zim u61 61) (R TMl (R (R (R TBv Zom 38) Zbd 14) Zdd 9) 46) 13) Tnk 41) ZPi 33) TMe 17) TKe 22) Zcm 37) Zbm 47) 34) 46) 21) 13) ThF 170) TCJb 173) TRC 157) 214) 206) 154) Zyh 30) Zbc 10) (R TBu (R ZCu TAf 26) 29) 25) 26) ZQt 8) ZPs 2) Zrt 3) 42) 45) 36) Tanf 43) 32) Tqfe 28) TOJ 96) 84) 29) Tzzd 25) 27) 12) Zin 49) 113) Tcp 128) Zzl 44) TGl 76) TFl 100) TRLd 41) TBl 106) Twl 107) ZTh 31) 95) 29) Tzzd 25) TZlf 114) (R (R TTtd (R (R (R (R ZLu (R ZKu (R ZJu (R Tuu (R ZOu (R (R (R (R (R Tzk (R TsJb ThF 214) 170) TXl 46) TRm 49) ZUi 34) TXpd 59) 50) 45) 36) 42) 43) TRLd 41) (R Tncf (R TTnf (R (R (R (R (R (R (R TyXb (R ZTq (R (R Zll TUlb 35) TxJb 171) 214) 155) Zsc 11) TAo 59) TRLd 41) ZTh 31) Tzzd 25) ZTg 28) 12) 43) 27) TEo 116) 26) Tko 113) 122) TZlf 114) Tzzd 25) Zzl 44) Twl 107) TBl 106) TFl 100) 95) (R (R (R (R TXo (R (R (R (R TSge (R (R (R Takf (R TAjf (R (R TQt (R Zgu TKjf 42) 45) (R (R Zov (R Tdv (R ZFu Thqd 26) 45) 42) (R (R (R ZBu (R Tlu TKjf 45) 42) TQGc 26) TRm 49) 50) 12) 36) 20) TlMb 54) (R Tuse (R TfFb ZFg 83) 92) 114) 32) Tghe 28) TSld 84) Tno 113) 125) Tmde 111) TMh 87) TJh 96) 91) Tcp 128) Zzl 44) Twl 107) TBl 106) TGl 76) TFl 100) 95) 29
  have Tcqf:= R TJpf (R (R Tnlf (R (R (R (R Tuse (R (R (R (R (R Tsn (R (R TKsd (R (R (R (R (R (R Zdn (R Zfn TIo 128) 108) (R ZAn (R (R TUn TNj 102) (R ZDn (R ZAn TYe 118) 82) 86) 118) 110) Tkd 80) TMyd 98) (R TDIb (R (R ZAn TIj 98) TKj 118) 102) 104) (R TKsd Tod 79) 111) 79) TFBd 103) 99) TRg 96) TNg 91) TWm 113) Txn 116) 92) Tcp 128) Twl 107) TFl 100) 95) Two 122) 90
  have TPqf:= R (R Tsee (R (R TVZe (R (R Zlv (R TAu (R ZKu (R (R ThDd (R (R Zll TZzb 171) TAo 59) 155) (R Zlv (R Zgu Zsc 12) 43) 11) 27) 29) 43) (R (R TScf (R (R (R Teu (R Zqu (R Zvu (R Zau (R Zru (R Tbu (R (R (R TxLc TXl 46) ZIl 44) ZUi 34) 45) 42) 12) 50) 36) 56) (R (R TTh ZKf 24) Zcr 160) 20) Trlf 208) 56) Tih 30) 42) 29) TlMb 54) 32) TCve 28
  have TKsf:= R TJpf (R (R (R (R (R (R (R (R (R (R (R (R TJpf (R (R Tncf (R (R (R (R Tnlf (R (R (R (R (R (R (R (R (R Tsee (R TPqf (R (R (R (R (R (R (R (R (R (R Tnlf (R (R TJpf (R (R (R TPqf (R (R (R (R (R TKsd (R (R Tsn (R TGIb (R (R Ttn TsIb 83) Tna 81) 97) 99) Tgb 87) 79) TFBd 103) (R (R (R Twn TMld 83) TFBd 103) (R (R Tnlf (R (R (R (R (R (R TJpf (R (R (R (R (R (R (R TKyd (R Twn (R (R Zog (R Zqg (R (R TBIb Tla 73) Tad 78) 74) 94) TQae 82) 83) 81) (R (R TIbe (R (R Zfn (R (R ZMi (R Tyj THj 102) 101) (R TlIb TLj 102) 98) 110) (R (R ZMi (R (R Tyj TVj 103) TFj 102) 101) (R (R TlIb TIj 102) ZGj 100) 98) 104) 97) Tso 105) 89) TBl 106) TGl 76) TFl 100) Two 122) TsId 84) 90) Tcp 128) Tcqf 114) TJo 92) Tgb 87) Tkd 80) 95) Tum 111) 79) 116) TFBd 103) Zfj 99) 35) Tcqf 114) TsId 84) 90) ZTh 31) 95) TRLd 41) TFl 100) TGl 76) TBl 106) Twl 107) Zzl 44) Tcp 128) (R (R (R TXo (R (R Tvn TMld 83) Tum 79) 111) (R (R (R (R (R TVZe (R (R (R (R (R (R (R (R Zqg Tro 89) Tko 122) TeAd 82) Tko 122) (R TXo (R (R (R (R Zsv (R (R Zsv (R Zdv (R TEu (R Zku (R ZOu TZDd 27) 12) 29) 32) 43) (R Tdv Tqk 45) 41) 43) (R (R Tzu (R Zgv (R Zfu (R Zfv (R ZJu (R TZDd ZCl 44) 27) 42) 12) 43) 29) (R (R Tdae (R ZKu ThGb 27) 12) TUyb 42) 36) 50) ZBm 47) ZVb 10) 111) 74) TJo 92) Zzl 44) TRLd 41) 29) TsId 84) Zin 49) Tno 125) Tro 89) 116) Tno 125) 113) Zfj 99) 35) 32) TFBd 103) TCve 28) Zzl 44) TGl 76) TRLd 41) TBl 106) Twl 107) ZTh 31) 95) TsId 84) Tcp 128) TFl 100) 43) TlMb 54) 90) Tcqf 114) (R (R (R (R (R TiLb (R TAw (R (R (R (R ZYu (R ZZu (R Zdv (R Tzcf TMwe 46) 50) 42) 36) (R TSLd (R (R TVZe (R (R Zfv (R Zgu (R TXu (R Zru (R (R (R TKEe Zyq 148) Trlf 208) ZZa 4) 20) 56) 12) 36) (R TkAc (R (R (R TVZe (R TlAc Tih 30) 29) Zns 190) TDFb 210) 170) 42) 29) TlMb 54) 45) 32) Zve 19) ZVb 10) 83) 74) TaMd 75) TEFe 81) TGf 89) TNg 92) 91) Zzl 44) TGl 76) TBl 106) Twl 107) Two 122) Tcqf 114) TsId 84) Tcp 128) TFl 100) 90
  have TQuf:= R (R (R TJpf (R (R TVZe (R Tnlf (R (R (R (R (R (R Tncf (R TKsf (R (R (R Zgu (R ZKu (R Zru (R Zov (R (R (R Tanf ZWg 28) TDf 25) TRm 49) 50) 20) 27) 12) (R (R Tnlf (R TKsf (R (R (R (R TOZd (R TXo (R (R (R TJpf (R (R (R (R (R Tncf (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R TJpf (R (R TSLd (R TkAc (R (R (R Zyr (R (R Zvr (R (R Tnlf (R TKsf (R (R (R TXo (R (R (R (R (R (R Tncf (R (R TScf (R (R Txmf (R TTo (R (R Zog (R (R (R (R Twn (R Zjv (R ZOu (R TbJb Zfj 35) 27) 36) 99) Tgvd 50) TQae 83) Zee 18) 82) Zxh 94) 30) 12) TXl 46) 56) Two 122) 43) TlMb 54) TJh 91) TRg 92) Tno 113) Tpo 89) 125) Tmde 111) TKh 87) 96) 95) TVgb 171) 206) TMv 178) 212) Zns 190) TDFb 210) 170) 45) TsId 84) 90) Tcp 128) TFl 100) Zzl 44) TRLd 41) Twl 107) TBl 106) Tcqf 114) (R (R Zpg (R Zqg (R (R (R Tjwd (R (R (R (R Twn (R Zfn (R (R (R TTo (R TScf (R Zns (R Txmf (R (R (R (R Zjv (R ZOu TbJb 27) 36) Tgvd 50) Tkhb 171) TxFb 178) 12) 210) 56) 190) Zjm 46) Zfj 35) 110) 99) ZAk 104) TQae 83) Zee 18) 102) (R (R TzIb TYc 78) Zri 96) 80) Zxh 30) 82) 94) ZVb 74) 10) Zzl 44) TGl 76) TRLd 41) TBl 106) Twl 107) Two 122) TsId 84) TFl 100) 43) TlMb 54) Tcqf 114) TJh 91) TRg 92) 90) Tno 113) Tpo 89) 125) 103) TLh 79) Tmde 111) TKh 87) 96) 95) Tcp 128) 42) TJh 91) 96) 43) TGl 76) TRLd 41) TBl 106) Twl 107) ZTh 31) 95) 29) TsId 84) 90) Tcp 128) Tcqf 114
  have TIvf:= R (R (R Zdv (R Thv (R (R (R Tap (R (R (R (R TMo (R (R Zvu (R (R ZOu (R (R Zku (R (R Zdv (R (R Zsv (R TVZe (R TACd (R (R (R Thv TZed 56) Zdr 160) TjAb 210) 155) 29) 43) Tsm 107) 32) Tclc 96) 12) TqFd 76) 27) TVR 91) 20) TSg 84) 92) Two 122) TQuf 108) Tcp 128) 111) Tcp 128) (R (R (R TMo (R (R Zvu (R (R ZOu (R (R Zku (R TVZe (R (R TZed (R Zdr (R (R (R (R Tihe (R Zsv Tsm 107) 111) TACd 43) TIRb 100) TjAb 155) 210) 160) TFBd 103) 29) 12) TqFd 76) 27) TVR 91) 20) TSg 84) 92) Two 122) Tcp 128) 95) 56) 32) Tclc 96) TQuf 108
  have Tawf:= R Thv (R (R ZFu (R Zdv (R ZOu (R (R (R (R TVZe (R (R (R TRo TlMb 54) (R TnNd (R Zns (R (R Zvu (R Zdv ZKf 32) 20) (R (R (R (R (R ZOu (R TKFd (R TEu (R Zdv ZUh 32) 29) 31) 27) (R (R TOo TWg 92) TGl 108) 76) TYxe 107) TBn 116) TjAb 155) 84) 210) 24) 190) TlMb 54) 29) (R Zdv (R ZFu Tqh 26) 32) 30) Tcp 128) ZRg 28) 27) 32) 26) TIvf 90) 56
  have Tbxf:= R (R ZFu (R (R (R Zdv (R Tawf (R TVZe (R (R (R (R Tawf (R (R TVde (R (R (R Tap (R (R Zsv (R Zdv (R (R ZFu (R Tawf (R TVZe (R (R Tdv (R (R (R TYo (R (R TMo (R (R ZOu (R Zku TQg 76) 91) (R (R Zov (R (R TxD (R (R (R (R TVde (R (R Txg (R (R (R (R Zcl (R Twn (R TMyd ZFj 100) 99) 98) TEzd 74) Tixe 81) Tpud 97) 75) Tgb 79) 87) Tno 113) Too 105) Tpo 89) 116) TOBd 76) 106) TdJd 42) 12) 92) Tjo 122) 125) TQuf 108) Ztg 27) 45) TAf 25) 29) 91) 26) TIvf 90) 32) 43) Tsm 107) 111) Tcp 128) Tqe 83) 87) Tcp 128) 91) TPHb 103) Tcp 128) (R (R (R (R TXo (R (R TMo (R (R Zvu TAnd 20) TPg 84) 92) Tjo 122) 125) Tmde 111) TMh 87) ZTh 31) 95) 29) 91) 32) Tcp 128) TQuf 108) 26) TIvf 90
  have TBxf:= R Tbxf (R (R (R (R TOZd (R TVZe (R (R (R (R ZFu (R (R (R TXo (R (R (R (R (R TMo (R (R (R (R Zgn Zui 128) Zti 80) (R (R TNnc Zui 128) (R (R (R (R TTo (R (R ZFu TKFd 26) TDQb 155) 190) Tcl 107) Zjm 46) TWj 99) 110) 104) THnc 76) 92) Tlh 30) Tjo 122) TlMb 54) TlO 105) 125) Tcp 128) TQuf 108) 26) TIvf 90) ZTh 31) TJh 91) 29) 103) TLh 79) Tmde 111) TKh 87) 96
  have Tyyf:= R (R (R Tdv (R (R (R (R (R ZFu (R Tbxf (R (R (R Tap (R TYo (R TVZe (R (R (R (R (R Zsv (R (R TMo (R (R (R (R (R (R Zku (R ZOu (R Zvu (R (R (R (R (R Zjv (R (R (R ThGb (R (R (R (R (R (R (R TTo (R (R (R ThJb TYl 38) TUPb 14) TpOb 22) 46) TMJb 198) ZNq 154) Zps 190) TVm 17) TUm 33) TIXd 214) 49) ZFl 44) ZZa 4) 36) TIRb 100) TAo 59) TnYd 9) Zsc 11) 20) 27) 12) TUg 84) ZQg 28) Tqk 41) (R ThC Tdp 128) 91) THnc 76) 92) TlMb 54) 43) Tlh 30) Tjo 122) Tsm 107) ZBm 47) 29) 125) 111) (R (R TPHb Tcp 128) TBxf 95) 103) TBxf 95) 96) 26) TIvf 90) ZVs 2) Zxt 3) ZWt 8) 45) Tcp 128) TQuf 108
  have Tzyf:= R (R (R (R (R TxD (R (R Zmu (R (R (R ZFu (R TMo (R (R TVZe (R (R ZAu (R Tlu (R (R (R (R (R (R Tmde (R ZCu (R (R (R TYo (R (R (R (R (R (R Zxu (R (R (R (R TKSb (R (R (R (R (R (R Tgvd (R Tyfe (R (R (R ZZk (R Tqde TLxd 13) 110) Zge 17) Zje 22) 106) 18) ZQi 33) ZTi 38) ZNi 98) ZRr 178) ZJr 173) 34) TXzb 206) THJb 210) TAo 59) 27) Tzzd 25) (R (R (R (R Twn Tqe 83) (R Txg (R (R (R TGIb Tpud 97) Tib 103) Tgb 79) 75) 99) Tqe 83) TQg 76) 91) Tpo 89) Tno 113) THvd 105) 125) TAaf 95) Tqk 41) 43) 87) Tsm 107) ZBm 47) ZDs 2) Zgt 3) ZFt 8) 45) 36) TIRb 100) 29) ZQg 28) 92) 50) TKPb 54) Tree 49) 20) TBn 84) 116) TTtd 122) TORb 114) Tcp 128) TQuf 108
  have TFyf:= R Tbv TwLb 56
  have TGyf:= R (R Tyyf (R TVZe (R (R Tev TwLb 56) (R (R (R TDue TRm 49) Tqk 41) TlMb 54) 45) 29) 50) TAo 59
  have TSyf:= R TVZe (R Tyyf (R (R (R Tap (R TYo (R (R (R TMo (R (R Tzyf (R TFyf TGyf 43) 26) ZQg 28) 92) Tjo 122) Tsm 107) 125) 111) Tcp 128) TQuf 108) 50) 29
  have TeAf:= R (R (R (R TMo (R (R Tmee (R (R (R TXo (R (R (R (R (R (R (R (R (R (R TKo (R TMo (R TYud (R (R Zph (R Tap Zti 95) 96) TBn 84) 80) 92) 116) TAFd 103) Twl 108) Tcp 128) Tjo 122) Too 105) Zeg 90) Tsm 111) Tjie 76) TAFd 103) 125) TAie 105) Tsm 111) 75) ZQm 48) 92) TQuf 108) TIRb 100) Tcp 128
  have TMBf:= R Tyyf (R (R (R (R (R TxD (R TMo (R (R Zmu (R (R (R TxD (R (R (R Teu (R (R Tbu (R (R (R (R (R (R Zqu (R TMo (R (R TVZe (R (R Zsu (R (R (R (R (R TsJb (R TKSb (R Zru (R (R (R (R (R (R Ten (R (R (R (R (R (R TtJb (R (R (R (R Zau (R Zpu TVg 96) 76) TTyd 32) Tanf 12) TBJb 157) 216) TAo 59) (R (R Tap (R (R (R ZZk Tqde 110) ZBm 47) THvd 105) 111) ZTh 95) 31) TLxd 13) Zhe 17) Tpqd 22) 18) ZTi 38) ZQi 33) ZNi 98) (R ZKr ZKp 213) 173) ZRr 178) 106) 34) 214) TXzb 206) TdJb 42) Tqk 41) TAo 59) 43) TeAf 107) 29) Ztg 91) 92) 36) TIRb 100) Tcp 128) ZBs 2) ZDt 8) Zet 3) 45) TNn 54) 56) TRm 49) TBn 84) 116) TQuf 108) ZQg 28) 26) TBn 84) 92) 116) (R Tyyf (R (R (R (R (R TYo (R TXo (R TCtd (R (R (R (R Zru (R Zqu (R Zsu (R Tbu (R TdJb TAo 59) 45) 43) 36) 42) TlMb 54) TBn 84) TAn 100) 116) 111) 95) TQqd 107) Tvo 106) Tjo 125) Tcp 128) 50) 122) (R (R TVZe (R Tyyf (R (R (R TSyf (R (R (R (R TVZe (R (R (R (R ZCu (R (R Tmee (R (R (R (R (R (R TOZd TAaf 87) TAFd 103) Tmd 79) TKPb 54) TAie 105) Tsm 111) 75) TIRb 100) 107) TTtd 122) ZQm 48) Tcp 128) 29) (R (R TVZe (R TFyf TeAf 107) 29) (R TFyf TQqd 107) 122) 26) (R (R (R TMo TTtd 122) ZSg 26) ZQg 92) 28) (R (R (R (R (R (R (R TSyf (R (R TVZe (R Tyyf (R (R (R (R (R Tlu (R (R TMo (R (R (R Tou (R (R (R (R (R TKSb (R TXo (R Zbu (R (R (R (R (R (R (R Tyu (R Zdv (R (R TTo TRn 54) Tczd 30) 50) 29) (R (R (R (R TELd ZZk 106) Zjm 110) Tjo 122) Too 105) 46) TZed 32) TVg 96) ZNi 98) Zls 190) Zcr 160) 76) 125) 34) TXzb 206) TGJb 208) Tanf 12) Tzyf 111) 56) TKPb 54) Tqk 41) 92) Tree 49) 45) TTtd 122) TGyf 26) Tcp 128) TQuf 108) 50) 29) ZTh 31) 95) TAo 59) (R (R TQkf (R (R Zzu Tcue 96) ZSg 26) 76) (R (R Zmu ZUg 20) ZRg 26) 32) 28) Zfl 107) Tcp 128) Ztg 91) ZKe 84) 43) 95) Tcp 128) TQuf 108) 50) 29) Ztg 91) 20) Tcp 128) TQuf 108) 50
  have THCf:= R (R (R (R (R (R TxD (R TMo (R (R (R (R Teu (R Zqu (R Znu (R (R (R Zpu (R (R Zsu (R TyXe TAie 105) 107) (R TVZe (R Zmu (R (R Zau (R (R (R Tbu (R (R (R (R (R TCLc (R Zns (R TUqc (R (R (R TPSb (R (R TmMb (R (R (R TBv ZQi 33) Zhe 17) TJsb 38) 34) ZZb 14) 18) TxFb 178) (R Tpqd (R (R (R TRo TTn 54) (R u62 ZLh 62) 30) Trub 190) 178) 22) 10) 210) 190) TnYd 9) ZBs 2) ZDt 8) Zet 3) 45) TRm 49) TNn 54) 12) Zyh 30) 26) 29) 43) 32) TOBd 76) ThC 96) 91) 36) 56) ZQg 28) TBn 84) TIRb 100) 92) 116) ZQm 48) Tcp 128) TQuf 108) (R (R TYo (R TXo (R Tmde (R TCtd (R (R Znu TBn 84) TVqd 91) 116) 87) 111) 95) Tjo 125) 122) Tcp 128
  have TYCf:= R Tyyf (R (R (R (R (R TYo (R TXo (R Tmde (R TCtd (R (R (R ZLu (R ZKu (R ZJu (R Tuu (R (R TdJb TXpd 59) TvMb 54) 45) 36) 42) 43) TAn 100) TVqd 91) 116) 87) 111) 95) TQqd 107) Tvo 106) Tjo 125) Tcp 128) 50
  have TqDf:= R TVZe (R (R Tou (R (R (R (R TCLc (R Tap (R Zqs (R (R TTh TSyb 160) ZTh 31) 216) 95) 190) TWzd 30) ZKf 24) Tzyf 111) 56) Tcp 128) 29
  have TWDf:= R (R (R TVZe (R (R (R (R (R (R (R (R (R (R (R TMo (R (R Tyyf (R THCf (R Zxu (R TFAd (R ZWr (R (R TVZe TmLb 29) THF 154) 216) 178) 26) 20) 50) ZQg 28) 92) TYCf 122) TMBf 27) TQuf 108) Tcp 128) (R (R TMo (R (R Tyyf (R THCf (R TVZe (R (R (R Zzu (R TMu TwLb 56) 26) (R (R TVZe (R TqDf TQGc 26) 29) TRm 49) 32) TlMb 54) 29) 20) 50) ZQg 28) 92) ThC 96) 91) TQuf 108) Tcp 128) TYCf 122) TMBf 27) (R (R Tzzd (R (R (R (R (R Zzu (R (R Zmu (R TqDf TlMb 54) 20) Tghe 28) 32) TIie 84) TOBd 76) ThC 96) TTtd 122) 91) TAf 26) 25) 29) Tcp 128) TQuf 108
  have TYDf:= R Tap (R Tihe TFBd 103) 95
  have TbEf:= R (R TWDf (R TzV Two 122) 90) TQuf 108
  have TVFf:= R (R (R (R (R (R TWDf (R (R (R (R (R (R (R (R TWDf (R (R (R (R TMo (R (R (R (R (R (R TVZe (R Tyyf (R (R ZJu (R (R (R Znu (R ZIu (R Zcu (R (R (R TYDf (R Txu (R Tmde (R (R TvHd (R (R Zns (R Zos (R Zqs (R (R (R (R (R (R (R TCe (R TBe (R (R Tie TBa 3) TEd 17) 19) 18) (R (R TOa (R Ztq Tyv 193) 134) TUSb 14) 147) TJsb 38) TSyb 160) (R (R (R (R (R (R (R Zmf ZFq 150) ZJp 211) TTn 54) TKe 21) ZHf 24) Zzh 30) Zje 18) 22) TeY 148) TxFb 178) 216) 212) 210) Zsf 23) 190) ZKf 24) 87) 56) 111) TRm 49) ZZa 4) 12) 32) 20) ZFs 2) ZHt 8) 36) (R (R TWDf (R (R (R (R (R (R (R TVZe (R Tyyf (R TYDf (R (R (R ZYu (R TJu (R Zeu (R Zav (R (R (R ThGb TRm 49) Tqk 41) ZFl 44) 43) 12) 45) 36) (R (R (R TWDf (R (R (R Tyyf (R TMo (R (R (R TVZe (R (R (R Zsu (R Tbv Tsve 56) 20) (R (R (R (R (R (R Zau (R TZve (R (R TZed Zcr 160) TGJb 208) 56) 20) TRm 49) (R (R TqId TDf 25) ZUh 31) 12) TAo 59) TDf 25) (R (R Tev (R Tbu Tsve 20) 56) Tqk 45) 41) 43) TlMb 54) 29) ZQg 28) TSg 84) 92) 50) TqFd 76) Two 122) 90) TQuf 108) Tcp 128) 32) ZBm 47) 111) 50) 29) Tclc 96) TqFd 76) TVR 91) Two 122) TQuf 108) Tcp 128) 90) TbEf 100) 27) 50) 29) Tclc 96) TqFd 76) TVR 91) ZQg 28) TSg 84) 92) Two 122) TQuf 108) Tcp 128) 90) TbEf 100) (R TYDf Tsm 111) 107) TbEf 100) TVR 91) TqFd 76) Tclc 96) Two 122) 90) Tcp 128) TQuf 108) TORb 114) TQuf 108) Tcp 128
  have TyGf:= R Zcv (R TJu (R (R TMu (R (R (R Zpu (R (R TbJ (R (R Tlj (R Znr TYzd 208) 164) Zfj 35) 99) ZZa 4) 20) ZJl 44) Zyk 40) 56) TUl 46) 45) 48
  have TBGf:= R (R Tjv (R Txme Tqo 105) 113) TAn 116
  have TCGf:= R TJu ZCm 45
  have TNHf:= R (R (R (R (R ZZc (R ZXc (R ToIb Tjd 79) 75) 80) Zjc 74) TnJd 78) TEl 108) TTg 92
  have TaIf:= R TVZe TnNd 29
  have TkJf:= R (R TZa Txz 135) ZEm 15
  have ThKf:= R (R (R (R (R (R (R Zdv (R TJu (R ZYu (R (R (R (R (R TTZd (R (R ZZu (R Zns (R Zps (R (R (R (R Zeu (R (R TfOb (R TjRb TkJf 163) 47) TOlc 43) 12) TCEb 176) TsFb 164) TNHf 76) 214) 210) 106) Zyk 40) 190) TEke 42) TRm 49) Zmt 3) ZLt 8) 36) 45) 50) (R (R (R (R Zku (R TQt (R Zfu (R TTZd TNve 190) 36) 45) 50) (R (R (R (R TPu (R (R Zjv (R TTZd (R Zns (R Zos (R Zqs (R (R (R (R Tgvd (R TIFb (R (R TTQb ZKf 24) (R TWKb (R (R (R (R (R TuQb (R (R TPve ZXh 27) (R (R TFtb TTtd 122) Zeg 26) 91) 15) Zxh 94) Zje 22) Zee 82) TUSb 14) 30) 31) 40) 18) TSyb 160) TREb 184) TxFb 178) 216) 212) 210) 190) 50) ZLs 2) 45) Zot 3) TQde 36) Zah 28) 12) (R (R (R (R (R Ttqd (R Zns (R Zos (R Zls (R Zqs (R (R (R (R (R (R (R TIFb (R (R TBAd (R TPu (R Zjv (R (R Tgvd (R (R (R (R TkAc (R (R (R TPve (R TaIf ZUg 28) 27) Tfzd 91) ZVb 74) 10) (R (R (R (R TIFb (R TcAd (R (R (R TNl (R TPve (R (R (R TuQb TwMd 14) Tmpb 15) ZUg 28) 27) 13) Tile 91) ZSm 47) 107) 40) Zot 3) TNsb 36) ZKf 24) 44) Zje 22) Zee 82) 18) (R TPu (R Zfv Tnk 42) 45) 41) 50) 45) 42) TNsb 36) 40) (R ZVs TrGc 50) 2) TSyb 160) TCJb 173) TREb 184) TDFb 170) TxFb 178) 216) 206) 212) 210) 190) TNHf 106) TeMb 68) Two 122) ZKf 24) 76) ZKf 24) 32) TeMb 68) (R Tcrd (R (R (R (R (R (R (R (R TJu (R TPu (R Tdv (R TQt (R (R TIFb (R (R (R (R (R Zbs (R Zas (R (R (R (R TNce (R ThJb TKJb 198) 138) TXDc 22) TgJ 190) TwFb 140) 208) 210) ZJl 44) ZZa 4) ZPd 16) Zah 28) 184) Zyk 40) 12) 50) 36) 32) Tzs 2) TAt 8) TNHf 76) Tam 42) Tcm 38) Tdm 14) TUl 45) 106) 46) TeMb 68) Zeg 26) TlMb 54
  have TwKf:= R (R (R Tbu (R Zqu (R Zvu (R Zpu (R (R (R (R TTZd (R Zru (R Zps (R (R (R Zau Tlce 12) TCEb 176) TNHf 76) 214) 106) 190) TqRc 42) TRm 49) TUl 46) 32) 50) 36) 45) ThKf 20) TeMb 68
  have TDKf:= R (R (R (R (R (R Trv (R TNce ZJd 16) 15) Zbq 138) TEv 196) TNJb 200) Zxj 44) Zje 22
  have TVKf:= R (R (R (R (R TyLc (R Taob (R (R (R Zns (R Zos (R Zqs (R (R (R (R (R Tgvd (R TIFb (R TDKf TUSb 14) 40) 18) TSyb 160) TREb 184) TwFb 140) TxFb 178) 216) 212) 210) ZUi 42) ZTi 38) 190) 34) TRm 49) ZKf 24) Zah 28) ZZa 4
  have TgLf:= R (R (R (R Zns (R Zos (R (R (R (R Tgvd (R Tdn (R TIFb TDKf 40) 34) 18) TREb 184) TwFb 140) TxFb 178) 212) 210) TRm 49) Zah 28) ZZa 4
  have TnMf:= R TKAb TMve 190
  have TyMf:= R (R (R Zdv (R Zzu (R (R TcJb Zke 18) TRm 49) 26) 50) (R (R Thaf TnMf 36) ZKf 24) 32) (R TALd (R Thaf (R (R Tdv (R Tlu (R (R (R (R TIFb Zbs 184) TbTb 210) TNn 54) Zyk 40) 26) 50) TUl 45) 36) 32) 46
  have TXMf:= R (R Tbu (R Zqu (R Zvu (R Zpu (R Zmu (R (R TnHb (R (R (R TyLc (R Zos (R Zps (R Zru (R (R (R (R (R (R (R Zau (R Zsu (R (R Tovd (R TPve (R TMGd ZVb 10) 27) 74) Tile 91) 107) 76) TOlc 43) Tlce 12) Tvo 122) TCEb 176) TREb 184) ZNi 98) 106) 214) 212) 34) TqRc 42) TRm 49) 190) TUl 46) 26) 32) 50) 36) 45) TyMf 20
  have TjNf:= R (R (R (R (R (R (R TZve (R TSu (R Teu (R Thv (R Tev (R TMu (R Tgv (R (R (R (R (R (R (R TnHb (R (R TXu (R Zns (R Zps (R (R (R ZPc (R TCm (R (R (R (R Tbv TXv 107) (R Tev ZCm 45) 43) ZBm 111) Zoc 75) 47) 11) TCEb 176) TwFb 140) 214) 210) 106) TUl 46) 190) TEke 42) TRm 49) ZJl 44) ZZa 4) ZPd 16) Zah 28) 48) 32) 45) 50) 20) 36) 12) (R (R (R Zuu (R Zxv (R Zcv (R ZEu TDhe 26) 32) 50) 20) TXMf 48) (R (R (R (R (R (R (R (R (R Ziv (R Zxv (R Zcv (R (R (R Zju (R (R (R TyLc TaId 34) Tcrd 46) TNHf 106) 76) (R (R Zuu (R (R Zxv (R Tcv (R (R (R (R (R TVKf (R (R (R (R (R TgEe TvHd 29) TgLf 190) TYl 38) TZl 14) TXl 42) 46) Zeg 26) ZUt 8) ZTs 2) Zvt 3) 45) 50) Txn 114) 20) TBn 84) 12) TRm 49) 32) 50) 36) TwKf 48) TWn 23) TVn 39) TeMb 68) TBn 84) TAn 100) TlMb 54) Txn 114) 90) 56) TAn 100) TBn 84) TlMb 54) Txn 114) TVFf 112
  have TeOf:= R (R (R (R TiLb TEzd 74) TIbe 89) Tpud 97) Tnd 79
  have TiOf:= R (R TwV (R (R Tap TeOf 111) TEFe 81) 75) TJh 95
  have TePf:= R (R (R (R TKAb (R Zns (R Zps (R (R (R Tlj (R TrOb (R (R (R TfOb (R (R (R TRIb TkJf 163) Tni 33) TOAd 8) 47) TOlc 43) (R (R (R Zot (R Tlj Zyk 40) 36) (R u7 (R u1 ZRa 1) 7) 4) TCa 35) 3) 34) 35) TCEb 176) TsFb 164) 214) 210) 190) TUl 46) Zyk 40) ZZa 4
  have TjQf:= R Zxv (R ZEu TjAd 26) 50
  have TnQf:= R (R (R (R TjQf Tozd 90) ZJl 48) Zzl 108) TVFf 112
  have TsQf:= R (R TiOf Tdp 128) TRg 92
  have TTRf:= R (R (R Tcv (R Tdv (R TQt (R (R TUu TjXc 106) TqRc 42) 76) 50) 48) TVFf 112) (R (R (R (R (R (R Zku (R (R Ttqd (R Zov (R Zns (R Zps (R (R (R (R TBm (R TFm (R TkAc (R (R (R (R (R ZQd Tlb 8) (R Zpq (R (R TZa ZWp 135) ZDp 199) 200) 144) Tlb 8) TQc 14) ZEm 15) 10) 16) 47) TCEb 176) TDFb 170) ZGl 44) 214) 210) 42) 190) TjXc 106) 76) Zxt 3) (R (R (R TTZd (R (R TcJb (R Zps (R (R (R (R (R ZBu (R Zgu (R Zlv TtAb 107) 76) 90) (R (R (R Zbu Tozd 90) (R (R Zhu TEl 76) Tul 107) 108) TjXc 76) 106) TOlc 43) TCEb 176) Zke 26) 214) 18) TEke 42) 190) Tdp 128) TUl 46) 50) TUl 46) Zyk 40) Zhi 32) 45
  have TIUf:= R TjNf (R (R (R (R (R (R (R (R (R (R Teu (R Tbu (R Zqu (R Zvu (R Zuu (R (R TTZd (R (R (R (R Zos (R Zps (R Zru (R TcJb (R TyLc (R (R (R (R (R Zau (R (R Tbo (R (R TxHb Tef 23) TQe 22) 24) (R (R TFm ZNd 16) ZJl 44) 14) 12) ZTi 38) TjXc 76) TCEb 176) TREb 184) 34) 18) 106) 214) 212) TUl 46) Zyk 40) TqRc 42) 190) TRm 49) 48) 50) 36) 45) 56) ZDt 8) ZBs 2) (R TjNf (R (R (R (R (R (R (R TjNf (R TVZe (R (R (R (R (R (R (R TSu (R TPu (R (R Ziv (R Zjv (R (R TTZd (R TyLc (R Zns (R Zls (R (R (R (R (R (R Tgvd (R ZAu (R (R (R (R Tozd (R (R (R Zfu (R (R Zfv (R (R Zgv (R (R ZJu TzLd 27) TsQf 91) 43) Tul 107) 106) (R TkAc (R (R TQId Zac 14) ZXb 9) 10) 42) 12) (R (R Ziv (R (R (R (R (R (R (R Zfv (R Zgv (R (R (R (R TcSb TLxd 13) ZCm 47) ZRi 33) ZVi 38) 43) 42) TtAb 107) TjXc 106) Tdp 128) Zot 3) ZLs 2) ZNt 8) 48) TVFf 112) 76) Zzl 44) 108) Zje 22) Zge 17) TTtd 122) 90) 18) TKRb 26) TCJb 173) Tkhb 171) TDFb 170) TxFb 178) 206) 210) 34) 190) TUl 46) 50) 48) ZNt 8) 45) 56) Zot 3) (R TjNf (R TVZe (R (R (R (R (R (R TZve (R (R (R (R Zju (R (R (R (R Znv (R (R TlHd (R (R ZVr (R (R (R (R Tzk (R TTo (R (R (R Tzeb TTtd 122) Tlh 26) Zzl 108) 30) 44) Zos 190) ThF 170) TMv 212) 214) Tyce 41) 178) TaId 34) 42) Tcrd 46) TVg 92) TjXc 106) 76) TTRf 48) TWn 23) TVn 39) 56) (R TVZe (R (R (R (R (R (R (R (R TVZe (R (R Thv (R Tev (R Tgv (R (R (R TXu (R (R (R (R Tgv (R (R TXu (R (R (R (R (R TVZe (R (R (R (R u55 Zpo 55) u51 51) u63 63) (R ZZr (R (R (R TZa ZXp 135) ZEp 201) (R (R (R (R Tgvd (R (R TTo (R (R (R TOa (R ZRp ZEp 201) 134) Tnh 14) Zje 22) 30) TJsb 38) 18) Zls 190) ZRr 178) (R TVZe (R (R (R Tgv (R (R (R (R (R TNl (R TOl (R (R (R Tbv (R (R (R Tou Tozd 90) Tul 108) (R (R (R Zwh u61 61) Tlh 30) TAf 25) 26) 107) TKn 21) Tqk 43) 37) 41) TCJb 173) TRC 157) TUl 46) ZEm 47) 48) TVFf 112) Zcd 13) 29) 206) 15) 202) 183) 29) Tht 3) TFs 2) TGt 8) TUl 46) 106) TEke 42) 48) TVFf 112) (R (R (R (R Tou (R TFAd (R TEAd (R ZRr TRC 206) 157) 178) 26) (R (R (R Tgv (R (R TVZe (R (R Tozd (R (R (R Tbv (R (R (R (R Txu TiOf 91) ThGb 27) Tqk 41) ZCm 47) 43) Tul 107) TRg 92) 108) Tdp 128) 29) ZIc 76) 48) TVFf 112) Tvo 122) 90) Tjf 31) (R u53 Zdf 53) 21) 23) (R (R (R (R (R (R Tlj (R Znr (R (R (R (R TTo (R TLn (R TOl Zsh 13) 21) 30) (R ZXr ZHp 207) 181) TEJb 173) TgJ 190) 208) 164) TTj 35) Twj 37) ZDm 47) Ztk 40) TUl 46) 39) 106) ZJl 44) TEke 42) 48) 45) 50) TVFf 112) 29) ZZa 4) (R (R (R (R (R (R (R (R Tcv (R Tdv (R (R (R TUu (R (R (R TEFb (R TyLc Tfo 49) 41) Tcrd 46) ZUi 34) 42) (R (R Tlu (R (R TYu (R Tlu TvP 90) 107) (R (R (R Tuu (R (R (R (R (R (R (R Tanf (R ThGb (R TOHb ZTh 95) 47) 31) (R (R (R (R (R (R (R (R (R TXob (R (R TQo TPn 54) Tcm 46) 38) TdRb 14) TZQb 22) (R (R TyXb TDQb 155) Teyd 31) 190) TzHb 196) (R (R Tcob Trk 33) Tsk 9) 194) Tsk 9) Trk 33) TDf 25) 41) (R (R (R (R (R (R ZDg (R ZSq (R (R ZZd Zqq 145) ZJp 211) 212) 155) TMe 21) Zge 18) Zwe 19) TRm 49) TDf 25) 17) TAo 59) TDf 25) ZWg 28) TOLd 11) 27) TsQf 91) Zfl 107) 43) 90) TTtd 122) 106) TjAd 26) 50) 48) Tbt 3) Tzs 2) TAt 8) (R (R TVZe (R (R TVZe (R (R (R (R (R (R Zxv (R (R (R (R TVZe (R (R Tap (R (R (R (R (R ZNu (R (R (R (R Zrv (R Tanf Tqk 41) 43) (R TOZd (R TXo (R (R (R TXo (R (R (R Tgl (R TQld TZi 103) 99) Tno 113) TlO 105) 125) (R (R TKyd (R TuIb Tla 73) 81) TZi 99) 75) Tno 113) 125) 103) 107) TDf 25) ZWg 28) 27) TLh 79) TKh 87) TJh 91) ZTh 31) 95) Tdp 128) 29) ZIc 76) TVFf 112) (R (R (R ZEu (R Tozd (R (R Zrv (R (R TMae (R (R Znv (R (R TCGc (R (R (R Tdob (R (R (R (R TiLb TRg 92) Two 122) ZVb 74) Tpo 89) 10) Tyce 41) TYpd 81) 125) TaId 34) 42) Zql 99) 87) Tul 106) 107) (R (R (R (R (R (R (R (R ZNu (R TwV (R TeOf TEFe 81) 75) 91) ThGb 27) Tqk 41) Zfl 107) TVFf 112) ZIc 76) ZBm 47) TRg 92) 43) 108) 90) TTtd 122) TjAd 26) 111) 50) TePf 48) TBn 84) Txn 114) TVFf 112) Tdp 128) 29) TnQf 44) 29) Txn 114) 45) TnQf 44) TWn 23) TVn 39) 56) ZIc 76) TBn 84) Txn 114) TVFf 112) Tdp 128) 29) 12) TAn 100) TlMb 54) Txn 114) TVFf 112) 29) 96) 36) TAn 100) TBn 84) Txn 114) TVFf 112) 29) 96) (R (R (R (R Tdv (R Zjv (R Thv (R (R (R Zxv (R Tbce (R (R (R TnHb (R (R (R (R (R Zns (R TXo (R (R (R (R (R (R Zku (R Zsv ThOb 107) 76) TjRb 12) Zlr 163) Tjo 122) TsFb 164) TUdb 204) 125) 210) ZCm 43) ZEm 15) ZBm 111) Zyk 40) 190) TWn 23) TVn 39) 47) 48) Zxt 3) ZWt 8) 56) 36) 45) TIn 37) TRm 50) Tfo 41) 49) TAn 100) TlMb 54) Txn 114) TVFf 112) Tdp 128) 96) 20) TVFf 112) TAn 100) TBn 84) TlMb 54) Txn 114) Zhi 32) 96
  have TRUf:= R (R TDue TAo 59) TRm 49
  have TAVf:= R TZve (R (R Tgv (R (R Tev (R (R (R TFu (R Txu (R TMu (R (R (R (R Tjrd (R Zcr (R (R (R TTo (R Tch (R u55 (R u53 ZYn 53) 55) 21) 54) (R ZXq ZHp 207) 157) TgJ 190) 208) 160) Tih 30) TJzd 31) TDf 25) 32) 27) 29) TPbe 96) TUl 46) 45) TIUf 116) 48) TVFf 112) 12
  have TGWf:= R Tev (R (R Tgv (R (R (R TZve (R (R TMu (R (R TAVf (R TYFd (R (R (R Tbv (R (R (R TCm (R ZMr (R (R (R TMl (R (R TFu TDLd 29) TFn 54) 37) TEJb 173) TgJ 190) 208) 176) Tqk 41) ZCm 47) 43) (R (R TAVf (R TYFd (R (R (R (R TZve (R (R Tgv (R (R TMu (R (R (R Tev (R (R (R (R TXu (R TSu (R (R TUzd (R Zns (R Zps (R (R (R Tzk (R TBk (R (R Tsce Zkm 46) (R TFm (R (R (R TQyd (R (R (R Teu (R (R (R (R ZPc (R TAe (R (R Tvg Zve 83) Zoc 75) 19) 11) TeY 148) TwFb 140) Zah 28) 20) Zee 18) (R (R (R TQyd Zdh 92) Zre 82) Tyo 122) 84) 82) ZVb 74) Zyj 4) 40) 114) 10) 34) TCEb 176) TDFb 170) 214) 210) 190) Tnk 41) 36) 42) Tyl 100) TPI 106) TUl 46) 45) Two 122) ZPd 16) 32) TPbe 96) 48) TVFf 112) 12) TNg 92) TGf 89) Zzl 44) 108) 91) TIUf 116) 107) Zzl 44) 108) 91) ZPd 16) 32) TPbe 96) 12) TUl 46) TIUf 116) 48) TVFf 112) 45
  have TJWf:= R (R (R TaDd (R TYo Tjo 125) 122) TJh 95) Tdp 128
  have TcXf:= R Tev (R (R Tgv (R (R TZve (R (R Tbv (R TKve (R (R (R (R TVZe (R (R (R Txu (R TzLd (R ThGb (R ZCr (R (R TTo TgJ 190) (R u55 (R u53 ZWn 53) 55) 54) 208) 49) 171) 27) TJWf 91) (R Tou (R TFu Tlh 29) 26) 30) 29) Tqk 41) ZCm 47) ZEl 44) 96) 43) Tzue 76) 12) TUl 46) 48) TVFf 112) 45
  have TMXf:= R (R TZve (R (R Tev (R Tgv (R (R (R Tou (R TcXf (R (R (R (R TcXf (R Tou (R (R TZve (R (R Txu (R (R (R Txu (R TMu (R Tyve ZVg 28) 32) 27) (R (R Tgv (R Tev (R TZve (R (R TVZe (R (R TXu (R Thqd ZHl 44) 42) TYH 106) 29) Tdp 128) 12) 45) 48) TVFf 112) 96) ZTg 28) 27) Tzue 76) 12) TVFf 112) 26) 107) TGWf 90) TIUf 116) (R (R TMu (R TVnb (R Zns (R (R (R TXu (R TPI (R (R Tou TNg 90) (R TZve (R TVZe (R (R TMu (R (R Tgv (R (R TXu (R (R (R (R (R (R (R (R Tev (R TKve (R Tyve (R TzD (R (R Tywd (R (R Zns (R Zps (R Zqs (R TYDc (R TwEd (R (R (R Teu (R (R Teu (R Thv (R TFu (R Tou (R TTt (R (R TYDc ZZg 28) Zke 18) 12) 26) 29) 50) 20) (R (R (R (R (R (R (R (R (R (R TWKb (R (R Zcl (R (R TSu (R (R (R TRZd (R Tkj (R TOQb (R TASb Zvk 38) 47) 35) 40) ZJl 44) ZNi 34) 36) ZNe 4) 98) TNQb 100) 24) ZZb 14) ZVb 74) Zie 22) Zee 82) TSyb 160) TCEb 176) TsFb 164) Tul 108) Ttk 105) 114) 20) (R TTtd (R (R ZZu Tvnd 32) Tvo 106) 26) 122) ZVh 23) 10) 18) 216) 214) 210) TPg 84) 31) TUl 46) 190) 91) 107) 45) ZQg 28) Tzue 76) TFs 2) TGt 8) Zeg 90) Tqh 30) ZPd 16) 106) (R Tiuc ZYg 28) 42) 48) TVFf 112) 32) TAf 25) 29) 12) 26) 92) 106) (R (R (R Tiuc (R TdOb Tho 41) 25) Tam 46) ZYg 28) 42) TDFb 170) 210) 190) 32) TJWf 96) 91) 107) 26) TGWf 90) TUl 46) 48) 45) TVFf 112) 12) TIUf 116
  have TqZf:= R (R (R (R (R (R (R TMXf (R (R (R Zcv (R Zpu (R (R TyMf (R (R (R TbJ (R Ttn (R (R TmMd (R (R (R (R (R TORb (R TtQb (R (R Tdl (R (R TMae (R (R TfFb (R (R Tto TWm 113) (R TmMd (R (R (R ZVc (R ToIb (R (R Zbl TZc 110) TXc 74) 78) 80) (R Tlae TAb 73) 74) Toe 81) 106) 89) 83) TUo 125) 87) Twm 79) 111) TWm 113) 92) 128) TAl 108) TVFf 112) (R (R (R TbGc Zzc 73) (R TCvd Toe 87) 81) ZAc 79) 75) Ttk 105) 106) TZi 103) 83) 99) TWm 113) Tuo 122) 114) TOn 54) 20) 48) (R (R (R (R (R TMXf (R (R (R ZNu (R Zuu (R TaIf ZKf 24) 20) 27) (R TMXf (R (R (R (R (R (R (R (R (R TVZe (R (R (R (R (R (R (R Tbu (R Zqu (R Znu (R Zmu (R (R (R TYMc (R (R (R (R (R TiBb (R Tch TSRb 157) 190) Tczd 30) TAf 25) Zeg 90) (R (R (R (R TKZc Tixd 190) Tlh 30) TAf 25) (R TZZe (R TnNd (R Zos (R Zls (R (R (R (R (R (R TJMc (R (R (R (R (R (R TDEb (R (R Tch Tgf 21) Teyd 31) 23) TzHb 196) TMJb 198) TDf 25) (R (R (R ZWj Ztr 166) ZJp 211) ZOi 34) 33) TRC 157) 38) Zbd 14) Zdd 9) Ted 15) TMe 17) TKn 37) 206) 212) 24) 16) 13) 21) 190) Zyk 40) TUl 46) 26) 27) 36) 45) Zet 3) ZDt 8) ZBs 2) (R (R (R (R TTh (R (R (R ZEu (R Tou (R ZAu TNsb 36) 56) 48) ZKf 24) (R Zer TREb 212) 184) 160) (R TlQb (R (R Zcr (R TXdb TgJ 190) 208) Tlh 30) 160) 26) ZKf 24) TOn 54) 20) (R TVZe (R (R Znu (R (R Tpu (R Zxu TKZc 26) 29) (R ZJu TNve 36) 190) 20) ZUh 27) 29) 31) TWzd 30) 29) ZQg 28) TVn 39) Tile 91) TBGf 100) TWg 84) TTg 90) TVFf 112) TOn 54) 56) 48) TOn 54) 56) ZQg 28) Tile 91) TWg 84) TVFf 112) 32) TVFf 112) 56) TQKb 97) TIUf 116) TTg 90) TeMb 68) TWg 84) TBGf 100
  have TCZf:= R ZYu TyGf 36
  have TEZf:= R TCZf (R (R (R TDLd (R Zns (R Zps (R Zqs (R (R (R (R Tove TExe 36) TSyb 160) TCEb 176) TeY 148) 216) 214) 210) 190) Tih 30) TOn 54) 32
  have Tqag:= R Zju (R (R Zeu (R (R (R Zfu (R Zcu (R Zau (R (R (R (R ZAg (R (R ZSq (R (R (R (R TNsb (R (R (R Trv (R (R (R (R TEv (R TTh Zzh 30) 22) TJMc 24) (R (R TWh Tmb 24) Tlb 16) 8) (R TWh (R TTh (R u6 Zjd 6) 30) 16) 14) 196) TPn 38) Tmpb 15) 54) Zdr 160) TREb 184) TjAb 210) 212) ZUh 31) 155) ZKf 24) TDf 25) (R Zeu (R Zcu ZUh 27) 32) 31) 20) 27) 36) Zct 3) Zzs 2) 32) ZBt 8) 48
  have Tncg:= R (R (R (R (R (R TYH (R (R (R TYH (R (R (R (R Tsn (R Ttn (R (R TXv (R (R (R TMae (R (R Tto Ttk 105) (R (R (R Zph TIbe 90) Tme 84) ToDd 91) 89) 87) Twm 79) TUo 125) 111) (R (R (R TVZe (R Ttn (R (R (R (R (R TMXf (R (R (R (R (R (R (R (R (R (R (R (R TVZe (R (R Ttn (R (R (R TMXf (R TJIb (R Zcl (R (R (R Thm (R TmIb (R (R ZBn (R (R (R (R Zeu (R Zcu (R Zau (R TvId TOn 54) 20) 27) 32) TEZf 12) ZVe 84) Zee 18) 82) TsEd 118) 114) 78) TLj 102) Zjm 46) 98) 110) 56) TqZf 76) TVFf 112) 83) ToQb 100) 29) TQKb 97) TIUf 116) Ttk 105) Tul 108) Tvo 122) (R TEzd (R (R Zph (R Tqag (R (R Zcv (R Zpu (R ThKf TCZf 114) 20) 48) (R (R Tbu (R Zqu (R Zuu (R Znu (R (R (R (R (R (R Tlce (R TUh (R ZQr TSyb 216) 160) 176) ZVg 28) ZPd 16) ZUh 31) TUl 46) Tih 30) 27) 48) 36) 45) (R (R (R Tuu (R (R ZNu (R ZJu (R TQde TUl 46) 36) 48) TZxd 54) 45) (R (R (R (R ZAg (R TAMb TLN 160) 155) TDf 25) ZUh 31) ZKf 24) 27) ZKf 24) 20) 32) 12) 90) Tke 84) 81) 74) ZHg 91) Zoc 11) ZQg 28) TWn 23) TVn 39) 56) TqZf 76) TVFf 112) ToQb 100) Zve 19) 83) 29) TQKb 97) TIUf 116) 75) 83) 99) TQKb 97) TqZf 76) Tvo 122) 128) TIUf 116) (R (R (R (R (R Tvn (R (R (R (R (R (R TJIb (R Zcl (R TEHc TLj 102) 98) 110) Tvo 122) Tul 108) Ttk 105) (R (R (R (R TXv (R (R (R TVZe (R (R (R Tybe (R Trzd TFAc 160) 190) TtDd 26) TlMb 54) 29) (R (R TxDd (R (R (R (R (R (R (R (R Txg (R (R Txg (R (R (R TbGc (R Twn TYi 99) 97) Tswd 113) Ttud 73) 75) (R TYpd Ztl 99) 81) 75) Tqe 83) (R (R (R Twn TZwd 99) TJf 81) Tro 113) 89) Tqe 83) (R (R TBvd (R Ttud Tqe 83) 87) TKf 89) 73) Tvm 103) Twm 79) TMh 95) 87) Ztg 27) 91) TWo 95) 111) Tpxe 90) TEzd 75) ZVb 10) 74) TVi 100) 99) (R (R (R (R (R (R (R (R Tcl (R (R TMae (R TJIb (R Zcl (R (R (R (R TmIb Tiae 100) Tzvd 68) TLj 102) Tme 84) 98) 110) 87) (R (R Tel (R TYFc Tyb 73) 75) TDce 105) 74) 111) Trn 99) TVFf 112) Tvo 122) Tul 108) Ttk 105) TWm 114) TZm 81) 83) TZm 81) TWm 114) Tro 89) 113) 128) TQKb 97) TIUf 116) ZQg 28) TqZf 76) TVFf 112
  have Tndg:= R (R (R (R (R TMXf (R (R (R (R (R (R (R (R (R (R (R (R TMXf (R (R (R (R TlHd TwKf 48) TiAe 100) TWn 23) TVn 39) 56) TqZf 76) TVFf 112) Tncg 106) Two 122) TSg 84) TSnb 178) TlMb 54) (R (R (R (R (R (R (R (R TbJ (R Trqd (R (R (R (R Tto (R (R TXFc TIf 73) THf 81) 89) Tyo 122) TWm 113) (R Ttn (R (R TQae (R (R (R (R Ttn (R (R TVZe (R (R (R (R (R (R Tap (R (R (R Tdl (R Tqag Zoc 11) 75) TEZf 12) TIo 108) 128) ZQg 28) TVFf 112) TNg 91) TSg 84) TXPb 100) 29) Zve 19) 83) TWm 113) (R (R TKo Zql 108) TUo 128) 111) Tmf 95) 87) Zee 18) 83) 125) 82) 99) TWm 113) TQKb 97) Tcrd 46) TVFf 112) Two 122) TNg 91) TSg 84) 114) TIUf 116) TWn 23) TVn 39) 56) TqZf 76) Tcrd 46) Tncg 106) TVFf 112
  have Todg:= R TSnb Tcrd 46
  have THdg:= R (R Zgu (R ZZu (R (R (R (R TFm (R TTo TGAb 190) 176) Tqh 30) ZPd 16) TBAd 40) 32) 12) TXve 44
  have TKdg:= R TlHd (R THdg (R (R (R (R Tzk (R Zku (R Zgu (R Zfu ZUi 36) 42) 50) 34) TdOb 12) TWEd 44) Tyce 41) 42) 48
  have Txeg:= R TMXf (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R TMXf (R (R (R (R (R (R (R (R (R (R TMXf (R (R (R TtHd (R TXMf (R (R (R TLPb Teae 111) Tyl 108) TVi 99) 100) 48) Tzvd 68) TIUf 116) 56) Todg 178) TlMb 54) Tndg 90) Tncg 106) TVFf 112) TqZf 76) (R (R Tyfe (R TKdg TAFb 170) 26) (R TLPb (R (R (R (R TOZd (R (R Tvn Tme 83) TCn 116) 87) TVi 99) Twm 79) Tvm 103) 111) 100) 84) Todg 178) TlMb 54) 56) TqZf 76) Tcrd 46) Tncg 106) TVFf 112) Tndg 90) (R (R Ttn TmMd 83) TWm 113) 114) Tndg 90) TIUf 116) Tncg 106) (R (R (R TDce (R Ttn (R (R (R (R TEge (R (R (R (R TWLd TAFb 170) TwKf 48) TlMb 54) Trqd 114) 90) TId 82) Tke 84) ToQb 100) 83) 81) ZDk 41) Tqo 113) 105) Tcrd 46) Tncg 106) TVFf 112) TqZf 76) TVn 39) TWn 23) TIUf 116) 56
  have TBeg:= R (R (R Tsn (R TNo Zol 108) 99) Tlo 122) Tqo 113
  have Tkfg:= R TlHd (R (R (R TUqc TLzd 30) TtDd 29) (R THdg (R (R TQt (R TUu Zbc 42) 12) Twfe 45) 42) 10) 48
  have TKgg:= R (R (R (R TNo (R TTtd (R (R (R Tsn (R (R Ttn (R (R (R TMXf (R (R (R Tsn (R (R Tdl (R Tbp (R TKsd Tmd 79) 95) 75) TZi 103) 99) (R (R TMae (R (R (R (R (R (R (R (R (R (R TGee (R TlHd (R THdg Twfe 42) 48) 45) TAFb 170) Todg 178) TlMb 54) Tcrd 46) (R ZYc (R ZXc (R TwTb TXc 78) 74) 80) 76) TeMb 68) Tme 84) ToDd 91) (R Tsn Ztl 99) 75) 87) Twm 79) 111) TVFf 112) 56) TPI 106) TBeg 105) 83) ToQb 100) 99) Tjo 125) Two 90) 26) 122) (R (R (R Tsn (R (R (R (R (R Tsn (R (R (R (R (R (R (R (R (R TMXf (R (R (R Tto (R (R TLo (R TMXf (R (R (R (R TVZe (R TOge (R (R (R (R (R Tkfg Tdje 28) TAf 25) TAFb 170) Todg 178) Tug 91) 26) 29) Tcrd 46) TlMb 54) TVo 95) 56) 128) TIUf 116) 125) (R (R (R (R (R (R (R (R TOge Tkfg 26) Tdje 28) TAFb 170) Todg 178) Tqxe 91) ZQf 25) Tcrd 46) TlMb 54) 89) (R (R (R TLo (R Tsn (R (R (R (R (R (R (R (R Ttn (R (R (R (R (R Tto Two 122) (R (R (R Tvee (R (R (R (R (R (R (R (R (R (R (R (R (R TXFc TBvd 73) TZi 103) TYi 97) (R (R (R ZZu TzId 32) (R TBk Tyce 41) 42) Tme 84) 87) TAFb 170) ZHd 79) Tug 91) TlMb 54) Tcrd 46) TVo 95) (R ZVd Tpb 72) 80) (R Tlae Zhc 73) 78) ZVb 10) 74) (R (R Zpg (R Zqg (R (R (R Txvd (R u70 Zod 70) 78) TXe 86) TEyd 102) 82) 94) (R (R TBIb (R u70 Znd 70) 78) (R u65 ZRb 65) 73) 74) 77) (R (R TVFc TId 82) Tla 73) 81) 125) TIbe 89) TPI 106) TBeg 105) 83) Zzl 44) Twl 112) TAl 76) TmDd 111) TQKb 97) ToQb 100) Zrl 75) 99) 128) TIUf 116) Txeg 92) 90) 56) TQKb 97) TPI 106) TBeg 105) Txeg 92) ToQb 100) Twl 112) TAl 76) Zrl 75) 99) TIUf 116) (R (R TXo TCo 128) Tjo 125) 122) TmDd 111) TQKb 97) 99) TIUf 116) ToQb 100) 108) TIUf 116) Txeg 92
  have TLig:= R (R (R (R (R (R (R (R TKgg (R (R TNo (R (R (R (R (R (R (R (R TKgg (R (R (R TNo (R (R (R (R TMXf (R (R (R (R Tyfe Todg 178) TlMb 54) (R (R TlHd (R (R (R (R (R Zgu (R ZZu (R Zov (R Zfv (R (R Tlce ZMr 176) (R (R TBNc TgJ 190) TbP 178) 208) 36) 50) 32) 12) (R (R (R (R (R TTHd TWm 114) (R (R TBk (R TQo (R (R Zps (R Zqg (R (R (R (R Zjv Tgvd 50) (R (R Zku Tlce 12) TjQe 50) 36) Zee 18) TCEb 176) 82) 214) ZVb 74) 190) 10) Tyce 41) 32) Tko 122) Tro 89) TAFb 170) 42) Tko 122) Tro 89) Tcrd 46) 48) Zzl 44) 90) (R (R (R (R TKdg Todg 178) TAFb 170) Tcrd 46) TlMb 54) 26) 56) TlMb 54) Tyl 100) Twl 112) 108) TdDd 76) Tko 122) 113) TPI 106) Txeg 92) TIUf 116) TSnb 178) TlMb 54) Tcrd 46) Twl 112) 108) Tko 122) 113) TPI 106) Txeg 92) TIUf 116) (R (R TtQb (R (R TVZe (R (R (R (R Ttn (R Trqd (R (R (R (R (R (R TMXf (R TUzd (R Zns (R (R (R (R TJu (R Zcv (R ZYu (R Zeu (R TCZf (R (R ZZu (R (R (R Zzu (R (R Zdv TEde 114) TnGb 50) 90) Zkm 46) ToTb 26) 42) TBn 116) 84) 12) 36) 48) 45) Tyvd 68) (R (R (R TdGd (R (R (R Zqs (R (R Zos (R (R (R TAxe (R (R (R (R Tove (R Zju (R Zau TsNb 20) 48) 36) TEZf 12) Tevd 84) Tih 30) 90) TWm 113) TREb 184) 212) TSyb 160) 216) (R (R (R (R (R (R Tug (R (R TOZd (R (R (R Tbp (R Ttg Tpo 89) 125) Tqe 83) TMh 95) 87) ZEc 79) 75) TGf 89) (R TMld TNh 79) 95) (R (R (R (R (R TAwd TBwe 105) Thb 79) (R (R Tlae (R TbJ Zoj 99) 97) ZDc 73) 75) TZBd 81) (R (R (R (R TSNb Zeh 92) (R (R (R (R (R Tvg Zeh 92) ZBc 75) TGf 89) (R (R (R TAwd TJxd 111) TMh 87) TNh 79) 83) ZBc 75) 95) TBwe 105) TGf 89) 76) 103) (R TJxd Tnwd 87) 111) TGf 89) 91) TIbe 89) 90) (R (R TAxe TEde 90) TbId 91) 84) TOn 54) 32) TDFb 170) 210) 190) 56) Tyvd 68) TXPb 100) TdDd 76) Zee 18) TId 81) 82) 83) TWm 113) Tcrd 46) TPI 106) 29) Twl 112) 108) Tuo 122) 114) Txeg 92) TQKb 97) TIUf 116
  have TTig:= R TYH Tdp 128
  have Tjjg:= R TjQf TePf 48
  have TIjg:= R (R TLig (R (R (R TLig (R (R (R (R (R TLig (R (R (R TiE (R TOo (R (R (R Tsn (R TXo TmDd 111) 99) Tjo 125) Tko 113) 108) 122) Tdp 128) TQKb 97) 96) TIUf 116) (R (R (R TNo TgHb 122) Tyl 108) TVi 99) 100) TIUf 116) (R (R (R (R (R (R (R (R (R TMXf (R (R TGee (R TVZe (R Takf (R TAjf (R (R (R (R Zku (R Zbu TwLb 26) 50) Tjjg 12) TVn 39) TWn 23) 36) 20) 29) 45) TXve 44) 56) ZQg 28) TRg 90) TUg 84) (R (R TLig (R (R (R TLig (R (R Ttn (R (R TiE (R TmMd TRg 90) 92) Tuo 122) 83) TWm 113) 96) TIUf 116) TTig 106) 96) TIUf 116) 114) TnUe 100) TOg 91) TIUf 116) TVg 76) 92) 96) TVFf 112) TTig 106) 96) TIUf 116
  have Tnkg:= R (R (R (R (R TSu (R TPu (R Zqu (R Zjv (R Zgv (R (R ZJu (R ZAu (R TRUf Tqk 41) 26) 27) (R Zjv TNn 50) 54) 43) 50) 20) 45) 56) TJWf 91) TPbe 90) TIUf 116) TIjg 107
  have Tokg:= R Tvaf TAo 59
  have Tpkg:= R Tokg ZCm 47
  have TOkg:= R THue TVg 92
  have Tmlg:= R (R (R (R (R (R ZDg (R Zml TZzb 171) 155) ZTg 28) Zsc 11) TAo 59) Tzf 25) ZCm 47
  have Thng:= R TYo (R TXo TCtd 111) 95
  have Tlng:= R (R (R TiE (R Thng (R TNJ Tjo 122) 125) 122) Tdp 128) TUg 92
  have Tmng:= R Thng Tjo 125
  have Trng:= R (R (R (R (R (R TLo (R TKo (R Zam TVg 76) 108) 92) Tmng 122) Tdp 128) (R (R (R (R (R (R (R TMXf (R (R Tnkg (R TMXf (R (R Zju (R Zku (R Zau (R (R (R (R TTRf TNn 54) TRm 49) TVn 39) TWn 23) 20) 50) 48) (R Tnkg (R (R TMXf (R (R (R Zuu (R Zvu (R Zsu (R (R (R (R Tbu (R (R Znu Tpkg 27) Tzzd 25) 45) TJWf 91) TPbe 90) TNn 54) 43) 50) 48) (R (R (R (R (R (R (R (R TVZe (R TKo (R ZCu (R (R Tlu (R ZEu (R Zxu (R (R (R ThGb Tqk 41) Zzl 44) TKMb 47) 27) 48) 45) Tree 49) 43) 108) 29) TJWf 91) TPbe 90) Tdp 128) (R TMXf (R (R (R Zxv (R (R (R (R Tdv (R TVZe Tjjg 29) 45) TVn 39) TWn 23) ZJl 44) 48) (R TMXf (R (R TVZe TwLb 29) ZZg 28) 56) 50) Zeg 90) 56) 26) TIUf 116) TIjg 107) Tvo 122) 20) TIUf 116) 56) TIjg 107) 36) 12) 56) 36) (R (R TbJ (R Ttn (R (R (R (R (R TiE Tvo 122) TIUf 116) (R (R (R (R TuOb (R TMyd (R (R Tap (R (R (R Zrv (R ZNu (R Zju (R Ziv (R Zuu (R Tcv (R (R (R TbJb (R (R (R ZGr (R ZEg TnFb 155) 216) ZWg 28) Zsc 11) 171) TAo 59) Tqk 41) 45) 20) 36) 12) 27) 43) (R (R (R (R Ttn (R TbJ (R (R TuOb (R TMyd (R (R (R ZBn (R (R (R (R (R Zhu (R TMOb (R TQt Tpkg 45) 27) 43) (R (R TORb (R (R (R (R (R (R Ttn (R (R TbJ (R (R (R (R Zgv (R (R TPu TDl 100) (R (R ZYu (R ZJu TOg 91) 96) (R ZAu Tmlg 26) 27) 45) 43) (R (R TORb (R (R (R TVZe (R (R Ttn (R (R TbJ (R (R (R (R (R (R Zsu (R ZCu (R (R Tlj (R Znr (R Zrr (R (R (R TBe (R TKZc TYn 54) 24) TgY 148) TgJ 190) 216) 208) 164) ZZa 4) 26) 20) (R (R Ttn (R (R (R (R Znu (R Zmu (R Tbu Tmlg 45) 26) 27) (R (R (R Ttn (R (R (R (R Tlj (R Znr (R Zrr (R (R (R TAe (R TBe (R (R (R Tynb (R TMyd (R (R Tap (R (R (R Tlu (R Zbu (R Zxu (R TzLd (R TyXb TZzb 155) 171) 27) 12) 45) TKZc 26) ZTh 31) 95) TYj 111) 103) 98) TYn 54) Zee 82) 24) 18) TgY 148) TgJ 190) 216) 208) 164) ZZa 4) Zfj 35) Zve 19) 83) TWm 113) Zyk 40) 20) Zfj 35) Zve 19) 83) TWm 113) 43) Zyk 40) Tvo 122) TOkg 76) Zfj 35) 99) Zve 19) 83) TWm 113) 29) Tzzd 25) Zzl 44) 108) Tdp 128) 36) Zhi 32) Zfj 35) 99) Zve 19) 83) TWm 113) ZQg 28) TOg 91) TRg 90) Zzl 44) 108) Tdp 128) 12) TOkg 76) Tzzd 25) Zeo 54) 118) TQae 82) Tib 87) 103) 98) TRg 90) 99) 83) TOg 91) TWm 113) Tvo 122) 48) ZTh 31) 95) TYj 111) 103) 98) Tdp 128) TRg 90) TOg 91) 92) Zve 19) Zfj 35) 83) 99) TWm 113) 114) 56) TIjg 107) Tvo 122) TOkg 76) TIUf 116) TyGc 84) Tvo 122) 106) TIjg 107) TIUf 116
  have Tzng:= R TOAc (R TSld (R (R (R TEnb (R (R Ttg (R TLAc TVe 86) 95) Tro 89) 88) TPg 92) Tne 83) 113) 82
  have TAng:= R THue TQg 92
  have TDng:= R Ttn (R (R (R Tlj (R TEzb (R ZBq ToA 214) 148) 164) Zve 19) Zfj 35) 83
  have TFng:= R (R TbJ TDng 99) TWm 113
  have TGng:= R Tsn TDng 99
  have TFrg:= R (R (R Zav (R ZYu (R (R TiFb (R ZMr TBEb 208) 176) TCGf 47) 36) 43) (R (R (R (R (R (R Zfv (R Zgv (R Zqu (R TPu (R (R (R TxLc (R (R (R Tjmc (R (R TQo TURb 190) (R Zns (R Zls (R Zps (R (R (R (R (R (R (R Tgzb (R TNl (R (R (R (R (R (R TPIb Zhr 162) TQId 50) TQHb 194) Tub 9) (R (R TCm ZLd 16) Zkm 46) 15) TjGc 14) 13) 10) TCEb 176) TCJb 173) TDFb 170) TxFb 178) Tvj 38) Txj 33) 214) 206) 210) 37) 190) TOn 54) ZCm 47) 34) TVn 39) TWn 23) 45) 20) 43) 42) ZNt 8) Zot 3) (R (R (R Zru (R Zsu (R Tbu (R Tjmc (R TOlc TGAb 176) 190) 45) 43) 42) (R (R TnMf TOn 54) ZKf 24) 20) Tcrd 46) 36) TcAd 44) Tcrd 46) 32) Tcrd 46
  have Tksg:= R (R (R (R (R (R (R (R TMXf (R (R (R Zcv (R Ziv (R Znv (R Zuu (R (R TKAb (R TxLc (R (R Zns (R Zos (R (R TaId (R (R (R (R (R TIFb (R ZDn (R Ttn (R (R (R Tze Zve 19) Zee 18) Zyj 4) 83) 82) 40) TWm 113) Tuo 122) TREb 184) TeY 148) 114) ZNi 98) 212) 210) ZKf 24) 34) 190) TOn 54) 20) 42) 36) 32) TFrg 48) Tcrd 46) 56) TRLd 41) TcAd 44) (R (R (R TLqc TlLd 122) TPg 92) (R TSld (R (R Tzng (R Zam (R (R (R Tvg TPg 92) ZTc 75) Tro 89) 76) 68) Tne 83) 113) 108) 84) (R (R (R TMXf (R (R (R (R (R (R Ziv (R ZYu (R (R (R (R Zfu (R Zgv (R Zqu (R TPu (R (R (R (R (R (R (R (R (R (R TCm (R ZMr (R ZQr (R (R (R (R TTo (R TNl (R TMl (R TTQb (R (R (R Tcfe (R u7 Zzd 7) 15) Trh 22) TUSb 14) 31) 37) 13) 30) TSyb 160) TEJb 173) TgJ 190) 216) 208) 176) TUl 46) TOn 54) Tqk 41) ZCm 47) Zah 28) ZKf 24) ZPd 16) ZEl 44) TWn 23) 45) 20) 43) 12) ZNt 8) ZLs 2) Zot 3) 32) 48) (R (R (R (R (R (R (R (R TMXf (R (R Zrv (R Zcv (R Zju (R Zuu (R (R (R (R (R (R (R Zju (R Zuu (R (R (R TIFb (R (R TGng (R Zbs (R (R (R (R TtHd (R TADd TGEe 74) 90) TxFb 178) Tqo 105) Tno 125) 210) 113) TFng 114) 184) ZZa 4) Zah 28) 20) 12) TAng 76) (R (R (R Zuu (R (R Tcv (R Zju (R (R (R (R (R Zxv (R (R TVKf (R (R (R TVZe TvHd 29) TgLf 190) TZl 14) 46) TDhe 26) 50) ZQk 42) ZUt 8) ZTs 2) Zvt 3) 12) 45) TOn 54) 20) (R (R (R TVZe TCLc 29) Zos 190) TNBe 212) 114) Zwk 38) 40) ZFl 44) TVn 39) TWn 23) TOn 54) 20) 12) 32) 43) (R (R (R (R (R (R (R TMXf (R (R (R (R Zeu (R TMXf (R (R (R (R (R (R TXMf TlMb 54) TwKf 90) TyGf 114) TWn 23) TVn 39) Trng 96) 56) 12) Trng 96) (R (R Zau (R Zhu (R TQt (R Tqwe (R (R ZOr TaUc 212) TOn 54) 176) 45) 43) 20) (R (R TMXf (R (R (R (R (R (R (R (R (R Zsu (R Tbu (R (R TEm (R ZMr (R (R Tbu TyHb 45) TgJ 190) 208) 176) ZCm 47) 45) 43) (R TMXf (R (R (R (R (R (R (R (R TGng (R (R (R (R TIFb TlMb 54) Zds 184) (R (R (R (R (R (R (R (R (R ZQc (R TrOb (R Tlce (R (R (R Zdl ZNi 98) Zjm 110) ZVb 74) 46) 34) 10) TCEb 176) ToA 164) THO 140) Zyk 40) ZJl 44) ZPd 16) ZZa 4) Zah 28) 214) Tqo 105) 113) TFng 114) Zah 28) ZZa 4) TIUf 116) Tvo 122) Zyk 40) ZJl 44) 56) 20) ZPd 16) TIjg 107) Tzng 84) Tyvd 68) TAng 76) TIUf 116) Zyk 40) 56) ZJl 44) 12) 32) Zyk 40) 56) TIjg 107) Tzng 84) Tyvd 68) TAng 76) TIUf 116) Trng 96) 48) 56) TIjg 107) Tzng 84) Tyvd 68) TAng 76) Tvo 122) TIUf 116) Trng 96) 36) Tzng 84) Tyvd 68) TAng 76) TIUf 116) 56) TIjg 107) Trng 96) 106) Trng 96) TIjg 107) TIUf 116
  have Tzsg:= R Zgv (R Zrv (R (R Zav (R (R (R TKAb (R Zos (R Zps (R (R (R (R (R Zsu (R Zhu TXie 76) 84) Tlce 12) TIFb 20) TCEb 176) TREb 184) 214) 212) 190) TOn 54) Zyk 40) 32) TPLb 46) 48) 36
  have THsg:= R (R Tcv (R TPu (R (R (R (R Tbu (R Tlu TiXc 26) 20) Tive 90) TXie 84) Zyk 40) 36) 48) TOn 54
  have TIsg:= R TQt (R Tnwe ToGd 29) 12
  have TTsg:= R (R TMXf (R (R (R TRLd (R (R ZLu (R Tuu Tqk 45) 43) (R Tzsg (R (R Tcv (R TJu (R TIsg THsg 76) 32) 48) Tqk 45) 43) 27) 106) Tksg 91) TIjg 107) 56) Trng 96
  have Thtg:= R Zns (R Zps (R (R (R (R (R (R Tcv (R (R (R TQt (R (R (R (R (R (R (R (R TEm (R TFm (R TNsb (R (R (R TJMc Tcm 38) Tdm 14) ZGm 15) 24) 46) 47) (R (R (R TEm Ztk 40) ZFm 47) ZDl 44) 39) Zas 184) ZMr 176) Zyk 40) ZDl 44) ZPd 16) TOn 54) 12) Tbt 3) Tzs 2) 48) TAt 8) TgJ 208) (R TdMd Tqwe 48) 45) TCEb 176) TjAb 155) 214) 210
  have Tgug:= R (R (R (R ThJb (R TXob (R (R TQHb (R (R ZCg (R (R TQHb ZXh 15) TrSb 23) 31) (R (R (R (R ZNc Zsc 11) TVIb 10) TFf 9) ZJd 16) 25) 15) TKJb 138) 194) 198) TAo 59) ZVg 28) Zsc 11
  have TIvg:= R (R (R TMXf (R (R TJve (R (R TJu (R Zcv (R ZIu (R Zeu (R Tqwe TiMe 176) 12) 27) 48) 45) (R TMXf (R (R (R (R TJve (R (R (R TKAb Tcrd 46) Thtg 190) (R (R (R (R Tcv (R Tuu TIsg 27) 48) (R TMXf (R (R (R (R TJve (R (R (R (R (R TMXf (R (R (R (R TJve (R (R (R (R Tlu (R Zxu (R ZAu (R ZEu (R ZCu (R Zzu (R Zbu (R (R THPd ZJl 44) TUl 46) 12) 32) 43) 48) 36) 27) 45) (R (R (R (R (R ZNu (R Zju (R (R (R (R (R (R (R (R (R (R (R (R TbJb (R (R (R (R (R Zxv (R Thsb (R Taob (R (R (R TXob TYl 38) Trh 22) Tsh 14) 46) 30) 50) TbJ 114) TQHb 194) Zfj 99) Tdaf 15) 35) ZUt 8) ZTs 2) Zvt 3) TAo 59) ZFl 44) (R ZCr (R ZEr (R ZGr (R (R (R (R (R (R (R (R (R Zxv (R Thsb (R (R Tgug Trh 22) Tsh 14) 30) 50) (R (R Zuu TNBe 20) TEde 84) 114) (R (R (R (R (R (R (R ZWj Zsr 166) ZHp 207) (R (R (R (R Zxv (R Zuu TIIb 84) 114) ZNi 98) TIFb 20) (R (R Tij ZTi 34) Zwk 40) 50) 34) TYl 46) Zwk 40) Tvj 37) TOn 54) 38) (R (R (R (R (R (R (R Tvn (R (R Tsn (R (R (R (R Zxv (R (R (R ZEg (R Thsb (R Taob (R Tgvd (R (R (R (R (R (R (R TXob (R ThJb (R TQHb (R (R (R (R ZBg (R u55 (R u7 ZAf 7) 55) 19) Tjf 31) (R (R (R (R Ten Zme 18) TEf 17) Tgo 49) Tzf 26) 25) (R Zsq ZCp 197) 146) 23) 198) 194) TrGc 2) Tkqd 20) Tsh 14) TXDc 22) ZXh 15) (R (R Tdn (R u6 ZVj 6) 54) TBj 34) 38) 18) 46) 30) 31) Tkxe 9) Zin 49) 50) TLd 81) Zve 19) TfMb 97) 113) TbJ 114) 83) Zgj 33) Zfj 99) ZUt 8) Zvt 3) TOn 54) TAo 59) 35) TnFb 155) TAJb 140) Trnb 164) TREb 184) TbP 178) 216) 212) 208) 171) ZFl 44) Zsc 11) ZVg 28) TVn 39) TWn 23) 12) 27) Zvt 3) ZTs 2) ZUt 8) Tyvd 68) 90) TYMc 26) Thtg 190) 36) TIUf 116) Trng 96) TTsg 41) 56) TIjg 107) Tksg 91) TyHb 48) Thtg 190) 36) TTsg 41) Tksg 91) Trng 96) 56) 45) Tksg 91) ZQk 42) 106) 36) Tksg 91) Trng 96) TTsg 41) 56) 32) 36) Tksg 91) 56) Trng 96) TTsg 41
  have TZvg:= R TJu (R Zcv (R ZYu (R (R ZIu (R (R (R TOlc (R (R ZNr (R ZMr (R (R (R Zil (R (R (R Zdv TbJ 114) Zfj 99) Taob 50) 35) TgJ 190) Tkhb 171) 208) 210) TAo 59) 176) ZDl 44) TCGf 47) 27) TALd 46) 36) 48) 45
  have Tmxg:= R (R (R TnHb (R Tvaf (R Tbce (R Zns (R (R (R (R Zil Tbqd 35) Tkhb 171) TEf 17) TFf 9) 210) 37) 25) 190) TAo 59) ZCm 47
  have TExg:= R TIvg (R (R TMXf (R (R (R (R (R ZJu (R TPu (R (R (R (R Tvaf (R Tmxg (R (R TcAd (R (R ZAu Tive 90) TXie 84) 106) Tzf 26) 44) 25) ZCm 47) TAo 59) TOn 54) 45) 27) ZLs 2) (R TMXf (R (R (R (R (R (R TZvg (R TIvg (R (R (R (R (R (R TFrg (R TUu (R TxLc (R (R (R Tdv (R Tynb (R (R (R Tlu (R Tuu (R TJu (R TNFc (R Zns (R (R Tzld Tqh 30) TTHb 154) 210) 190) 32) 27) 26) Zee 18) TIIb 90) 82) 114) ZNi 98) TEFb 50) 34) 42) 84) Tcrd 46) TOn 54) THsg 106) (R (R TOlc (R (R (R (R (R TOlc (R ZNr (R ZMr (R (R (R (R Zkl (R Zil (R (R (R TNl (R (R (R (R Tvn (R (R Tsn (R (R (R ZFu (R (R (R Tvee (R Tlae Zfc 73) 74) Tro 89) Tqo 105) 90) TLd 81) TfMb 97) 113) TbJ 114) 83) Zad 77) Zfj 99) Zoc 75) 13) TTZd 50) TYMc 26) 35) 11) TEJb 173) TgJ 190) Tkhb 171) 208) 210) 176) TUl 46) ZCm 47) ZDl 44) (R ZMr (R (R (R TnHb TZxd 54) TgJ 190) TAo 27) 208) 59) 176) TUl 46) 45) ZDl 44) 76) 32) TTsg 41) TIjg 107) TIUf 116) Tksg 91) Trng 96) 56) 36) Tksg 91) TIjg 107) 56) TTsg 41) 76
  have TAyg:= R (R (R TYMc (R (R Zns (R Zos (R THJb (R (R (R (R (R (R (R (R (R Tsn (R (R TLn (R (R (R (R TDEb TVn 39) TMJb 198) TUm 33) TWn 23) 49) (R (R Zll Ztc 11) Zfj 35) 9) 99) (R (R (R (R (R ZCg Zuc 11) ZXh 31) ZRg 28) Tzf 25) TAo 59) 15) (R u55 (R u53 Zbo 53) 55) 21) TIn 37) TVm 17) Zin 113) TWHb 181) Tkhb 171) TjAb 155) 49) 212) 210) Tzf 25) 190) TOn 54) TAo 59
  have TYAg:= R (R TMXf (R (R (R (R (R (R (R TMXf (R (R (R (R (R TYu (R Zgv (R Zrv (R ZLu (R (R Zav (R (R (R (R ZCu (R (R (R Zhu (R Tlce (R ZMr (R ZOr (R (R (R (R (R Zsv (R Zsu TEde 84) 114) TIFb 20) TTZd 50) TREb 184) TgJ 190) 212) 208) 176) 12) Tyvd 68) (R (R Zrv (R Zgv (R (R (R (R TFrg (R Zlv (R TxLc (R (R (R Zsv TIIb 114) ZNi 98) TEFb 50) 34) 42) 84) TcAd 44) THue 106) TTg 92) 36) 48) TPLb 46) 76) 90) (R Zrv (R Zgv (R (R Zav (R (R TYMc (R (R (R (R Zps (R TjCb (R (R (R (R (R Zlv (R TBm (R TxLc (R (R TZMb (R Tynb ZNi 98) 114) TEFb 50) 34) 47) 42) TcAd 44) Zee 82) TCEb 176) Tzsg 106) 18) 214) Tzf 25) ZRg 28) Tqh 30) 190) TPLb 46) 32) Zyk 40) 36) 48) 26) Zyk 40) TOn 54) 32) TPLb 46) 27) 48) 36) 45) (R TMXf (R (R (R (R (R TZvg (R TIvg (R (R (R (R (R ZNu (R (R (R (R ZEu (R (R (R (R Znv (R TQo (R TxLc (R Zns (R (R TaId (R (R Tynb (R (R (R (R Ttn (R Zuu (R (R (R (R ZQe u52 52) ZUg 28) ZKf 24) Zve 19) 20) 83) Zee 18) TIIb 84) TWm 113) 82) TeY 148) 114) ZNi 98) 210) 34) 190) 42) Tcrd 46) THue 106) TTg 92) 90) TAyg 26) (R TMXf (R (R (R Ziv (R (R (R (R (R (R TZvg (R TIvg (R (R TcAd (R TNo (R (R (R (R Zuu (R ZEu (R TYMc (R (R Zrv (R Tcv (R Zuu (R Zxv (R ZNu (R ZEu (R (R TRUf TNn 54) Tqk 41) 26) 27) 50) 20) 45) 43) (R Zns (R Zos (R (R Ttn (R (R (R (R TEzb (R TIFb Zzj 40) 4) Zve 19) TREb 184) TeY 148) 83) TWm 113) 212) 210) 114) 190) 26) 20) ZQg 28) Tive 90) TXie 84) 92) 106) Zzl 108) 76) 32) TTsg 41) TIjg 107) TIUf 116) Tksg 91) Trng 96) 36) TOn 54) TExg 48) 56) 44) TOn 54) 27) Zvt 3) ZTs 2) ZUt 8) TExg 48) 76) 32) TTsg 41) TIUf 116) Tksg 91) Trng 96) 56) 43) TTsg 41) Tksg 91) TIjg 107) 56) TIUf 116) Trng 96) (R (R (R TTtd (R (R (R (R (R (R Zgv (R Zlv (R Zsv TEFb 50) 42) 36) (R TZvg (R TQo (R Zns (R Zps (R (R (R TlHd (R (R (R (R (R Tuu TAyg 27) Tbt 3) Tzs 2) (R (R (R ZJu Tmxg 27) ZLs 2) TOlc 36) 45) TOAd 8) 48) TCEb 176) TxFb 178) 214) 210) 190) 32) 43) TlMb 54) Tcrd 46) TcAd 44) TRLd 41) 26) Tuo 114) Tvo 106) 122) Tksg 91) Trng 96) TIUf 116) 56) TIjg 107
  have TdBg:= R (R (R (R (R TCud Tyn 116) TWm 113) Txo 122) (R (R Trxe (R Tynb TId 82) 81) ZZi 98) 105) TDl 108
  have TlBg:= R (R (R Tmng (R (R TTld (R (R (R Tbp (R (R (R Tug Tod 95) Tnd 75) Tmo 89) 111) TNh 95) TDo 92) 79) TUtd 87) 128) Tjo 125) Tko 113
  have TaEg:= R TMXf (R (R TYAg (R (R (R (R (R (R TYAg (R (R (R (R TMXf (R (R (R TYAg (R (R (R (R (R (R TMXf (R TYo (R Tbp (R (R (R (R (R (R Tsn (R Ttn (R (R TTld (R (R (R (R (R (R (R (R (R Tto (R (R (R (R (R (R TXzd (R Zns (R Zps (R Zqs (R (R (R (R (R (R (R Txxe (R Zjl (R (R (R (R TZa (R Zvc (R ZWp (R Zeq ZDp 200) 199) 139) 135) TAa 3) TMNb 12) (R (R TEm Tlb 16) Tnb 40) 8) 11) 48) TSyb 160) TCEb 176) Tkhb 171) TTHb 154) TVn 39) TWn 23) 216) 214) 210) 190) Tnyd 44) Tcrd 46) Trxe 106) ZDk 41) TWzd 30) 105) TTK 90) Tkxe 9) Tqxe 89) Zvd 15) Tpe 81) TQce 75) TTi 97) Zfj 35) 79) TUtd 87) 83) 99) Zhi 96) Ztg 27) TnQb 76) ZBm 47) (R (R (R (R (R Txg (R (R Tug Tro 89) (R (R Teae TIo 108) Trn 99) 92) 83) Tro 89) (R (R TzJd (R (R (R TNo (R TEMb (R (R Tzvd TPg 84) TQg 76) 68) 92) (R (R (R (R (R (R (R TzJd (R (R TMXf (R (R TYAg (R (R (R TRud (R Tdde (R TxLc ZNi 34) 42) 98) TWzd 30) TQce 99) 100) Zhi 96) 56) TXj 104) 103) TRLd 41) TIjg 107) Tcrd 46) Tib 87) TDl 106) Zzl 44) 108) TADd 90) 103) (R (R TEzd TZm 81) TYm 97) 74) 75) TWm 114) Tqo 105) 113) 111) 128) 56) TIjg 107) Tzvd 68) TnQb 76) TlBg 122) TIUf 116) 100) (R (R Tsn (R Ttn (R (R TTld (R TVZe (R (R (R (R (R (R (R TVZe (R (R (R Ttn (R TMXf (R (R (R (R (R (R (R (R TFu TKAb 56) (R (R Tou TKAb 56) TiBb 26) 29) (R Tdde (R Zns (R Zqs (R TxLc (R (R (R (R Txxe (R (R TZee TuOb 114) TMNb 12) 48) ZNi 98) TSyb 160) TTHb 154) 34) 216) 210) 42) 190) Tnyd 44) Tcrd 46) TRLd 41) TIjg 107) Zhi 96) 56) 83) TIUf 116) Tih 30) 29) (R (R Tybe (R Zns (R Zqs (R (R (R (R TtHd (R TZee TMNb 12) 48) TSyb 160) TTHb 154) TxFb 178) 216) 210) 190) TdBg 114) 106) TTK 90) Tih 30) (R TbGc ZCc 73) 75) Tpe 81) TTi 97) 29) 79) TUtd 87) 83) 99) Tno 113) 125) Zhi 96) 56) TnQb 76) TlBg 122) TIUf 116) 100) (R (R (R TOZd (R (R (R Tvvd (R (R (R (R TLo (R (R Tszd (R TQzd (R (R Zov (R Zxv Tam 48) 42) (R (R (R ZZu (R Zcv (R Taob Tam 46) 48) 42) TCLc 32) TRn 54) 50) 29) 46) (R (R (R Zos (R (R Zrk u119 119) (R (R TIFb Zsk 40) TREb 184) 104) 212) TWo 111) (R (R ZJj (R (R (R Zdj (R u70 ZYj 70) 102) (R u65 ZJi 65) 97) Txa 66) 98) (R (R TEIb TFj 102) TVj 103) 104) 101) 190) 128) TeLb 106) ZFg 92) TlMb 54) 83) TUi 99) (R (R TTld Tyn 116) TWm 113) 114) 103) TNh 79) TMh 87) 95) Tzvd 68) TnQb 76) TlBg 122) TIUf 116) 100) Zhi 96) 56
  have TmEg:= R (R (R TVZe (R TUzd (R (R Zns (R Zqs (R (R (R TdMd (R (R Zcu TAMb 27) TMNb 12) 48) TSyb 160) TjAb 155) 216) 210) Tih 30) 190) 29) Zhi 96) ZKf 24
  have TpEg:= R (R Zcu (R TKAb (R TCPb ZPd 16) 190) 12) (R ZNu (R ZLu (R Tuu ZCm 45) 43) 48) 47
  have TyEg:= R (R (R (R TMXf (R TmEg Tcrd 46) 56) TCve 28) TaEg 91) Zhi 96
  have TdFg:= R (R TqDd TdBg 83) Tvo 122
  have TGFg:= R (R (R TYAg (R (R TMXf (R (R (R TyEg (R (R TeLb (R Zph (R (R (R (R (R (R TYAg (R TyEg (R (R (R (R (R (R TMXf (R (R ZNu TaIf 27) ZKf 24) 56) TCve 28) TaEg 91) Zhi 96) TlMb 54) TdFg 114) 106) 100) TIUf 116) (R (R TMXf TmEg 56) (R (R (R (R (R (R (R (R (R (R Tuu (R TQt (R (R (R (R TRo (R (R TXob (R TQHb (R (R Tmpb (R Zdr (R (R (R (R ZEg (R ZCg (R (R (R Tvn (R Zll Zfj 35) 99) Tho 41) Zve 83) 25) 19) Tkhb 171) TjAb 155) TAo 59) 210) 160) ZXh 31) 15) 194) Trh 22) 30) (R (R Zns (R Zqs (R (R (R (R Tgug (R TMNb Trh 30) 22) TSyb 160) TjAb 155) TwFb 140) 216) 210) ZEl 44) 190) ZEl 44) TOLd 11) 12) 27) Tbt 3) Tzs 2) TAt 8) Tcm 38) Tdm 14) TUl 45) ZKf 24) TVn 39) TWn 23) 46) 48) TlMb 54) TdFg 114) Zeg 26) 90) 92) ZQk 42) 106) TCve 28) TIUf 116) 56) TIjg 107) 100) Zhi 96) TaEg 91
  have TKFg:= R Tdv (R (R (R ZOu Tokg 27) (R ZFu (R ZOu Tzf 27) 26) 25) TZMb 47) 45
  have TzGg:= R Tmxg ZAl 44
  have TlHg:= R TaIf TOn 54
  have TwHg:= R Tvaf Tzf 25
  have TaIg:= R TYAg (R TMXf (R (R (R Zuu (R (R Tbu (R (R (R (R Znu (R (R (R Zau (R (R (R TCm (R ZMr (R (R (R Ttqd (R Zvu TdFg 114) 106) TTZd 50) TgJ 190) 208) 176) ZPd 16) ZEl 44) 12) TnQb 76) TlBg 122) 91) (R (R (R (R (R (R Zau (R (R Zmu TwHg 26) TpJd 90) 76) TTHe 12) TAo 59) TOn 54) ZCm 47) TUl 46) 27) TUl 46) ZCm 47) 45) TOn 54) 48) (R TMXf (R TYAg (R (R (R TGFg (R (R (R ZEu (R ZNu (R TlHg (R (R Znu ZXg 20) ZRg 27) 28) 27) 26) (R TMXf (R (R (R (R TGFg (R (R (R TYAg (R (R TMXf (R (R Ttqd (R Zns (R (R (R TYAg (R (R (R TKFg (R (R (R TqDd (R TuOb (R (R TzId TEGb 42) ZNi 34) 98) 83) TWm 113) Tuo 122) 114) TIUf 116) TIjg 107) 100) Tcrd 46) TDFb 170) 210) 190) (R Ttqd (R Zns (R (R (R (R (R (R TmQb (R (R Tmaf (R ZBu (R Tlu TzGg 45) 42) 27) TWFd 90) 92) TTtd 122) TrGc 2) TDhe 26) Ztj 36) TxFb 178) 210) 190) 50) 56) TpJd 90) 100) TRLd 41) (R TMXf (R TYAg (R (R (R (R TeLb (R (R (R (R (R TKFg (R (R Tmaf (R Tlu (R (R (R (R (R (R (R (R Tbce (R (R (R TQo (R Zns (R Zos (R Zls (R Zqs (R (R (R (R (R TIFb (R TNl (R Tgvd (R (R THJb (R (R Tkqd TwMd 14) (R u1 ZOb 1) 9) 25) Zxk 38) 18) 13) 40) TSyb 160) TCJb 173) TREb 184) TxFb 178) 216) 206) 212) 210) 190) ZKf 24) Txj 33) 37) TUl 46) Tqk 41) TAo 59) Tree 49) Zgt 3) ZFt 8) TKMb 47) 45) 27) TDhe 26) 50) TlMb 54) ZQg 28) TWFd 90) TdFg 114) 92) Tvo 122) TIUf 116) TIjg 107) 100) 56) 106) 76) TaEg 91) TIjg 107) TOn 54) 56) 48) TpJd 90) 76) TaEg 91) ZKf 24) 100) 56) 20) TIUf 116) 56) 100
  have TbIg:= R Tmxg Tqk 41
  have TEIg:= R TJu (R (R (R TVZe (R (R (R (R Tlu (R (R TUu (R TQt TZCd 12) 42) Tcrd 46) 26) TTMb 76) Tmng 122) TPBe 106) 29) TPbe 90) Tdp 128) 96
  have TMJg:= R TMXf TOn 56
  have ThKg:= R TYAg (R (R (R (R (R (R Zcv (R Zuu (R (R (R (R Tcv (R TVZe (R (R (R (R (R ZEu (R (R Znv (R Zju Thqd 12) 42) TQkf 28) 26) TTMb 76) TFId 44) Tmng 122) TPBe 106) 29) 45) TJWf 91) TPbe 90) Tdp 128) 20) 96) (R (R TMXf (R (R TYAg (R (R (R (R (R Zpu (R (R (R (R Tbu (R (R (R (R Znu TbIg 27) TFId 44) Tmng 122) TPBe 106) 45) TJWf 91) Tdp 128) TOn 54) 96) ZBs 2) Ztj 36) (R (R (R TYAg (R (R TEIg (R (R (R ZIu (R (R (R TVZe (R (R (R TLo (R Zxu (R ZKu (R TMOb TZCd 12) 42) 26) 92) Tmng 122) TPBe 106) 29) TPbe 90) Tdp 128) 96) (R (R (R Tvaf (R TVZe TDf 29) 25) TAo 59) ZCm 47) 27) TUl 46) 45) TIUf 116) 100) TaIg 32) (R (R (R (R (R TEIg (R (R Ttqd (R (R (R ZZu (R Zns (R Zps (R Zeu (R (R (R Zav (R TnHb (R TIld TbX 170) 190) 43) (R (R (R (R (R Tgzb (R TuDd (R TCm (R (R (R TRud (R Zjl Zfj 35) 99) ZJc 11) Zsk 104) 16) 40) 10) ZNi 98) TCEb 176) Tkhb 171) TDFb 170) 34) Tnyd 44) 12) 214) 210) 42) TCGf 47) TnQb 76) 190) TALd 46) 45) TJWf 96) TlBg 122) TRLd 41) (R TeLb (R (R (R (R Zdv (R Zzu (R TKRb (R TEIg (R (R TnHb Zos 190) TMv 212) 45) 178) 26) 50) TNg 90) TOg 96) TdFg 114) 92) 106) 91) 20) TaIg 32) 100) TIjg 107) 56) TIUf 116) 48) TMJg 54) TaIg 32) TIUf 116) TIjg 107) 100
  have TUKg:= R (R (R TMGb (R Tqxe (R (R Twv TTi 99) TCn 116) 97) 89) TPg 92) (R (R (R TOZd (R Tvvd Tne 83) 103) TNh 79) TMh 87) 95
  have TaLg:= R ThKg (R TYAg (R (R TMXf (R (R (R (R Zcv (R (R (R ZNu (R (R ZEu (R (R (R TKAb (R Zns (R TdMd TjAb 155) 210) 190) Tcrd 46) TpGd 106) 90) (R (R Tcv (R (R (R (R (R TYMc (R (R TAyg (R Zns (R THJb (R Tnyd (R (R Zxv TdFg 114) TRm 50) 106) 49) 210) 44) Tzf 25) 190) ZUt 8) ZTs 2) Zvt 3) Tqk 41) 45) TAo 59) 26) 27) TjEd 76) (R Tcv (R (R (R TTtd (R (R Zxv (R TYMc (R ZNu (R (R Zns (R TmEd TAo 59) 210) TRm 49) 27) 190) 50) TlLd 91) 26) Tuo 114) Tqk 41) 45) 122) 32) Tlng 96) TUKg 91) TIUf 116) 56) TIjg 107) 100) 84
  have TxMg:= R (R TYAg (R ThKg (R TaLg (R (R TMXf (R (R (R (R TYAg (R ThKg (R (R (R TaLg (R (R (R TEIg (R ZIu (R (R (R ZZu TzGg 42) ZJs 2) Tqk 41) 27) 45) TMJg 54) Ztj 36) 48) Tlng 96) TUKg 91) 84) 100) TIUf 116) (R (R (R (R (R (R (R (R (R (R TpEg (R (R (R (R (R TQt Tmxg 45) Zzs 2) TOn 54) (R TiCb ZEl 44) 12) (R (R TQt (R TCu ToGd 29) 12) ZCm 45) 47) 27) Tnyd 44) TjEd 76) TTtd 122) (R (R (R (R (R (R TYMc (R Zns (R Zps (R (R (R (R (R Tuu (R ZKu (R TBBd (R (R Trzb (R TuDd (R (R (R (R ZMj Zsk 104) ZNi 98) Zab 68) THl 108) 40) 34) ZAl 44) 76) 42) 45) (R (R (R (R (R THJb (R TYMc (R Zqs (R (R (R (R (R Zns (R (R (R (R (R (R TAyg (R (R (R TKFg TtQb 114) Zzl 108) TRm 50) 44) TOn 54) Zeg 90) (R (R (R Zit TfSc 27) TBa 19) TAa 11) 3) TAo 59) TjAb 155) 210) (R (R TXh Tmb 24) Tlb 16) 8) ZRg 28) Tqh 30) TSyb 160) 216) 190) 49) (R ZDs TjC 26) 2) ZRg 28) Tzf 25) TAo 59) 27) TCEb 176) TTHb 154) TDFb 170) 214) 210) 190) Zeg 90) TUKg 91) TRLd 41) Tcrd 46) TeLb 106) 26) Ztj 36) TUKg 91) TRLd 41) Tcrd 46) TeLb 106) 32) TeLb 106) 56) TIjg 107) 48) 84) 100) TIUf 116
  have TDMg:= R (R TQt (R Zbu (R (R TwHg ZCm 47) TOn 54) 26) 45) TAo 59
  have TBNg:= R TaLg (R ThKg (R TYAg (R (R TMXf (R (R (R (R TxMg (R (R (R ZIu (R Tuu (R Zcu (R (R TpEg ZEl 44) TUl 46) 12) 45) 32) (R (R TYAg (R ThKg (R TxMg (R (R (R (R (R TMXf (R TaLg (R (R TDMg (R (R (R (R TEIg (R TbIg ZJs 2) 45) TMJg 54) ZEl 44) (R TDMg (R (R (R TvIe ToGd 29) (R (R TJPb (R (R (R (R (R (R (R (R Tlu (R TAyg (R (R (R (R TUqc (R Zbl ZVb 74) 10) ZDk 105) Tzf 25) Tqh 30) 41) 26) Tbt 3) Tzs 2) TAt 8) TOn 54) TDl 108) Tvo 122) TUl 45) 106) Zjm 110) 46) ZEl 44) 12) 32) 12) Ztj 36) 48) 56) Tlng 96) ZQg 28) TWg 76) TSg 90) 92) 84) 100) TIUf 116) 27) TWg 76) 92) TUKg 91) Tlng 96) TIUf 116) 56) TIjg 107) 100) 84) 48
  exact Cert123444.empty f (R (R (R (R TYu (R Zrv (R TYAg (R TMXf (R (R (R (R (R Zav (R (R ZLu (R (R (R (R (R (R Zhu (R ZCu (R Zsu (R TVnb (R (R TMNb Tqh 30) TFAc 160) 190) 20) 26) 12) TPLb 46) (R Zhu (R Zsu (R (R TYFd (R (R (R Ttqd (R TBxe (R Zqs (R (R (R (R (R Zpg TNg 92) TGf 89) (R TMNb Zxh 30) 94) TSyb 160) ZVb 74) 216) 10) 190) Zzl 44) TeLb 106) 108) TNg 92) 20) 12) 90) TUKg 84) TnQb 76) TlBg 122) 91) (R (R (R Zav (R (R Zsu (R (R TMXf (R TlHg ZKf 24) 56) ZUg 28) 20) (R (R (R Zav (R Zrv (R TYu (R (R TMXf (R TYAg (R (R (R Zav (R Zrv (R TYu (R (R (R (R (R (R Zhu (R (R (R (R (R Zrv (R (R TYu (R (R ZCu (R (R TZZe (R TVZe ZUh 29) 31) Tqh 30) 26) TUl 46) 45) ZPd 16) 48) ZVg 28) (R (R (R Zlv (R Ttqd (R (R TxLc (R Zns (R Zps (R Zqs (R TBxe (R (R (R (R (R (R (R TFm (R (R Zhu (R Zrv (R Zav (R TCm ZPd 16) 32) 48) 12) (R Zsv (R (R (R (R (R TXh (R Trv (R (R TEv (R TmMb TAj 34) 38) Trh 22) 196) 30) (R (R TWh ZGf 24) ZWh 31) 23) TQj 39) ZEm 15) (R u55 Zro 55) 24) 50) 47) 40) TIIb 114) Zac 14) TSyb 160) TCEb 176) TxFb 178) ZNi 98) 10) 216) 214) 210) 34) Tnyd 44) 190) 42) TRLd 41) TpGd 106) 90) ZVg 28) ZPd 16) 12) ZQt 8) ZPs 2) Zrt 3) TOn 54) TUl 46) 45) 48) 32) (R (R TiEd (R (R (R (R (R TTtd (R Tvwd (R Tsn (R TTld (R TMGd (R (R (R (R ZXc ZVb 74) (R TcGc Zyc 73) 75) TTi 97) Tke 81) 10) 79) 99) 83) 26) Tko 113) (R (R (R (R (R Tuud (R Tvn (R (R (R TGIb TTce 107) TYm 97) Tko 122) 99) 113) Tme 83) Tib 103) TBn 116) (R TiEd (R (R Tuud Tko 113) Tme 83) 122) 100) 87) Zab 68) TWg 92) 122) THl 108) 76) TIUf 116) 100) 56) TUl 46) 45) 48) 32) TBNg 43) TIjg 107) 84) 32) TBNg 43) TIjg 107) 27) 32) (R TYu (R (R (R TVZe (R (R (R TLo (R (R ZCu (R Zlv (R (R (R Zhu Thqd 12) ZQg 28) TwFd 76) 42) 26) TFId 44) 92) Tmng 122) TPBe 106) 29) TPbe 90) Tdp 128) 45) 96) TUl 46) TOn 54) TIUf 116) 56) 100) 48) 45) TIjg 107) TBNg 43) TVFf 112)
