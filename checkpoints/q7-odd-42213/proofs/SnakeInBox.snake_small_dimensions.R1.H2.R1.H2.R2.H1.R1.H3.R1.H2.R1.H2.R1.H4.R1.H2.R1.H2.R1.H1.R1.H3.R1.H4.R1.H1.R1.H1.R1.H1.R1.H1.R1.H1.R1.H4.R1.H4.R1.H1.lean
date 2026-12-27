import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2749552 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309867) (lf 57349) (lf 57349)) (lf 4094009381) (lf 647245) (lf 9003074085041038983332)) (node (node (lf 95118293082253) (lf 125353990062096) (lf 95118293082253) (lf 95118293082253)) (lf 1466515) (lf 14027432137) (lf 130307497500845)) (node (node (lf 1237015) (lf 117661971955796) (lf 1237015) (lf 1237015)) (lf 68723570745373) (lf 136904298930377) (lf 16443547861)) (node (lf 123156108116112) (lf 11953940565911115702276) (lf 53332690034775) (lf 9445881521099734106302))) (node (node (node (lf 11074084997) (lf 3260741) (lf 11074084997) (lf 11074084997)) (lf 4228259887) (lf 6241755149) (lf 9076843046387410583718)) (node (node (lf 44533509398537) (lf 92369446043676) (lf 44533509398537) (lf 44533509398537)) (lf 1466535) (lf 14698586323) (lf 140203773452463)) (node (node (lf 119859250946194) (lf 138553498501216) (lf 119859250946194) (lf 119859250946194)) (lf 139100905906333) (lf 16846135515) (lf 16712130777)) (node (lf 125906229436549) (lf 47834058006599) (lf 123710025195735) (lf 141304224751809))) (node (node (node (lf 4765048839) (lf 3342673) (lf 4765048839) (lf 4765048839)) (lf 16040452239) (lf 5436465167) (lf 136904835916005)) (node (node (lf 5570207763) (lf 117659019165736) (lf 5570207763) (lf 5570207763)) (lf 4228358203) (lf 119311307530389) (lf 1153052362061512880)) (node (lf 8117414157133615939724) (lf 17114341567) (lf 68725987057749) (lf 17114816731)) (node (lf 15503581351) (lf 127008023109831) (lf 436900847076114464) (lf 3178761))) (node (node (node (lf 9740061023700435124228) (lf 3211631) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11879686313) (lf 8781650092566125265038) (lf 9150634525732254580904)) (node (node (lf 29139004465157) (lf 116561118134336) (lf 29139004465157) (lf 29139004465157)) (lf 1548349) (lf 122609976533143) (lf 2023635)) (node (lf 1318945) (lf 12953559217) (lf 121510733455517) (lf 139104127525053)) (node (lf 11342749833) (lf 114912455614661) (lf 1876069) (lf 3244321)))) (node (node (node (node (lf 1106053) (lf 3244337) (lf 1106053) (lf 1106053)) (lf 11879686309) (lf 1695949) (lf 61029808365639)) (node (node (lf 918828891648401540) (lf 1376296) (lf 918828891648401540) (lf 918828891648401540)) (lf 29140480991253) (lf 15101206729) (lf 69826438291535)) (node (node (lf 14429642887) (lf 136353669906516) (lf 14429642887) (lf 14429642887)) (lf 139101174472891) (lf 1117015867454570696) (lf 17114800375)) (node (lf 29139809902597) (lf 125908377215173) (lf 69825498701911) (lf 9408965512754617893054))) (node (node (node (lf 13221601413) (lf 3211591) (lf 13221601413) (lf 13221601413)) (lf 3154436111) (lf 15906513101) (lf 66527500755045)) (node (node (lf 2951695242168969035784) (lf 116558702215196) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1368215) (lf 14698569875) (lf 16040960233)) (node (node (lf 33537319477269) (lf 138553766936676) (lf 33537319477269) (lf 33537319477269)) (lf 1564735) (lf 14967070875) (lf 9445854497302812360920)) (node (lf 1026919682631049348) (lf 47833655336967) (lf 140202833862863) (lf 17249018081))) (node (node (node (lf 13355786375) (lf 3293533) (lf 13355786375) (lf 13355786375)) (lf 26941189333009) (lf 7449862223) (lf 15638257865)) (node (node (lf 12013707411) (lf 136350717116456) (lf 12013707411) (lf 12013707411)) (lf 3959840795) (lf 9003002018649834406036) (lf 1007667)) (node (lf 6375612443) (lf 1144019871287689390) (lf 68725987057693) (lf 2072701)) (node (lf 26940786663461) (lf 1035945575462789254) (lf 123710025179345) (lf 3244301))) (node (node (node (lf 110510650499205) (lf 3342703) (lf 110510650499205) (lf 110510650499205)) (lf 11879653521) (lf 53331750395977) (lf 68726792233005)) (node (node (lf 10182836931262867980292) (lf 126456722931776) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 33539064504349) (lf 9076770979996205891734) (lf 2056371)) (node (lf 4362346513) (lf 17248559281) (lf 123709890928797) (lf 9445872513899808129212)) (node (lf 385069) (lf 119311039013063) (lf 59930430971973) (lf 3260709)))) (node (node (node (node (lf 1089541) (lf 3244349) (lf 1089541) (lf 1089541)) (lf 11611185293) (lf 1679437) (lf 495453140528414758)) (node (node (lf 9961593105863934074886) (lf 1736788) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 29140413874196) (lf 1728595) (lf 1648386740299874350)) (node (node (lf 6107144219) (lf 125358687682646) (lf 6107144219) (lf 6107144219)) (lf 106115557138589) (lf 8255152219) (lf 17114783975)) (node (lf 55528894275589) (lf 117111747289221) (lf 8523620447) (lf 141304359002305))) (node (node (node (lf 7231862348606289805445) (lf 3195211) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4058562945784431820814) (lf 15906611405) (lf 66527500754985)) (node (node (lf 7674638247921714299016) (lf 126454307012636) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1482921) (lf 51132995624981) (lf 17248919785)) (node (node (lf 51131384569877) (lf 139653412798566) (lf 51131384569877) (lf 51131384569877)) (lf 69823350956079) (lf 1810525) (lf 8389615675)) (node (lf 56627600613383) (lf 12027736546106405347334) (lf 1144037465621479638) (lf 3187075))) (node (node (node (lf 11208417415) (lf 3228003) (lf 11208417415) (lf 11208417415)) (lf 35737416605713) (lf 14966989007) (lf 16712016101)) (node (node (lf 14161207443) (lf 109963242962996) (lf 14161207443) (lf 14161207443)) (lf 12685107379) (lf 1761367) (lf 67076786634802)) (node (lf 6375612431) (lf 35738356162593) (lf 68725718491165) (lf 68726792364093)) (node (lf 468400752277372964) (lf 57729259987013) (lf 9445746397716005126304) (lf 3178773))) (node (node (node (lf 900812293645844612) (lf 3277179) (lf 900812293645844612) (lf 900812293645844612)) (lf 3959857203) (lf 12396576851988690042896) (lf 16980484325)) (node (node (lf 117110136283283) (lf 116561655005256) (lf 117110136283283) (lf 117110136283283)) (lf 35738221977629) (lf 119311441764553) (lf 9224480056518695862450)) (node (lf 53330676293661) (lf 55530505183301) (lf 139103053717709) (lf 69826438225983)) (node (lf 1433773) (lf 119310502109321) (lf 468429893160960036) (lf 3211559)))) (node (node (node (node (lf 4630683653) (lf 3277119) (lf 4630683653) (lf 4630683653)) (lf 15906218125) (lf 6241755205) (lf 127008828350631)) (node (node (lf 9346855575561) (lf 1884262) (lf 9346855575561) (lf 9346855575561)) (lf 12148056213) (lf 6107619411) (lf 17114718415)) (node (node (lf 120409073885339) (lf 139652339056726) (lf 120409073885339) (lf 120409073885339)) (lf 139101174472861) (lf 8255135771) (lf 2023655)) (node (lf 125906229469349) (lf 954875284611965060) (lf 69825364418639) (lf 17249067201))) (node (node (node (lf 4764803079) (lf 3342667) (lf 4764803079) (lf 4764803079)) (lf 11745419407) (lf 1695823) (lf 57731139051561)) (node (node (lf 1204243) (lf 98967321215016) (lf 1204243) (lf 1204243)) (lf 2039977) (lf 50583239802900) (lf 1153052362330144976)) (node (lf 103914654638229) (lf 11732696719620923932718) (lf 68725718605909) (lf 13946306041455445753914)) (node (lf 127005338443943) (lf 113812943986823) (lf 1843297) (lf 3260675))) (node (node (node (lf 22541129293831) (lf 3178861) (lf 22541129293831) (lf 22541129293831)) (lf 11879702697) (lf 13893165199) (lf 128108474212521)) (node (node (lf 1220629) (lf 136351522422836) (lf 1220629) (lf 1220629)) (lf 16845889723) (lf 51682885550102) (lf 2007251)) (node (lf 4228046863) (lf 35738289143840) (lf 123709890978005) (lf 563017030879117372)) (node (lf 97318121824421) (lf 468418346611163204) (lf 6913040483) (lf 3326229))) (node (node (node (lf 42333143965709) (lf 85771570872336) (lf 42333143965709) (lf 42333143965709)) (lf 1482931) (lf 15101206735) (lf 16980484269)) (node (node (lf 117110136283269) (lf 126457259802696) (lf 117110136283269) (lf 117110136283269)) (lf 68723839311901) (lf 136903762043081) (lf 16712114357)) (node (lf 123705863938193) (lf 55531042086981) (lf 8265136760400524181660) (lf 69826371108926)) (node (lf 1417261) (lf 8560226109437932765320) (lf 9003074085041039229092) (lf 3162411))))) (node (node (node (node (node (lf 155653) (lf 3326251) (lf 155653) (lf 155653)) (lf 7315234853) (lf 745549) (lf 1892455)) (node (node (lf 112710479126669) (lf 126453501706256) (lf 112710479126669) (lf 112710479126669)) (lf 1482805) (lf 15101206733) (lf 139104127393965)) (node (node (lf 5838659603) (lf 123159530176596) (lf 5838659603) (lf 5838659603)) (lf 95509714830349899919622172) (lf 1008925627905638600) (lf 16443547829)) (node (lf 1351717) (lf 117111747322053) (lf 69825498701915) (lf 9445881521099733975230))) (node (node (node (lf 13221568645) (lf 3293509) (lf 13221568645) (lf 13221568645)) (lf 3288719375) (lf 3984911095072614285324) (lf 9076870068535266164902)) (node (node (lf 2951623176328392572936) (lf 98966515908636) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 1564839) (lf 14295916691) (lf 131407143362735)) (node (node (lf 1286173) (lf 139653010145376) (lf 1286173) (lf 1286173)) (lf 7084401006900703232156) (lf 14832853147) (lf 17249018101)) (node (lf 810742502202318980) (lf 56630151028807) (lf 140202833862875) (lf 17249050849))) (node (node (node (lf 9597689991) (lf 3178845) (lf 9597689991) (lf 9597689991)) (lf 8781505959783715618958) (lf 6375989319) (lf 128108608659657)) (node (node (lf 3422740499) (lf 123156577386536) (lf 3422740499) (lf 3422740499)) (lf 4094124059) (lf 121510599237829) (lf 1153051262549885104)) (node (lf 8117414157133615890572) (lf 140200686117039) (lf 53332555767837) (lf 17114816699)) (node (lf 15503515783) (lf 127008023044231) (lf 53332622934048) (lf 3211529))) (node (node (node (lf 9740205138888510980100) (lf 3244399) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12953460909) (lf 1712209) (lf 1941613)) (node (node (lf 46731190509573) (lf 117660629778496) (lf 46731190509573) (lf 46731190509573)) (lf 35738222026805) (lf 9076798002144061571270) (lf 2023603)) (node (lf 2214830097) (lf 12953559201) (lf 139103053766813) (lf 9445872513900345131228)) (node (lf 15637749925) (lf 119310502125765) (lf 59930162520133) (lf 3326241)))) (node (node (node (node (lf 1204357) (lf 3227955) (lf 1204357) (lf 1204357)) (lf 12685025453) (lf 1794253) (lf 56631493189671)) (node (node (lf 918828892453732493) (lf 1474612) (lf 918828892453732493) (lf 918828892453732493)) (lf 33538661720085) (lf 123709085524113) (lf 69826438291503)) (node (node (lf 117657878806662) (lf 138552693194836) (lf 117657878806662) (lf 117657878806662)) (lf 103916399665309) (lf 1117015867454554312) (lf 16712130791)) (node (lf 55528894308389) (lf 117111478853765) (lf 6510338135) (lf 141304359002361))) (node (node (node (lf 11074183301) (lf 3227975) (lf 11074183301) (lf 11074183301)) (lf 7449468967) (lf 14832738501) (lf 57731273498697)) (node (node (lf 114910844559501) (lf 117658213859356) (lf 114910844559501) (lf 114910844559501)) (lf 2023591) (lf 981902380739747986) (lf 17248936173)) (node (node (lf 51129505521685) (lf 139653278580836) (lf 51129505521685) (lf 51129505521685)) (lf 4362592315) (lf 14698569883) (lf 2056315)) (node (lf 1368103) (lf 56629748359175) (lf 140202699612375) (lf 17249018049))) (node (node (node (lf 10134610055) (lf 3342685) (lf 10134610055) (lf 10134610055)) (lf 35737416622097) (lf 7449731087) (lf 15638257833)) (node (node (lf 14161191059) (lf 138549740404776) (lf 14161191059) (lf 14161191059)) (lf 8254873627) (lf 9002984002601856041108) (lf 811091)) (node (lf 2214780943) (lf 1581121) (lf 68725718556749) (lf 68727732019293)) (node (lf 22542605918217) (lf 1035945575865442438) (lf 9445746397716005191888) (lf 3244303))) (node (node (node (lf 110512261111941) (lf 3252619) (lf 110512261111941) (lf 110512261111941)) (lf 12953460881) (lf 53331750395921) (lf 1639378441399468108)) (node (node (lf 10182981046450943836164) (lf 136352327729216) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 68723570860085) (lf 9076798002144061472918) (lf 1859795)) (node (lf 6509830161) (lf 9445602264933595480224) (lf 139103322218701) (lf 9335178535360133824700)) (node (lf 483373) (lf 114912455614601) (lf 59930162274341) (lf 3309861)))) (node (node (node (node (lf 1409359877) (lf 3277117) (lf 1409359877) (lf 1409359877)) (lf 15906218149) (lf 5436448837) (lf 468430992672604198)) (node (node (lf 113811198713999) (lf 1753174) (lf 113811198713999) (lf 113811198713999)) (lf 32988905898004) (lf 5839167571) (lf 17114718439)) (node (node (lf 6107389979) (lf 126458199326806) (lf 6107389979) (lf 6107389979)) (lf 139101174472885) (lf 6241869851) (lf 17114783959)) (node (lf 10773348923201055662084) (lf 125907840311429) (lf 69825364451415) (lf 17249067257))) (node (node (node (lf 1105927) (lf 3244363) (lf 1105927) (lf 1105927)) (lf 11879702695) (lf 14832738445) (lf 57731273269289)) (node (node (lf 7674638256168252850316) (lf 136349911810076) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 2039989) (lf 46734814781461) (lf 15906709713)) (node (node (lf 3394471143134332141580) (lf 138555109113976) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 8523358271) (lf 53332555817045) (lf 8523833435)) (node (lf 1324083581899038726) (lf 12027736550504854511622) (lf 1144037465621479630) (lf 3195139))) (node (node (node (lf 13355901063) (lf 3309923) (lf 13355901063) (lf 13355901063)) (lf 35737416572945) (lf 16040730831) (lf 15638241481)) (node (node (lf 12013756563) (lf 123157382692916) (lf 12013756563) (lf 12013756563)) (lf 12685107355) (lf 51682885648454) (lf 2023669)) (node (lf 6375858209) (lf 35738221944865) (lf 105180088500219139439820828) (lf 68727664902236)) (node (lf 468396903785332744) (lf 40136939708425) (lf 9445746397715736690848) (lf 3227925))) (node (node (node (lf 900812294115631238) (lf 3309947) (lf 900812294115631238) (lf 900812294115631238)) (lf 3557187603) (lf 12396644407632502292496) (lf 15906676941)) (node (node (lf 99516339626117) (lf 117661166649416) (lf 99516339626117) (lf 99516339626117)) (lf 68723839311925) (lf 136903762043093) (lf 16980582645)) (node (lf 53330676293649) (lf 55531042054213) (lf 121510330736797) (lf 69827176546398)) (node (lf 1532077) (lf 128107668906121) (lf 486445941139210276) (lf 3227943)))) (node (node (node (node (lf 4630814725) (lf 3350935) (lf 4630814725) (lf 4630814725)) (lf 8707709976289488437388) (lf 7315497029) (lf 131407143297191)) (node (node (lf 26939175854089) (lf 2031736) (lf 26939175854089) (lf 26939175854089)) (lf 103915996881045) (lf 5839151123) (lf 17114718383)) (node (node (lf 120409073868947) (lf 125359358771296) (lf 120409073868947) (lf 120409073868947)) (lf 103915996946589) (lf 4501428942933745877018) (lf 2023639)) (node (lf 125905424130181) (lf 1026932878649892996) (lf 6376054863) (lf 141304358772929))) (node (node (node (lf 4764852231) (lf 3178833) (lf 4764852231) (lf 4764852231)) (lf 16040452263) (lf 5436465223) (lf 66527500509225)) (node (node (lf 1543675923) (lf 105564391079976) (lf 1543675923) (lf 1543675923)) (lf 12953493673) (lf 46734747664404) (lf 1153052362330144944)) (node (lf 6936696433977169445004) (lf 12953575611) (lf 51133398294557) (lf 17114833147)) (node (lf 15503532199) (lf 127008023060679) (lf 53332690051153) (lf 3293443))) (node (node (node (lf 40134925950983) (lf 3244397) (lf 40134925950983) (lf 40134925950983)) (lf 106114751783057) (lf 16040845519) (lf 16712016073)) (node (node (lf 29139004465171) (lf 138550545711156) (lf 29139004465171) (lf 29139004465171)) (lf 12550824091) (lf 119311441748167) (lf 2007219)) (node (lf 6375858199) (lf 35738289045536) (lf 139103322218715) (lf 68726725247036)) (node (lf 11342766245) (lf 468414498119122952) (lf 194620404039779) (lf 3244315))) (node (node (node (lf 9887797121271134789636) (lf 109960827043856) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12550840499) (lf 123709085573265) (lf 15906480301)) (node (node (lf 810733704834072708) (lf 136352864600136) (lf 810733704834072708) (lf 810733704834072708)) (lf 33538661785629) (lf 123709622493385) (lf 16980549861)) (node (lf 123708011454621) (lf 55531042021381) (lf 9298167940976811278492) (lf 572024230268092478)) (node (lf 3288703013) (lf 8560262138234951729288) (lf 8707908163813707907236) (lf 3195179))))) (node (node (node (node (node (lf 155655) (lf 3178801) (lf 155655) (lf 155655)) (lf 7315365933) (lf 745551) (lf 61029942616135)) (node (node (lf 112710479093893) (lf 139647641436176) (lf 112710479093893) (lf 112710479093893)) (lf 33538661834789) (lf 123709085556881) (lf 1135037413527748780)) (node (node (lf 5838659591) (lf 125358553464916) (lf 5838659591) (lf 5838659591)) (lf 95509714816837451367415836) (lf 1117015867454570708) (lf 16443416757)) (node (lf 29140078370853) (lf 125907840344261) (lf 6510338139) (lf 9445881521099197104318))) (node (node (node (lf 10000375941) (lf 3342661) (lf 10000375941) (lf 10000375941)) (lf 7449485359) (lf 14027432133) (lf 9076870067985174806694)) (node (node (lf 2951695233922430500872) (lf 105563585773596) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 1564823) (lf 14698602707) (lf 140203773255855)) (node (node (lf 33537051025429) (lf 126459138850916) (lf 33537051025429) (lf 33537051025429)) (lf 9298023808194401697948) (lf 14967070931) (lf 16712114393)) (node (lf 1026919682631073957) (lf 43435608825863) (lf 123710025162959) (lf 17249050817))) (node (node (node (lf 10134560903) (lf 3244381) (lf 10134560903) (lf 10134560903)) (lf 1450033) (lf 7449731143) (lf 128108608659625)) (node (node (lf 3025491222364862709779) (lf 125355600674856) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 8254890043) (lf 9003002018649834406084) (lf 1007715)) (node (lf 2214813719) (lf 17114325179) (lf 68725987057741) (lf 16846119099)) (node (lf 1035923583082487942) (lf 963883583378350214) (lf 53332622835744) (lf 3227913))) (node (node (node (lf 110512261111943) (lf 3285391) (lf 110512261111943) (lf 110512261111943)) (lf 11879686289) (lf 53331750412361) (lf 68726792429645)) (node (node (lf 46732801187861) (lf 123158187999296) (lf 46732801187861) (lf 46732801187861)) (lf 35738222026781) (lf 8191327264458147414166) (lf 2056419)) (node (lf 4362346525) (lf 106115557105825) (lf 123709890928845) (lf 9445872513900345131196)) (node (lf 15637749897) (lf 128106595147973) (lf 59930162520101) (lf 3178789)))) (node (node (node (node (lf 1204359) (lf 3309875) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 1794255) (lf 61029808136231)) (node (node (lf 918828892453707908) (lf 1572928) (lf 918828892453707908) (lf 918828892453707908)) (lf 32988906012708) (lf 14027399313) (lf 1648386740300070990)) (node (node (lf 1269787) (lf 139652204838996) (lf 1269787) (lf 1269787)) (lf 139100906021045) (lf 1794139) (lf 16712130775)) (node (lf 55528088969221) (lf 125907571875973) (lf 69825498701903) (lf 17249067261))) (node (node (node (lf 13221666949) (lf 3342663) (lf 13221666949) (lf 13221666949)) (lf 7449600047) (lf 15906480325) (lf 57731273498665)) (node (node (lf 6493974569610265067656) (lf 123155772080156) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1107989973884518550) (lf 1744981) (lf 16040960209)) (node (node (lf 51131384602653) (lf 136354877866086) (lf 51131384602653) (lf 51131384602653)) (lf 69823350956091) (lf 16846119067) (lf 8523849851)) (node (lf 25841275035655) (lf 56630687948871) (lf 140202699579599) (lf 17248821441))) (node (node (node (lf 11208351879) (lf 3318163) (lf 11208351879) (lf 11208351879)) (lf 35737416605737) (lf 4058707078566841466894) (lf 136904835915977)) (node (node (lf 10403111059) (lf 139649252048936) (lf 10403111059) (lf 10403111059)) (lf 4501284810151336230938) (lf 9003002017000365523092) (lf 811059)) (node (lf 4228128791) (lf 35738356260913) (lf 51132995575837) (lf 68727732019261)) (node (lf 26940786647049) (lf 1646665) (lf 8302034753247350751392) (lf 3293455))) (node (node (node (lf 110512261177481) (lf 3187075) (lf 110512261177481) (lf 110512261177481)) (lf 7084346957107568115856) (lf 53331750363153) (lf 1639370194458083372)) (node (node (lf 99516339626131) (lf 138551351017536) (lf 99516339626131) (lf 99516339626131)) (lf 68723570860061) (lf 9076798001593970114710) (lf 1859763)) (node (lf 6510092321) (lf 1613893) (lf 123709890863261) (lf 9445872510601273245884)) (node (lf 483375) (lf 128106595147913) (lf 486445941139456068) (lf 3326245)))) (node (node (node (node (lf 4630585349) (lf 3326269) (lf 4630585349) (lf 4630585349)) (lf 12684992653) (lf 6241787981) (lf 495453140528185382)) (node (node (lf 113259362508934) (lf 1835104) (lf 113259362508934) (lf 113259362508934)) (lf 12685058213) (lf 6107603027) (lf 16040911055)) (node (node (lf 10404369013426366930962) (lf 136353804124246) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 106115557073053) (lf 6376087635) (lf 2089207)) (node (lf 10773348927599370608644) (lf 125908377182341) (lf 6376087639) (lf 141304358969569))) (node (node (node (lf 1543577607) (lf 3260747) (lf 1543577607) (lf 1543577607)) (lf 12819243183) (lf 15906480269) (lf 66527500738633)) (node (node (lf 7674638256168252850312) (lf 138548935098396) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1581225) (lf 51132995510293) (lf 17248919761)) (node (node (lf 103914654638235) (lf 139654620758136) (lf 103914654638235) (lf 103914654638235)) (lf 8523341883) (lf 68725987057755) (lf 8523833403)) (node (lf 1324114368627269638) (lf 118211393167559) (lf 1144037465621446862) (lf 3227907))) (node (node (node (lf 13356032135) (lf 3342691) (lf 13356032135) (lf 13356032135)) (lf 11215841098488869093392) (lf 14966972615) (lf 15638241449)) (node (node (lf 14161240211) (lf 125356405981236) (lf 14161240211) (lf 14161240211)) (lf 16845873339) (lf 51682885648406) (lf 2056437)) (node (lf 1812127759) (lf 292768064666468384) (lf 105181121531399715726917660) (lf 68727664902204)) (node (lf 468400752277372936) (lf 57729796874311) (lf 9445746396616225063072) (lf 3277077))) (node (node (node (lf 900812294115631236) (lf 3342715) (lf 900812294115631236) (lf 900812294115631236)) (lf 3959840787) (lf 123709085573321) (lf 15906676909)) (node (node (lf 117108525670533) (lf 123158724870216) (lf 117108525670533) (lf 117108525670533)) (lf 35738221912093) (lf 123709622509769) (lf 16712114405)) (node (lf 10625756967207516209168) (lf 46734143692805) (lf 139103053717661) (lf 69827176546366)) (node (lf 1532079) (lf 8560262142083443769540) (lf 130307497435301) (lf 3309863)))) (node (node (node (node (lf 9463472261) (lf 3178821) (lf 9463472261) (lf 9463472261)) (lf 1433647) (lf 5167947789) (lf 9076870068535266394310)) (node (node (lf 18143082815497) (lf 2064508) (lf 18143082815497) (lf 18143082815497)) (lf 9002857884217955877012) (lf 6107586579) (lf 16040714415)) (node (node (lf 102265051635858) (lf 126458870415456) (lf 102265051635858) (lf 102265051635858)) (lf 139100905971885) (lf 14967087323) (lf 2039929)) (node (lf 125906229502117) (lf 1026937276964839556) (lf 8523604055) (lf 17249050873))) (node (node (node (lf 2617434119) (lf 3211601) (lf 2617434119) (lf 2617434119)) (lf 12819226767) (lf 6376005711) (lf 13282128667113555558440)) (node (node (lf 1812111379) (lf 109962437656616) (lf 1812111379) (lf 1812111379)) (lf 136352328220840) (lf 50583239688212) (lf 1071986469257216176)) (node (lf 8117288054694580748428) (lf 140200686117051) (lf 68725718605853) (lf 16980599003)) (node (lf 127004935774343) (lf 118210990497927) (lf 53332690051105) (lf 3326211))) (node (node (node (lf 40134925950981) (lf 3309933) (lf 40134925950981) (lf 40134925950981)) (lf 12953460911) (lf 14966972559) (lf 16712016041)) (node (node (lf 46731190509587) (lf 139650057355316) (lf 46731190509587) (lf 46731190509587)) (lf 16845856923) (lf 122610110881991) (lf 2056439)) (node (lf 279240770828025870) (lf 35738154827808) (lf 123709890977949) (lf 139105067049149)) (node (lf 11342766217) (lf 468418346611163144) (lf 15504023779) (lf 3293467))) (node (node (node (lf 86321394720901) (lf 117657408552976) (lf 86321394720901) (lf 86321394720901)) (lf 12148170899) (lf 14027448465) (lf 139104127590605)) (node (node (lf 954862087519248530) (lf 138551887888456) (lf 954862087519248530) (lf 954862087519248530)) (lf 68723570810925) (lf 136904298930389) (lf 16980549845)) (node (lf 123708011454609) (lf 11953868503918762827780) (lf 9298154428528259072156) (lf 140203773386943)) (node (lf 4094042157) (lf 8560262142083443769480) (lf 9003056068993060733092) (lf 3244331))))) (node (node (node (node (node (lf 141838207991812) (lf 3211569) (lf 141838207991812) (lf 141838207991812)) (lf 3984766962290204639244) (lf 181425459019852) (lf 57731273252903)) (node (node (lf 112711552966797) (lf 1277980) (lf 112711552966797) (lf 112711552966797)) (lf 33538661834773) (lf 14027432081) (lf 1957999)) (node (node (lf 14429642899) (lf 126458065109076) (lf 14429642899) (lf 14429642899)) (lf 106115557187741) (lf 1117012018962530504) (lf 9298276040562678857908)) (node (lf 55528357437477) (lf 112713432342661) (lf 53332690001999) (lf 9445881518900173848766))) (node (node (node (lf 11074117765) (lf 3162439) (lf 11074117765) (lf 11074117765)) (lf 4228243495) (lf 14832771277) (lf 1908841)) (node (node (lf 2951695242168969052172) (lf 109961632350236) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 2023615) (lf 14430134419) (lf 1144045712428351662)) (node (node (lf 51129237069845) (lf 136354743648356) (lf 51129237069845) (lf 51129237069845)) (lf 9298023808193998979228) (lf 16846151899) (lf 17249018073)) (node (lf 1026915284316102788) (lf 56630687899719) (lf 140202833862871) (lf 141304224555201))) (node (node (node (lf 11208302727) (lf 3277149) (lf 11208302727) (lf 11208302727)) (lf 35737416622121) (lf 5302181903) (lf 16712016103)) (node (node (lf 10134659219) (lf 126455112319016) (lf 10134659219) (lf 10134659219)) (lf 8254906427) (lf 8117540287063797563540) (lf 1007699)) (node (lf 4228128795) (lf 17114325167) (lf 53332555702301) (lf 1144052860663316666)) (node (lf 1384489) (lf 1035941177416278150) (lf 53332488618016) (lf 3326217))) (node (node (node (lf 92918464454789) (lf 3309935) (lf 92918464454789) (lf 92918464454789)) (lf 12953460905) (lf 53331750412305) (lf 68726792429613)) (node (node (lf 46732801122309) (lf 125357211287616) (lf 46732801122309) (lf 46732801122309)) (lf 68723839311931) (lf 9076798002144061571222) (lf 2056403)) (node (lf 6509830173) (lf 12953460897) (lf 139103322218709) (lf 9445872513900345000124)) (node (lf 8560081976655523119240) (lf 110514274869385) (lf 55531981545509) (lf 3227941)))) (node (node (node (node (lf 9798992004) (lf 3178813) (lf 9798992004) (lf 9798992004)) (lf 12684992677) (lf 14631420108) (lf 495453140528414790)) (node (node (lf 3154255887) (lf 1638472) (lf 3154255887) (lf 3154255887)) (lf 32988906012692) (lf 15101206673) (lf 1648378493358686254)) (node (node (lf 3959660571) (lf 123159664394326) (lf 3959660571) (lf 3959660571)) (lf 139100906021021) (lf 6376104027) (lf 2040055)) (node (lf 55528894341157) (lf 125908377247941) (lf 6510338127) (lf 141304359002337))) (node (node (node (lf 13221798021) (lf 3162443) (lf 13221798021) (lf 13221798021)) (lf 7449468943) (lf 13758931085) (lf 66527500755017)) (node (node (lf 7674566190327676371080) (lf 125354795368476) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1581237) (lf 51132995625029) (lf 16040960177)) (node (node (lf 51129237020685) (lf 138553901154406) (lf 51129237020685) (lf 51129237020685)) (lf 4362592303) (lf 9224371956933029675162) (lf 8389615707)) (node (lf 56628003282983) (lf 56630687883271) (lf 1008928926708973774) (lf 3162371))) (node (node (node (lf 13355835527) (lf 3162467) (lf 13355835527) (lf 13355835527)) (lf 26941055115281) (lf 14027448519) (lf 128108608430249)) (node (node (lf 12013723795) (lf 105565196386356) (lf 12013723795) (lf 12013723795)) (lf 12819341499) (lf 9003002018649834291348) (lf 679987)) (node (lf 6375612439) (lf 35738356260897) (lf 68725718556701) (lf 68727731888189)) (node (lf 216195324652584968) (lf 44535120453701) (lf 9445746397716005191840) (lf 3326223))) (node (node (node (lf 756683911430455428) (lf 3219847) (lf 756683911430455428) (lf 756683911430455428)) (lf 1466419) (lf 12396644407632502292552) (lf 1639378441399271468)) (node (node (lf 117108525670547) (lf 139650862661696) (lf 117108525670547) (lf 117108525670547)) (lf 35738221977645) (lf 123709622509781) (lf 1728691)) (node (lf 35736342732817) (lf 46734412161093) (lf 139103322218653) (lf 2089087)) (node (lf 163831125229612) (lf 119311039013061) (lf 486445941139456036) (lf 3162407)))) (node (node (node (node (lf 2483200005) (lf 3244351) (lf 2483200005) (lf 2483200005)) (lf 15906349229) (lf 7315529805) (lf 128108608413863)) (node (node (lf 113261375774854) (lf 1867876) (lf 113261375774854) (lf 113261375774854)) (lf 12685058197) (lf 5704933395) (lf 16040911023)) (node (node (lf 120407060603027) (lf 138552827412566) (lf 120407060603027) (lf 120407060603027)) (lf 139101174472877) (lf 8255168603) (lf 16577781975)) (node (lf 125905692598437) (lf 1026937276964864197) (lf 8523604059) (lf 17249067233))) (node (node (node (lf 2617319431) (lf 3293515) (lf 2617319431) (lf 2617319431)) (lf 16040468655) (lf 8707854109071898083468) (lf 66527500738601)) (node (node (lf 7674638256168252833928) (lf 139648446742556) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 2040001) (lf 50583239802948) (lf 17248886961)) (node (node (lf 121506840682651) (lf 139654889193596) (lf 121506840682651) (lf 121506840682651)) (lf 8523341871) (lf 53332555816989) (lf 8255135803)) (node (lf 11745435815) (lf 127007486189767) (lf 1144036915530088654) (lf 3252619))) (node (node (node (lf 1122313) (lf 3211625) (lf 1122313) (lf 1122313)) (lf 11215908654132681342992) (lf 16040714439) (lf 136904835899593)) (node (node (lf 7748434236364146507923) (lf 126455917625396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819325083) (lf 47834259308566) (lf 2007267)) (node (lf 4228079639) (lf 35738289143856) (lf 105181121517887267174711324) (lf 68727664771132)) (node (lf 468400752277356552) (lf 44535120437257) (lf 1859683) (lf 3293461))) (node (node (node (lf 24740957921293) (lf 1179664) (lf 24740957921293) (lf 24740957921293)) (lf 1378133375302656018) (lf 14027448521) (lf 16980484301)) (node (node (lf 117110136348821) (lf 125357748158536) (lf 117110136348821) (lf 117110136348821)) (lf 68723839311917) (lf 136904298930391) (lf 16712114389)) (node (lf 106113677893777) (lf 55530236715013) (lf 139103053652125) (lf 69827176415294)) (node (lf 12483674284) (lf 7969930299079227113608) (lf 9003074085041039229124) (lf 3326247)))) (node (node (node (node (lf 10000343173) (lf 3227973) (lf 10000343173) (lf 10000343173)) (lf 3288719399) (lf 7315628109) (lf 9076870068535266394278)) (node (node (lf 26940249612297) (lf 2080894) (lf 26940249612297) (lf 26940249612297)) (lf 1564851) (lf 14430150867) (lf 140203773452495)) (node (node (lf 119857237680274) (lf 136354475212896) (lf 119857237680274) (lf 119857237680274)) (lf 139100905971869) (lf 14832853203) (lf 17249018103)) (node (lf 125905692565637) (lf 1630279) (lf 8523604047) (lf 141304224751841))) (node (node (node (lf 4764917767) (lf 3293521) (lf 4764917767) (lf 4764917767)) (lf 16040583343) (lf 7449747535) (lf 15638257893)) (node (node (lf 3422724115) (lf 116559507521576) (lf 3422724115) (lf 3422724115)) (lf 1531963) (lf 121510599237843) (lf 1153052362329948336)) (node (lf 8117414157133615939732) (lf 12953575599) (lf 53332555767885) (lf 16980598971)) (node (lf 11745419399) (lf 127007083520135) (lf 53332622934096) (lf 3350935))) (node (node (node (lf 40134926016521) (lf 3342701) (lf 40134926016521) (lf 40134926016521)) (lf 11879702673) (lf 16040714383) (lf 15638012073)) (node (node (lf 46732801122323) (lf 109964048269376) (lf 46732801122323) (lf 46732801122323)) (lf 9224227824150620029082) (lf 119311441649815) (lf 2023651)) (node (lf 423372451980984334) (lf 12953575585) (lf 139103053766869) (lf 141304224653533)) (node (lf 11879653541) (lf 468418346611146760) (lf 15436906723) (lf 3326235))) (node (node (node (lf 95117487743109) (lf 123154966773776) (lf 95117487743109) (lf 95117487743109)) (lf 1532083) (lf 123709085556937) (lf 139104127590573)) (node (node (lf 954862087519248516) (lf 139651399532616) (lf 954862087519248516) (lf 954862087519248516)) (lf 68723570810909) (lf 136903762026697) (lf 16980549813)) (node (lf 105563922071696) (lf 11953940561512800755716) (lf 1826911) (lf 9445881521099734106334)) (node (lf 7315267629) (lf 8560262142083443753096) (lf 9003074083391570215076) (lf 3260715))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x134a49cc3a709a5 0x1dda49dc3ad0b0e 0x124c26a493d8e5a 0x1d4c36384b6927f) (w 0xcf41a181f69283 0x250e3638776867b 0x1da24a2c42f0111 0x138a3b4c76d0daa)) (q (w 0xab23b6c7130b5a 0x7dc1a387810476 0x251e3b4830f0642 0x17ee2fd86d70c01) (w 0x180637186ed0c3d 0x1b8e37086e70efd 0x1324338802d0735 0x1bf439e8763098a))) (q (q (w 0xb4c09049498942 0x13524a5c13d0286 0x3bc007494d8d9e 0x1314264802d129f) (w 0x133c36c84c692a3 0x133e39d8762898f 0x124c25c49538dfa 0x255e38984e692ab)) (q (w 0x13aa4acc72d0ead 0xed4272c4e50dc2 0xe2c26544eb8b4a 0x1e2c267495b81f2) (w 0x19c446a44cf8de6 0x1b743b1495d91b6 0x25862ec860e92bf 0x226c44784ff1121)))) (q (q (q (w 0x223c280889492c7 0x1e443b349659136 0x19c44a949678e76 0x23b447788e712d3) (w 0x25a4462496b91c2 0x22fe45f88cd1196 0x172a4b4c86f1061 0x1cec3b3496d8912)) (q (w 0x25c637b872892df 0x17c24b9c6930f01 0x196444b49758d96 0x25e615a888c92ef) (w 0x6ec310497b9112 0x223c44483bb0e2e 0x222432788991126 0x13a24bec899111e))) (q (q (w 0x1b1c3b9497f8776 0x22324c1c4d31303 0x13124c2c8890576 0x1cec3b249878706) (w 0x169c1de84e49313 0x25be3c7896e9317 0x5024c6c383098d 0x19c43b4498f810e)) (q (w 0x1bcc37e89089323 0x200442688369327 0x7da4cac1ef080e 0x112c4c149978d36) (w 0xef4007444b888e 0x1bfc18987669307 0x266e17087669333 0x200e0f787bf1005))))) (q (q (q (q (w 0x13224cec6d909d1 0x1b342f8499f893e 0xc7c37f87669343 0x269639f81f69347) (w 0x13224d3c32906b5 0x103a4d4c5750dfa 0x1da24d5c5610ae6 0x26be2bb89ad8cee)) (q (w 0xe0c2b980ef098d 0x14a629485b29363 0x7da4d9c7190c45 0x198c3b449b5868a) (w 0x26e624984ba936f 0x1ae24ddc7330eed 0x1cf429749bd8ce2 0x27062b585ca937f))) (q (q (w 0x12ea4e1c563081d 0x20040f749c58d9e 0x271e2b789a29003 0x251c4e4c6db0ec5) (w 0x12a408b852e928f 0x272e4a184d4822f 0x27362a482ff0ead 0xa4a4e7c9ab12a1)) (q (w 0x15243ab49d18316 0x275629086f093a7 0x15cc1c180f5098d 0x1284251840f001e) (w 0x15cc4c649d7939e 0x276e298875693b3 0x1d5a4eec2b31115 0x1bc42a489df8e56)))) (q (q (q (w 0x273c17982a1110e 0x2774391849f113a 0x273e1c485fc8e47 0x27860c1818b112e) (w 0xffa4f1c7450de1 0x279e1c189e58902 0x1bdc4f082ff0519 0x1d5a4f0c79d113a)) (q (w 0x15244f089e98d92 0x2224178879d113a 0x222c15b82b9111a 0x278637b84ff0e52) (w 0x1bc24f5c6cf051d 0xacc4f049ed8542 0xedc27f89d7110e 0x186430b80550e16))) (q (q (w 0x1bdc4f649d78dee 0x27be2c484d293c3 0xa8c4f8c789113e 0x27861cf89e10922) (w 0xbfc44687a11139 0x1e7439447a185e2 0x134a4fac6f713e7 0x274c44e49f78b16)) (q (w 0x11544f0872b13ea 0x1e8402a84d1078a 0x3a3d0c6f70e52 0x139c01689d3818e) (w 0x148429384c50992 0x127c20789ed093e 0x1543d088930782 0x1bdc4eb86190c36)))))) (q (q (q (q (q (w 0x1e8644586170e16 0xadc446879d0e45 0xf1420486f70e52 0x186402a87a10812) (w 0x1c8e30b870b13ae 0x16243d0c16d0b85 0x27b6179875693c3 0x15d444e82b7111a)) (q (w 0x1b9c39589510a62 0x221c44586f700aa 0x25a443047238e46 0x25a63478951880e) (w 0x224c1e2845513e1 0xa843788491093e 0x27c602a839f0546 0x27c24fac18303a1))) (q (q (w 0x1c8c38586190c36 0x1ca2391c6f713ae 0xacc39149f18f26 0x27e6199835a8e47) (w 0x1b0412289fb82da 0x227c151878693fb 0x1dfa4fec70b13fa 0xadc44649ff8e76)) (q (w 0x1c9e39389fd1403 0x1ed24fec05f10ed 0x1c3fe8a0390d6 0xc3418e81f6940b) (w 0x281e199893c861b 0x101c0038a031065 0x282633187549407 0x17ba505c86b1065)))) (q (q (q (w 0x11543934a0d8d8a 0x1c8c27983c5089e 0x186c30b805513ae 0x1c9e1b984b68e47) (w 0x2ba4ebc49313dd 0xc840fb4a0f8106 0x15dc4e14a11861e 0x28560c585f09427)) (q (w 0x35a3dec7bf0f79 0x1b2c2f640d784fa 0xbcc4ee47bf896e 0x286613f86f0942f) (w 0x22442a08a170ead 0x1cb43d5888d0e46 0x1e7444e8793113e 0x285e0c581d08f57))) (q (q (w 0x12ea503c57f140d 0x1cf43784a1b8d96 0x287e07284b8943b 0x1a0c0fb4a218a86) (w 0x1d9c39e873f081e 0x1a0e5098a110ed2 0x124c511c39f13dd 0x221a512c7231122)) (q (w 0xbcc178889d0d06 0x22742a08752944f 0x10a4331840f0e7a 0x28a639586c10d76) (w 0x186c514824506b9 0x223451387231122 0xf044ee81c1056e 0x1ca426d82a10de2))))) (q (q (q (q (w 0x224c30b870b0f56 0x22340b68619144a 0x27b2150c89f056e 0x18e42f844db8e5a) (w 0x136c50046198316 0x227437c888b0a82 0x224444f82a10de6 0xa8c3c042a18e46)) (q (w 0xa8c4ef8780944b 0xadc4ee888d05e6 0x1c8c44882a10a82 0x1c8e3d5870b0c36) (w 0x22724efc73b1449 0x1eac15089df0e46 0x17da150c61b0e16 0xb841b547238ce6))) (q (q (w 0x19ec20747ab82c2 0x277e36086bb089e 0x2896360820d0d71 0x1e0426e86d50e51) (w 0x13cc3944a278f0e 0x28943424a298dee 0xfa45124a2b8d72 0x28be3a181f6945b)) (q (w 0x171a518c44f0d81 0x198c3a94a3388c6 0x1a51bc5f9146b 0x17da3dac7b70f6a) (w 0xadc47147b78dea 0x28ee1b984bc9473 0x28f614886cf0971 0x1d5a51fc5910b85)))) (q (q (q (w 0x12944f14a4185c2 0x290e401886893c7 0x7da522c41b0ea5 0x28140f74a478372) (w 0x1ff63fe81ee940b 0x292625c86c70ea5 0x101a525c6c50bd9 0xc2c0fb48339066)) (q (w 0x1b1c3ab430b8636 0x24da527c4b7149b 0x17e2528c7930f3a 0x27141484a538ce2) (w 0x295e040821a94ab 0x1dda52cc67f0bf1 0x1ebc0034a5b8d92 0x150c2e147af8f62))) (q (q (w 0x29761a087808f63 0x170a52fc10109b1 0xdb425b4a618afe 0x299613f82de94c7) (w 0xc8a533c73b0f01 0xcb45214a69842e 0x1dcc3bb822d0d1e 0x29b61ca85fc94d7)) (q (w 0x2ca504c2f31411 0x27a41474a6f8102 0x29ce36789ee94e3 0x131a53ac72d1399) (w 0x27444574a77872a 0x29ee2c8893c94f3 0x29f646085891199 0xa3a53fc1bb1175))))))) (q (q (q (q (q (q (w 0x59c2e14a8181ca 0x2a1624f84e69507 0xb7616e82db0de1 0xd72543c58b0f41) (w 0x7cc1934a8984a6 0x5842e84325864a 0x28b41e243278a62 0x1b5451784550e52)) (q (w 0xa8c51387810f0e 0x185c02a870b0382 0x60c14946178c36 0x185e30b889e944f) (w 0x248a516c36d098d 0x2a2e30b82a10f52 0x2a2a546c49f0995 0x1dda30bc6170f26))) (q (q (w 0x2a3e2ce8a8b8666 0x2a4617f854f0ead 0xa44549c6cd0bdd 0x2a5e2a78954952b) (w 0x10a636084290d75 0x2a6626b86cb0c1d 0x265254dc54f0971 0xfda54ec10f0222)) (q (w 0x86a54fc4f50912 0xd22550c2630d52 0x42a551c1f103e6 0x138a552c00b0012) (w 0x13a2553c4a50b42 0x1c6c0838aa9894e 0x263e2b6898e9557 0x1e0a556c107001d)))) (q (q (q (w 0x2abe38d83410b4e 0xc1e183831503ed 0x2ac6344868b1329 0xffa559c6cb0c25) (w 0x177430f4ab58912 0x2ae623f85d4956f 0x199c3ac4abb8ad6 0x16942e943018602)) (q (w 0x15742e74abd88f2 0xe9c26c4abf8b42 0x2a162778a849583 0x1872561c36d0be1) (w 0x1e6c5574ac58d0e 0x2b1e03783fc955f 0x2b2631d863111f1 0x1882565c6710ec9))) (q (q (w 0x1b943c04acd8092 0x1dfa567c7110c4a 0x1ef40034ad18d26 0x18fc38b86208f7b) (w 0x1b4c52e4ad38bba 0xe9c30a4a5d8daa 0x26d61a389b495ab 0x255a56bc5d90c21)) (q (w 0xb5437849578b4e 0xbe42a7895895b3 0x2b763d1876695b7 0xe9c56fc5d90c25) (w 0x2b8e3968a8e95c3 0xff2572ca2f0f01 0x1322573c4890c92 0xe142fb4ae98ace))))) (q (q (q (q (w 0xc240fb4aeb8ce6 0xe7c5624aed862e 0x2a6e0728a9a958b 0x1dd2577c5dd0c39) (w 0xefc5734af18e5a 0x1e0c34d8a2e95cf 0x282c40f4af38f0e 0x17fa505c37f080e)) (q (w 0x2bde3b18af58dca 0x1e163c286dd0f0d 0x69a3c3c59d1279 0x251257cc0270422) (w 0x13d427549458052 0x28a63868a2889d7 0x273a4c5c4f51315 0x1bec52c49cf8e02))) (q (q (w 0x29b63808a6c94b3 0x2bda570c62b15c1 0x16642254af78df6 0x251e39d89468897) (w 0x1a3ddc7bb000d 0x1ee400347b38f66 0x1ee63fc81ee800f 0x7ba3fcc7fb03dd)) (q (w 0x202c13b41ef8ffe 0x9de40682768ff7 0x101a3ffc82f080d 0x20d4203480b9062) (w 0x20be41b8406901b 0x176a203c839080d 0x21542ed483190a2 0x20de42985da906b)))) (q (q (q (w 0x1ce22edc84f0bb5 0x21d439c483990e2 0x1ce64398738909f 0x209a3f7c86d0fdd) (w 0x21b43dc482790da 0x1ffe43687fe8f73 0x1eca2edc86d0bb5 0x21bc3fc47b390de)) (q (w 0x202e437880a8ff3 0x1f4a3e2c86b0f89 0x21ac3f347d390d6 0x1fce43587f28fcf) (w 0x20aa40fc86b103d 0x21ac3fd482b90d6 0x20c643588308ff7 0x20823f4c8650fd1))) (q (q (w 0x2194003482190ca 0x7be43281ee800f 0x1f32406c8651019 0x21343eb47cd909a) (w 0x1f7642687dc8faf 0x20fa411c84d1045 0x2134424483f909a 0x1eee42687ba9093)) (q (w 0x1f3a417c84d105d 0x206c3f647cf9036 0x1f7e40d87de8fdb 0x1f1a3fbc81b0fed) (w 0x206c3ec47c79036 0x205640d88148fb3 0x25223f1c81b0fc5 0x1c544a3481b8816)))))) (q (q (q (q (q (w 0x21460c58a94909b 0xa32429c18b0be5 0x3a42ac18b1342 0x131c25188658716) (w 0x21ae37e85670992 0x21b617882f31169 0x21be31d863711ed 0x21c613982711409)) (q (w 0x1224329838907fd 0x12241c683fe90e7 0x1c6431048758ca6 0xc8a4a4c1bb128f) (w 0x1d8c361873f04c2 0x195437d86710ed2 0x19cc24186b89343 0x2bee2d4840e952b))) (q (q (w 0x85c3b34afd8b46 0x2c06199835895ff 0xe9c46b4b0385e2 0x1a4c35d4b0591a2) (w 0xea43da4b078c96 0x2c2626a84d90936 0x2c2e2cd8595105d 0x2c3647f86351255)) (q (w 0x2c3e17982f91145 0x16a4588c4790b95 0x24a431a88fc9627 0x1a4c0dd861e962b) (w 0x2c5e38a86550bba 0xdf258cc36d0999 0x2be40a14b1b903a 0x17bc3628752963b)))) (q (q (q (w 0x125c24a8a02963f 0x2c8e4e2828e9643 0x1da43b3820d1349 0x6bc0d88a04841b) (w 0x2c9639d8782934b 0x2c9e0c181ab03a1 0x13a24ddc5831375 0x16142e14b298dce)) (q (w 0x2cb629984b69657 0x2c92597c5830b85 0x14c44db4b318e26 0x2cd62998b2a9667) (w 0x204a59bc73f0ecd 0x2cba182c30503de 0x10bc0464b2f8a6e 0x2ce62188766811b))) (q (q (w 0x261a59dc3b50ed9 0x1a405b4b3d8ae2 0x1e445924b3f80fa 0x2d0e29884b89683) (w 0x22c25a2c3350eed 0xe6a5a3c8a70776 0x50c266842f0052 0x1d5a217c70501ee)) (q (w 0xbb61768b498e62 0x256a5a5c7130f11 0x424556495b8e0a 0x8841128774969b) (w 0x8841128778969f 0x2d4e3c8898896a3 0x19ba5aac2790539 0x105c5abc7ff10b2))))) (q (q (q (q (w 0x7fc5ab4b5983fe 0x95c3dc880496b7 0x2d7e00c85f296bb 0x11c45b0c7ff1075) (w 0x1c5c1dd84e296c7 0x2d9e0ff866e96cb 0x641be87bd1049 0x127c27884e696d3)) (q (w 0x2db63c689fe96d7 0x1d6a5b7c78d1661 0xde43df4b7183fa 0xb9c5a44b738cca) (w 0x104c525875296eb 0x17943684b778cca 0x2dee01f861296f3 0x2df6112821f15ad))) (q (q (w 0x2c825bfc5d90bdd 0x2e0625c84bd06f2 0x110c5c1c4490c1d 0x2dee01e8b7a970b) (w 0x17b25c3c6930d81 0x4540af4b898bb2 0x2d7e0c68b5e9717 0x17ca5c6c4651065)) (q (w 0x1d9a5c7c419083e 0x2d6a5c8c29d0dd2 0x200c42f4b5b883e 0x1dda5cacb671727) (w 0x23ba5cbc32d0e6a 0x24da5ccc78d0f4a 0x2e665cc88ed0f32 0x2e425cdc41f0bd9)))) (q (q (q (w 0x1a4c3c24b918dfe 0x2e7e1dd861c973b 0x2dea5d0c6930c92 0x127c2664ba38bb2) (w 0x21643f781b4974b 0x2ea63318762974f 0x16342e2843f0ee5 0x199c0fe87549757)) (q (w 0x2ebe1968358975b 0x1d525bcc74b16f1 0x11941ee4a4b9496 0x2ece22085c49763) (w 0x17ca5dac02f001d 0x17643684bb78ea2 0xb9c19583589773 0x2e2e1118b8a9777))) (q (q (w 0x2eb63338a0d1759 0x1b425dec1c10559 0x5c0e94bbf8962 0x2dc60ff8b709783) (w 0x25fa5e1c6930f11 0xd6a5e2c49f09e2 0x1e343b34bc7865e 0x2f2e37f8bc98e76)) (q (w 0x2d525e6c79906d5 0xca43bb4b1d963a 0xab402a84ec979f 0x2f4e0c185f297a3) (w 0x2f5620984170f7d 0x6d25ebc8630d1d 0x1cd43ba4bd98fe6 0x132c215857a97b7)))))))) (q (q (q (q (q (q (q (w 0x2f7e34c89fe97bb 0x1bfc18e86791311 0x4040d582ac97c3 0x104c20b894097c7) (w 0x20bc42e866c97cb 0x2fa6434868e97cf 0x2fae04086790435 0x1d5a5f6c5410b85)) (q (w 0x1a4c30f4bef8e5e 0xb9c5d74bf18c92 0x91c1268800975f 0x1a5c0e0861e97e7) (w 0x2fde3c68be097eb 0x17125fcc0970161 0x1b943c44bfb88ca 0xef408484e897fb))) (q (q (w 0x26d43c14bff8e36 0x2f8639d878d17c2 0xf6a600c2e506b1 0x2e5c4ca4c0386da) (w 0x301e092851a980b 0x1de2604c495096d 0x1cfc3b54c0b8666 0x1e6419e8af2981b)) (q (w 0x97419e8ae4981f 0x1d4a572c79904c6 0x1a4c2144c118cca 0x1a4c5728c138c92) (w 0x127c5b24c158f32 0x1a1c3b94b6589e2 0x187411d81f6982f 0x19e4372873f0c42)))) (q (q (q (w 0xff260cc7690ece 0x30763248c1b8776 0x307e23b8481081d 0x1324265842b0735) (w 0x308e39f87649843 0x188a612c43f16c5 0x300c2654c278d2e 0x30a629885c29807)) (q (w 0x1324265842b081d 0x16342c1882e9857 0x2cb624a8b2c8b07 0x30b624f84f30991) (w 0x2622617c7931451 0x115c3c44c318f16 0x11ae23585c69867 0x7da61ac5490b85))) (q (q (w 0x13b261bc26304ba 0xed42074c39873e 0xa7457c813a9877 0x30fe12f80b2987b) (w 0x256a620c0f1001d 0x8c1fa4c43893e 0xe741fa4c4587fa 0x312607884ca988f)) (q (w 0xfda59ccb391861 0x4242724c4b808a 0x129c00743bd877a 0x313e3968772989b) (w 0x50a628c6991455 0x1a6c3c04c538106 0x19dc2b8895298ab 0x2be4377829c98af))))) (q (q (q (q (w 0x27c638489f098b3 0x2f1a520c72b1481 0xbdc1ae4bc78496 0x31765be835a98b7) (w 0x17b25c1c3a31705 0xe6a62fc3710cca 0x163c2e24c61885a 0x2e142e24c6388ca)) (q (w 0xdfc411885c970b 0x81400c8c658cda 0xde44a04c678972 0x10ec30749418cca) (w 0x2e165c28c69887e 0x1d6a430c8610d21 0x16ac2714c6b8cc6 0x2e863898ba098db))) (q (q (w 0x1b143c486870c21 0x187a637c7570e56 0x1c243b7861d0c2e 0x31c617987548c2f) (w 0x14c22a84e10789 0x31d6066812098e7 0x171263bc389034d 0x5c43d84c7988da)) (q (w 0x31f623a85d298f7 0x132a63fc4550795 0x1c545334c818dee 0x32163d187629907) (w 0x1d8a643c57f09a5 0x1cf4644c6fb0ce2 0x1c443498ae49917 0x32361b983da95cb)))) (q (q (q (w 0x1b0a566c0471599 0x198c2f64c8f8ce6 0x324e33c87689923 0x15411d861b0389) (w 0x325e3c88a66992b 0x32662738455078d 0x326e45e862f118d 0xdfa63bc38b18ed)) (q (w 0x2da64ec7af103a 0x162c2df4c9f8102 0x2ace55989389943 0x328e33a819d0bf1) (w 0xa8630e82a10c3d 0x5b4652c58b0b89 0x32a62ee85f8994f 0x32ae23287d9080d))) (q (q (w 0x32b632085dd0f6d 0x3a657c49f09d1 0x31dc26340ed81da 0x17741504c7789fe) (w 0x1132658c70b0c82 0x127c262444b8896 0x32ce3848b24889b 0x32d627d83890989)) (q (w 0x7124cfc4ef133d 0x159c3b44cb78466 0x32ee24486c29973 0x170a076c0f301d9) (w 0xd7265ec5350b02 0x174a65fc2f716e2 0x12e2660c4f50912 0x1bc2661c50f0a2a)))))) (q (q (q (q (q (w 0x331e37a8cc58bba 0x3326262802d0991 0x1ea42e54ccb8dee 0x333e2c48c7a999b) (w 0x172a668c69b0f09 0x131a669c48909ea 0x174266ac0f50716 0x33663d18cd7891e)) (q (w 0x18725e1c7111785 0x1c4434f8cdb876e 0x2b463888ad099bb 0x2e7a042c0851295) (w 0x16a43c24b9f8e2e 0x1bec5654cdf8d32 0x338610981a29597 0x25fa671c3190ed1))) (q (q (w 0xc643b3497f8e2e 0x17d62fa84cc99cb 0x3112673c3890995 0x311a674c3bb0912) (w 0x13d433b8c47988a 0x271a675ccbb0912 0x1bf457449c78e76 0x139c22a84e899db)) (q (w 0x1c3427984e699df 0x33ce32d89f099e3 0x33d627484550b65 0x1ca2659c78b1965) (w 0x10ac2654cf78e16 0x2f742644cf98992 0x33ee2d68cf097bb 0xd6a67ec6990f09)))) (q (q (q (w 0x191c3944cff84a6 0x190467b4d018e16 0x138c02984e69a07 0x341e0b6835a9a0b) (w 0x1c3424f84f31a09 0x1bcc38689f29a13 0x342e4d7839893e7 0x1c3427b87a90e51)) (q (w 0x14a629484ec9a1b 0x185a687c4830ba9 0xa542fc46178d26 0xe6a689c7651a23) (w 0x1b0268ac6710cee 0x1c046734d1784d2 0x13c437e8b3c99cf 0x11dc1ff4b3d893e))) (q (q (w 0x346e23185be9a33 0x330268ec47f0b99 0x169c2e54d1f8b4e 0x348e25184c89a43) (w 0x1afa611c6711845 0x128c6734d25846a 0x26fe2d089be9a4f 0x34a62d187410a5d)) (q (w 0x1d8a695cd05001d 0xeec3114d2d8dce 0x12946824d2f8e2e 0x34ce179828c9a63) (w 0x264269ac083016d 0xc7c5654d37863e 0xe241fa4d398e76 0x34ee1da84770ca6))))) (q (q (q (q (w 0x1aea69ec1830bf5 0x71c3304d3f8d3a 0x350e34c86c09a83 0x138a6a2c58b0b85) (w 0x150425b4d47878e 0x352e0b683589a93 0xab2226c3890899 0x12942734d4d8652)) (q (w 0x354637585f69a9f 0x17da6a9c73b155d 0x1b6437585fd19c2 0x355633a85fa99c3) (w 0x26426abc59d09a5 0x1c6c1564d598f46 0x19c43c687629ab7 0x1a426aec6fb0e76))) (q (q (w 0x14c45d44d5f8456 0x1bf42624ba98bda 0x1e3c4a94d618ace 0x102c2d94d638ace) (w 0x359e0b28b029acb 0x1af26b4c5310ed5 0x16a45ef4d6b884a 0x84610881a297bf)) (q (w 0x35b6239883f0fe9 0xd626b7c6750bf1 0x10b41ce4d7185e6 0x31426b9c3f5188a) (w 0x31463cb840908f2 0x139427383c31899 0x20c09e4c4d8e2e 0x96435d4d758ada)))) (q (q (q (w 0x35de3b48a110d2e 0xf2a6bcc49309ad 0xfd41ff84570092 0x35f6388861c9af7) (w 0x35fe20f850f080d 0x28625e2c7171789 0x1c443114a198e32 0x13f44b846238d26)) (q (w 0x360601781a292e3 0x1b942fc87b7041e 0x1e7433889910ec6 0x184c11581b29b07) (w 0x17744a441b38c1e 0xc643d287689b0b 0x7dc5088c0c9b0f 0x37c07387bc981b))) (q (q (w 0x362e2a08a4e9b13 0x26fe2ad84a5137d 0x7da641c9b51905 0x1d9c3b18217059e) (w 0x21c6438828e9b1b 0x31b2226c7010899 0x1d5a636c713094a 0x5ac2e24d8f85fa)) (q (w 0x1a042ff4d9188da 0x36163228d849b27 0xec24c3c565130d 0x20bc39c4d958876) (w 0x167419989ca9b2f 0x36663638a8e9397 0xbe46cdc16506b1 0x310e2788c429b3b))))))) (q (q (q (q (q (q (w 0x2c026cfc3730be1 0x70455b4da185c2 0x368e33185ee956f 0x12da6d2c3bb15a5) (w 0x260426a4d699ad2 0x369e2ee8ba09303 0x29626d4c6771311 0x13c46734dab833a)) (q (w 0x1c445334dad893e 0x106c1ec4daf8d26 0x1a1c2bf87849b63 0x36d621683989b67) (w 0x36de39685890ee5 0x1d526dcc54112a9 0x1e5c5ce4dbb8cda 0x309e0dc8c269b7b))) (q (q (w 0xf126dfc3cf0b7d 0x13326e0c61f08ae 0x25226e1c7010712 0x5dc5e64dc19b82) (w 0x37162808728979b 0x26da531c53114c5 0x208440949b785c2 0x1d9a409c30306fe)) (q (w 0x1c3c4b84dc78ade 0x372e2618cac9b93 0x28b26e6c6e70999 0x15d43b34a2d81b2) (w 0x374634d8aec9b9f 0x1b426e9c4510ba9 0x10542ab4dd58e66 0x122427d85d49baf)))) (q (q (q (w 0x10ec36389ee9bb3 0x1c6455b4bab9756 0x185e3238616956f 0x2cca6edc5410ead) (w 0xbc1cc4b3385c2 0x19e43498c829bbb 0x19dc24186c29bbf 0x1bf42778ae89bc3)) (q (w 0xc644d74ae9893e 0x5e42458b3e9bc7 0x30c63798c30967f 0x33c2616c6f71859) (w 0x1e346d74cf1893e 0x1136278844c9b5f 0x21ca6f1c7a51bc5 0x1e5c589487389f6))) (q (q (w 0x2b7e3148ade9627 0x2e8a6f2c62915ad 0x1c2c1504ba38c52 0x33ee24f8cfa8543) (w 0x308a65ac7011969 0x1c2c6634c238df6 0x34e63c68d38998f 0x34ea6bac1791ae9)) (q (w 0x192c6134d3b89e2 0x206e2af881a984f 0x2dfa435c4fb10d5 0x152c4a04de78c52) (w 0x2ce639d8b389283 0x25aa5e3c169178d 0x1c545f0496b9732 0x30563888c1497c3))))) (q (q (q (q (w 0x360a608c4151821 0x7ec5d64d838dea 0x33ae3d18cea975b 0x1d26bbc64b1aed) (w 0x3fa039c0730012 0x16d203ac0fd0016 0x2ce207ec5b1081a 0x152c5b940ff8f16)) (q (w 0x16d620a8bd48b63 0x2dda59cc6511b05 0x152c5f24b73882a 0x18c431b892496ef) (w 0x2aa60638aa897ab 0x2f96299853f080d 0x34da50ac5d91429 0x1b9c2fa4d378ade))) (q (q (w 0x15d43b387691722 0x103a2fac0f7063e 0x77c1f786c10d3a 0x10b40d3839b03c6) (w 0x132426681f7005e 0x1b9c39f873d0426 0xc7c4d18b910ed2 0x69e37e857501ee)) (q (w 0x223a0f1cac91935 0x18a450a49fd93fa 0x1c9c59988529937 0x1a426c1c63510aa) (w 0x644148486390c6 0x37a63c789fe8323 0x1b0a66bc79719ad 0x1d8a6f5c67904ca)))) (q (q (q (w 0x1a541504b439686 0x37be21687689bdb 0x17e46f8c42b1bb9 0x12ec6c48be49be7) (w 0x12242834df58e4e 0x183a6fbc5cf0ba2 0x37ee2ec8df9874e 0x37f639d87150de1)) (q (w 0xc7633c831d0ed1 0x156c6ffc56b081d 0x122427d85ca9c03 0x15a40bd85d49c07) (w 0x38163d6848909f6 0x1cdc08981590599 0x381e1d384d68227 0x1322620c0f91881))) (q (q (w 0x310426683e387c6 0x101c29c84b69c13 0x152c52284b69c17 0x1ebc3e880e89c1b) (w 0x38460fd81949c1f 0x384e2c8858b1231 0x21e270ac5d91239 0x173a43cc16702d6)) (q (w 0x1e2c4ff4dd39ba6 0x1c4c2d384ec9c2f 0x120c2b685d09c33 0x38762778d609c37) (w 0x387e23a85a90ba1 0x388639985930ee5 0x1332711c82d0761 0x170a712c6d70dd6)))))) (q (q (q (q (q (w 0x16ba713c5c5082a 0x11944ca4e298a3a 0x226c27988929c57 0x38be40688469c5b) (w 0xccc6a54dd79bae 0x38ce1d586129c63 0x2d8c71ac2511329 0x38e6048815e9c6f)) (q (w 0x38b638e8e2d1121 0x17740dd86450c3d 0x17bc20d866e9c77 0x38f60c585d9142a) (w 0x38fe10982090d79 0x1faa720c7af0f81 0x2e2a721c1930f76 0x1eec3da88010fb6))) (q (q (w 0x385e3848e169717 0x365a722c5990ef1 0x2e063688b810a22 0x1b4441c85890ef1) (w 0x19dc24086b89073 0x391e21d8a029b2f 0x392623283a107b1 0xdaa725c1711869)) (q (w 0x41c2734e4d82ee 0x1b0a727c4a70e36 0x1dac44e4e518ce2 0x37ba729c5310a82) (w 0x1cf42bc4def8856 0xa4272ac7650ed2 0x374464b4e578316 0x272637489c89ba3)))) (q (q (q (w 0x86610c82170285 0x154e3ff88430aa5 0xa3414780171c85 0x16641d084d29c87) (w 0xea46c488349cb3 0x7d41914e5b874e 0x2ec7074e5d83e2 0x161c2c088329cbf)) (q (w 0x398e112868e9cc3 0x39962a780e514e1 0x2a02733c9b50f11 0xdbc5014a8185e2) (w 0x39ae2a087a09cd3 0xe2c263801f07ed 0xa4436686189cdb 0x39c60c58a3c9cdf))) (q (q (w 0x24f271dc7191c75 0x18fc30f4e739c26 0x20cc41583b09ceb 0x24f42cb8ab09cef) (w 0x5f42ea4e798eea 0x39f638887809cf7 0x1d4a711c7bd1c45 0x200c5f44e7f8e5a)) (q (w 0xab41cf8a5e97d3 0x3a0638c862514bf 0x3a0e2fc8d810bed 0xd5a64bc711192d) (w 0x14041e24e858666 0x127c70e4e8789ee 0x1bf424f8cc89c3b 0x2b0c2664e898ace))))) (q (q (q (q (w 0x3a2e29884b69587 0x12f2746ca630ed5 0x40c3de4e8f8516 0x80410285ee9d23) (w 0x3a5611689949d27 0x3a5e17182ef1005 0x3a660a08025027d 0x3a6e13882731349)) (q (w 0x351a74ec33315e1 0xbdc4ca4e9f9a0a 0x3a8e1b98a149d43 0x1ae2752c18903ad) (w 0xe9c5594ea78f2e 0x390672080629567 0x3aa639785390ea5 0x74214fc29f0de1))) (q (q (w 0x5a41ae4eab934a 0x3abe39687549d5b 0x1fd2758c2f31c61 0x14d45584eb38f76) (w 0x24e43658df89d6b 0x3ae624984b69d6f 0xa3275dc6cf1271 0x13c1e34ebd8316)) (q (w 0x3b061b984ba9d7f 0xa32761c02b0345 0x1a243b94ec584e2 0x14e46044ec78b1a) (w 0x164c2694ec986e6 0xd72765c3a70932 0x9340eb4ecd97e6 0x2d842394ecf830e)))) (q (q (q (w 0x6341bd85f096c3 0x6c41d78ade9da3 0x2f6e1968bda9da7 0x173276ac22b1005) (w 0x143c3a94ed78916 0xbac3aa4ed98e5e 0x17ac1464edb8e62 0x3b7e00987b49dbb)) (q (w 0x2002770c53f0b8d 0x3832771c331065a 0x1c641564ee58926 0x3ba622284069dcf) (w 0x3bae3d3856f19c5 0x17ea53bc0f514ed 0x1afa1f3c3ed07ce 0x389c71543ed891e))) (q (q (w 0x329c4dd824d048e 0x3bb619989fb02da 0x2152777c463194d 0x1b143084ef186e6) (w 0x3bd621f89949de7 0x1842235c54508d5 0x38ca77bc227045a 0x59c3d84e338362)) (q (w 0x62c1b98e6e8f63 0x2f1c23389949cdf 0x25d61b989749df3 0x288277dc17319fd) (w 0x1ed277eca810d9e 0x1040ea4eff81ce 0x327a780c3b10072 0x22540b488770916))))))))) (q (q (q (q (q (q (q (q (w 0xbd47714c9f82c2 0xfc72f4f0386ba 0x124c49f84d31e0b 0x3c0405d8d789e0f) (w 0x20cc3ec882b01d2 0x6340eb47d9880e 0x4a41ab4f098026 0x1e3c5924f0b86b6)) (q (w 0x208c7718e449e1b 0x371a787c37f1416 0x146a6e3c7a3063e 0x2e6c25b42c98592) (w 0x11143484b9b86f2 0x379c0e48ad715be 0x2df442f886916ce 0x20941bf8e0a9e23))) (q (q (w 0x3c4e34886109c17 0x2b5c0e881871561 0x134c2228c4e9e2b 0x211c2aa4f178b32) (w 0x12242824f19901a 0x155278dc3fb07f2 0x36542694f1d880a 0x3c863cb87849e3f)) (q (w 0x20ca5f7c53917dd 0x389c2e1843b0a66 0x3c8e24985c509a6 0x3c965f285b50b8d) (w 0x12da793c6670ea9 0xb2413b4f2986f2 0x87c0da42c98d92 0x74a795c1d303ae)))) (q (q (q (w 0xabc45d4f2d8082 0x3cc642185549e5f 0x3cce3b5872b0ee5 0x122c32987a31ca1) (w 0x34de3d18d369ca3 0x265442c87311b75 0x1d5279ac5390ffe 0x7a40da4f378e62)) (q (w 0x3cac708819503aa 0x3cee3fb8f2a9e73 0x3cc63ff8f351e61 0x322418f873b116d) (w 0xb0c0ae4f3d9322 0x2fcc048832b06b2 0x1ce43684f3f848e 0x1fc43f58f388e73))) (q (q (w 0x7527a0c7b30f76 0x3272708c1d31c22 0x7527a1c01507a6 0x19c457b4f458456) (w 0x2fcc781835a9e8f 0xa4a7a4cb971e07 0x3d360c58f4b85e2 0xa4c7a7c2050cdd)) (q (w 0x313c22289949ea3 0x9de3dd82769ea7 0x11243f8860f1e55 0x75c10f89950ff2) (w 0x14447744f5583a6 0x1eec77187770ef2 0x15c3248f1a9dd3 0x24f41168f529e37))))) (q (q (q (q (w 0x7a41814f53989e 0x1444547888c9eaf 0x1dcc3958dc69eb3 0x155442187ff088a) (w 0x22542698419110e 0x3b8a6e3c89d0dfe 0x4b403183571d9e 0x1f1c5f98f4902de)) (q (w 0x4b65cb8407105e 0x124c25c853115b9 0x2b763b9872b112a 0xc340e082791dcd) (w 0x391444c832915ba 0x371c0968445075a 0x1064080889d0dfe 0x24fc269803f0972))) (q (q (w 0x124c25d837306f6 0x2b7617b8f26825b 0x2e5c096872d1ea6 0x1064269888b111a) (w 0x3d6424984b90976 0x271a096c4930972 0x227c443889d0f1e 0x14e44e3c88b112a)) (q (w 0x3a442034dc78a76 0x1e02773c03f1d23 0x28943728f27936a 0x122432486931afa) (w 0x12ec1b9888f0f2e 0x226438888950926 0x24fc44f8ee7075a 0xdec269839f0832)))) (q (q (q (w 0x12e425d812d1b8e 0x12241fa412d8926 0x19dc2074dc78c92 0x3d66157888a9dcf) (w 0x1824368412d825a 0x10142888e210762 0x3ce40b780629eb7 0x282c2aa83ad1e92)) (q (w 0x1fb43e388451eb6 0x208c40f87ef104e 0xdfc061881d104a 0x134c01f8419193a) (w 0x1fb62888a8e8f8f 0x20cc3f287f31e71 0xe9c3f687e58ffe 0x10643e383a107a6))) (q (q (w 0x24fc24984d3007e 0x19c432986c28f8f 0x94c72888768fdb 0x6c44781d7048a) (w 0x22743e38375002a 0x6d23e3c897112a 0x80c3fb81d10c1a 0xbdc2228755080e)) (q (w 0x313c39681e9049a 0x2e5c3e385391ea6 0x124c269803f0832 0x1cec64447c7927e) (w 0x2274413c78f0fdf 0x227c44b88950a62 0x40c64e48458f8e 0xe9c3f24e51807e)))))) (q (q (q (q (q (w 0xfc72883a107a6 0x39462d1840e8fcb 0x1b0c70f8cd70ce6 0x122c0bc87970ca6) (w 0x75c122825310ee 0xdd400a801b111e 0x2a5c29c88870fca 0x24fc3e3889f108a)) (q (w 0x12ec20c853109a6 0x225c44a84930972 0x1f96157888c8f8f 0x23523e3c88b0f8e) (w 0x234c46d88dd104e 0x182c79d8834904f 0xb9c798484583a6 0x3cda70fc539132a))) (q (q (w 0xe845014f3185ce 0x4b43e34f3b86ea 0x1f1e3de8ee8825b 0x268c35a86b107e9) (w 0xc7c37f85311ca6 0x150444e8543110e 0x2fcc3068f148d63 0x1dcc222882f1cee)) (q (w 0xe7c5cb86b10e56 0x1ac6446888f0a66 0xc7c3588bcb113d 0x222c282889d110e) (w 0x14c426884ad0e3a 0x24fc24984d3007e 0x1ac62a185410b72 0x11142e283511c89)))) (q (q (q (w 0x2e5c12389950876 0xeb40d789949c8b 0x2f665ec87fc9ca7 0x329a722c24d1c89) (w 0xb143684ee98876 0xdb41b986b09e2b 0x39144fd46b18832 0x391644685330832)) (q (w 0x221c7228d39113d 0x15044458897113a 0x391624984d30a86 0x329c0eb825308e1) (w 0x282c41d80150036 0x20ee29984190ffe 0x4b47ac86b11c89 0x4b624984b90976))) (q (q (w 0x2f4a358c1c30c41 0x2e463b48b910cc6 0x38c29d854d1405 0x39163d18b9097a7) (w 0x2c025e0c0131781 0xb8418f88870256 0x36444a8e451eb7 0x223409684b50a62)) (q (w 0x225c7ad8d589c8b 0x22340968531112a 0x5c0eb4e459c8a 0x3c1c1268f5b8026) (w 0x153c2a585391ea6 0x22345cb8e45113a 0x391624984d3025a 0x1df44da82190d7d))))) (q (q (q (q (w 0x5e466b8797055a 0x21dc13c8715091e 0x1df644a889f110e 0x3d761d08b6107bd) (w 0x91412981ab0ef9 0x4c00b8f5b03a6 0x40429880d91e0e 0x29c031477d927e)) (q (w 0xcac0da8bf303aa 0xe841d6815f065e 0x1fc45e9843b088e 0x49c3d987bb0f86) (w 0x1df4071812b025e 0x124c269803f0176 0x19243114127927e 0x3914093888c825f))) (q (q (w 0x1e344d1477d825a 0x227c4d1c73b110e 0x1fc47954e45913a 0xa0c157877c9ebf) (w 0x22340b28f488efb 0x6472f80bb0f76 0x134c01f877d096e 0xa0c096893f0926)) (q (w 0x3d2612487fc8efb 0xa4a3bec2af0ef9 0x296a7b0c18505de 0xa4414981d7069a) (w 0x225a7b1c0150036 0x62c7b2c2e11ab2 0x1f1c1398291051e 0x12ec20c8f611ec6)))) (q (q (q (w 0x24fc24984d3007e 0x1ff27b3c5311116 0xa2c17781d10456 0x2fcc19983570ef2) (w 0x39c06f87b50f76 0x3da47b384b89ed3 0x24fc24984d3007e 0x1f1a7b3cb971116)) (q (w 0x12ec7b084191ec6 0x22547b3888c8f8f 0x7f41494f638efa 0x1cd45a24f67830a) (w 0x3d9c5a887fc968b 0x111439984069ed3 0x3d0a7b5c7790eee 0xa4c0eb86cd1d26))) (q (q (w 0xcdc3fe81850522 0x3da65a28f691ed6 0x3da27b6c1ff03ad 0x1ed425c84bb0832) (w 0x124c269803f0f7a 0x200c7b54f69927e 0x3c627b7c247069a 0x1ddc3bc8733088a)) (q (w 0xe9c0da81d49ee3 0x208c3f9837f07a6 0x3dc41988ee30ffa 0x3dbe5cb8a811ede) (w 0x17cc42a82050605 0x3cec72d8dd49ee7 0x37c249837306de 0x641b98f409bab))))))) (q (q (q (q (q (q (w 0x1df63be888a9e83 0x3d460c58f5110a1 0x3cec18c853b110d 0x3d4444b837f1ab2) (w 0xfc3de882510be 0x14c43a4893f09a6 0x124c25c84bb0832 0xdec7b282929eeb)) (q (w 0x24fc0818f750312 0x124c25c85310976 0x226478d8f2a9ecb 0x62c3938de7111e) (w 0xdb425a84ad0e3a 0x356444b818b0be6 0x1ecc3f8856f0632 0x3bac33180df01ce))) (q (q (w 0x13447b280e5110e 0x124c269803f073e 0x8947a24f1b927e 0x9c43fe83370ef6) (w 0x20d428881850da2 0x3d0c1d38f3b1e56 0x12ec20c8f51193a 0x1ef442f87b50972)) (q (w 0x134c01f87b30fe2 0x21523bdc93f0926 0x20d625b88531666 0x2cce1e983a71e55) (w 0x360a7a2c0a71c81 0x3c6c7b14d8386e6 0x9cc3bd4f1b8efa 0x12ec0c5837b0522)))) (q (q (q (w 0x3c6c44a477b8926 0xfc7b788ec9e37 0x12ec20c893f09a6 0x3d8e14784930972) (w 0x3d8c29c82eb1ea5 0x6147b48273051e 0x106426981890316 0x3d8e24984b90976)) (q (w 0x23b429c82fd1ea5 0xa4c13982710f8e 0x134c01f8f630522 0x12e425d8419127e) (w 0x40c49f4f538926 0x313c29d83029ec7 0x203c795860d1ca6 0x3d9c3fe87b90fe6))) (q (q (w 0x74c0eb8271043e 0x62400a82910526 0x106449f84d3007e 0x3d9624984b90976) (w 0xd2c7b28f631ed1 0x14e428d4f539ea6 0x38340ab84451066 0x2274396893d189e)) (q (w 0x3d4c07380df0f6a 0x24fc24984d3007e 0x3caa3becf1b0efa 0x74c3fe8e530fe6) (w 0x3d4e0a685c49e37 0x24e43068b630ef2 0x10ec7a94f639276 0x1fdc4058f539ed6))))) (q (q (q (q (w 0x93c7b18f2b0fe2 0x2d4429f8b451e36 0x3d6c0e984b7165a 0x3c1c0098019002e) (w 0x124c269803f0f62 0x104c2384b2d927e 0x2cb40964f638876 0x24e45054b2d8efa)) (q (w 0xb043bb4f6f9276 0x8ac3bc47358e6a 0x2d4418181d51dc6 0x20bc4ca881507a6) (w 0x14fc2998be51cee 0x204a7bac7350a82 0x3dd422283a11e1e 0x9cc1478f6f0e6a))) (q (q (w 0xfc0c481851ed2 0x12ec510893f09a6 0x15043bd853f0a66 0x3da23bdc4930972) (w 0xa4413987c71eca 0x134c01f84b90ef6 0x2f923bdc93f0926 0x3daa3e3c53f1ea6)) (q (w 0x170c2df814d0826 0x1dec6c487c7096e 0x24fc24984d3007e 0x21323bdc77d165a) (w 0x24ac45789251bbe 0x35f23bec36d1e8e 0x204e31f86930bba 0x1ff45f9832f06ad)))) (q (q (q (w 0x14443688271050a 0x32741d38f3b106e 0x6240c587b50f76 0x2cb601f84190926) (w 0x2f1c5998e4103ad 0x1eec3fe87f117e6 0x3c3e01f87b50f66 0x1f3420285131c71)) (q (w 0x94c1a683531e36 0x74c0eb821f17e6 0xa4c1388f0f002a 0x10647b08b2d0522) (w 0x1df444e47cd807e 0x3cec29d85391732 0x6240c58c9d074e 0x1df620c85310306))) (q (q (w 0x214474987510cdd 0x217c3f88b33193a 0x12ec20c87bd0f66 0x124c269803f0972) (w 0xa443668293127e 0x14ec29c8302965b 0x87c3dc8f1b101e 0x540e981d71ece)) (q (w 0xa441498271165a 0x106408087cd0efa 0x134c01f84b90976 0xdfa3bec93f0926) (w 0x211c3ff88210742 0x203e20c85551086 0xe9c596c82f106d 0xeb42ed4f478742)))))) (q (q (q (q (q (w 0x3d1c1bf8a0b103a 0x1064407874f0da2 0x18c23780a6901f 0x20bc39c4f5383aa) (w 0x1df239cc3a11e8e 0x1dec096893f0206 0x39040b483548efb 0x2fcc3fe81d5065e)) (q (w 0xb327b2c7bb0f6a 0x20dc3058f650656 0x144428986d11cb6 0x39c06f87bb0926) (w 0xa2c14481850316 0x3d964d28f649ed3 0x3dd644b87ef113d 0x1b441718511109d))) (q (q (w 0x3d3c42a4f77851a 0x3de638a82ac9e9f 0x3dee2a585391065 0x3d227bec9b51ef1) (w 0x15bc457424f849e 0x15bc4534f499236 0x194c2fd4f7f91ea 0x81c7b24f818ce2)) (q (w 0x1eec138828717e6 0x3e160ba8e389f07 0x1c747bc83410579 0x404141828d04de) (w 0x3e1e0e881ab127e 0x93c10f8e4103a5 0x3b127c4c7b50ffa 0x2ee40da4ec585d6)))) (q (q (q (w 0x3caa5dcc1ed058a 0xcbc3fe4f8b9c82 0x39040ea4f8d8656 0x1ff40af808f0452) (w 0x5941aa82e5024a 0x2352092c7b51f1a 0xf4c7a04f8f855e 0x7341ef4f41874e)) (q (w 0x3e342aa8357082a 0x3940c2828b1ed2 0x3e4625a8d891096 0x7441ab832f0369) (w 0x3e4e138828717e6 0x36242498f911eee 0xb327bbce5b074e 0x388c7c8c6911de6))) (q (q (w 0x7241238bf3028a 0x15541ab83590802 0xa241458f691f1a 0x39c3dd87b5030a) (w 0x362442588690176 0x3c727b4c0e5007e 0xa1c1ae4f1d8802 0x390430581690da2)) (q (w 0xb327cac1d703a2 0x2fcc7c682e304e2 0x14442898f95049a 0x3aaa7cbc7bb0f6a) (w 0xa3417782e317e6 0x1554210841f1f06 0x3c7471187bb1f2e 0x3942498f771ed2))))) (q (q (q (q (w 0x362442587bb0f6a 0xfc07387b30fe2 0x3cdc5f94eab8176 0x3cde7c6866d06ae) (w 0x3cdc0c28f930519 0x2fbc2a58407075a 0x1eec3da8eab05e6 0x1ecc3f88d8910be)) (q (w 0x3aae05d803f01ce 0x2e3c17982ef0cdd 0x3aac0c5885310aa 0xfc6c4885f096a) (w 0x1cdc5f983569d57 0xa2c3688f3b1f1a 0xdbc59981850512 0x1eec3da84931cb6))) (q (q (w 0x3cde07387b30fe2 0x7b40e481451f21 0x3e347b2835706b2 0x1ed40c282890516) (w 0xb8c7874f658176 0x3e0c1468f0f85de 0x106c20e8e231eca 0x39c79b8c9d0802)) (q (w 0xfc6c488690176 0x3e4c5f98f949e6f 0x3c3c14686c904e2 0x12dc79b818b0e4e) (w 0x1fc43dd84931d56 0x2ec01f80e70f66 0xf7c02f8f849d57 0x15540f682c7082a)))) (q (q (q (w 0x212c288884f0596 0x89c114815e9e1f 0x88c110815e9e6f 0x38e27b2cf3703a2) (w 0x45271ccf650672 0x17c0ba8e390a26 0x1b4413882891e56 0xe9c72d8f7b1e1e)) (q (w 0x362424984d30742 0x1f843ed87cb102e 0x39c3d987f10f6a 0x8c2787c4b501ca) (w 0x39040478f53029a 0x3da63d987c303aa 0x88c110817502bd 0x1ff47b48223849e))) (q (q (w 0x1ed43e4807b0fc2 0x11bc05182569ed3 0xb340a68f53039a 0x18247b481ed0226) (w 0x144428986d10c16 0x20243e4855500f6 0x388c3d987c30f6a 0x29a089c03f1e3a)) (q (w 0x39040478231029a 0x1824111808f83aa 0x26943fe81150da2 0x1ed43f087db109e) (w 0x3d140ea446f807e 0xb343058155028a 0x292304c03f0da2 0x242052c1750296)))))))) (q (q (q (q (q (q (q (w 0x72c052815f0152 0x182436282cb0c22 0x388c3da87e10f96 0x752048c1ed007e) (w 0x29c3688e410c16 0x2440a68159058e 0x7b401f8e230d22 0x2a60f68f128123)) (q (w 0x5160a681450599 0x28c0ac81550599 0x2a43628257028a 0x7b404881c9039a) (w 0x108420a809188de 0xa2414581130806 0x20244348841030a 0x212c78e8e230f6a))) (q (q (w 0x742051c0bb007e 0x81a054c9a51f12 0x27604e81138cd6 0x2740af80990225) (w 0x38e204cc1d71c82 0x26404ec24f02ea 0xa1c05481e90672 0x1f843e5881704e2)) (q (w 0x57a04cce230f6a 0x27c04d824f0582 0x21143058e4103a2 0x144c04c828d0da2) (w 0x388c3da85550a22 0x27410340999e3a 0x9c414381150152 0x1f843ed87cb102e)))) (q (q (q (w 0x182c0e8409d8f6a 0xc0c42781fd0da2 0x27c04d815e8227 0x182c72081d10137) (w 0xb0416186d1108a 0xa34089809f858a 0x100c210841f013a 0x3c7471180a30132)) (q (w 0x1ed4408885f1096 0x3cda04cc03f0176 0x23c0e580a3814a 0x2e2a047c7b50fc2) (w 0x23c127822102ea 0x1b4439881150ffa 0x1f240c2828900f6 0x2ec3da87e10fb6))) (q (q (w 0x194c3118898811f 0x93c0e881ab111e 0x227c44b87b5073e 0x1ecc3f88f2b1c82) (w 0x24fc24984d3007e 0xeb441b808f1d8a 0x14e47bd843b088a 0x362478780990a96)) (q (w 0x2ec07387bb0f6a 0x124c2698eab007e 0x752047c0e5127e 0x1cdc3fe82230146) (w 0xa2403d86d10a32 0xdbc5998f3b030a 0x124c1e983cf1cb6 0x1ed43f087c901ca))))) (q (q (q (q (w 0xfc07387b30fe2 0x1d6c048407b8176 0x21a40c282890516 0xfc71187b51012) (w 0xbf408940918176 0x27c3da88110152 0x388c048809d051a 0x100c209841b083a)) (q (w 0x12dc03d8c9d0802 0xfc0738d89011e 0x124c2698eab0176 0x3e1203dc0e5127e) (w 0x17c28981ed0582 0x3cac5c785551ee6 0xdcc3938ef11ef6 0x1f2c24983a1074e))) (q (q (w 0x23e0c588110fc2 0x215471187511e39 0x39425a8853142a 0x2466c4884b01ce) (w 0x7447c38f570369 0x20447958e41049e 0x3aac047889f0316 0x362442587b30fe2)) (q (w 0x1ec07280e70f6a 0x2ec269803f0ef6 0x266249877d127e 0x2a410281ff1f0d) (w 0x23c44f818b1bce 0x212c3d987f11d56 0x39407387b51b12 0x134c01f877b00f6)))) (q (q (q (w 0x124c3be893f0176 0xa1c3a686d0813b 0x2c7c12785e31f0e 0x27479580991c82) (w 0x24425b889f0316 0x1ecc3f88eab011e 0x39c3da8d891096 0xfc3bd807b01ca)) (q (w 0x1df449f80bb09a6 0x26c72040918926 0xb041618a1703a6 0x244138828d1772) (w 0x3aac03d818b011e 0x1ed43d9884b0fe2 0x1dec07280e71b12 0x134c01f877d0176))) (q (q (w 0x35b203dc93f0926 0xf7c7958253082a 0x3c1c00980171eb6 0xe9c7a084b717a6) (w 0x2fca047c4930742 0x1ed40928f8d1802 0xd72048c1650f76 0x594048824d05ea)) (q (w 0x134c01f80bb1e0e 0x222a048c93f0926 0x24400c84b7024e 0x1df405d877b011e) (w 0x24fc24984d3007e 0x58c0af408f80f6 0x2b5c720822d045e 0x44471189a503aa)))))) (q (q (q (q (q (w 0x2463da87fd080a 0x6d204ccf591119 0xe841d384070fee 0x23c03d80988137) (w 0x12ec20c8c9c80f7 0xb14427408f8972 0x106c3ad409d8a22 0x2fbc3978c06813f)) (q (w 0x12da051c54f0926 0x3c5414740a59b7e 0x3d1c79d82730e72 0x2f946c484bb0926) (w 0xe8424985330a7e 0x24fc269803f014a 0x150405241138926 0x29624984d30226))) (q (q (w 0xb8c1a785db1071 0xa3c2e2881d1042 0x24ec21d844506fe 0x1f3441d800304e6) (w 0x14cc49f849309a6 0x44e05284b50a7e 0x49664e8f431d49 0xb143688f6f106d)) (q (w 0x208c0c288150606 0xdfc1478291104a 0x3c6a093c00304e6 0xa440e98271043e) (w 0x3d0c09281891ece 0x12d40898127193a 0x124c269803f1442 0x14fc29980a5127e)))) (q (q (q (w 0x1ed40b68f228227 0x134c01f80bb01ce 0x44c25d893f0926 0x3d940da41258926) (w 0x9c4144811503a2 0xb2c163815e824f 0x49e09386d1109e 0x6d414481ed1071)) (q (w 0x5ac72081d503ae 0x1f6c0038127029a 0x2ec3d987f10f6a 0x24ec2228447106e) (w 0x134c01f80bb0f76 0xa241278f8a800f 0x1ecc3f887b504e2 0x57c0b58256824f))) (q (q (w 0xb2c16381eb03da 0x202409386d1109e 0x2ec3dd88370f6a 0x2f9449d8447000e) (w 0x12ec0738d89024a 0xfc51085330226 0x29449f849309a6 0x327420985be800f)) (q (w 0x12e425b80bb01ce 0x124c269803f000e 0x1dec03d80a5127e 0x10ec2098e0a800f) (w 0x12dc2df80e71b12 0x29400385410972 0x124c49f84d3007e 0x236a003c07b0ef6))))) (q (q (q (q (w 0x29646e88d51aba 0x1504298877b1c8a 0x44e003807b0a86 0x32740b384130b81) (w 0xfc00c80bb1e82 0x12dc26980191e0e 0x4b403d8493127e 0x3c12003c113000e)) (q (w 0x24fc25b84d30032 0xabc46e41138926 0x1ef442f8f50824b 0x1504093c37b04e6) (w 0x12e425d82910a7e 0x3d3c42941458316 0x362442f853f096a 0x134c49f803f028a))) (q (q (w 0x3c44795414b8926 0x3df444f415583ae 0x8140d5828d04de 0x379c71e8a1703f2) (w 0x5ac2e08d950142 0x62c08081551c82 0x1ecc3f8885f105a 0x37c6c4877b007e)) (q (w 0x24fc01f814501ce 0x12dc1bc872709a6 0x1c249807b0296 0x101c1758bee8143) (w 0x199c21d8d950152 0x250458f87270b7e 0x37c41680a10a82 0xfc0a280e71b12)))) (q (q (q (w 0x124c0c5893f09a6 0x2d9a050c00700f6 0x176410f803f174e 0x3c247688b5f03a6) (w 0x150c7838013002e 0x4b4003807b0a7e 0x124c269893f0142 0x1dc7498132828b)) (q (w 0x44436887370122 0x11c42ec8f110592 0x170421d8d95080e 0x210441687bb02ce) (w 0x1c9c3bd803f0f7a 0xdec783837900f6 0x134c0038145096e 0x4b449f80bb0926))) (q (q (w 0x28c72340778142 0x12dc08985bf06f6 0xfc03b85411282 0x124c49f80bb09a6) (w 0x284096800700f6 0x6247a58554800f 0x101c40687bd108e 0x1de2cd8103020a)) (q (w 0x5941aa827117e5 0x155419482f11502 0x203438a8847164a 0x357448d878f105e) (w 0x135c221889d0a62 0x1064661857f00ee 0x162c24984bb0972 0xb845138af680ef))))))) (q (q (q (q (q (q (w 0x19c46ac87a300f7 0x19c403d89908123 0x2442c5892280f7 0xdb403b89371256) (w 0x124c25c84bb0a62 0x2463f7889680ef 0x28e29880a18f1a 0xa347bf81831f01)) (q (w 0x2fcc203827106de 0x4141aa87bd0f76 0x37c073814f02b6 0x16542cd80e506da) (w 0xdbc1d48f3a8227 0x27fc1678996825b 0x17dc10786df15e6 0x19c437d86531f02))) (q (q (w 0x135a099c73b1596 0x124c2ca8113025a 0xb840998f7f01be 0xdb439d857f1596) (w 0x1e3444b87ef01ca 0x124c05184b70b16 0x135c0828d888147 0x124c1b7812d080e)) (q (w 0x44e2cd859501be 0x1c03b80a31139 0x212478e4077913e 0x2d5c178885d0b0e) (w 0x3d841498b8f0cde 0x124c25c88511986 0xe479640a38316 0x36240a2c10509ae)))) (q (q (q (w 0x124c2cd8595080e 0x20d40c583790297 0x55644e84930f1a 0x1dc44f80070146) (w 0x28e2ce800680ef 0x2e3c794407780ee 0x1ec44b4159880e 0x14c41b68b99113a)) (q (w 0x7b624984b90976 0x3d247bf8133113d 0x3942bf81131eea 0x4ce5cc889d06da) (w 0x12dc29880911139 0x2e6444f84930266 0x2392048c1ed0b16 0x361a099c7a30f4a))) (q (q (w 0x167404841ed8ce2 0xa445c781268123 0x49e0c584b90976 0x5140938155113d) (w 0x1c03b80910316 0x16640ac41558926 0x49c6c481550b26 0x1dc048818b028a)) (q (w 0x84203bc0070926 0xd045a04027804e 0x41426b40918e2a 0x61417d8292824f) (w 0x56613987bc82ab 0x2144148837b1afe 0x166c0c584b90976 0x1a4c73e42078926))))) (q (q (q (q (w 0x88e2cd84068423 0x1852117c2730f7a 0x72c118424f9562 0x6bc30a42c3839a) (w 0x135c2cd8e90858b 0x2a6c117828f101e 0x330c25c854b0a82 0x11ca117c4930976)) (q (w 0x6b41ee81d50492 0x26541d4805b107a 0x36ea163ca0b1016 0xf741bf882310ba) (w 0x110c21e84d7006a 0x1b241388285058e 0x20da164c145030a 0xf7430a837f1046))) (q (q (w 0x10f42248035007a 0x203c16386d109ae 0xb2414782eb0e9e 0x2a6c1178145030a) (w 0x330c25c854b0a82 0x3d52117c4930976 0x9c417e821f1e36 0xa4c0e981d70d9a)) (q (w 0x40c480150522 0x12ec661854b045e 0x52a117c4930972 0x1b2425a87590836) (w 0x52a163c289050e 0xb1c25b82c98a96 0xb1e11784930512 0x1d6c165c41b0cd9)))) (q (q (q (w 0x17743498e748607 0xd043c143558e22 0xa2c3ad44218e2a 0x8a40a780a6888f) (w 0xec40e8806309ae 0x20040548f891e56 0x111c14682eb05fa 0x1fc43d787c10f76)) (q (w 0x104c20d841d0f66 0x20b4089837f0802 0x37c0738d89104a 0x8bc25a8493058e) (w 0x39c0898a0a814f 0x2174336875a8153 0xd41ee837f1046 0x2a4221843d09ae))) (q (q (w 0xa2c0c284b501ce 0x2fbc04f8493028a 0x12d405381450516 0x1c03b822f0926) (w 0x44e6c48222814f 0x88e1d4805b07b5 0x8a62a582471e69 0x10761ab815306b9)) (q (w 0x111e2cd82298452 0x924110817502b9 0x1b443988995022a 0xebc01d81d51062) (w 0x41426b80390082 0x3dec20387e30fbe 0x152c28785410926 0xa2c08984470b36)))))) (q (q (q (q (q (w 0x143c2a582c9030a 0x37c16380a7096e 0x1dc54d8007045e 0x52c103403b8926) (w 0xec0c585b1028a 0xee03b80070926 0x3ce2020c59b1ef5 0x1de26b8e0707a6)) (q (w 0x29e1bf87bd0186 0x234a089cdf71129 0x49a0a5c8e5055e 0x208c3f541278752) (w 0xf41ee8e1106fe 0x110c21e84d7006a 0xf426b415d8002 0x1fac1d4805b1c22))) (q (q (w 0x40ae882f1416 0x15ac5ef840e82bb 0x1e3c41381758ab6 0x237438a88d311ba) (w 0x166c0ae8a02840f 0x1fd403b422f8b2a 0x57450580bb0fd6 0x166c00c822f1616)) (q (w 0x2f8444f40778b2a 0x81c44e82c78afe 0x1b942fb4207913a 0xea606e8bd28593) (w 0x81a1e9c25310ed 0x162c01d80070b3a 0x1a846f44207800e 0x18fc2fb44478e22)))) (q (q (q (w 0x144e33f81a288df 0x4c6098812b06b1 0x1a237c5dd08dd 0x384228cc1c70b16) (w 0x110c26b803d006a 0x1f443ea87ff0fd2 0xf6002800101d2 0x15560e3803b0131)) (q (w 0x12dc3ad841b00ed 0x1c249854f05f2 0x176e2aa81c70076 0xa743c1819d1369) (w 0x9e438a87030f2e 0x15fc44a889f112e 0x1cac170888b01b2 0x1dc20d8ee50eb6))) (q (q (w 0x12dc28c803b000e 0x107203bc493038e 0x20da114c229049a 0x65436881d10c16) (w 0xb9c17b874f17e6 0x3dec41787e70452 0x397c05f84d70886 0x155401d84931c1e)) (q (w 0x152c0e380070a1e 0x9342cd8e1e832b 0x6547ad841d848e 0x1dc287854b007a) (w 0x71c01d80070926 0x28c2ed85190aaa 0x203c26b403d838e 0x1fd4081881f014e))))) (q (q (q (q (w 0x8bc41984070fd6 0x1de0ae859b1616 0xec03b859b0451 0x36e40038cc30976) (w 0xf425c854b152e 0x1de0e385550926 0x6c00a841d03ad 0x152c25d8a971b72)) (q (w 0x1c2aa803d0972 0x81c03b8493038e 0xd426b403d838e 0x2df40e8407783aa) (w 0x29e72989950147 0x39da051ce530145 0x397c26b8443014e 0x1cc42f58667028a))) (q (q (w 0x1c5f787570eb6 0x1c9c2d881c70076 0xf424984b706f6 0x1b4405f8e0e814f) (w 0x3b642f585e3028a 0x89c578415d8a2e 0x176479541958456 0x400980171da2)) (q (w 0x28c400420781d2 0x1d2c33386d104ea 0x18a051c5d90bde 0x2b5c0ea822d1df6) (w 0x1f644018005035e 0x1f4c5f982f701d2 0x2dd41bd80a70f8a 0x3984203882f0e4e)))) (q (q (q (w 0x16042a08d491b72 0xec00384930b0e 0x8a60e3803d0b62 0x2fcc5e3806303a9) (w 0x20cc41789950f8a 0x110c031ce771ca6 0x8be00280bb09ae 0x2fcc22181ad00ed)) (q (w 0x1f443eb87ff0f72 0x57411780e91c1e 0x2dd4053837b05ee 0x124c4aa8727096e) (w 0xf42d8803b000e 0x3cc40314077838e 0x39dc05181870bd6 0x143c417810309ae))) (q (q (w 0x1e5c0894063800a 0x166c03140a7913e 0x71c2d880070926 0xdcc1bd855500ee) (w 0x3cc45f94063807a 0x51426b85eb1e02 0x20ac3da81051da6 0x18c2cd8833105e)) (w 0x16c4249837b06e6 0x155403b850f007a 0x31c1c7000e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,50779349004306307181355049),(19,98967322140813),(29,50779349004302458756177961),(30,4464580495180378578985),(32,14610384308564430348373),(49,309521583664703038490358915100),(57,109962438246537),(58,116560313417877),(59,2535600813381431767769754286497820),(61,77380587539282838314983444),(66,544759511306622050728527675525),(70,887303695062114436),(71,247613700556333164107648778244),(72,140204712902849),(76,524340),(77,222855504012178968678792224774),(78,15053110685878018875453),(79,563000536124137532),(80,140204712886372),(81,302320109819943217945798030305464300840257675698929683),(82,8117378109642684268596),(83,5030594721826793206153853552017504),(84,16617276999079299664230745996400173077),(107,7748447747163028619411),(118,99516339626118),(126,139653010940118),(127,9408979025203169960124),(139,9224371956933029240979),(146,139650929770548),(147,47834259333127),(150,27204041057644087159070738),(151,1148544912062988454),(152,418870503634346005),(153,141304223498304),(162,3837314625581896466439),(165,123151745286196),(170,238715522013962260),(172,1842001388075270148),(186,9445881522749001441501),(200,454892702778163205),(202,69827377356839),(211,9445872501803636400285),(217,88859885128367218314510342),(241,1035937876733272169),(246,1139536614571647133),(247,220455974060076),(259,48854727047668322874736987725451403282),(262,77380587606836832189685934),(264,1153061709118496958),(268,8744747577974843482260),(273,3837314620635906121735),(276,2535600813381616235210491382013980),(295,2576123542325094114260507378941990),(315,2140056527769685770244),(335,9224480056518695862463),(336,9187550532977523703905),(353,33247747647359167246745609),(354,4058752127206894723113),(355,139100368650335),(356,9261364533069216522436),(357,1639370194458026028),(366,9076897086833086128283),(374,68725651234845),(384,4612235513113438691357),(385,110016861721360227189096492),(386,37478951172067865758367772),(387,106115557081245),(389,103915996954781),(390,139100905971886),(398,1153060607593193645),(402,1135012671898681500),(403,9445746397715198877729),(414,140200686117036),(426,140203236565158),(468,3431477246561202905094),(478,999917878962102407),(489,79169199677481),(497,604181237950603220591673122964),(499,8707894637619850805385),(502,9445804952208077619345),(515,224306412503116),(528,1153061709118423233),(532,1153052362061488304),(535,4624934147632914851794182187778205),(547,9408979015306290380975),(549,38387453479846891496267846),(550,1031445275377049801),(565,563003284902903825),(567,1099008066954502340),(611,990910679573102740),(615,1148557009912430812),(621,572025878327337013),(626,999917878962077846),(629,1013428127551529110),(649,76473302878739515617616004),(660,5152341173534631639017965820797078),(681,29017651170518961356374044),(682,4464580488033418608681),(705,1824027674583752780),(728,563007134804648013),(730,468429892288651341),(762,77380587606841781669765277),(765,1062977070777794724),(768,1071984270166614182),(779,140204444541154),(780,3726683695789549985833),(785,1148545463832068262),(833,9445872510599259603101),(856,9076843046387410583687),(881,1153061708313116883),(913,9003056068993060806852),(915,454914145604223049),(922,69825297096763),(948,1153060608667254972),(950,9408812373322977894598),(962,1153061708313116862),(963,69827377684542),(976,53332622934081),(981,9445602264932789231649),(983,213856219611140),(984,53332622876701),(985,216055242866692),(986,218254266122244),(987,9187541525778134745284),(988,213858904293420),(989,222652312633348),(990,224851335888900),(991,3984965149814021595204),(995,1010197459030734808591603654679),(999,3350799),(1001,3252501),(1006,3318043),(1010,1482816),(1011,3252517),(1014,9445872502353056833712),(1015,1153061709319807196),(1017,3252519),(1019,3350823),(1020,216057927548972),(1021,1787960941393371154),(1022,217707194990636),(1023,213861052039244),(1024,222105241501740),(1025,224854020571180),(1029,216060075294796),(1033,140203236565190),(1037,9445872496856035664072),(1039,3252549),(1041,3318085),(1045,3252551),(1047,222657145061452),(1049,217709342736460),(1055,3318097),(1062,77380661434354321914568854),(1064,3984965149811403989012),(1065,3984965149812410720297),(1066,3837377668281373466665),(1072,1765480330611507246),(1073,1783494729120989230),(1074,959377234770149510),(1077,9335065928324669931654),(1078,1134992872366907445),(1079,1026930674324283433),(1080,18135842856281024290144260),(1081,1031448024021803144),(1082,8449622214435878797445),(1084,85771571437601),(1119,633891797232867035848850964520),(1180,463922444504809545),(1181,463924093772251215),(1182,69827377741886),(1183,51682885672982),(1184,68726255427661),(1185,69825297276990),(1186,108313439240333),(1187,1044962122311188646),(1188,1044962122311188649),(1189,66498963579883003948712076),(1190,51682885394454),(1191,959353042293014660),(1192,201766424133708),(1193,9445881522748330311893),(1194,50583374045204),(1195,9408852906269715611798),(1196,69827377725500),(1197,7969952822025367494789),(1198,1067452076055625780),(1199,9445872512251077689564),(1200,495453140528439366),(1201,119305065365576),(1202,119305065463880),(1203,9408979022452780179644),(1204,4095636601008770613294),(1205,66498004196050638557839424),(1206,9445746397716005191881),(1207,9408979022453115945148),(1208,9445854497302006997205),(1209,9445881521099734048958),(1210,3837377677628765970468),(1211,128106594902116),(1212,1384512),(1213,524328),(1214,1017869596650700840),(1215,8523368657784919367830),(1216,572017632124526614),(1217,968384434159108228),(1218,12147228712),(1219,73752777004220180550230217),(1220,9445881522748867313852),(1221,9408852905719019782279),(1222,8117540287063462060180),(1223,68009641365164960433545370),(1224,1153060608197492924),(1225,139104663568468),(1226,3320765255823988736044),(1227,140203773083820),(1228,9445872513898734166197),(1229,9445872513900344999997),(1230,9076901584935490994326),(1231,9003024538847128756372),(1232,5192923325413826708133835431026844),(1233,1148557007965823004),(1234,31131979875570177766735876),(1235,105007722922016),(1236,9335025395928627650708),(1237,121510330744989),(1238,1153060607593390268),(1239,1153060606586618013),(1240,7969952819276588228755),(1241,1071984270166769830),(1242,17114325164),(1243,1153060607592603709),(1244,47834460618772),(1245,69825498669118),(1246,9445872507302470000848),(1247,1139534415481462938),(1248,77380587521269540660576461),(1249,1139532215585702045),(1250,46733808001044),(1251,567521729212481564),(1252,1153060608667254963),(1253,69824827367446),(1254,563017030140600349),(1255,8560320698775009566884),(1256,454896551270359060),(1257,83023128215684),(1258,74357940935342691024781490),(1259,572010484829167686),(1260,7969952819276588228756),(1261,121504424476732),(1262,2039860),(1263,77380034150470326601253037),(1264,572010485164728385),(1265,74357940935341591244529842),(1266,8560262140434176311432),(1267,8560262144832491298952),(1268,68725651243059),(1269,45633759518740),(1270,563017029805154357),(1271,572010484829143110),(1272,1148554810553598168),(1273,1139547610493419735),(1274,743151116342337574),(1275,53332153090118),(1276,69823350833184),(1277,69825498456112),(1278,109960826789897),(1279,9445881522749001547998),(1280,2039872),(1282,2140029502323630850052),(1283,122604070346817),(1284,1067421839351357493),(1285,30226466255621554296102916),(1286,554002134774620196),(1287,62871706505693199774892168),(1288,139100905914525),(1289,139103053660317),(1290,3837386693623106936873),(1291,3837377660034230853670),(1292,9224471042172615540923),(1293,54431530385428),(1294,76473634987712128990462130),(1295,414377900465627165),(1296,436895898602479645),(1297,896286151345365074),(1298,1153052362061512877),(1300,1153058409375523029),(1301,77380550686333686760734924),(1302,990910679572062229),(1303,140204578291884),(1304,9445804950007846592688),(1305,114905475416096),(1306,130300517498972),(1307,604184865318429912086009036892),(1308,136903559659584),(1309,454914145604149268),(1310,414377898519330836),(1311,69825498677280),(1312,138001393885276),(1313,201764276387884),(1314,563017029805252677),(1315,1040433780048076967),(1316,563009333223923732),(1317,4612172464368527114300),(1318,68725651431484),(1319,563000536661000252),(1320,141303955308668),(1321,9335151507164830122148),(1322,382843355278901268),(1323,71333560125763489279221905),(1324,9335097462319832473764),(1325,69825297104947),(1326,1153061708783009985),(1327,74356280566222827522080855),(1328,122602056810528),(1329,121509256011858),(1330,1126004373065261210),(1331,9445881522749001547966),(1332,8744621485983115149468),(1333,38387896237737305700835372),(1334,8560320698775009263749),(1335,62870636653085369849487502),(1336,563000534983155732),(1337,572010484829044787),(1338,572025878662783005),(1339,8449599696438547423365),(1340,68914527372429977790414868),(1341,69827377766462),(1342,9371909852130196578344),(1343,1040437078246555688),(1344,382841706011574301),(1345,53332622934045),(1346,9076811516241478590614),(1347,53332488675393),(1348,292766963879641105),(1349,69827176415297),(1350,9002984003701568995476),(1351,69827176357953),(1352,563017029335293981),(1353,486445941139071012),(1354,9445804950009323200717),(1355,562997787881611284),(1356,4058752127208035762198),(1357,562996688168853533),(1358,2878034374362090676251),(1359,8302003217603390636168),(1360,72241914774010535626440844),(1361,139650863194285),(1362,14362534021),(1363,9076811514592278274246),(1364,9076770979995400183955),(1365,118761685827731),(1366,118207634522244),(1367,1148555359034204353),(1368,38387490413869084560539692),(1369,3837386689776091471910),(1370,8560302678878136598664),(1371,1071984270167023791),(1372,77379554481080115515695264),(1373,77380587521266241387438240),(1374,9445746394417134690464),(1375,77379554476576516559077533),(1376,463922444504735766),(1377,4949452701291341344343972727504932),(1378,9076843046387409870919),(1379,4706053881015717925517961905356932),(1380,1035937873579024425),(1381,1153060609606852796),(1382,9076843046387410083975),(1383,77380661366797577248817318),(1384,1153061709118496990),(1385,1040457422433992870),(1386,4058752127208035786790),(1387,495453140528439334),(1388,74357940935336641697374386),(1389,572025877857574941),(1390,563017030409134125),(1391,544992186539229222),(1392,463926292795432998),(1393,69827377684545),(1394,140203236270257),(1395,8523409190730717003911),(1396,1139534415213011092),(1397,9003056068993060806857),(1398,139101174472878),(1399,9076870068535266418886),(1400,69827377872958),(1401,9445881518899099844780),(1402,9261364533069014925476),(1403,77380587570812985120686244),(1404,125355601207437),(1405,1148541615004664012),(1406,140202833862860),(1407,77380587633871627382128813),(1408,69823350931488),(1409,571992890360987677),(1410,8486403092793753395252),(1411,9445881513402145570985),(1412,14647138180724011745284),(1414,9371972920119112179817),(1415,810733703222796349),(1416,9445746397716005191887),(1417,1148541614803321039),(1418,9298185943824139755625),(1419,140203236565161),(1420,9003002017000365129797),(1421,14315051745353585434628),(1422,4949472510446778586668704984178836),(1423,4612172464368527310884),(1424,3136320334185749331972),(1425,382843355748802580),(1426,9445881522749001416894),(1427,752191854459879465),(1428,9261373529272213880982),(1429,53332488708128),(1430,3763586205431351590988),(1431,572010485097168925),(1432,9445881522747390746814),(1434,53332421550112),(1435,9445872510600199241915),(1436,9335174023513095176360),(1437,9408812373322977894601),(1438,1139528917520589001),(1439,8301940153461960220805),(1441,633901773896676370955582980116),(1442,8523595835),(1443,7932996253789706584092),(1444,68725651243067),(1445,9408965508355497582782),(1446,14429642884),(1447,69827176046639),(1448,69825296998447),(1449,9408979022453853921468),(1450,1098981675319459988),(1451,4575283472122610548780),(1452,4575283472122811891761),(1453,4575283473772683313201),(1454,2361444477154332344336),(1456,3542180230654153293840),(1457,3320778767723590647824),(1458,1040453574143418569),(1460,25390246441303524251942918),(1461,9076798001594171465878),(1462,1148557009711120606),(1463,1148557008100319422),(1464,68725651152941),(1465,563007134804615245),(1466,68725651284027),(1467,68725181653069),(1468,37782953708079925550268453),(1469,468430992672219143),(1471,486445941273698340),(1472,11510708177673530382704159784512483238466725920772),(1473,3837386691975651647561),(1474,3837386691975785865248),(1475,9445881511203122577584),(1476,486445941273698372),(1478,14610258205025279508553),(1479,468429892825489444),(1480,5192923322692562900758818080989252),(1481,200664764760108),(1482,37480722140567033904218156),(1483,69825297129531),(1484,141295700901952),(1485,3837377684775725842509),(1486,1153061707843354814),(1487,8781695141208057897161),(1488,1148544913740849353),(1489,544992186538844167),(1490,9003002018100078477460),(1492,5192923331761572236401782127566916),(1493,4685909891720273322016),(1494,563007134804353069),(1495,572025876515348512),(1496,3837359659931050491912),(1497,436900846203305999),(1498,108312969494662),(1499,37782769240639187515318308),(1501,68723839295520),(1502,9076838520244573429910),(1503,4501446957881608257557),(1504,468396903785209861),(1505,1148555359436914878),(1506,1040449725718405270),(1507,4362461201),(1508,1148557009576755388),(1509,1148557007965880501),(1510,77076142299432356880294033),(1511,105011884277854),(1512,609133602644441519251971555463),(1514,1035953266741813289),(1515,1783486482179801134),(1516,3763397025106856566790),(1517,69826370871355),(1518,5111771402567281864138860839272596),(1519,9445881522749001441487),(1520,140204712902837),(1521,1107989973883478039),(1522,1837521980522930254),(1523,4021840617514677665836),(1524,4095636594410358423596),(1525,76471494859125663271723153),(1526,563003286044188704),(1527,68725584339004),(1528,9408947490108965724326),(1529,1819489987478298665),(1530,1108013067185963183),(1531,140204712566957),(1532,515045322516465967765447049350),(1533,436900846203641888),(1534,9408947493957323702462),(1535,972895731106521223),(1537,4949442797771027061301771655233544),(1538,314465183056012789434441646124),(1540,50583642480708),(1541,69826371108929),(1542,76473561164703735578198173),(1543,1148553159809441964),(1544,563017030409265229),(1545,9445881510651621875888),(1546,1148544912331448513),(1547,131400163344478),(1548,5192923330552646993319381700231356),(1549,70126220906306276918108296),(1550,8523368657784785150088),(1551,14631444681),(1552,604183655912936430039030988932),(1553,1153060608197230779),(1554,4095582552865305591824),(1555,1108012515215138985),(1556,121502545199136),(1557,73752518749803148616515732),(1558,1121517267924459668),(1559,1148554809748152533),(1560,1148557009912430780),(1561,77078245480477032680317118),(1562,563003286043754525),(1563,12953534641),(1564,9076798001593969721415),(1565,981902929958609095),(1566,40546078726349731936860903593536077972),(1567,7674633752568625479820),(1568,117110136283270),(1569,968391031363379333),(1570,8560262142083443769477),(1571,574473094970082798742581878982),(1572,73752444949314404689027219),(1573,65289669010057028514799751),(1574,8523395679932774531204),(1575,69827377872990),(1576,9408974512256620175567),(1577,66498484090639526938181777),(1578,9445881521099733713071),(1579,1153061709319676109),(1580,604183655728356383366185123981),(1581,562985690770808864),(1582,31435871794158843363450912),(1583,4612154448320548937801),(1584,1067478469435760772),(1585,53331616145440),(1586,32946918275626545650696196),(1587,2211030262614319319231187575676989),(1588,468430992672694351),(1589,130300517253180),(1590,1148538315999994054),(1591,42374132388109497791028127430919815206),(1592,563017030878896181),(1593,122608969900183),(1594,119859250946199),(1595,616560638343416474999018791060),(1596,436900845800652817),(1597,436900846606229533),(1598,77379554490087314904653984),(1599,1035950524204638342),(1600,9187451443338951557268),(1601,1153061709319880876),(1602,9335178535360133865692),(1603,122601385640006),(1604,1153060609606852828),(1605,1153060608197492955),(1606,3837377677628094857224),(1607,9445777926760882086064),(1608,1067410293070250052),(1609,1153060607593250989),(1610,131404995559591),(1611,9408979019154983493822),(1612,4990042280206309504225034221305990),(1613,4464575992129231691817),(1615,497705094912066503611370709025),(1616,53332488675408),(1617,9003056068993060610221),(1618,53332153073696),(1619,53332153073729),(1620,9003074085041173471396),(1621,10219933115482406223945),(1622,1121526065091354820),(1623,9076770979996407218326),(1624,1121527164602982497),(1625,1148557009912316094),(1626,8449622216635707965641),(1627,1035925232349929606),(1628,9445872506202488479932),(1629,9445795942809799827632),(1630,563003285842878496),(1631,563000535318634528),(1632,9445746397715669524640),(1634,75566940623003906559590578),(1635,9224493560170953719986),(1636,9003002018649834406021),(1637,9187469459386929922181),(1638,9187491980684071469264),(1639,4685909891720541642781),(1640,1153061707239112879),(1641,9445746397716005183689),(1642,8117540287063193264261),(1643,9408852909568585629841),(1644,9335065933273747423377),(1645,74357719601440902302261449),(1646,9408884439714182586569),(1647,1153061707440578750),(1648,70126147096801536703266948),(1649,9445872506202152771741),(1650,77380587633871626241056925),(1651,8449581680390569533588),(1652,70126220946839223790018693),(1653,5132024102819174754963721633185968),(1654,9335065929974743187604),(1655,9076770979996205965462),(1656,1121518367436087446),(1657,1148554810553467081),(1658,5152341173534926822957440892027030),(1659,9445854496202495418584),(1660,9002984002601856114836),(1661,9408960992110882447510),(1662,1153061707239252158),(1663,292768063391268881),(1664,1153058410180960472),(1665,9445854496202428293336),(1666,9076798002144061571207),(1667,53330676531248),(1668,1121518367436087431),(1669,633901772494525641536488841348),(1670,1121530463204942039),(1671,9445746396616225038496),(1672,73753182904656193364926645),(1673,5192923331761572830948959744442549),(1674,1139541011276013700),(1675,9445804950007913455761),(1676,8560262141533687939208),(1677,114905475432540),(1678,68010268698602297154412704),(1679,9445881507353758081184),(1680,77380661308244735987212496),(1681,9003002018649833898131),(1682,9445804952206936891567),(1683,8449581680389965119635),(1684,9408852908469007302810),(1685,74357129233564152391417988),(1686,9445872510601273245907),(1687,8781695141207319584934),(1688,9076798003793396162695),(1689,562985691106394148),(1690,62871706577752443885592712),(1691,1139536614907093149),(1692,1148557008569802909),(1693,1031442526463713481),(1694,1062977070777794597),(1695,9445795942808591663279),(1696,9150634525732254580777),(1697,9445881511201579065520),(1698,53332488675360),(1699,4990042282019735149658621567631494),(1701,53330676531260),(1702,1107983376009314367),(1703,9076798003793396162710),(1704,9003074085041039106244),(1705,1148557008301646017),(1706,1044961020786090148),(1707,69824827506758),(1708,1139536614907412668),(1709,968378385436033174),(1710,140204712960220),(1711,1648386740299874343),(1712,9335065929974743187652),(1713,1148557009039925461),(1714,1144037465621381325),(1715,69823350874141),(1716,626473226745202394264494555204),(1717,8781713156154913759408),(1719,9003056068993060544676),(1720,562985691710398496),(1721,586853704731496090487578239174),(1722,8301958157414907936913),(1723,77380587570814084632092829),(1724,47834460635158),(1725,591805464962424588981524570308),(1726,9408911461862038323398),(1728,887308094182588581),(1729,5192923292768438699446070352977961),(1730,127008962560169),(1732,1842018980395655174),(1733,563003285440069692),(1734,77380587633871626241040558),(1735,563017029805056045),(1736,53332622778385),(1737,73752924623204367514050724),(1739,9445872507302469804233),(1740,69824827514945),(1741,35738289143837),(1742,68723839320093),(1743,3837377684775725768740),(1744,103912372183072),(1745,1067410293070250020),(1746,1040457422434017446),(1747,1148544913942175945),(1748,9445881522748867059900),(1749,9335097462319832539309),(1750,1031442526463664276),(1751,140204712976574),(1752,4021858626415561875526),(1753,1153061705090981983),(1754,1067469673342738564),(1755,572025879535558743),(1756,563003285574426644),(1758,1148544913673797822),(1760,4990047236500344315685011329433734),(1761,8449599694789079015572),(1762,77380440041904638860730569),(1763,8523409190730717511876),(1764,1153058409375604949),(1765,75264340174670879870623957),(1766,9261364524271848161428),(1767,77380587633871625771253917),(1768,9408979023550479843517),(1769,9445746396616225054880),(1770,21103259213192929372145870189560504326),(1771,307037240588872628475169177628),(1772,9445746396616023679136),(1773,563017030140862524),(1774,954875284611965093),(1775,1153061709319872743),(1776,9445872504003465158832),(1777,139101979811997),(1778,544996034964398118),(1779,544994935452770340),(1780,9408979023553500029150),(1781,9445872504002324045969),(1782,9187523510829667967073),(1783,1153060606586691772),(1784,995412079304810661),(1785,4949492321115697447302158857339077),(1786,2048763556029139360751868812107782),(1788,4058752127208774099017),(1789,4058752127208975425609),(1790,9408979022453182972082),(1791,1139534415615705294),(1792,139103322218702),(1793,9445746397716005167305),(1794,1013427027637182621),(1795,463918595878494230),(1796,604181237950603220591672991878),(1798,563017029335531597),(1799,1918587496001439842308),(1801,139652338819167),(1802,1035951066376331360),(1803,1148557009912447198),(1804,9408852905719624155286),(1805,9445746397714998100125),(1806,1139534415213011140),(1808,69826371084375),(1809,30830486416546749686530052),(1810,1022438075987951764),(1811,53332622811168),(1812,1008928926910300366),(1813,240187571441019956135555612716),(1814,136903760986196),(1815,191870819483724),(1816,69825498456124),(1817,3837386691974174941191),(1818,222852783929048799819505975313),(1819,1825617434191872281639170223775790),(1821,130857387729065),(1823,1071984268623061157),(1825,247606143699950350403966746630),(1828,3837359664329499680836),(1829,563003286044024861),(1830,77378373754336014173970577),(1831,122060287959187),(1832,1148541615004565708),(1834,5192923329947888899567644306800796),(1835,454892702778335252),(1836,572004986935435337),(1838,864795044384989340),(1840,1783478785128718412),(1841,1648378493358686257),(1842,562996686692458525),(1843,9408965512754617893036),(1844,222854899623056136557652131844),(1845,563003286044188737),(1846,66498890031625530464845957),(1847,3726625148993387438100),(1848,3726656680787848798228),(1849,9371909829592087273534),(1851,30830929165428868883472390),(1852,314474553411819013518439956524),(1853,77379554481080115716956305),(1854,9445881521099197178046),(1855,69827377856604),(1856,589329282504707858800415850583),(1857,604186074354943536044875022504),(1858,69823350931504),(1859,9187491977934352736390),(1860,9335065929974877429893),(1861,121501739794500),(1862,626473226745202399219209117778),(1863,3394583752918373408805),(1865,468429893160902701),(1866,33551012259561783922475052),(1867,1842007985816510510),(1868,8117414157133615939717),(1869,31131795439656287464644612),(1870,69827377872961),(1871,609136020754362200886062203080),(1872,309512213530320782689804173358),(1873,31435871794169839217975337),(1875,9408911464061128679632),(1876,68726725238869),(1878,35738154827793),(1879,69827377856572),(1880,572025878662881333),(1881,162179173105668),(1882,2576175538225075449395465706487852),(1883,4058752127208505663561),(1884,50583374045252),(1885,463922444504735795),(1886,454896551270432809),(1887,1035941177416278159),(1888,454910297112125460),(1889,810742502202318997),(1890,68723436593188),(1891,572024229798355023),(1892,563005484866117705),(1893,572013783632502857),(1894,14905261978522338271264),(1895,3837377666631099293704),(1896,3837377684775725506565),(1897,4464575992130506661895),(1898,1842033274382549031),(1899,68010268698602296885641361),(1900,68726725271643),(1901,68726724976693),(1902,4021845109568224796722),(1903,1787940598146211846),(1904,436895898468458528),(1905,1819524072808636460),(1906,563017029469773901),(1907,139104127500494),(1908,436896997912928321),(1909,1139540463197888669),(1910,314466089897991983743378079785),(1911,114905475375169),(1912,31435797935129352399659049),(1913,554003234286264358),(1914,33551012273072582468943916),(1915,468430992672546863),(1916,240187571441019951737509085201),(1917,436884902143926289),(1918,436895897461628957),(1919,14647097629632178044934),(1921,122106193546838133239447581),(1925,292768063861006357),(1926,9408979023552627589310),(1931,572025877991931983),(1932,37480242601799905253621788),(1934,12839492374438441771036),(1935,807167736690847856388574085126),(1936,1148548761964495038),(1937,14610258207224705490976),(1938,1010190507854859483463891394592),(1939,9445881521099734106284),(1941,88859885123832280323784710),(1943,99517077127208),(1944,68726725025851),(1945,626471413061253009550160543838),(1950,77380587539282837308948508),(1951,67131490230869530513710367312277798918),(1953,30225949715258441121996806),(1956,9335079443514820132892),(1957,292763115253374996),(1958,3726535066004918345748),(1964,1581108),(1965,468400752277233669),(1966,17281911279381360920289159400036368392),(1967,118478567704390695104086022),(1968,292763115857453076),(1969,12396576848689819590672),(1973,15053115172981817532478),(1974,4021858607171692167176),(1976,2576173057811192995662985037332508),(1980,1148522370530853014),(1981,1783494178157273166),(1984,1139536613296603300),(1988,17281424422311224789912552945005674500),(1990,217707664891948),(1991,125357278396468)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749552,get4 s2749552 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749552 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17640518b790bd9 0xd5c113809a8147 0x54c166409b83a2 0x17c04d8f3f17e6) (w 0x17cc795874b0ea2 0x1f3c41987f3105e 0x143c2218e77080e 0x3d7434682c28137)) (q (w 0xcbc5e3835b02a2 0x292c173899517e6 0x39dc04d818716f2 0x110c41788670146) (w 0x2ec05f80bd09ae 0x81a002c50f000a 0x1402087d30fe6 0xec24980630976))) (q (q (w 0x1dc114803d0b62 0x16740e380070aaa 0x1ff2002c1c7000e 0x1ed478581d1044e) (w 0x17ac33381451f12 0x12dc3ad80dd01c6 0xbe41768a970e4e 0xf424980050a9e)) (q (w 0xea425d40058aaa 0x16002889c807b 0x140e382c7000d 0x16740e3803b1116) (w 0x2fca002c1c7000e 0x1444440078656 0x10634386c08077 0xea031c64b0c45)))) (q (q (q (w 0x25e401d40778562 0x19540cb8d548137 0x2f65bd81b28147 0x1d6a06ec5eb0325) (w 0x1b2414640e385e6 0x22744f6888a8227 0x390c0fd835682a3 0xbbc4004153851a)) (q (w 0xbcc76e415d85c6 0x54444586c901c6 0x1dc04d84b70327 0x191444c41b38926) (w 0x11240c1860f0bf6 0x2a4331828d0886 0x1b2436280e305e6 0x25540a8888b112e))) (q (q (w 0x124c04d84b706da 0x2a60d9803b00ee 0x2a420d80e31115 0x1dc04d8493096e) (w 0x44c3ab40a98b2a 0x2272103c5eb0367 0x37fc6c640a98152 0x37a459286a10d3e)) (q (w 0x1a6c18642298e22 0x1e3c39d8228845f 0x25846af8ade8453 0xb1e3d185d08587) (w 0xea632a86710bf5 0x222a20ec5d90be1 0x324a28bc88701ca 0x15bc28cc9b51422))))) (q (q (q (q (w 0xd1c25c8517112a 0x1c54249878d164a 0x15fc05480770b16 0x5a443b40a9913e) (w 0x1de03b888a8aab 0x16c605485411129 0x176e12c826103ed 0x9cc14782e31701)) (q (w 0x12ec1bd85d90f6a 0x2e6c5688e148bc7 0x3c6439d80a10f1a 0x2a428785310926) (w 0x162c2d889210b36 0xcbc4ca40a18afe 0xd741ac827103f6 0xbc40728a810526))) (q (q (w 0x153404888e502ca 0x143c2bf859b0142 0x162c49080770152 0xcbc71a40a18b62) (w 0x2eec1ac835d10ee 0xbcc053816102f2 0x1c7426884ad0a96 0x2a428785310afe)) (q (w 0x25e4443859b0b72 0x29e03b80a10076 0x1e3c59283470a31 0x221c38a80a7113a) (w 0x28405485310afe 0x2274048888c814f 0x178c1d789608a33 0x357456888971132)))) (q (q (q (w 0x1cec3c78de90d0e 0x227428c88330e2a 0x3942a7854d0b36 0x14c42bf8493014e) (w 0x28403b80a90a1e 0x1e8404d40a1913e 0x222c4d1889c814f 0x29c29885410a86)) (q (w 0x178c4bb40a78142 0xf3c4478e7707ea 0x2f946c489b906da 0x171479184630876) (w 0x12b438e84d10a0a 0x124c269839f0b72 0x1e840b6853f0a66 0x124c269803f0076))) (q (q (w 0x29c04d8e6b127e 0x115c3bf40a78142 0x299c22d85ae8153 0x19e442643af964a) (w 0x27436845058f1a 0xc3204ec7bd0bce 0x365c3b286c3046e 0x146637f86770902)) (q (w 0xa4414781910139 0x83c3b4409d8976 0x16c651289b48a9b 0x146a076c0ed110d) (w 0x9144d345e38e5e 0x122432f86c08bcf 0xe84096803c8c13 0x225201ec53b0926)))))) (q (q (q (q (q (w 0x17ac047460b814e 0x9cc00d812d0eaa 0xa3c14984bb0d92 0x2002047cbef0926) (w 0x390a2f5ce4305c6 0x12dc0c981510d92 0x54617987490506 0xe84447806d193d)) (q (w 0x91443b81511ef6 0x3e341ac835702d2 0x221c01d800503f2 0x39c3da84931536) (w 0xdfa0a8c2f3011e 0x64c071812d0836 0x1d241418493096e 0x3de2096c2f317de))) (q (q (w 0x6ec32789490dda 0xe841d6888f1132 0x5444da812d1ef6 0x39c6c487b5104a) (w 0xec179808f0176 0x23e01f839f0202 0x4b62d485a31dcd 0x2c920a8c56f0a09)) (q (w 0x21340a889b5025a 0x227438a856f0f1e 0x40430582830a2e 0x24fc24984d3011e) (w 0x29c03b809b0142 0x6ec308889882a3 0x320c15686870356 0x1b341378715136a)))) (q (q (q (w 0x1bec4b741938a0a 0xa3c04e82e1112e 0x27644e84b90a62 0x22640dd864f0c45) (w 0x6c3da8833075a 0x14ec01e8293111e 0x2740c9888705e2 0x182c44e878f0206)) (q (w 0xfc1cf81010076 0x28449f84d3011e 0x12e420c8531014e 0x26c24981510976) (w 0x9447c6403d80ee 0x5740b4835d06b2 0x98435d408f978e 0x7da04dc64b0d26))) (q (q (w 0xf444f409d8676 0x1822050c59d007b 0x29e133865f1af6 0x1aea04ec33f0139) (w 0x54646a895d0caa 0x2c020c9c3751cd1 0x361444b425182c2 0x8b434745059132)) (q (w 0x182e2ec8b9a8c13 0xd5a322c2030519 0x1742327c7751cc6 0x1a363d1866b88f2) (w 0x37239bcb4f06ad 0x1d5414982030036 0x1ed47bd40dd85e6 0x12ec25b80df01ce))))) (q (q (q (q (w 0x1f9c06e897a8e73 0x1ce439684b51ef6 0x134c01f8c4f088a 0x39c50240dd8926) (w 0x12e46c7873501be 0xfc11680dd12b2 0x24f449f84d3189e 0xf400284930e5a)) (q (w 0x17aa06ec0a100ee 0x54c1d882ef0d16 0x18420a8b9b07be 0x1b2436287791ed6) (w 0x3c745478333011e 0x1f0c4148843111a 0x1eec3da87bd056a 0x39c01f87b30f5e))) (q (q (w 0x12ec26980df01ca 0xf40028493127e 0x1606e80a100ee 0x39c01f87bd0f8d) (w 0x24fc25d84d301be 0x28403b803d0926 0xccc7b84005800a 0x1862dc84191ace)) (q (w 0x195433886fb0591 0x18401e41539912 0x28424984d300ee 0x18600280dd12f2) (w 0xec67718ab10ef1 0x20bc1d882ef1c61 0x2a3a1d8c4191e32 0xeb41d845eb8e66)))) (q (q (q (w 0xe7c1d385048763 0x14161b9849309a6 0x14cc1d88ee91ced 0x10645cb8d67112a) (w 0x24fc24984d3007e 0x1dc002850512f2 0xf405080dd00c2 0x1b240ab851a800b)) (q (w 0x39646ea81931ed6 0x362406f84b706de 0x124c25c84d3007e 0x225c32c83f880c3) (w 0x21dc1bc848b00da 0x25e4199808f1ed6 0x3d8a047c39f06da 0x22542e185bf02d6))) (q (q (w 0x2104030888f011e 0xfc6c487b50f76 0x37c07384b709a6 0x28401e893f12aa) (w 0xec2498077000a 0xee20a83d8800b 0x363201ecc3706d5 0x1e5c3c14061868e)) (q (w 0x23e0cb8a5880ef 0x1afa050c6970c3d 0x1e8c64440dd8d3a 0x19c432a85f882af) (w 0x105633f81f68763 0x24e2282c42b0731 0xb46da47398afe 0x103a3a7c5fd0bf2))))))) (q (q (q (q (q (q (w 0x1dee2ae87598ada 0x33623becba9096d 0x1e5439447c182f2 0x8fc50847958e12) (w 0x19cc1c285fa8f87 0x176c34d81508f8b 0x5463a4830f1422 0x1b4425d82890be1)) (q (w 0x1cde1988736861f 0xf2a3e3c39f09a5 0xfee1fd83ff089e 0x2c8a3e4c6871365) (w 0x1b7c2fe47cb8036 0x14e44ca47cd8da6 0x2e4c33647cf8a96 0x1f5678f85be8fa7))) (q (q (w 0x221a3ebc4810d85 0x1b5c30b47d98a9e 0x1f261cf87c88fb7 0x7da3efc46307b1) (w 0x1f8e3b487e18cf2 0x1f9e2b78a1112dd 0x1fa62b189b5075d 0x103a3f5c0a103ed)) (q (w 0x203623c88098906 0x203e0ab89a10e7a 0x3062408c46d07b9 0x1df240acc271422) (w 0x2c92187c30f0e56 0x28443b3406180c2 0x111c2ad8d8c8efb 0x8a639d8b250452)))) (q (q (q (w 0xc3a223c0e5116d 0x1702187c5d906e6 0x198c42945c182d6 0x116c59248178ed2) (w 0x3712410c73b0f02 0xb84149464d8c9a 0xa4c4db8850904f 0x195e32b8dc49063)) (q (w 0xcf241ac6951365 0x1cf43b348378cf2 0x20ee33c89b49073 0x20dc4c448439b5e) (w 0x1a5436048459b5e 0x212634a86b8908f 0x36041cc83171bdd 0x18fc2fb85f9005e))) (q (q (w 0x212e2ee86fb0ce2 0x213650080051135 0x226a427c2331365 0x144c2fe48db9402) (w 0x1aea289c6fb0bee 0x2b943498daf106e 0xe340d085fc906f 0x25266f783989243)) (q (w 0x1a54207495d8342 0x2b2c35d873d12ef 0x360418b82631343 0x19c42fc85f7070a) (w 0x18dc44b86fb0bba 0x25e44d1c6271112 0x236c1418899111e 0x362441649ed909a))))) (q (q (q (q (w 0x1f5624984b90faa 0x18dc450856f1185 0x11dc361482d9e92 0x1cf461b8385081e) (w 0x18dc48d4a038bee 0x1bec5294a059186 0x308c3728a02944f 0x280e33886fb1596)) (q (w 0x187a525c6a1192d 0x18dc44b4a538d42 0x223c4448a03152f 0x18dc45c4a9b8c4e) (w 0x2a6c4264b0b91aa 0x1a5c35d4a9b91b6 0x2c2c5768671186e 0x189c54d83090626))) (q (q (w 0x2a6e4f688db109a 0x71c4f689851115 0x25724c2c8991536 0x212c2fc85f70626) (w 0x231437d85dd0ce2 0x17da4aec62703c6 0xec4338819b1292 0x12b444b86fb0bba)) (q (w 0x18d44ae88990c4e 0xec625683cd0c76 0x1a5c35d8671112d 0xec444c826715da) (w 0xf3431d863512ba 0x213431384ad130a 0x124c51043b191b6 0xec63d283b0909b)))) (q (q (q (w 0x264472a84270d85 0x25ea4a4c6fb0ce2 0xec446d80050c62 0xc5c19e8a4a8763) (w 0x194c501495d95da 0x1fb624487ec930b 0x30da4f6c53100f5 0x1c546e84a039846)) (q (w 0x37bc4d04a218682 0x3a0c2fb820f0412 0x1bec33885dd0bf2 0x18dc31888e711d2) (w 0x20d24d0c627038e 0x19e404d4835876e 0x7dc5238a528137 0x11dc4234a478e22))) (q (q (w 0x292e2988954908f 0x103c34b84770d71 0x2b2c611873d03ee 0xf844274a538ce2) (w 0xc3434b86b90d76 0x36ac2fb838514a6 0x18c446f88e90bba 0x19c437f86270c76)) (q (w 0xec61d8888c87c3 0x1a540fb8a13166d 0x1b946f6484f8d2e 0x294e3b487651426) (w 0x30c254dc6791905 0x1e82585c89f1bbe 0xa8437287670a62 0x333c4438589109e)))))) (q (q (q (q (q (w 0x1c2c32688950762 0x1e8433c8a528f43 0x193444a8ccf110e 0x193644d83b10e16) (w 0x1a4c3d0ca9b1311 0x19363268b0b126a 0x1b9439f8bf50fc5 0x193444747e38ece)) (q (w 0x191c32488fa8c9b 0x4ba326c64d109f 0x320c51282a307d2 0x26ca1f4c6931b5e) (w 0x284434b81c11446 0xfa444f8ccf110e 0xec42498cf712ca 0x38c41d843e9909e))) (q (q (w 0xfa444d484f85c2 0x2fd21f4c88f0c9a 0x1c643b58c0d0dca 0x23ee3ce889a8c9b) (w 0xfa2511c72b151d 0xb8471843e991f6 0x1b5408c852e91f7 0x1a5466d4a538db2)) (q (w 0xfa4379889a9537 0x1d9c38787e887d3 0x19e43ce86f30e76 0xa7c6594b0b9862) (w 0x3fc2bc851d0a3e 0x227c39d87671616 0x177c26884ad0e1e 0x3fe2dc879d0de6)))) (q (q (q (w 0x30c433c86a91905 0xa7e3ce865b11fe 0x1bcc38789650e51 0x1e741f4829f01fe) (w 0x5cc132887681ff 0x1cfc34e85c303ee 0x198c3b286b90d86 0x17640c584770bde)) (q (w 0x225c4438a130c5a 0x1e7437985311132 0xa7e1d88ccf0b12 0x2264354c62d16fd) (w 0x198c44b818b1617 0x16e4281829f0ed2 0x1bcc39484d1095a 0x1ca44b2879d0e1e))) (q (q (w 0xa7e387879d0de6 0xa7c599c65b111d 0x3fe4ee80ff07d2 0x145c44f83210fd1) (w 0x124c26887611686 0x1fa634d8c82853f 0x2c2e0c586631615 0x227a14fc29f0ec5)) (q (w 0x16e4585829f0e76 0x1c3c3ce86f3112e 0x284419087e8853f 0x259459987289617) (w 0x1bcc1f4829f1667 0xa7e38780ff0f3a 0x1c3c14f884f1665 0x277407f879d0de6))))) (q (q (q (q (w 0x39414940ff9136 0xfa610486c2853f 0xfbe74185f907de 0x213e32885dd195a) (w 0x37ca599ca4b1671 0x17746568cf7109e 0x83c2fc484f8ca2 0x1b7436f8acb1d06)) (q (w 0x19443ce86710df6 0x19441f787b69683 0x2cce59980fe87df 0x1ae4565869d1421) (w 0x284c1f784770dca 0x19c45998517111e 0x1e745a087291672 0x3fe07f86510df6))) (q (q (w 0xfa674183e90bf1 0x5d63f7871502e9 0x2cce74182090bf1 0x3fc1d8834b0579) (w 0x140c39440ff9112 0xcb45584b418e1e 0x1aea5afc7770ee6 0x27f41ed4b679922)) (q (w 0x1da433185f296f7 0x12b45a085170ade 0x1e7437983cd09a2 0x22625bec3730c72) (w 0x62c5be8647061e 0x1bcc24986391d82 0x2fd40fb430f8f3a 0x2dfe372873f16fb)))) (q (q (q (w 0x355a187c30f112d 0x70434b89b3073e 0x18e47784b819422 0xc3c44b8b8b85c2) (w 0x3772187c88b01fe 0x1b943db85f91bde 0x19c43ce86f31596 0x162c49c4b938ca2)) (q (w 0x15bc28b8b429737 0x19c424984d11682 0x1d743ce86f30ca2 0xf3459c84ad1726) (w 0xc3e44480ff061e 0x124c72482231be9 0x2152111c3730c72 0x2e2c40b475d85c2))) (q (q (w 0x15bc3d183730c72 0x3944598223123e 0x2522111c4931d82 0x2ccc107802f1a16) (w 0x177474185f70bf2 0x252633886fb0c7e 0x24b448f84931735 0xf3411189271292)) (q (w 0xc3c46c88c9095a 0x1a1c799494981fe 0xe6421285770d7a 0x17e45998321005e) (w 0x18fc2ee8e830bee 0x19c437d83cd095a 0x24e44964b338b12 0xec466788b31666)))))))) (q (q (q (q (q (q (q (w 0x23644648223124e 0x25243c689350b12 0x124c07f830f123e 0x15bc50f88b29293) (w 0x249c24989910a62 0x355a599c7a30446 0x3a0c31f892d074e 0x1fbc64489350dca)) (q (w 0x1bec249856f0642 0x1e8c11189270ce2 0x236446489491666 0x32a23f7c0ff061e) (w 0xdb45914b418c7e 0x1cfc191820f15ee 0xec41a58a4b1912 0x1e8c11189270ce2))) (q (q (w 0x22cc0728b3305c2 0x23244a487ef11b2 0x320a07fc0ff061e 0x1cfc20a42238d42) (w 0x19f42bb8762861f 0x1d8c3728e82882b 0x1fbe75981b48aef 0x28443b3830f0ed1)) (q (w 0x23661678322861f 0x153633f854d14b1 0xa324a4c6a1156d 0x14ac2554a4b830a) (w 0x9fc50c82df01aa 0x14ae02d81d481ab 0x3a22046c0290119 0x194c3e24a5989de)))) (q (q (q (w 0x20d632488348f8b 0x2f7a599c6f51a05 0x18b450a4b438f1e 0x17d638185f4942b) (w 0x195a5c5c7a31bc1 0x1c0c49046578dea 0x1fb63d187ec9243 0x2a6a5cdc71917e9)) (q (w 0x1bec20a4a9b8c92 0x2e560ff8b94882b 0x3a8a5d3c7151ccd 0x1e6441b4ba98c72) (w 0x2c2e3c68b0a906f 0x3822187c6fb061d 0x1fb46754bb98e0a 0x5463c6815097a7))) (q (q (w 0x2682114c7110451 0x1bd41f743e187c2 0x2056325881487df 0x37ea0d3c5f5034d) (w 0xe47a145f58c56 0x2f7e17f8e649343 0x8a20a8c31f02a1 0xacc07f42298f1e)) (q (w 0x2f963388d1281ff 0x1f8207fc2b901fd 0x1f863b387690e7e 0x35ec35c4bf59422) (w 0x1aa41b686631803 0x3fe07f889a980f 0x303636e86e90559 0x1daa60cc6e50ed5))))) (q (q (q (q (w 0xb26298836d0592 0x2b2c0fb86e51b55 0x1ae411b830d1846 0x1ae434b830c9847) (w 0x6841cc84831bde 0x18fc2ee8b410bee 0x30c633887a30dfe 0x1fb2117c22f1905)) (q (w 0x2b143bc4c239846 0x325e0b888869923 0x15e411a851d0f09 0x19c432985190d76) (w 0xc3434d8d391912 0x14663c6873b1596 0x327645380e511a1 0x3402223c44711b9))) (q (q (w 0x21bc45e4c9f8f3a 0x14c44f0882c9953 0x20b607f83b1000a 0x2224123824d0609) (w 0x16744fc8b01168a 0x2be4416814302c2 0x2d5409182830e92 0xc1637f83b1063e)) (q (w 0x6742fb8a630c99 0x124c18286710bba 0xc7c5aa80050c4e 0x231a182c0ff0dfe) (w 0x19365ea88c50c52 0x124c4dc82c90971 0xb2607f80050c4e 0x20b646186311239)))) (q (q (q (w 0x22244f0c6311131 0x3fc002830514c7 0x228431b88ae860b 0x2be60028a05199e) (w 0x17dc14a8b7f1d19 0x1c642ee8b411b56 0x22c2659c6710dfe 0x20b466788a10c62)) (q (w 0x124c1828af91966 0xec41a582bd0c4e 0xc1607f80050e3a 0x36bc0f185190c99) (w 0x222228ccbf7136a 0x19c4164482d952e 0xc1406c8297105a 0x1bfc0028519113e))) (q (q (w 0x1c741d8834b057a 0x36ba182c4ad01fe 0x231228ccbf7136a 0x2a5e4378ca90c6a) (w 0x2be607f882d0009 0x17746d58b7f17c9 0x24c25f2c6ff0e32 0x308a654c8cd0c62)) (q (w 0x19c45f281e30912 0x1431387a315f2 0x1c741d8834b057a 0x27ba182c30501fe) (w 0x39da57cc4931dd2 0xfc3ea853f0a66 0x23123eac49309aa 0x1f525f2c6350c76)))))) (q (q (q (q (q (w 0x124c2c489ef15f2 0x19c437d8d6895f3 0x32ce21283989847 0x1f1e2bf87c71af9) (w 0x235a661cdeb1101 0x1422286050faa 0x2d041078e82999f 0x3244269420f8bba)) (q (w 0x1f52648c3330b3a 0x18d465384d30876 0x134449588dd1c26 0x26d23eac0050926) (w 0x26e3c68daf0136 0x291a3eac7d51245 0x2b4266dc5db13be 0x1cec3c686930f8e))) (q (q (w 0x189c1d884930faa 0x1f1e07f8603000a 0xf4400c84391c45 0x12e425b85af0176) (w 0x309c6c685310a3a 0x1354269839f007e 0x1e346d78ad10afe 0x1b7c37286d70faa)) (q (w 0x1424984d10f8e 0x3fc30183050762 0xe7c0dd86228b5f 0x1cec568857f09a6) (w 0x124c2d787a3113e 0xc1407f80050c4e 0x1f1e31488988b5f 0x1f5644b80ff000a)))) (q (q (q (w 0xca43bc45af8b5e 0x26cc3768687055a 0x13541cf81010c42 0x309e2c4871913de) (w 0x2be444a4ceb9236 0x33ac00286350c06 0x189c24981bb1116 0xec42d78305000a)) (q (w 0xe7c40a4af981fe 0x221c26986d70ade 0x124c6b3859d1922 0x1e8c18280050c4e) (w 0x222c38c80ff0762 0x16be3ea8af90b5e 0x308c4268a11116d 0x2c5c5cd8b7f1246))) (q (q (w 0xc1404784930e32 0x19c42ee85f706da 0x3fc00286270df6 0xd540ec8b068fab) (w 0x19c437d8b410f1a 0x20543ea88dc902b 0x32423eac3050b5e 0x1431384930e32)) (q (w 0x16bc2ee83b10faa 0x15bc6bb47d581fe 0x212240ac7a30ce2 0x15ac1cc840f0912) (w 0x1e8c40a880f0ab6 0x2d042fb819b0faa 0x1431384ad0bba 0xc1407f83b10696))))) (q (q (q (q (w 0x1f562d786710df6 0x3574407c531150d 0x20561d885af113e 0x2c2c2988a1f1159) (w 0x248c3c68d5d1312 0x19c437d8493102a 0x28cc36148158b5e 0x228c0b8835d048a)) (q (w 0x26240a8853105c2 0x237405288d30f1a 0x189c1d88749102a 0x1bec2f080ff000a) (w 0x29618285af0ce2 0x329c3bc83d5199d 0x124c2c489ef0666 0x54607f83b1000a))) (q (q (w 0xdb414981830751 0x124c16484bb05c2 0xb2633886fb060a 0x1de41d4c60509a5) (w 0x54448e83330b3a 0x3fc1d880050926 0x1fb2052c0a50faa 0x223c2b7830f04b2)) (q (w 0x226431787a3110e 0x3fc00282c901ca 0x2943ea85af060a 0x1f1c44b40a59116) (w 0x294158830481ff 0xc3459b81f6814b 0x18a447c41518dfe 0x18bc49242c98c6a)))) (q (q (q (w 0x1d9a164c2c911ee 0x1ca2182c6e50dae 0xbc4718430f89fe 0x94617082508763) (w 0x1c642ba88270fc5 0x16be3d1897087ab 0x221a3e3c18b1061 0x29444883d51e96)) (q (w 0x225c323879d0316 0x264c44d888b1112 0x15d445343d5814a 0xdc0da47d58ece) (w 0x1e7433883ee806f 0x31da1f7c5dd193e 0x144c109875f0056 0xe244e7830f0f6e))) (q (q (w 0x2ce46e585028a27 0x1f523afcc9f0ce2 0x213a3eac2e105e2 0x19c459c875f12e2) (w 0x1d7e320870b0f3a 0x18fc338820f1ab1 0x157c2b8840e902b 0x1904289875e9063)) (q (w 0x177444d88910e16 0x2944c984d107aa 0x3bc25189a887ab 0x1624048889e8a27) (w 0x15d467140918afe 0x21264ae89668ebf 0x131a1eac3d51401 0x21361ca8a6d0056))))))) (q (q (q (q (q (q (w 0x8321eac3d51135 0x1f8a106c36b04b6 0x254a12dc7190c92 0x213e37e873b15fe) (w 0xc645fa825d06d5 0x287e1718bf29147 0x213a519c26f0559 0x2b444da857f1852)) (q (w 0x221a57cc73b1b5e 0x1c7415e4aff9b9e 0x225c5f28850960f 0x96c4c88663111e) (w 0x28ca59bc8890ed2 0x2bb4147809d0382 0x2f9638c82e1062e 0x170c29887a5166d))) (q (q (w 0x2f9404888910dfa 0x308e44580a5160e 0x15d4614c167110d 0x2f9463bc6fd166e) (w 0x308c3d280a51122 0xf54583888b0202 0x250c39a8e9497cb 0x10ec424889f1302)) (q (w 0x170c71385c50a62 0x126405288910dfa 0x31dc4484c2389aa 0x2c244474c77814a) (w 0x8b430e87fd0c86 0x26044a187350d0e 0x308c63b8791113e 0x62c17088970bba)))) (q (q (q (w 0xa4414781850312 0x135426c894d073e 0x1c64583809117ca 0x2461ea888b1112) (w 0x3caa583c63710a1 0x3d40a14be58312 0x190c4e74c2380fa 0x3ec26446438bba)) (q (w 0x62c40a889698ef 0x1bf459b4c918526 0x2cde05288910ace 0x22442b386fd1921) (w 0x222c0488895014a 0x1e8c59b4c919112 0x22544458c9105c2 0x7da048c3d50122))) (q (q (w 0x1c646e04235846a 0x2e542f743d58376 0x26cc3008a5e966f 0x250c3b983290d0e) (w 0x1c642c48c270d8e 0x309e3728d8c94bf 0x1e3c3f3884f0445 0xbd440047e78ace)) (q (w 0xbec40042f585ca 0x10941cd42e985d2 0x333e00a85f09923 0x1f9c671c165110d) (w 0x21da675c6fd113e 0x15fc4438cd902de 0xa3c367894d1702 0x1e8c32587e305c2))))) (q (q (q (q (w 0x1bf438c816119d6 0x5be05288910ace 0x1e8c3258da10fc5 0x22442b386fd0e32) (w 0x244445816f014a 0x26e04d889e82df 0x5be446809102de 0xa3c5c0c6c9151d)) (q (w 0x1e8c32587e305c2 0x222c37e80910e32 0x1f8e05288910ace 0xc8c4da827f0559) (w 0x1e3c4b787e7109e 0x5bc08087e3113e 0x2440dd87190ace 0x223405288910dfa))) (q (q (w 0x6ec3258a5e82df 0x1f9e138828e8fc7 0x5bc44a87e30135 0x24604882b50122) (w 0x20c204dc95d1089 0x5be1a088491042 0x1bf417082f115fd 0x1bf42ba877c908b)) (q (w 0x1cac60b8e808efb 0x1cac5e786e50dd2 0x257612981d69093 0x2fd257fc38f081d) (w 0x6ec52f4bcf8382 0x2c242228bd6982f 0x3daa5ebc4d91302 0x1ecc7af4ceb8652)))) (q (q (q (w 0x251404e820c8f67 0x373418c81430432 0x1e9c0bd8eeb0ece 0x250a106c5750632) (w 0x2f5c4c084d5045a 0x1bcc27e8c9e8433 0x213c111877c928b 0x26ba111c73b0aea)) (q (w 0x1bac56649819616 0x19242648ae70dc2 0x21ae44784fb10d6 0x2b363d787d101d5) (w 0x2f5e3da81051611 0x211456680170519 0x296c39580bb020a 0x359c1998a8f1396))) (q (q (w 0x167444580a51122 0x83637e820c9397 0x321426686790119 0x11742db873d0942) (w 0x9ac2e880b7016a 0x15c4fe848f02fa 0x15e3d185670dfa 0x15c10c81050f65)) (q (w 0x205441688970316 0x180c26882b51112 0x22442b386fd01b2 0x272c446859d014a) (w 0x36c070889f0f46 0xf344458091110e 0x272c446820d10d6 0x36444a85670f46)))))) (q (q (q (q (q (w 0x29444886fd0122 0x225a02bc89b113e 0x2360c1818b0c86 0x11a43fb8ceb0559) (w 0x2f041ef8f2b0356 0x2ec56680170026 0x27bc09384d50202 0x131c377849106da)) (q (w 0x36444385751352 0x8362c480a51122 0x389c2e28b2f1719 0x36c0b38bd70433) (w 0x18ec284820d01c2 0x16e430184d1079a 0x83644d87190b12 0x103a22ec6cf0519))) (q (q (w 0x9142af8571108e 0x268c57681d104b6 0x23432486fd0f4a 0x3092046c88b1112) (w 0x389c77d87791376 0x22340b68333194e 0x297c0d581c1011a 0x2224106888f0c92)) (q (w 0x29444880910fc6 0x15c2c4888b1136 0x2f3c52f4057913e 0x221a046c6fd0aea) (w 0x223404680918762 0x251444a888b056e 0x2244323879d113e 0x8a202bc057014a)))) (q (q (q (w 0x224437e8d63025a 0x5ba046c057014a 0x4b638886fd0f22 0x1e340b7c16d15f1) (w 0x294448812d111a 0x236046889500ae 0x29a2096c5471329 0xab43b3876304fe)) (q (w 0x359c450420d981a 0xb8451187668453 0x2a4c75e425b9602 0x246c331818b0763) (w 0x2c623c8cc890ec6 0x1bf43e3885501b2 0x1f8e0c585ee8f67 0x62c42a8a2d0525))) (q (q (w 0x36c07087ba902b 0x25161cd8d6090d7 0xba24d1cb811d79 0x1bec5a0486b90d6) (w 0x1d841b280dc9353 0x3544673436595da 0x1bf433883890ca6 0xa4c1398b688ec3)) (q (w 0x157c25084c49397 0x1c541d74a2d8dfa 0x2d4c2af8679067a 0x1bf42688a2112ce) (w 0xdb45c4433d8b72 0x62c6f349678cc6 0x297e19e888c9443 0x83a534c4550789))))) (q (q (q (q (w 0x134a107c6710c7e 0x3643e34a938d96 0x221423e86be9683 0x2e060c586a8910b) (w 0x2b0e24886cb1585 0x177c19182d11bf9 0x157c2508d5d109e 0x103c34c8c8285a3)) (q (w 0x128437843238abe 0x36bc16883ae971b 0x82c35f42d18dfa 0x1df41684bc18cf2) (w 0x299c2af869b0ece 0xb4639d86fd075e 0x103a228c4511781 0x3184262477d8cfa))) (q (q (w 0x1bf43b18ccb184b 0xc3e32d830e99d7 0x339267bc21f16b9 0x1eda672c6fd0aea) (w 0x1c846754d038986 0x2bfa390c6dd0dc2 0x54e64481530e7a 0x1a542618c8b15fd)) (q (w 0x327c3388cb1195a 0x288448e44c38dfa 0x234c48f88c31236 0x1ecc37387909917) (w 0xdb442947918dfa 0x1b9c33184cd195b 0xb843b387691963 0x1bf43e380d90f22)))) (q (q (q (w 0x1b346d18c848f23 0x1bf43d98ebd0dce 0x1d9a3d9c18b0ace 0x1ecc1708cb91962) (w 0x159c37e87c701b2 0x374c40d88088f67 0x159c1b18dd90baa 0x133406c807a9963)) (q (w 0x116c35f407b8dfa 0x342e23c868d19d7 0x17fe2ff8ec30999 0x11e435f869d15d9) (w 0x372689c309186e 0x3761848aed186e 0xc2638a89b505a1 0x1c54641845113fd))) (q (q (w 0x168c56844518d32 0x159c6ae889e9a73 0x8be5fb822e9a93 0x2fdc11783231795) (w 0x2c645c8422f98ae 0x266437383130dfa 0x1fa63f481508647 0x2c662b3831d113e)) (q (w 0x1fa62b3831d0fd1 0x18e40c683770be1 0x1f8657687e08be3 0x23c2ed8d3f03ed) (w 0x195433886e50e7e 0x103c2d18b24811f 0x315c4278715136a 0x25ba592c567113e))))))))) (q (q (q (q (q (q (q (q (w 0x159c37e889f08a2 0x1bf4664894492df 0x23c0a949458ace 0x15fc3438eb6811f) (w 0x2e466d98a9882a7 0x3ea5e5c4750b95 0x11fc2e54d3f818e 0x1b946884d5189f6)) (q (w 0x19c464489911672 0x1b9c4a24b398ca2 0x251665c87670cee 0x32c62b386fd1962) (w 0x1aa2688c6a70d7d 0x1b742d74d558cc6 0x16be2b386511912 0x2bfc3be8d2d1ac1))) (q (q (w 0x2d5a3bec5670dfa 0x3af46f383711d26 0x176431a818b142a 0x355e18e81509a5b) (w 0x230a425cc311095 0xcf448e4c31867a 0x218a6afc6fd0136 0x2b8449c822b1706)) (q (w 0x645b487b50bea 0x3af414986cf017e 0x198c5a9886385c2 0x3b4c50a85ef0836) (w 0x1dbc05285d90316 0x2d4c19e891a96a7 0x26c0f18c311abe 0x8bc469409b8dfa)))) (q (q (q (w 0x26e04d833d045f 0x289464148d3911a 0x17d4653868708c6 0x26225a9c8c3117a) (w 0x379c20d866310c6 0x2940c58ed31936 0x2d4c431c5d90ede 0x330a6afc60303c6)) (q (w 0x329c6c889b508c6 0x246c26882d10b16 0x19846af88f70e2a 0x26c38e86fd0c06) (w 0x22c204dc8d30506 0xb8417887670aea 0x330e37e88c71d7a 0x198c20784511311))) (q (q (w 0x1b346fe85ef0942 0x231c661818b04de 0x1cec37e85df03c6 0x5bc4614cc398ae) (w 0x1bf417087a082df 0x2fcc0a287ba8f43 0x1b3c13882730032 0x62c75e88550526)) (q (w 0xd5c0b78d5f8c6e 0x36bc34983290f42 0x5be469809b1986 0x2be41118171115d) (w 0x26c0b7891b124a 0x10456b409b91a6 0x1aa41ae81c9048a 0x254c3b3866305c2))))) (q (q (q (q (w 0x329c2e184630a62 0x1cec37e858b02da 0x180c3308b530c52 0x234c04d871d045e) (w 0x1b0434d81508083 0x9146d7866111ae 0xb841ac835d0652 0x118c298884f0ece)) (q (w 0x162c0b68ca70b86 0x10439d871d0dfa 0x106469809b045e 0x26d440d8821081d) (w 0x235438a8bf70a12 0x134462b809b0082 0x1a2469640418e3a 0x24e42fa86cf0932))) (q (q (w 0x1f1c7ad837c8137 0x1ffc2988b5b103a 0x59c59785c3170a 0x26c46f875f114e) (w 0x18a42ec80a50e92 0x62c6f3841b0cc6 0x384c444889f1936 0x15c498416f89a2)) (q (w 0xa0c02b88988447 0x564696416f82de 0x106c1bb8593080e 0x322c64d8ed30136) (w 0x248c0468439123a 0x281447a87911062 0x1c743a4816f1186 0x56644b82830082)))) (q (q (q (w 0x1a1c3318eef0d71 0x23fc0c585f51bce 0x366449c416f919a 0x2e145ac422f917a) (w 0x5b465389fb1376 0x8bc0c58de70666 0x5bc2c485d90c52 0x1c743a486030cc2)) (q (w 0x5bc141822282df 0x38c4424899a8447 0x1bf41148575179e 0x2fca114c8c70b12) (w 0x1624776422f905e 0x1e8439587d48f43 0x2e5c37e89a3151e 0x5bc11182290b12))) (q (q (w 0xd5a0b7c1590082 0x17d417887711abe 0x15d448e88ad0136 0x23d43c88923011a) (w 0x1d240b788c3140a 0x26e0ac82830082 0x5be2c48b970f41 0x246c47b88c51256)) (q (w 0x26e02081590136 0x3092092c12511dd 0xc8c3b486e701f2 0x56618986fd1332) (w 0x170a111cf2f1171 0x56444642299852 0x14240d382290a62 0x18dc38e84d11116)))))) (q (q (q (q (q (w 0x26c09285890446 0x52e04d814b0082 0x56623485470b8d 0x3c0a111c24706b5) (w 0x2372191cb2f105e 0x27ba2a3c8b902de 0x17cc2f783cf0d96 0xbd41ae8b9503f6)) (q (w 0xc740a8821d132a 0x170c2328531105e 0x5c459781590b8a 0x233453e88a1172e) (w 0xf3e31a84d10e92 0xbd41ac800706b9 0x20bc18e8151043a 0x170c23285310a6e))) (q (q (w 0x384c0b881590b8a 0x69c1e784d1116e 0x151c0d383cf02de 0x1e020809b0296) (w 0x5462e28bab0645 0x2e5c45381711c4e 0x234447f81a70b12 0x26c0208007117a)) (q (w 0x17c4ae40078296 0x1e00388948297 0x2fcc10e82f506b9 0x1194298882f1aae) (w 0x389c2e285c3165e 0x3e3c4738171172e 0x24ac0d38589115e 0x246c47b88c511aa)))) (q (q (q (w 0x1e020809b000e 0x170c5b48531102d 0xec2020c0a51c4e 0x1d9c4a982e10cc6) (w 0x26e39d818b0dfa 0x19246d786930b61 0x5bc19e88e882df 0x26c29885bf08c6)) (q (w 0x26e31b86fd10c6 0x2ec0208b690eb9 0x36456184d5028a 0x389c2e185310f8e) (w 0x62c31b86fd014a 0x162c04d889e8083 0x49419e88ce8137 0x355a04dc8890136))) (q (q (w 0x320c410869b1c52 0x2fdc38a8be1136a 0x134404d8283024a 0x228c443409b800e) (w 0x1bf43f0833f02ce 0x15d4114412582c2 0x162402081250a62 0x22247ac888d079a)) (q (w 0x225c003809b111a 0x2e341d74007912a 0x1cec37e871504f2 0xd641948daf0bbe) (w 0xb8418484d102da 0x1bf4268884f0ece 0x227c407873b0696 0x7246f24041800e))))) (q (q (q (q (w 0x17ac6eb409b8d52 0x170c7138bab0646 0x2e5c05287490b8a 0x1040b688890b12) (w 0x211a003c895000e 0xcc411140418c92 0x22ec61888cc824b 0x3741d387de82df)) (q (w 0x2bfc31388bd0393 0x15dc463836d0712 0xc5c189820f0bfe 0x264437286e70e7a) (w 0x88e33886fd1912 0x162411185311505 0x22ec3af88a102de 0x23fa0b7c0070ce2))) (q (q (w 0xdb41c48aff0392 0x83c2ff89311952 0x1b9c39e83170626 0x357464489910dca) (w 0x1bf4052874912d6 0x35120e4c6710bc2 0x22da111c1c90a62 0x7242ba8a5f02ce)) (q (w 0xd8435f41c98446 0x11f443c85c48447 0x88e3af822308c6 0x237c5598be31581) (w 0xe2457f822311d2 0x1bf4141807b041e 0x1b9c36e86711392 0x1dcc34389910e7a)))) (q (q (q (w 0x322439587770652 0x1f7a111c1c90b12 0xdb435f88d1160a 0x15dc2ff8c370ca6) (w 0x1bf41898317041e 0x1b9c37289910ce2 0x88c4468c890e7e 0x322439587730d0e)) (q (w 0x103a111c1c90b12 0xbd62b8855f01ba 0x1dcc3438a030d7d 0x19c417a8acb0e56) (w 0x59c45242f58b12 0x16fc231857505ea 0x88c29882f58b86 0x3a0a111c1c90b12))) (q (q (w 0x264437283170626 0xbd2184c6711912 0xf8418485310b12 0x5bc0e482230c4e) (w 0x30320b7c0070dfa 0x2acc19481010356 0x231c45e87771582 0x1cac26888bf14fa)) (q (w 0x72c22e41c983c6 0xf6c7098ab31272 0x134449888ff074e 0xe240f181c91c62) (w 0xa0c107807b06da 0x178437e80a50e92 0xb8464486e71aba 0xa6c266407b9322))))))) (q (q (q (q (q (q (w 0x22120e4c6fd15ee 0x1a741ae824504a6 0x3cf40b881c915fe 0x1d2445f88dd1aae) (w 0x1b9c6ae86710bc2 0x26441708c890e7a 0x7245118c888393 0x5bc40780a500f6)) (q (w 0x20c2003c895000e 0x1ee6ae898908a2 0x7420b7c25f03ed 0x5344a641c9806e) (w 0x103a0e5cebd14b6 0x7bc40c42238abe 0x2c240818bd683df 0x10bc62c814284bf))) (q (q (w 0xc76717855685eb 0x16e400387a51119 0x3af44e588548647 0xeb44b0433d8316) (w 0xebe5d585c486c3 0x389c0a8cb9702a1 0xc7454343b182e2 0xf3e19180a50e92)) (q (w 0x21a40e887f7006d 0x29ac34781871d9e 0x30c0c6827687c3 0x176430686d103a2) (w 0xd441a781cb07c2 0xcc426a84d3007e 0x1b142ec8a6a8397 0x2e3c20c85ed030e)))) (q (q (q (w 0xec444f4187883e 0x1c268878d1c26 0x9de19188890b72 0x2a3c44f434f879e) (w 0x14442dc80070f1a 0xd461a783230b86 0x1ccc4dd81cb1c41 0x12641a8889f172e)) (q (w 0x222431b8323069e 0x72e2dc80070f1a 0xd3e2e28bab113d 0x72c2dc80070f1a) (w 0x3dc18f8b1c86a3 0xd821d8c5750dfa 0xec402b88990d12 0xd440b0889f110e))) (q (q (w 0x9dc44486370396 0x15e2dc80070f1a 0x222c20b841310a5 0x221c0c383b10b7e) (w 0x10047138161113e 0x222431b832300ae 0x16e4003878d04ee 0x15c2c4889e80af)) (q (w 0x15e2dc80070f1a 0x5460b8858902a1 0x1dca02bc057112d 0xfc73b41878c12) (w 0x7da01fc4d309aa 0x2f426c41cb842a 0x2f649c83a70d96 0x1e344448151113d))))) (q (q (q (q (w 0xc8c2dc80071c4e 0x16243c6889e82a3 0x16e40038151042b 0x18fc0e189b282a3) (w 0x1d241a7831c84ef 0x3a18ece27014a 0x29dc44c868704ee 0x221c49c8e210a26)) (q (w 0x142424c888f113e 0x14c42dc871d09a2 0xc7424c84d3073e 0xa4c44542778b86) (w 0x1dac06c82e10536 0x17dc0c186e51c4a 0x9dc1c486531f02 0x14c437e878d0ce2))) (q (q (w 0x15c2dc80070b86 0x16e4003821502a2 0x2b32003c32302da 0x3b1c4194057802e) (w 0x2f436384990fe6 0x2d4471b40bd9272 0x2d1419989fb1376 0x85615888d082a3)) (q (w 0x2b84405822b10c1 0x541c042778bea 0x398218ec3dd07b2 0x1a191c31d103e) (w 0x2364168434f92f2 0x1e345e4884f1616 0xfe2168c7150dfa 0xb421a8c6590712)))) (q (q (q (w 0xa0c1a585b909a2 0xb461a785c30a62 0xebc71381510b89 0x389c168889f017a) (w 0x71c141808d1132 0x1a05ec34f000e 0x162c05e888b0562 0x226205ec34f02da)) (q (w 0x3fc05e4151811a 0x1bf43c6807a85a3 0x18bc47f407b8ce2 0x18bc46843619262) (w 0x18bc44743af91ae 0xf3e05e83b19132 0x1bb436f81db0559 0x227c6b3888a87c3))) (q (q (w 0x1dac06c88268827 0x117637286fd1c4a 0x222c22e8575110d 0x17dc0c1807b0826) (w 0x1bf41e783891f02 0x19c41a780bd0c4e 0x23400382b105a2 0x222a003c0070562)) (q (w 0x4cc44488970f66 0x22243d98896817b 0x17fa099c88b0f46 0x24e2168cd1315fe) (w 0xd3e547859d0d8e 0xb421e7c0071129 0xc5c37286e70e7a 0x22343388d5902ae)))))) (q (q (q (q (q (w 0x159c00386fd017a 0x1f940f183cf0f46 0xf3c0f1813285a3 0x55c5118d488827) (w 0xb441e785670826 0x22641a78b188827 0x104c3d182d1111e 0x193405e42d1879e)) (q (w 0x3002003c3cf000e 0x2f633883890ca6 0x122405e87e5000d 0xf3c3d182d109f6) (w 0x96c58c400789a2 0x4cc3d185670dfa 0x58405e864d000e 0xb4427d84891bb2))) (q (q (w 0x13441e785670f46 0x2f61b68af6800f 0x1261ff804907e9 0x366a099c979000d) (w 0x25bc592425b85e2 0x259c1fa42d18f46 0x197c2448c85073e 0x223c39584d309f6)) (q (w 0x16741a78a8f1286 0x225c2b386fd0666 0xf3c099800705a2 0x5e476b413381fe) (w 0x159c047815685a3 0x104e3628df8811f 0x1c1e787a3011d 0x7841ff40078266)))) (q (q (q (w 0x1e0038898811f 0xf12099c33b14c9 0x78630e861f00aa 0x1f94003c08d000d) (w 0xf3c3d18b1888bb 0x221c1998d9a8a8f 0x1bf4511876705c2 0xf3c2b387a3034e)) (q (w 0x1c22e8547000e 0xf3e05d8acc800f 0x298222ec0071135 0x5cc63c45478a62) (w 0x18744ef81f68aaf 0x1b943a087431736 0x1e643498ae51cfa 0x5e42e845718682))) (q (q (w 0x1f6c32389f08aef 0x17fe27b87948bd7 0x138a304c6310c1d 0x2a22306c49f09de) (w 0xd8c3b4465982e6 0x1a54577468f8cee 0x1dc636c84e28ebb 0x12e23c8c3331ae1)) (q (w 0x1e74261479593d6 0x12043538e3e8987 0x68a3d0c1f10812 0x14f456647b38cea) (w 0x1f563da88331ef6 0x1f6e634843d1525 0x33416981350239 0x1f96244881a8fbf))))) (q (q (q (q (w 0x2e223fbc55b12d9 0x2444315c3730c56 0x1acc4f988f31226 0x1d8c3318c9f02ae) (w 0x203e39e855b0de6 0x1acc4f9881b1201 0x1bcc3b18489101e 0xf1a407c73d0ab6)) (q (w 0x1f7c08e84e5001a 0x34141e344e585a6 0x1d9c3698e9e902f 0xbc459144e589ca) (w 0x2e6c0fb481981ca 0x1acc2718d05078e 0x1d9c3b486d30cf2 0x26fc08c8135060a))) (q (q (w 0x172c2e7840d094a 0x224a09ac55b0e7a 0x5fc09a881d814a 0x172c24787f70b9e) (w 0xe7c1ec48218ab6 0xdcc272871709c6 0x225c25289bf0c6a 0x118c206888f1126)) (q (w 0x55c3fb80a50b96 0x173c410817b0e7a 0xaa430f41578ab6 0xc143b486b30d5a) (w 0x139438b8d4f0fbe 0x1cf420684a5137e 0x156c2e7817b0b96 0x172c2e7848f02fe)))) (q (q (q (w 0x245209ac1350ab6 0x156c2e58135101e 0x172c2448157014a 0x1f9444841358ab6) (w 0x4d609a855b0b96 0xab20abc0071121 0x4245e844e580aa 0xe5c0d28031001e)) (q (w 0xb6c04587670df6 0x4740f982d705a6 0x129438d873d0816 0x2745de81f68063) (w 0x22c18b8c928117 0x46c06984ed078e 0x1cc018800d019a 0x5ec03a82b50063))) (q (q (w 0x156c4cc840d02fa 0x129439e871b137e 0x168409a84f509de 0x103401840738f4e) (w 0x266403a84a50e36 0x13bc4df8cd90e7a 0x16842ad813509ea 0xdaa018c7a7056a)) (q (w 0x46461b8679013a 0x26fc01883191dd6 0x55a018c0730f4e 0x168c2104073814a) (w 0xc6018889280eb 0x1cc045c2b71135 0xadc48440318062 0xadc22e407382ae)))))))) (q (q (q (q (q (q (q (w 0xed4271407380e6 0x30ec555800e81a7 0x29646588b3d17fe 0xc43d3849f09de) (w 0x1694346411b9126 0x1cc08d8890834b 0xb4e2d28bca8237 0x1df42d28e4f1a55)) (q (w 0x1c6c24f84ef14b2 0x22443d380311126 0x2e22039c0730236 0x2074039411b86e6) (w 0x169427a80d285b7 0x393c622800e81a7 0x13d423a83b5077a 0x39c444b43178b4a))) (q (q (w 0xabc44585171112 0x15bc29882b500e6 0x225c3e3888a872f 0x1e9c28b845d9112) (w 0xabc0458a9700e6 0x11722adc2b5072e 0xabc0458a970f4e 0x103a22ec2b5072e)) (q (w 0x3640a18435034a 0xc64775817b08ba 0xb6c01883970ab6 0x19f4018840e834b) (w 0x9404443979dd6 0x13b463a8141027e 0x16942e8847b089e 0x19fc373873f072e)))) (q (q (q (w 0x3bac0bd87670cfa 0x1c6c01887a70632 0x3562044c6fb05b6 0x11e43d3867101ba) (w 0x60c05e40dd834a 0x1da417082931646 0x37428b840f0cfa 0xabc04480310f4e)) (q (w 0xabc4458073034a 0x1e9c42581e28113 0x18444258898817b 0xba40d681d5044a) (w 0x2c84147882f00b6 0xdbc36786cb092a 0x28f40c484bd0972 0x223c20788870872))) (q (q (w 0x12b405e87a71112 0x15ac2b785171eb2 0x69415780890a62 0x1cc04582b50062) (w 0x13d42d28c7c8113 0x15ac3478aba817b 0xb6c04484f50f4e 0x1d943318b0681bb)) (q (w 0x194c44b414186ca 0x145c4458141034b 0x15bc37386d9055e 0x11d406980bd062e) (w 0x222406e840f05a6 0x1c6c045808909ea 0x1e9c03982b505b6 0x1bac27140318062))))) (q (q (q (q (w 0x2263898de880e7 0x4d206ec6d312bd 0x1b4c3b841418b42 0xb6e36e8b28835b) (w 0xb6c06e899d0ec5 0xb6e26f83c881bb 0xd9634f83c11af9 0x1e5c4098a690f09)) (q (w 0x313c3e484d2872f 0x11761268c5a886b 0x11d638985a71e19 0x137e409805506a9) (w 0x33e22adc2fd1495 0x2d8a33ec6db0dde 0x2dd4750424b8496 0x3dc4cf468d949e))) (q (q (w 0x14471468f8e0a 0x1dc6758890c8d67 0x1c3c4b986e50c2d 0x1e9e063810a8efb) (w 0x60c3648a090bf5 0x1f261798293051e 0x1f7e05280071205 0x27c23f2c7a91a01)) (q (w 0x19c44d447f78dea 0x53e0a78358901f 0x208624c850f09a5 0x154a01dc4190075) (w 0x169c0444827883e 0x31a41d183d88113 0x1cec3c68aca9063 0x21262b68d1c908f)))) (q (q (q (w 0x3bfa425c4431329 0x125c25c484f81be 0x1832431c0df10c3 0xf1c2764885878e) (w 0x22f622783c69147 0x16fa45fc5651571 0x169c54248c38b1e 0x16842ac85ce918b)) (q (w 0x10342d08884918f 0x1a3e2b4868e910b 0xf1c22b83410f09 0x1312467c79b0b4e) (w 0x13fc26248d38e0a 0x126476c84d291ab 0x23762d08d0491af 0x1d043a18cdb1af9))) (q (q (w 0x2b44349864b0dca 0x1b1c26b49038f2e 0x1eb42478e7a923b 0x176477b8c5c9287) (w 0x25764f48ebc92a7 0x2e124afc2531d59 0x12da4b3c5d90c5a 0x15142e3496b92ea)) (q (w 0xf043ae496d88d2 0x25ce37b830e92df 0x25d6673838919c1 0x34a4bccc1f07fd) (w 0x115457f49998e36 0x127c62684e90a3a 0x116c271499b8e2e 0x312222dc7170c3a)))))) (q (q (q (q (q (w 0x1594687499d8e0a 0x8140ff835c933f 0x26a61ea88cc9347 0x272606380cd0275) (w 0x50c090c5230241 0x2676251899c9397 0x171c2e1843d08e1 0x277e70985c288e3)) (q (w 0x27b24f4c2f912bd 0x27ae25d84b906da 0x33324f6c5a11a9d 0x158426449fb88f2) (w 0x128c07884c89407 0x196c4f94a058e0a 0x3240074a0989f2 0x5a467f4a238056))) (q (q (w 0x293e3cb8b869497 0x297e2a08b770b8d 0x1b0a3ebc67b0fad 0x15ea530c6730caa) (w 0x212534c409081a 0x25a042c40b0ada 0x8fc0fb42418482 0xc3e3ce830e94d7)) (q (w 0x308253ec00901f5 0x5e42ea4a899a7e 0x2a4e1cf8960951f 0x1b0c360821714d5) (w 0x9743534a6b859e 0xc1c1b54ab38d72 0x2ace55986c29573 0x16746278ac509a5)))) (q (q (q (w 0x2b0e2408c8e9577 0x1bc2562c383081d 0x31c06484e70a4e 0x266c06786f08193) (w 0x32426484cb0a42 0x177438b8701093e 0x139e38b896e819f 0x2bfc4b7c67308dd)) (q (w 0x34c41e3499b881e 0x117c1204ad798da 0x204c26f83c48483 0x2bbe38a8c0e88bf) (w 0x1db257bc79915a1 0x114c227876d8dc6 0x1e945768984889f 0x1dac355876688a7))) (q (q (w 0x1dae2c88c0a8ecf 0x2a0a57ccb270bf1 0x10246b24a838b22 0x2c1e3898b6c960b) (w 0x2c26246865f1a2d 0x2c1a58cc26b1c99 0x139a583c6990b5a 0x61c3bb44e78c7e)) (q (w 0x1dcc22283d8830f 0xeca222c58d08ca 0xece1ec83df0072 0x16362c684650b7d) (w 0x1af436187990d4d 0x1941dc8350963b 0x9ac3d683ec964b 0x2c9e2c2899487db))))) (q (q (q (q (w 0x33c2582cb050735 0x17ca4e9cd0913a6 0x3bdc3ba42018402 0x2ca61b386be8be7) (w 0x2b7a5a9cb0f1601 0x3453e4b598356 0x1c041ca8ba494fb 0x2da63cc8b9c96b7)) (q (w 0x315a46ac6f711a9 0x1cec0304b6d8f1a 0x332c4e98c2c80c3 0x1824e9c49f09e6) (w 0x2e9a5c6c6fd0f1a 0x10ec3ed4997932e 0xb3c10582348fb7 0x1b5c3698bf08417))) (q (q (w 0x26cc63982ac846b 0x1c6432581bb0c02 0x1cd41168a42859f 0x164c710893d030e) (w 0x541be47358e5a 0xf1422a8c329487 0x1c641df86b0973b 0x275625489d49757)) (q (w 0xab206bc2a901ad 0x1c640e08ab7047e 0x103c57583c4847f 0x17744a3845715d7) (w 0x12a4253800d0e06 0x2f2e54d840e977b 0x17f42fc842d0732 0x177438c80d5052a)))) (q (q (q (w 0x128c373800b0e06 0x187a06ac4a9094e 0x1c6406a82a3177a 0x41c57540d58bba) (w 0x251c30f82ad08ae 0x1bc416c8745001a 0x1c642ee827901aa 0x10b45e542958e06)) (q (w 0xa643a785fd0bf2 0x1d1414a80d701e2 0x1c6406a86f105ba 0x35638182790bba) (w 0x17740e08ca303ed 0x35ba06bc0d50e06 0x31c11f81f70532 0x177406a870304f2))) (q (q (w 0x17e410b829c852b 0x245210bc703033a 0x242448f893513ae 0xa5410b87ea85bb) (w 0x177438c80d501ae 0x135c44940d584f2 0x7dc3a286f10922 0x17e41c98675081e)) (q (w 0x70c00781a10bfa 0x9e438c86210eba 0x17745cd80d50e06 0x7dc2558ad881af) (w 0x1d3c33a840d053a 0x68449085f9078a 0x245a14ac7030012 0x2462254c90b1af2))))))) (q (q (q (w 0x1bc424884d715e2 0xab4194834905b2 0xa5400780530386 0x1c0c13c871901ae) (w 0x12a42ee8b9b01aa 0x1d9c28285f681af 0x8fc186867116fe 0x70c4a3861f00a6)) (q (w 0x1c0c13c87191756 0x35400785dd1b56 0x8fc186829c8953 0x6844908aa50e9e) (w 0x1c0c13c85dd0952 0x233431d88fe8953 0x1d7657880050a0b 0xb743ae8af11219))) (w 0xab41948893113a 0x9e438c8bab0386 0x3aec1010562 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,66527433515093),(3,139102516093015),(19,98967322140813),(24,16980385985),(27,1324114368627269641),(29,468425493705203782),(30,9445602264933595562144),(31,252568181091784311385539313736),(32,1153048512093036720),(36,8560262142083443753095),(43,3099219652963989602310),(48,77380661434359821083853020),(49,1148544911861424294),(57,9076820523440800456902),(58,9445881521098324664513),(59,9408965512753745477822),(61,140204712960213),(66,68009641239055373968752773),(68,1148557009174143191),(69,1581176),(70,139103724535895),(71,70125667467947571225632933),(72,702631367368253493),(76,524340),(77,36574064813484140019458089),(78,12953575596),(79,563000536124137532),(80,9076843046387410395302),(81,125907236135081),(82,16979255381),(83,42539961376464455385942970261061509289),(84,77380661420849020725223623),(94,9445746393866841956512),(100,4990076945549871644891738849583251),(103,571997517233665424539738333316),(105,9076811512392852299977),(106,1044962122512375955),(107,2832537683391543126368434498646796155929280534),(110,633901773380059439514267467926),(113,563009333223759925),(118,99515802632220),(126,139653010940118),(127,126459139006569),(137,67623992074276),(139,9224371956933029240979),(141,3984965150914137202761),(144,121508518387858),(146,571992889958408224),(147,47834259333127),(150,240188478467435059386320781341),(151,1148544912062988454),(152,418870503634346005),(153,1126006022332702874),(154,9445872500154973249752),(160,9445872500154771898583),(162,3837314625581896466439),(165,3837251565841264443409),(167,427877702889340951),(168,139100301344855),(169,8818548027131586863177),(170,238715522013962260),(171,139096341798996),(172,436891499951816733),(174,1819489987679658030),(183,102266461061265),(186,1153061709319807201),(195,13503588686185123004494),(200,454892702778163205),(201,27203967239142594794635270),(202,69827377356839),(210,15638012004),(211,1153060607123431581),(214,1103503968993730758),(217,563000534983155748),(228,727940178934465571109608914953),(229,103916332499085),(240,609138438975003871660595593416),(241,1035937876733272169),(246,1139536614571647133),(247,175375997321260),(256,3984965149812410785837),(259,37782953708079374922121269),(261,12819341489),(262,348491185552484628286462855085392068313238),(263,76473561142190686250369192),(264,1153061709118496958),(266,109962504765492),(267,70126147164347284642439316),(268,119688342051743856322674717),(273,1139532216055480524),(276,85768417296476),(279,27203708975713964821717033),(282,1148552610657673382),(287,8560329707621182726294),(288,16040190086),(293,222853690697250034379781447727),(295,2576123542325094114260507378941990),(296,103914654392385),(301,35738289086493),(303,1787980734951661572),(315,311992023466418580665611681865),(330,2743307479509505011119046723760458065704534149),(335,382838957232390173),(336,9187550532977523703905),(353,906210194384796718875747663942),(354,4058752127206894723113),(355,9335065933273747816608),(356,1035953272043544681),(357,1639370194458026028),(359,8781690633208638980265),(360,68010268698602296885616785),(361,77379554481080116186833097),(365,8486479664990051819654),(366,76775940139513491034669126),(372,1819487788119474205),(374,68725651234845),(378,332153477575373346155962212367201870258324),(384,4612235513113438691357),(385,110016861721360227189096492),(386,1153060608063275196),(387,106115557081245),(388,633901773675261395036309823656),(389,103915996954781),(390,139100905971886),(391,9335174032860554895561),(395,1044958823038181577),(398,802216581217963559589350285382),(401,17281992426353354334483322461829537862),(402,1135012671898681500),(403,9445746397715198877729),(414,2109620688057955812204622354128902),(423,572013783363952705),(424,69218862422772157221511304),(426,140203236565158),(432,9371981927318366920809),(434,9408884439714182652111),(459,5172603778213791504075572200849542),(468,4095650118955552137298),(471,8486403092796035375156),(472,126457259958377),(473,807168341448901064183173947460),(478,999917878962102407),(487,3099179117818564100100),(489,79169199677481),(490,70126220951341722898866310),(496,1022421580360491158),(497,604181237950603220591673122964),(499,8707894637619850805385),(500,5192901044609182572066543083356328),(502,1071986468787331217),(503,626472924513724995156837826728),(509,574473699433001609407595872390),(515,224306412503116),(521,4538394495273078022217),(522,9445872513899338244253),(526,468430992873914404),(528,1153061709118423233),(532,1153052362061488304),(535,4624934147632914851794182187778205),(538,574473999819390250738065793106),(546,38387896246746154290192452),(547,9371756723147742289941),(549,38387453479846891496267846),(550,1031445275377049801),(551,77380661294731738014687439),(552,1153061709319626941),(553,1139536613296578734),(557,574474002033400409435856822470),(558,562985690569449504),(559,9408879935014238273736),(565,563003284902903825),(567,1099008066954502340),(568,101553347930352102320373776),(570,1148557008301646014),(596,76473118420332918899114165),(609,9335174024613211054177),(611,990910679573102740),(615,1148557009912430812),(621,572025878327337013),(623,140203236565127),(626,9076694405056497369223),(627,127008962699471),(629,1013428127551529110),(642,9371846801737359761513),(649,1139529467276009619),(651,98966516178965),(652,140204712976565),(660,5152341173534631639017965820797078),(661,3837251556495415623687),(675,122610378350624),(678,77380587552798587014054061),(681,29017651170518961356374044),(682,9664208929),(683,436900845800923153),(685,562979093835259945),(696,1148553160480841921),(699,77379554490089513994657937),(705,1824027674583752780),(710,572010485164662857),(727,9445872513349582594261),(728,9445881514501724569791),(730,468429892288651341),(736,436900847076114449),(749,12483698857),(753,4612109407376003186714),(755,105015239254048),(757,140204444541144),(760,454917443333464069),(761,38387896273771601955930159),(762,495452590638293065),(765,1062977070777794724),(767,9408961008055076266199),(768,1071984270166614182),(772,4464607518428148318249),(773,3837386693624248025165),(774,9076811516241478590662),(779,140204444541154),(780,3726683695789549985833),(785,1148545463832068262),(789,486445391383535689),(801,1040457422299799716),(802,490925348289396781),(806,1035953269896061033),(807,906210496653136089734894305340),(811,9445854497301805670601),(812,436884902009708561),(821,9445746397716005118112),(830,972894631259168916),(833,9445872510599259603101),(838,2535529008627654552108231844962350),(839,1013428127954018461),(852,486445391383175204),(856,9076843046387410583687),(857,7896071221203576725568),(881,1153061708313116883),(912,633901773859796389218060247240),(913,9003056068993060806852),(915,454914145604223049),(922,314474552673895213422917165100),(923,572024227247915055),(924,1004359347591594057),(935,604184865318429938479321612437),(940,1013431426824650909),(942,190088386348005449467857171127419594089567573789687831),(943,9445872506201683009693),(944,9335083944373252595860),(948,1153060608667254972),(949,69826371133505),(950,633902377916765230322947842246),(952,76774611528019490816663605),(957,123709890871453),(958,1153061709051388094),(962,1153061708313116862),(963,69827377684542),(968,572025876515299360),(970,414377898989232148),(976,76775349870719781553152165),(979,117657878831238),(981,9445602264932789231649),(983,213856219611140),(984,53332622876701),(985,8744788114220317450372),(986,218254266122244),(987,9187541525778134745284),(988,213858904293420),(989,222652312633348),(990,224851335888900),(991,3984965149814021595204),(992,9335065933273747398801),(993,1139542110183596189),(994,125907840344228),(995,633901772789241148365995319316),(996,70126147029208501911461908),(997,3136216737647807332357),(998,1112516666678870180),(999,37782363340203724858834988),(1001,4021840609816753848364),(1002,309513120224685469469543284740),(1003,9445777913566272553133),(1004,85770296336469),(1005,468430991934496847),(1006,3318043),(1007,1139533859148005463),(1008,9445872510600199282862),(1009,3984965149814423986217),(1010,1121530463137833176),(1011,32989308690452),(1012,9445881522747592057013),(1014,1139536614907257008),(1015,3763342978061292322820),(1017,3252519),(1019,1148554809748267224),(1020,216057927548972),(1021,1787960941393371154),(1022,217707194990636),(1023,213861052039244),(1024,222105241501740),(1025,224854020571180),(1028,123709689569486),(1029,216060075294796),(1030,15101280465),(1031,139103724937380),(1032,3837359656632313847816),(1033,140203236565190),(1034,544758907138607916221928480809),(1035,4990042282019735149658621567631559),(1036,382843356084346909),(1037,9445872496856035664072),(1038,16980295765),(1039,3252549),(1040,51133398310982),(1041,3318085),(1043,32946770778245046251143196),(1045,3252551),(1046,125355600846953),(1047,222657145061452),(1048,3837386691974577856580),(1049,217709342736460),(1050,127007486189734),(1051,1148557008771539137),(1052,9445872510600199495868),(1053,140204713025727),(1055,3318097),(1057,140204713025767),(1058,77380587633854573407871029),(1059,140204712960188),(1060,68010268680581851062206621),(1061,28715308972093318854197292),(1062,70126147164368727669645445),(1063,1787975784867209222),(1064,3984965149811403989012),(1065,3984965149812410720297),(1066,3837377668281373466665),(1072,50583239294995),(1073,50583239565331),(1074,959377234770149510),(1077,2250741493063529701382),(1078,1134992872366907445),(1079,1026930674324283433),(1080,18135842856281024290144260),(1081,1031448024021803144),(1082,8449622214435878797445),(1084,85771571437601),(1090,609136020865056176127402901638),(1105,4990042282019698233650276585357446),(1118,1035942826683719814),(1119,77379554463064067738771616),(1121,53332488618063),(1122,9408947486809692741782),(1123,77379554476576516559511712),(1127,631418941572174998429800865926),(1129,8117540287063797563573),(1130,9187469457737461080260),(1131,563009333156831302),(1132,7084410015749225414812),(1133,983104),(1134,74357239927539943622721671),(1149,103912372445249),(1153,1148544913673797801),(1166,67625804152854),(1168,8560320698774204096645),(1180,463922444504809545),(1181,463924093772251215),(1182,69827377741886),(1183,51682885672982),(1184,68726255427661),(1185,1013430876934512785),(1186,42540427918930688050548436446148624572),(1187,1044962122311188646),(1188,1148545463832322223),(1189,66498963579883003948712076),(1190,51682885394454),(1191,959353042293014660),(1192,201766424133708),(1193,3837386693622905561120),(1194,50583374045204),(1195,9408852906269715611798),(1196,69827377725500),(1197,7969952822025367494789),(1198,4612140932571314167849),(1199,35738154770449),(1200,495453140528439366),(1201,119305065365576),(1202,119305065463880),(1203,3800484196078147936288),(1204,4095636601008770613294),(1205,31435797966661147733557284),(1206,563003284903239712),(1207,1099005318041018564),(1208,9445854497302006997205),(1209,1153058410315030729),(1210,4706086069875033720009534223843460),(1211,131407143452876),(1212,8560271153680745005192),(1213,524328),(1214,1017869596650700840),(1215,8523368657784919367830),(1216,1153061709319610525),(1217,968384434159108228),(1218,9445872502352587006140),(1219,73752777004220180550230217),(1220,9445881522748867313852),(1221,9408852905719019782279),(1222,8117540287063462060180),(1223,68009641365164960433545370),(1224,1153060608197492924),(1225,139104663568468),(1226,3320765255823988736044),(1227,1148555358832640172),(1228,1013428127752904905),(1229,9003051565392896630990),(1230,972894630655205523),(1231,9445746394417000456352),(1232,3689691127350883926025),(1233,59927746158624),(1234,31131979875570177766735876),(1235,105007722922016),(1236,5152306513329557679076586990583848),(1237,121510330744989),(1238,1153060607593390268),(1239,1153060606586618013),(1240,7969952819276588228755),(1241,1071984270166769830),(1242,17114325164),(1243,1153060607592603709),(1244,47834460618772),(1245,69825498669118),(1246,9445872507302470000848),(1247,1139534415481462938),(1248,77380587521269540660576461),(1249,1139532215585702045),(1250,46733808001044),(1251,567521729212481564),(1252,6936696433976968110220),(1253,465521675725580317569332691084),(1254,563017030140600349),(1255,8560320698775009566884),(1256,454896551270359060),(1257,1121518367771648213),(1258,74357940935342691024519315),(1260,7969952819276588228756),(1261,121504424476732),(1262,2039860),(1263,1144031959606591520),(1264,126451958226985),(1265,74357940935341591244529842),(1266,8560262140434176311432),(1267,8560262144832491298952),(1268,562985690300915729),(1269,77380587539208613629698068),(1270,9076811514592278274198),(1271,572010484829143110),(1272,1148554810553598168),(1273,1139547610493419735),(1274,743151116342337574),(1275,53332153090118),(1276,69823350833184),(1277,9187491980684071469263),(1278,109960826789897),(1279,9445881522749001547998),(1280,2039872),(1281,73752555643291296035217556),(1282,990910679572979859),(1283,122604070346817),(1284,139104932782281),(1285,30226466255621554296102916),(1286,554002134774620196),(1287,62871706505693199774892168),(1288,139100905914525),(1289,139103053660317),(1290,463926291520200745),(1291,3837377660034230853670),(1292,9224471042172615540923),(1293,54431530385428),(1294,76473634987712128990462130),(1295,14905261979071758606377),(1296,4464598511229094764585),(1297,98417364869254),(1298,1153052362061512877),(1299,1139538264443338916),(1300,1153058409375523029),(1301,77380550686333686760734924),(1302,1139531116745236676),(1303,140204578291884),(1304,9445804950007846592688),(1305,1107989973079081011),(1306,130300517498972),(1307,604184865318429912086009036892),(1308,136903559659584),(1309,454914145604149268),(1310,414377898519330836),(1311,69825498677280),(1312,138001393885276),(1313,11953868503918762827785),(1314,563017029805252677),(1315,77077581330138582339649705),(1316,563009333223923732),(1317,35738288988177),(1318,68725651431484),(1319,9408884439714115485872),(1320,141303955308668),(1321,9039904516195933970589),(1322,382843355278901268),(1323,71333560125763489279221905),(1324,1139534415213011077),(1325,69825297104947),(1326,1153061708783009985),(1327,563003285440143392),(1328,9445764404416926318761),(1329,126455112474729),(1330,1126004373065261210),(1331,9445881522749001547966),(1332,1135030266232430748),(1333,9445777915214869012656),(1334,8560320698775009263749),(1335,62870636653085369849487502),(1336,563000534983155732),(1337,572010484829044787),(1338,572025878662783005),(1339,8449599696438547423365),(1340,68914527372429977790414868),(1341,69827377766462),(1342,98966516703367),(1343,1040437078246555688),(1344,382841706011574301),(1345,69825498677277),(1346,9076811516241478590614),(1347,53332488675393),(1348,40546078795684046724134862921820987524),(1349,69827176415297),(1350,9002984003701568995476),(1351,77379554481080115716661393),(1352,563017029335293981),(1353,896276805966422117),(1354,9445804950009323200717),(1355,1026930677478531177),(1356,4058752127208035762198),(1357,1108012517094449353),(1358,2878034374362090676251),(1359,8302003217603390636168),(1360,72241914774010535626440844),(1361,139650863194285),(1362,14362534021),(1363,9076811514592278274246),(1364,9076770979995400183955),(1365,118761685827731),(1366,118207634522244),(1367,1148555359034204353),(1368,38387490413869084560539692),(1369,633902075611568394063201288385),(1370,8560302678878136598664),(1371,1071984270167023791),(1372,77378373754329416970010781),(1373,609136625549358389139478339666),(1374,9445746394417134690464),(1375,77379554476576516559077533),(1376,463922444504735766),(1377,9445777926760680726704),(1378,981901830581199045),(1379,4706053881015717925517961905356932),(1380,1035937873579024425),(1381,1153060609606852796),(1382,3099179116718851145732),(1383,77380661366797577248817318),(1384,1153061709118496990),(1385,1040457422433992870),(1386,4058752127208035786790),(1387,5172623584951930333818784113606856),(1389,572025877857574941),(1390,563017030409134125),(1391,544992186539229222),(1392,463926292795432998),(1393,69827377684545),(1394,140203236270257),(1395,8523409190730717003911),(1396,1139534415213011092),(1398,139101174472878),(1399,140202632290476),(1400,69827377872958),(1401,9445881518899099844780),(1402,9261364533069014925476),(1403,1148555359436914881),(1404,4949492321115697447272464794386473),(1405,1148541615004664012),(1406,140202833862860),(1407,1031444175731146949),(1408,69823350931488),(1409,571992890360987677),(1410,76775202269755489650253956),(1411,140204712845519),(1412,1153052359980818577),(1413,140204712632477),(1414,9371972920119112179817),(1415,810733703222796349),(1416,9445746397716005191887),(1417,1148541614803321039),(1418,9298185943824139755625),(1419,140203236565161),(1420,9445602264933595324561),(1421,14315051745353585434628),(1422,584377824726676274136057512110),(1423,4612172464368527310884),(1424,3136320334185749331972),(1425,382843355748802580),(1426,69218862422775455957721223),(1427,29319956358351318570876972),(1428,9445804952206936907937),(1429,53332488708128),(1430,3763586205431351590988),(1431,572010485097168925),(1432,9445881522747390746814),(1433,1153058409308528856),(1434,53332421550112),(1435,2515276312909971341079932716826660),(1436,77380587629368027217887400),(1437,9408812373322977894601),(1438,1139528917520589001),(1439,8301940153461960220805),(1440,633901772789443812001715757097),(1441,1148557009711014095),(1442,8523595835),(1443,7932996253789706584092),(1444,68725651243067),(1445,9408965508355497582782),(1446,14429642884),(1447,69827176046639),(1448,69825296998447),(1449,6641530497904685883424),(1450,1098981675319459988),(1451,4575283472122610548780),(1452,752167665137393734),(1453,8449599695888791535749),(1454,2361444477154332344336),(1455,314473646016437503046470606892),(1456,3542180230654153293840),(1457,3320778767723590647824),(1458,1040453574143418569),(1459,633897239760463712101279219780),(1460,1148544913472233662),(1461,9076798001594171465878),(1462,140204712829133),(1463,1148557008100319422),(1464,68725651152941),(1465,563007134804615245),(1466,68725651284027),(1467,68725181653069),(1468,37782953708079925550268453),(1469,60451604111439185205297193),(1470,9076843046387410485420),(1471,9335183040059004477612),(1472,486445391383273513),(1473,3837386691975651647561),(1474,3837386691975785865248),(1475,9445881511203122577584),(1476,486445941273698372),(1477,1139538264174731440),(1478,9408979023552426246357),(1479,468429892825489444),(1480,5192928265382676990855906528378902),(1481,9335174023512558469308),(1482,4575283464424686755886),(1483,69825297129531),(1484,141295700901952),(1485,127558852821167),(1486,631424986976031819071848169606),(1487,8781695141208057897161),(1488,1148544913740849353),(1489,544992186538844167),(1490,9003002018100078477460),(1491,1148555359906676908),(1492,3800484189480675614761),(1493,1044962122311213191),(1494,563007134804353069),(1495,572025876515348512),(1496,3837359659931050491912),(1497,436900846203305999),(1498,108312969494662),(1499,37782769240639187515318308),(1500,66498779337646440900370566),(1501,68723839295520),(1503,4501446957881608257557),(1504,9445872507300859060397),(1505,1148555359436914878),(1506,1040449725718405270),(1507,4362461201),(1508,1148557009576755388),(1510,77076142299432356880294033),(1513,626467785877943291241995747504),(1514,1035953266741813289),(1516,3763397025106856566790),(1517,69826370871355),(1518,5111771402567281864138860839272596),(1519,68725181423645),(1520,140204712902837),(1522,727940178934488086356751859717),(1523,4021840617514677665836),(1524,4095636594410358423596),(1525,76471494859125663271723153),(1526,563003286044188704),(1527,68725584339004),(1529,1819489987478298665),(1530,9445872510600199127197),(1531,140204712566957),(1532,515045322516465967765447049350),(1533,436900846203641888),(1534,9408947493957323702462),(1535,972895731106521223),(1537,4949442797771027061301771655233544),(1538,314465183056012789434441646124),(1539,2854811205668108802202594430148474839740260388),(1540,50583642480708),(1542,138001461330070),(1543,1148553159809441964),(1544,563017030409265229),(1545,9445881510651621875888),(1546,1148544912331448513),(1547,8560329674632410701911),(1548,9335151509363719110844),(1549,70126220906306276918108296),(1550,8523368657784785150088),(1553,66498779238544706290983045),(1555,77380587606840682627981486),(1557,73752518749803148616515732),(1558,1121517267924459668),(1559,1148554809748152533),(1562,563003286043754525),(1563,12953534641),(1564,9076798001593969721415),(1565,981902929958609095),(1566,40546078726349731936860903593536077972),(1567,7674633752568625479820),(1568,117110136283270),(1569,968391031363379333),(1570,8560262142083443769477),(1571,574473094970082798742581878982),(1573,65289669010057028514799751),(1574,8523395679932774531204),(1575,69827377872990),(1576,9408974512256620175567),(1577,66498484090639526938181777),(1578,9445881521099733713071),(1583,4612154448320548937801),(1584,1067478469435760772),(1585,53331616145440),(1586,32946918275626545650696196),(1587,2211030262614319319231187575676989),(1589,130300517253180),(1590,1148538315999994054),(1591,42374132388109497791028127430919815206),(1592,563017030878896181),(1593,122608969900183),(1594,119859250946199),(1595,4949452702198146668784348896051332),(1597,436900846606229533),(1599,1035950524204638342),(1600,9187451443338951557268),(1602,9335178535360133865692),(1603,122601385640006),(1604,1153060609606852828),(1606,3837377677628094857224),(1608,1026935627428962436),(1610,131404995559591),(1611,85768417058849),(1612,4990042280206309504225034221305990),(1613,4464575992129231691817),(1614,7379508363184359145493),(1615,1139547611298848984),(1616,53332488675408),(1617,9003056068993060610221),(1618,53332153073696),(1619,53332153073729),(1621,10219933115482406223945),(1622,7268503610982702424105),(1623,9076770979996407218326),(1625,954878033391034500),(1626,8449622216635707965641),(1627,1035925232349929606),(1628,9445872506202488479932),(1629,9445795942809799827632),(1630,563003285842878496),(1631,563000535318634528),(1632,9445746397715669524640),(1634,75566940623003906559590578),(1635,9224493560170953719986),(1636,9003002018649834406021),(1637,9187469459386929922181),(1639,3837377684772436910085),(1640,1153061707239112879),(1641,9445746397716005183689),(1642,8117540287063193264261),(1643,9408852909568585629841),(1646,9408884439714182586569),(1647,1153061707440578750),(1648,70126147096801536703266948),(1649,10469515297),(1650,9445872513898264404125),(1651,8449581680390569533588),(1652,70126220946839223790018693),(1653,9445795937860856701104),(1654,9335065929974743187604),(1655,9076770979996205965462),(1657,1148554810553467081),(1658,5152341173534926822957440892027030),(1659,2361444477154198085648),(1660,9002984002601856114836),(1661,9408960992110882447510),(1662,1153061707239252158),(1664,1153058410180960472),(1665,616565474747797338796618096853),(1666,9076798002144061571207),(1667,53330676531248),(1668,1121518367436087431),(1669,633901773380081959710890524832),(1670,1121530463204942039),(1672,633902075611559374769184178350),(1674,1139541011276013700),(1676,8560262141533687939208),(1677,114905475432540),(1679,9445881507353758081184),(1680,77380661308244735987212496),(1681,9003002018649833898131),(1682,9445804952206936891567),(1683,8449581680389965119635),(1684,9408852908469007302810),(1685,74357129233564152391417988),(1687,8781695141207319584934),(1689,562985691106394148),(1690,62871706577752443885592712),(1691,1139536614907093149),(1692,9445881521098727366875),(1693,1031442526463713481),(1694,1062977070777794597),(1695,810733704968315012),(1696,9150634525732254580777),(1697,9445881511201579065520),(1699,4990042282019735149658621567631494),(1701,53330676531260),(1702,1107983376009314367),(1704,77379554490089514330595529),(1705,1148557008301646017),(1706,1067409743313969188),(1708,1139536614907412668),(1709,968378385436033174),(1710,140204712960220),(1715,69823350874141),(1717,8781713156154913759408),(1721,586853704731496090487578239174),(1722,8301958157414907936913),(1724,47834460635158),(1729,5192923292768438699446070352977961),(1730,127008962560169),(1732,1842018980395655174),(1733,563003285440069692),(1735,563017029805056045),(1736,53332622778385),(1737,73752924623204367514050724),(1742,68723839320093),(1743,3837377684775725768740),(1745,1067410293070250020),(1746,1040457422434017446),(1747,1148544913942175945),(1748,9445881522748867059900),(1750,1031442526463664276),(1751,140204712976574),(1752,4021858626415561875526),(1755,572025879535558743),(1756,563003285574426644),(1758,1148544913673797822),(1761,8449599694789079015572),(1763,8523409190730717511876),(1764,1153058409375604949),(1766,9261364524271848161428),(1773,563017030140862524),(1774,954875284611965093),(1777,139101979811997),(1778,544996034964398118),(1779,544994935452770340),(1783,1153060606586691772),(1784,995412079304810661),(1790,9408979022453182972082),(1792,139103322218702),(1793,9445746397716005167305),(1794,1013427027637182621),(1795,463918595878494230),(1798,563017029335531597),(1799,1918587496001439842308),(1801,139652338819167),(1803,1148557009912447198),(1804,9408852905719624155286),(1805,9445746397714998100125),(1806,1139534415213011140),(1808,69826371084375),(1810,1022438075987951764),(1811,53332622811168),(1813,240187571441019956135555612716),(1814,136903760986196),(1816,69825498456124),(1817,3837386691974174941191),(1819,1825617434191872281639170223775790),(1821,130857387729065),(1823,1071984268623061157),(1825,247606143699950350403966746630),(1829,563003286044024861),(1831,122060287959187),(1832,1148541615004565708),(1834,5192923329947888899567644306800796),(1835,454892702778335252),(1838,864795044384989340),(1845,563003286044188737),(1846,66498890031625530464845957),(1847,3726625148993387438100),(1849,9371909829592087273534),(1852,314474553411819013518439956524),(1854,9445881521099197178046),(1855,69827377856604),(1856,589329282504707858800415850583),(1857,604186074354943536044875022504),(1858,69823350931504),(1859,9187491977934352736390),(1861,121501739794500),(1863,3394583752918373408805),(1865,468429893160902701),(1867,1842007985816510510),(1868,8117414157133615939717),(1869,31131795439656287464644612),(1870,69827377872961),(1875,9408911464061128679632),(1876,68726725238869),(1879,69827377856572),(1880,572025878662881333),(1882,2576175538225075449395465706487852),(1883,4058752127208505663561),(1884,50583374045252),(1885,463922444504735795),(1886,454896551270432809),(1887,1035941177416278159),(1888,454910297112125460),(1890,68723436593188),(1891,572024229798355023),(1892,563005484866117705),(1893,572013783632502857),(1894,14905261978522338271264),(1896,3837377684775725506565),(1898,1842033274382549031),(1901,68726724976693),(1903,1787940598146211846),(1904,436895898468458528),(1905,1819524072808636460),(1906,563017029469773901),(1907,139104127500494),(1913,554003234286264358),(1914,33551012273072582468943916),(1915,468430992672546863),(1916,240187571441019951737509085201),(1918,436895897461628957),(1931,572025877991931983),(1936,1148548761964495038),(1938,1010190507854859483463891394592),(1939,9445881521099734106284),(1944,68726725025851),(1958,3726535066004918345748),(1964,1581108),(1965,468400752277233669),(1968,292763115857453076),(1974,4021858607171692167176),(1980,1148522370530853014),(1981,1783494178157273166),(1984,1139536613296603300)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749552 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x237c47f8adb114d 0x228456d88cc8ecf 0x143b3863b1176 0x227416e88910ecf) (w 0x1d3c14e830b1126 0x1d7400781a11242 0x35c1588101047e 0x35438182790bba)) (q (w 0x3a7448c40d78952 0x24d216ec91711c6 0x22323aec90d0ece 0x22743ae876795c6) (w 0x1d3c14e82dd0616 0x70c00781a11242 0xe7c3108d850382 0x9e42ee871901ae))) (q (q (w 0xabc25480d50e06 0x70c14a800e81af 0x1c6430f861d156e 0xa5606a82790bba) (w 0x2eac00742dd8d26 0x85c2fe802d0e9e 0x1c0c13c85dd033a 0x1ab42e5402d81aa)) (q (w 0x102c1cc85f70d56 0x1bc425585250a3e 0xab428380d705b2 0x70c4a380530566) (w 0x9e42ee87191756 0xa5434380d50e06 0xb740fb80d5001e 0x147c2e54217805a)))) (q (q (q (w 0x1ab4378840f0a4a 0x141c16a86950d56 0xacc1c9829d01ae 0x24842fe85f90e9e) (w 0x7dc16e82170342 0x1c0c13c85dd0e32 0x35e01682950d0e 0x14c00789210789)) (q (w 0x704351823f128e 0x35413c85dd01ae 0x1c0c65140d7852a 0x2bfc391840e842f) (w 0xab416c86f10942 0x9e430d83c500a6 0x2e6c10b81f70e06 0x1a5438c80d70bba))) (q (q (w 0x8fe0d0800e842f 0x29b400742958386 0xa560e1829505b3 0x177406a82170c42) (w 0xb6210bc71901ae 0x187a16cc00f0342 0x35c06a85dd052a 0x248400740d78e32)) (q (w 0x177406b82171756 0x35416c40d781aa 0xf0c35842178bba 0xe4c4bb42958e32) (w 0x8fc2fe42d9801e 0xb40fb89e305b2 0x1c64310861d0382 0x85c06a870304f2))))) (q (q (q (q (w 0x8fe2ee80d7052a 0xe4c20789e316f9 0xb400781a10bfa 0x35438182790e32) (w 0xf042ee8295042e 0x2872016c0d7047e 0x18fc01640d5894a 0x1c0c0ce8d92805b)) (q (w 0x68640e889081af 0x17da10bc16910fd 0x10da11fc70115fe 0x158453e4027804e) (w 0xb6625084cb098a 0x178a16ec3730f7d 0x10d21e1c4950a72 0x313c30288990376))) (q (q (w 0x14249862709a6 0x112428789688953 0xd5c3bb8775044a 0x25643968c71083e) (w 0x159420744ab85e6 0x265228fc5590a0f 0xd643ad8221082e 0x149665f8b7506ba)) (q (w 0x19c42378df1101d 0x193c20f89508bc7 0x143c39689590eaa 0x24f4224872d0eae) (w 0x1d0c523460595e2 0x123c2bb461b8dca 0x18760bc8cd68aef 0x2312327c7011989)))) (q (q (q (w 0x14d471546a38e26 0x1ac671385c30b8a 0xbdc1ab81ff0ea9 0x39fc20b8db08e47) (w 0x8b4627474f8076 0x327a3dfc93d0ebb 0x14c16d47eb8de6 0x207636b8c2685b7)) (q (w 0x1f02462c5651aa1 0x13ec4c347c18ade 0x1d63a08074922b 0x2372169c4f505a5) (w 0x194c56148dd894a 0xc3e379830e92a3 0x2612227c5ad089d 0x1e343f449778f4a))) (q (q (w 0x83e37d820e8fd3 0x11423f0c7a50fc1 0x1bd459c44518f1a 0x261e31a8c8c930b) (w 0x2122b8c7150ae1 0xf0422d40858016 0x275e1058a6a88b7 0x2dfa3b6c5ad0ed9)) (q (w 0x1c7c3904a1d8dba 0xfbe37983ee8e3f 0xc22390c7a31a15 0xdcc4b543098f4a) (w 0x8a62c5822892d7 0xbd21cbc4df072d 0x92c71b42f581ee 0xf2646783c88497)))))) (q (q (q (q (q (w 0x24ba26fc0ef1319 0x293a467c8fd0c5e 0x198c69e4a478912 0xdb425a80e30366) (w 0x16644054a6b85e6 0x12a4772850d14db 0x22741db872d081e 0x18f442b80a51b0a)) (q (w 0xf3430185e1038e 0x394255bc7c5000a 0x2adc44f890319ba 0x1431385dd0f8a) (w 0x12a47728a6c9207 0x29444e889f0e5a 0x29b42c984a894db 0x29b6052889d113e))) (q (q (w 0x29b452781d906a9 0x215c24486271206 0xf3400281c70c7a 0x1b420ecc6030bc2) (w 0x35e419481011466 0x18f6249872d15e2 0x1cb431e8ee51659 0x124c26985991c42)) (q (w 0x19cc01387c48c7b 0x215e052889c804f 0x1d1418381190265 0x1c6455d8856860f) (w 0x177400286270926 0x240e2ce803e8e8b 0x1b4c3e687b308dd 0x28ce1c2896e8f67)))) (q (q (q (w 0x2fbc7548c671811 0x100e24984030a72 0x3a9a223c4470971 0x14c42b684470d26) (w 0x103c1c28673004e 0x124c01687191536 0x177424480050c4e 0x34e2013c74503b2)) (q (w 0x227c0ecc7970e82 0x1742013c745004e 0x111e1ad81611d16 0x111c47486311175) (w 0x98410485fb06da 0x26d433a8cbb048a 0x1d042d187830652 0x189c3cb871500ea))) (q (q (w 0x167425444478912 0x9c223889d113e 0x222400280a50926 0x240a254c0050c62) (w 0x1d163968ee51e2e 0x111c44e84a91262 0xf3424980a5000a 0x313a223c50d004e)) (q (w 0x12a62ce83a98752 0x254245dc9b515e5 0x22ea0efc7c503be 0x9c44c48bb8e2a) (w 0x8243e2840e804f 0x19d45128cbb0d32 0x29b631388bb0912 0x222453681df15f5))))) (q (q (q (q (w 0x9c3188447113e 0x1e5c44f4027800a 0xea401f4027804e 0x100c7728f170b3a) (w 0x124c00280270e5a 0x9e42b85e1079a 0x3aa420185e91811 0x3fa0efc0050a72)) (q (w 0x39f2223c005004e 0x186c4468169134e 0x28941228ae510ee 0x1a4c3cb8a4f1612) (w 0x180c48145e98912 0x225c4a0861b83be 0x17a444f8f17004e 0x124c052889d088e))) (q (q (w 0x20b40028627079a 0x293a013c027000a 0x8cc30f444795ca 0x8ce38886e5145e) (w 0x1a4c0ec880d1449 0x1e0a2f4c7970c4e 0x168c0f382a30556 0xe6420780230e82)) (q (w 0x65c36184790906 0xb2413086750146 0x1e5c31385e903c6 0xbcc15883ae8557) (w 0x23a4441816906ba 0x2984122826704d2 0xb24497840f0906 0xe5c54b43af83c6)))) (q (q (q (w 0x852167c693059e 0x21ec0b4835d05e6 0x914133826911be 0x23f4207848314c2) (w 0x78c16483af0c5e 0x26d42d485a3059e 0x1e5c05284d11176 0x12b400280270556)) (q (w 0x229c31788b083c7 0xb3e59686d0842b 0xe7c343863d1139 0x2946c28e3b0e32) (w 0x6f444f85e10c06 0x167421a439783c6 0x23f431d88ca875f 0x17a601688d0886b))) (q (q (w 0x17a431d802d1171 0xdb43d98aba8bd3 0x177400486271372 0xa0c24980a5086a) (w 0x101a31ec0050bd2 0x362443481870b26 0x3b9478b85e90c7a 0xcc30184930e5a)) (q (w 0x2940138397086a 0x141cb8505000a 0xeba019c1e3004e 0x2a5c58a8b0d037a) (w 0x189c24980a50066 0xce0f18027000a 0x3c5c3968ee50c35 0x1458a81e3161a))))))) (q (q (q (q (q (q (w 0xe5e2498027014a 0x217c73f8d8f0cd9 0x39c06f8d890faa 0x30c0c943af8e5a) (w 0xf4429c8d79059e 0x3b9424989b90972 0x225a061c0050c6a 0xb3e00283970c6a)) (q (w 0x1d121cbc493024d 0xe5c1e8c8ff0806 0x180c01381e30926 0x30a1cbc2cf0bc2) (w 0x30e2498f170e5a 0x26a2201c3d50bd1 0xb3c2ee80330c4e 0x18ec268802703c6))) (q (q (w 0xebc2014505800a 0x180c31384d10186 0x3c5c00285dd0bc2 0x14143968ee50926) (w 0x9c16783970066 0x9c0f1849307a2 0x30e16785e10c06 0x9c26883d50869)) (q (w 0x1431382cf0bba 0xce05280c30066 0xcc002862f1131 0x30c25488f88187) (w 0x78c0198361119e 0x140528493004e 0x1cbc28787568067 0x78e23c840e8187)))) (q (q (q (w 0x228a167c4691dc1 0xd8638d800d020e 0x23ac470803311c5 0x19c457a8aca872f) (w 0x34121d7c6fb0f4a 0x32e21e8c7130b4e 0x3bc69143d58f46 0x10d63288d0c8807)) (q (w 0x241a254c48f187d 0x27ea282c0a5000e 0x169458845938b4a 0x4a409589588bd3) (w 0x10fc21e8c4e8257 0xbcc0b483588c37 0x1d160848d5a8c7b 0x8b6113822d0c29))) (q (q (w 0x173e2e784270ba5 0x311a3d9c8170359 0x335240bc3f50856 0x212461d48a38ad2) (w 0x12842ac8cb49093 0x204c1cf89f69173 0x20402380ac91a3 0x2e1a056c04d04ca)) (q (w 0x163c41748ff8f32 0x125424b81929207 0x24a24d3c4bd0972 0x18a45c449a98c7e) (w 0x27de7688b209373 0x27ee29c854b16c1 0x18e43658c5f13ed 0x199c7498eae93ef))))) (q (q (q (q (w 0x1efe2c487be94c3 0x2cc05b80430481 0x21a2536c0810d7e 0x1e5c7014a979daa) (w 0x2aee3ff8b1a956f 0x131a1d0c3a11761 0x9940b74ac38722 0x9961998a4a82df)) (q (w 0x1eca21ac6f50869 0x1f3c3a947b38db2 0xe3403583fe95b3 0x2bae0b68a3e95b7) (w 0x1bac6708021139d 0x1bd432889f09613 0x2c362a08eb893e3 0x217c203866d1d51))) (q (q (w 0x20bc43381869623 0x12446438788830f 0x1e6c03a48678dce 0x7dc5178a18962b) (w 0x89477987529637 0x254c1ad866d043e 0x2eec65f8995065e 0x1b42590c82f10ba)) (q (w 0x1f6c2034b2d817e 0x149629285c69673 0x18525bec54905f2 0xd6c30ac21f044a) (w 0x105c3a94b7f845a 0xd4220bc5450b7e 0xf21a8c48d00da 0x20c059403d8f4a)))) (q (q (q (w 0x2e262c88d90970f 0x5600a801b03ad 0x2df200dc6730d79 0x1cc5cf4b7d82e2) (w 0x212627a884880e7 0x26f222cc4591d7d 0x7f477a49bd8f46 0x26ec5a28e270b8a)) (q (w 0xd6c580876b16a2 0x19aa3b5c33302da 0x3734672466b8b52 0x36bc4894b518dfa) (w 0x122432484469757 0x29e24480a6888f 0x2912189c3131115 0x6455d44198832))) (q (q (w 0x231e27788c6948b 0x1c5c1dd84f500e5 0x27063d189c080e7 0x266a55dc48f0169) (w 0xb4473499b8e02 0x3c5c01f4bb19116 0x150425c4bbd8b12 0x2f3e1b68a149797)) (q (w 0x260a5e8c2cb0979 0x45e3a085ab022e 0x31925a4c2eb1691 0x32b42634bd78836) (w 0x26325f1c5310ea2 0xee41fa498d8aca 0x300624c851a97e3 0x15602a804707ed)))))) (q (q (q (q (q (w 0x227a1fbc5a71175 0x3112604c89d1d5e 0x15f2605c6490776 0xb4e2d282d30c1a) (w 0x22742bec2ff110d 0xbfc7574c099812 0x1d663ac85d4983f 0x1eb40bd8abf157a)) (q (w 0x221c5ef88909843 0x256444f4c25913a 0x222c613c88705fe 0x30842988031113a) (w 0x24aa614c48909ea 0x233632688cd10a2 0x22ba618c8511251 0x228660f88a110a2))) (q (q (w 0x2a7c4988a931255 0x10dc343801d189e 0xe1c669857f0d7e 0x13d460589510c9a) (w 0xa2c6f3401d8912 0x3abc45088b1115e 0x74331889f183e 0x13d460589510c9a)) (q (w 0x1684207889d0912 0x222c15a8c2919a6 0xc424484f51842 0xb4a00ec7ad055e) (w 0xb4e204840d076a 0x17542988c271139 0xabc445801d06ce 0x122427a8c2105a6)))) (q (q (q (w 0x7601887ad0e36 0x224417f85170525 0x60c44e888b110e 0x1f5c46284331542) (w 0x172c207826306c6 0x1d43c283f71982 0xb4c00e83410b4e 0x13d438d82af1842)) (q (w 0x7624487ad0062 0x224a1b1c2630fad 0x74013c891004e 0x16dc60a83ca870f) (w 0x13ec46285651cda 0x1eb4204840b070e 0xe1e00e80090912 0xd0403a8cdf081d))) (q (q (w 0x192455a40758f5a 0x39b426383cb003e 0x24244840f0ab2 0x371a1dac38b09f6) (w 0x39fc44f43b7876e 0xd9c35f8663113a 0x115c2e98e030a62 0x2424487ad18fe)) (q (w 0xed41db803100ea 0x3002549c4fb0716 0xcdc3328995153a 0x24f473f8301066a) (w 0x225c44f859d0e5a 0xc0644e8893110e 0xc0254ec2ff1eb1 0x39b432985310062))))) (q (q (q (q (w 0xed421c8a93188a 0x1d424484fb1146 0x174c28e85d48603 0xe1c1808026876b) (w 0x194c65d401d803a 0x1ae433381a48603 0x154429e8687132a 0xcdc19a8757189e)) (q (w 0x1cb4757893d0cc6 0x2274443859d153a 0x381424487ad0062 0x1d4207889f0872) (w 0x325456341a5804e 0xabc63b43878386 0x188403786d7001a 0x222a549c71907fa))) (q (q (w 0x2a4c1df8bb91812 0xe1c2508e050cc6 0x22e415a80311456 0x13ec3d685591286) (w 0xd9c65d43878912 0x13ec1da8075070e 0x1a121c3c7ad0912 0xe1c3538ab303e2)) (q (w 0x12243d680311456 0xe1e45c840d00ea 0x199460880790845 0x313c55885510832) (w 0x24f42ec833514c2 0x225c43b88990e5a 0x192444e889f110e 0x250c2bf83870c4e)))) (q (q (q (w 0x14342ac88b91c06 0x1eb40188075034a 0x224c0138e0509f6 0x27b461d4075803a) (w 0x1c6c27a81071556 0x2374275840e80f3 0x69638d84f50212 0xe1e0d28079001d)) (q (w 0x1d2211c5a119a5 0x233203ac01d070e 0x325435f86631142 0x2aac1b3835f1ab6) (w 0x364063888b0c9a 0x234c65a800f0db6 0x2ffc48a85a7098e 0x23142b288bf0706))) (q (q (w 0x12243d6849f1c0a 0x17521afc60309ea 0x1a9c215842d1652 0x1eb46ad81bf00aa) (w 0x4244c584090912 0x15627a8bff0dde 0xcfc61b867b1a21 0x1541b3c33b013a)) (q (w 0x12243d681091316 0x10241b340558812 0x193461888ca86cf 0x131c06c835f0c06) (w 0x198c21886f10e0e 0x1afc3a385df07ca 0x32540fa89510852 0x102c01881c5196e)))))))) (q (q (q (q (q (q (q (w 0xabc4458d5b1556 0x129c27a895706ce 0xa0408387ad0912 0x1c6c3018055001e) (w 0x192444c435f856a 0x17540bd8b46870f 0x198c2188aab183e 0x24bc4988ab3001e)) (q (w 0x1024244803100aa 0xd8c1fb888b09ea 0x15615787ad070e 0x1bbc00780471ab5) (w 0xeec4bf8c1d1556 0xe1c1b1809d00aa 0x2d3427a84890f5a 0x13ec4c6405586be))) (q (q (w 0x244c019890686bf 0xd7c1578d3e870f 0x29721f2c0271c0a 0x3de448a81c50476) (w 0xa0425182b5182a 0xd0415780fb14fa 0x3814462835f0b6e 0x102c02a83e5004e)) (q (w 0xadc00e80750812 0xaec445401d8f5a 0x7600e888e80ab 0x2e9203ac9cb0275) (w 0x80c14942af8e02 0x370a15dc2fd1d5e 0x19241b343e58a62 0xd9e1a084810fae)))) (q (q (q (w 0x224c61d84f109d1 0x30dc1b38007054a 0x1cf437386dd0676 0x1e9404e86790eca) (w 0x16cc23b8cea8857 0x68461d84ec885b 0x1cf4215842d054a 0xd9c3b286dd0dce)) (q (w 0x27433c833b186e 0x16d45b143678f4a 0x16fc3bc816b087e 0x20b44dd85910b86) (w 0x2254448889f112e 0xcfc2298329003a 0xd9c37e8531111e 0x19e43b4888f003a))) (q (q (w 0x2bb415a87a5013a 0x2e0444b4367867e 0x14c43b486631112 0x9ac43b442b8f4a) (w 0x170c0b0816b06d6 0xad47ac842b0b22 0x223c4bb87a506ce 0x227c00e88951132)) (q (w 0x10b628289128857 0x243a229c0071125 0x2e7c0d044eb8fbe 0x14a2282c6490d5e) (w 0x6841dd86210552 0xc1436c86fd1536 0x1c6432487a50fc2 0x22243f18896860b))))) (q (q (q (q (w 0xdac28285d7105a 0xad44bb8579026e 0x19dc33185230f4a 0x15d4066811e826f) (w 0x13b208fc523178a 0x2a6c31082a90b66 0x4dc3b286d70db2 0x19243d283bb023e)) (q (w 0xc1444985230e32 0x47e141808d0266 0x1b0c24689c30301 0x10433c83630ed2) (w 0x47c61b803d03ee 0x103a08fc6490f4a 0x1cf450e8a9b06c6 0x192438c811f0dca))) (q (q (w 0xd9c7ac801d0856 0x25208fc88f0f4a 0x1b04156804b091a 0x70402086ed0486) (w 0x192438c8b9b0d2e 0x25654188868083 0x4ce2988895113e 0x1e941b3801d1632)) (q (w 0x225c5108898826f 0xd8e33183059112 0x284c23b869d0d7e 0x4dc12e87a50302) (w 0xf40208f59003a 0xad408f825d03ea 0x223c4bb87a506ce 0xf41b18768807b)))) (q (q (q (w 0x25dc08f825d0082 0x1e947ac888f056a 0x1e94020403d86ce 0x2bb4182804184ba) (w 0x2e540d881d0823f 0x106c13880e5067a 0x62c42a8ebd0526 0x222444b88871132)) (q (w 0x223c020811f0c9a 0xc6417083670e92 0x3d6401e8aed043a 0x1bec09983088083) (w 0x223c00e80410ca6 0x10615a803d0632 0x379c20e841b1485 0x4ce2a28eb4823f))) (q (q (w 0xfbc37a85e31309 0x3ac444f41378986 0x9766db889e8303 0xc1601681811115) (w 0x2272184c5270e8d 0xc162ee8617060a 0x4da1b1c9491635 0xb4182879d0572)) (q (w 0xae41078b92826f 0x278c207420f805a 0x3a0c0fb867304fe 0x1edc65983e8860b) (w 0x28dc1828675033e 0x1bd43858b330a06 0x1cb43208b9b005a 0x185c477820f11da)))))) (q (q (q (q (q (w 0x331a1b3c2b70bba 0xa545da8281094e 0x238a1f4c6410bba 0x1d1c1f4842b9b6e) (w 0xbc1cc81f30816 0x1aac3db85f91d06 0x1a1c2dc86f506ce 0x23bc32082a10d2a)) (q (w 0x150401685dd0c2e 0xadc470820f11da 0x1a1c279842a86cf 0x130c47686410542) (w 0xe662ee861711de 0x28e414a80cf1769 0x1edc2fc83951b6e 0x23b41cc8b330d56))) (q (q (w 0x1a1c1b384c31336 0x1bd430b88ef0d2a 0x19042ee82a10572 0x13a2067c2b7026e) (w 0x36941dd84a50552 0x103c215870b09f2 0x33c1f78a3311da 0xadc34a88ef0572)) (q (w 0x1a1c01686f50c2e 0x4dc32085dd0542 0x1e7c27b8140819f 0xd9e3648c70826f) (w 0x83a1ccc4571d0d 0x1fac4c283ef1a06 0x19042ee879d0ce2 0x2b8c486420f805a)))) (q (q (q (w 0x2b8c44f43ef9202 0x13dc30b888d1126 0x227415b88950bba 0xc24626442b841e) (w 0x17e401783e9169a 0x1bd40f986750f6e 0xc142ee86170c82 0x2e6c016870b09ce)) (q (w 0x10ac10785dd0c82 0x2b8c48743058dea 0x1f944728923060a 0x185c107889d0856) (w 0x33c2ee86f5056e 0x3645f140cf8572 0x83e0c58b1f10a2 0x200a182c4850ba9))) (q (q (w 0xd9c147430985ee 0x22a405288aa86cf 0x2054298895c87d3 0x130e2c58e6a8857) (w 0xd7412682470d61 0x13a62c5816d1776 0x30b2282c6390855 0x11e4515450d8aea)) (q (w 0x221a293ce870812 0xe6429345299522 0x386c20743998f52 0xf4c1ae4527957e) (w 0x31cc293816102f2 0x1b5c36c894708b6 0xbcc5528d0d09ee 0x1ea4159888b111a))))) (q (q (q (q (w 0xf4e15482b70c8e 0x12242808c0b0215 0xf4e1e980090016 0x1c2c4b885291121) (w 0x1ea4159888b0e5a 0xa7a1e9c3d30c8e 0x224a14fc18b05fe 0x343422dc2b3011a)) (q (w 0x191c1e9889d0de6 0x140615c888887a7 0x188c44f43d387a6 0xaa4449808d0732) (w 0x240678d011a1a 0x191c3d482b307a6 0x1b5c30b889e8733 0x227a1ccc3d30732))) (q (q (w 0xf4e3d482a50efa 0x2c3c1f7851714e1 0x222c3b7877b111a 0x1ea415985cb0a62) (w 0x14c1e28489056e 0x5e45a9888c87df 0xe740b083ff00de 0xfbc2db840b076a)) (q (w 0xacc3b783c50912 0x14c15c82b70f52 0x22740298695155a 0x1bcc39289470c3e) (w 0x1c2c4b880cf0dae 0x191c3d483d30732 0x2b8c44943998552 0xadc1e9888d073b)))) (q (q (q (w 0x227432383991a1a 0x25c41cc8d0d0342 0x225432387a90e16 0x222c17988548733) (w 0x225c31c889106e6 0x25c415c8889019e 0x22543d482b30e16 0x6821e2ca010c8e)) (q (w 0x22721e9c6f31a1a 0x1c2c4b883d3078a 0xf1632388950f52 0x1dfc3c085c90b61) (w 0x17ac30b86930dca 0xfbe3d486470e16 0xe721dac3b50eb1 0x223c3f286d912fe))) (q (q (w 0xfbc44f83c512ca 0x1c7450083d3113a 0x1ea438589710732 0x50a1ccc647112a) (w 0x16c4fb43c58616 0xf4e1b9863907be 0x5b42a08a3f113d 0x222c15b888d0ee2)) (q (w 0x1b5c30b86f70566 0xfbe379889d0732 0xdcc44585d70c31 0x39bc34185168a4f) (w 0x149c1508b9b0d2a 0xae41cc8889112e 0x191c159888b07de 0x13cc44e8891019e))))))) (q (q (q (q (q (q (w 0xa8644783ef1a02 0xa86150845b1139 0x13e422dc1a11139 0x340438582a112e6) (w 0xbcc4ae42a187de 0x38b450085410a4f 0xe640678889112e 0xa841f78d010572)) (q (w 0x1ffa294c2b31116 0x3ac02d87d10742 0xa4c31c85f1159a 0x3af413986cd0316) (w 0x14d42a4854505e6 0xf3428184ad0a4e 0x225c50084d10b72 0x14a415c8889019e))) (q (q (w 0xacc44583ef1a02 0x258a067c3990542 0x1c7450080cf0986 0xa841f78d010732) (w 0xf044d940cf8a52 0x3ac444542a18d2a 0xace50083990566 0xacc067879d1139)) (q (w 0xe66758889c8567 0x227a1d0cb4d12fd 0x33e06787930566 0xace0528db91139) (w 0x13121f7c56f151d 0x140e37b849f09e6 0x149e20789ab1585 0x31c2294c4a11405)))) (q (q (q (w 0x1e2c0304579941a 0xc160bc83048b67 0x16de47080a511c5 0x172617e86450ea9) (w 0x1b540d680a90f65 0x100a0d6c5a70153 0x1e7c39445eb8ad2 0x23c3e246178de6)) (q (w 0x2a9a047c481070a 0x15b418246218e1a 0xc46188888a860b 0x33c27b81ad0bfd) (w 0x16ac20741ad8e12 0x190657f84c48bff 0x28d2322c57f0f61 0x191e3bf86bf0e56))) (q (q (w 0x19360bb826b1a69 0x137e2b984f109bd 0x132a341c34b12f5 0x3732265c6d50dce) (w 0xf3400e46858daa 0xe8660583a08d3b 0x51c30d83c31329 0x16fc20b8205066e)) (q (w 0x39fc49e87570b86 0x16445a285410e5a 0x1aae3248d2e8787 0x61e23285bb030d) (w 0x291a357c5910ed5 0x1a3c44546d98c92 0x1b7607b888a8d1f 0x1e02377c4831381))))) (q (q (q (q (w 0x29c2378c69b1a4a 0xbcc53846f58a92 0x10342d58ad68e0f 0x9f613e888a8e17) (w 0x2652392c6cf0b91 0x3dc1e247479e62 0xf1636a8af481ef 0xd7463881fb0225)) (q (w 0x255a089c2ef1346 0x222a0fdc0cb018e 0xa74445431b8636 0x3ee14180fa853b) (w 0x222a079c0f31115 0xa5c44540f181e2 0x3e607c888a852f 0x222a14cc2991115))) (q (q (w 0x1bfc44546f98df2 0x1c16382888a8dff 0x222a381c7031115 0x9e444542b18562) (w 0x9ee13d888a84f3 0x222a0ccc1991115 0xa0c15e419d833a 0x68e14181a2857b)) (q (w 0xc920d4c2830351 0xa6c44543258506 0xc7e18f888a8537 0x222a185c30b1115) (w 0x2f84445430d861a 0x1dae5fb888a8eb3 0x222a3b8cb551115 0x256c445442f885e)))) (q (q (q (w 0x1df661e888a8ef3 0x222a3c5c28319c1 0x2ee444547b39886 0x1f7e69b888a8faf) (w 0x222a0d3c1a71115 0xa0c72e47e39882 0x145e14185168fcb 0x3272076c0ed1115)) (q (w 0x248444547eb8506 0x1fa63f4888a90a3 0x83228cc5191115 0xa0c46c420d8506) (w 0x54614181509143 0x23217ac2f51115 0xa0c69f408d8506 0x2316502888a9153))) (q (q (w 0x222a465c8d31115 0xa0c54448cd933a 0xb6016888a91a7 0xb6206bc0d71115) (w 0xa0c53e42d98506 0x24061418b0891b3 0x222a141c28312e9 0x27140c840f781ee)) (q (w 0x33c483419186f6 0x1f2c149437b9212 0x61414947cb81ce 0x1b0c21285fa9117) (w 0x1c7c39444258ce6 0x10a4207471f8de6 0xdec0528912920f 0x248627a8c1a814b)))))) (q (q (q (q (q (w 0x13bc24f87010c81 0x33b40638d2a8c83 0x169c389849f14b2 0xc22491c4ef0d46) (w 0x13c459d430985ce 0x169c55b4943893e 0x2294012894e928f 0x29c4331853d086e)) (q (w 0x253a29ec0d91d5e 0x251c477495199aa 0x9421b8663183e 0x23b41c188cb08fe) (w 0xd7c4a888a5167a 0x255e27a849f17fe 0xab429e81ab049d 0x307c19483350cce))) (q (q (w 0x23bc4748629127a 0x7ec2bf839f0776 0x3c7278aa9018e 0x254445282ff12ae) (w 0x113447388eb11da 0x11fc2088bff0e36 0x232c46a835f167a 0x245436d84f50706)) (q (w 0x18b440a41fb893e 0x249c49682b51192 0x235422682ff0d3a 0xeec24f83831196) (w 0xd7c38d84f51552 0x14f600e8932849f 0x235459e83cd049e 0x22ca127c49f0706)))) (q (q (q (w 0xf3426f824f003a 0x93e24f838311aa 0x7400788a31165 0x13d424f8bff079a) (w 0xf3429e46db856e 0x205229ec031056e 0xad455a88c90c4e 0x1ecc17f844d124e)) (q (w 0x131c00f853d0db6 0x2ffc34e800f0716 0x14f615b84f5093e 0x93e29e824f00f1) (w 0xd641948b590559 0x22dc495893102ca 0x14f4503889c8a7b 0x137c46a886d1136))) (q (q (w 0xeec59e838303f6 0x1e414085a7073e 0x23147278aab020e 0x1c6c226849f09ea) (w 0x251c49b44df849e 0x254445a81651606 0x232c1af8b3d17fe 0x7ec24f84f50706)) (q (w 0x198c1b3453d849e 0x3640078025086e 0x127c1c188cb05e6 0xd7c12781fb0a7a) (w 0x127c5ff84df08fe 0x1adc05841fb89ea 0x172c2e683ff02fe 0x4740fa80970912))))) (q (q (q (q (w 0x1684297801f004a 0xe2c20786d5098e 0x13d45ff88a31992 0x93c24f871b01a6) (w 0x2ffc00781fb09be 0x9626f84f5093e 0x39e2069cc4b195d 0x127c4cc411d8e5a)) (q (w 0x942ac8565081e 0x1d042d5877e804b 0x7fc75741f58e26 0x7ee0c282fd03a2) (w 0xf5452c8d151c39 0x6147b6424f804a 0xdcc5db896a86bf 0x19cc32985f686cf))) (q (q (w 0x84c0d143d5870a 0x1f343db8c810056 0x19b223fc6df0dc2 0x161441744df883e) (w 0x14be2e385c308d2 0x1aea29ec65312f1 0x2e4a105ca670416 0x29ac6c5467391f6)) (q (w 0x1a762a0870705e6 0x22aa35bc8471221 0x5a443e46db82ca 0x3b6c0c584de8e0f) (w 0x15ea26fc1eb1d8a 0xbfc37a47b7884e 0x4b629b812c8deb 0x14de44a88790b8d)))) (q (q (q (w 0xfd42318489091a 0x228e29886530712 0x339c51187190c9d 0x28cc2bd84a10a42) (w 0x1c53483cb0c86 0x16e4451870109a2 0x190e06c86f48a43 0xe2459e8a2d081d)) (q (w 0x190c44e864f9a76 0x14844498dad110e 0x13ae2b384ea8a43 0x29a321c5211129) (w 0x7c03740a78f5a 0x174c480817d19ce 0x194c1c48c7f014e 0x1be3d688730912))) (q (q (w 0x1ac00f890119cd 0x1f2444640a78712 0x227406c83b700de 0x29c0078d27081e) (w 0x190c43988b90aca 0x228c329838909d6 0x9444a406f8a42 0x24d2037c52100de)) (q (w 0x24cc48f88b314ea 0x1ab435a8a2903ea 0xac29e83ff0bf6 0x36b43298389003e) (w 0x393c007417d804a 0x23c0d1417d82fa 0x1f143298cf30f42 0x1f141ff80211136))))))))) (q (q (q (q (q (q (q (q (w 0x5f428e857b0f6e 0x1c0401283bb0c9e 0x1bc45186530712 0x1be037889a811f) (w 0xae43d4847f12e5 0x1ae20bec6530712 0x5f453486710f3a 0xfec1e583eb08ae)) (q (w 0x228c047806f019e 0x15ea037c6530712 0x1bac03283d510e6 0xb6467387610506) (w 0x1c04037800911b2 0x3ea037c6530712 0x131c37584a3109a 0xe24380806f098a))) (q (q (w 0x3464207406f8ca6 0x1e2c00783d500ca 0x29dc20186eb0942 0x194c1c48701098a) (w 0x11dc592408f80de 0x128c207878b001e 0x2fc20bec6530712 0x339a141c40f08ee)) (q (w 0x1584141817d129e 0x194c037808f0ae6 0x29c29e42b98712 0x1bc04785610572) (w 0x3a037c6530712 0x14a4375828310a2 0x1c0436e89d919ce 0xe2403788cd0ca6)))) (q (q (q (w 0x1bc466800e811f 0x120402440a78712 0x1bac3bc42838506 0xa0c05342b990a2) (w 0x194c03782b90712 0x23c2318536814f 0x12424685311172 0x233432982b9001e)) (q (w 0x12841c4806f1196 0x5ac43b406f814e 0x3294449408f891a 0x1bc2788463011e) (w 0x6cc06c83e4811f 0xe2417987c9014f 0x29e05382928507 0x103a15cc4531139))) (q (q (w 0x23c44a42d98942 0x2252047c06f09f6 0x29a1dbc06f09f6 0xda435c40a785e6) (w 0x841fc84570d7a 0xab21b4c6530712 0xf961fc8047008a 0x17ea1f5c05309c9)) (q (w 0x2ff21fdc675033a 0x12840be44038dbe 0x265c1928a6482fb 0x158428e852315de) (w 0x17ea192c9b50e82 0x29c179818318d6 0x12fc29886530712 0x13c44498007113a))))) (q (q (q (q (w 0x71c4bd80a780de 0x1e0434c840e88ef 0x227c1a08799064a 0x29c44e8e7f111a) (w 0x17ec37286630cea 0x1f343e28f81139e 0xc9629886530712 0x976343869904b9)) (q (w 0xda444f86631cfd 0x841fc845515de 0x103c12e8e3f0346 0xbfc44385730ac2) (w 0x29c44e888d0366 0x13c432983891126 0x11dc29883b7011e 0x29e192818300de))) (q (q (w 0x29a12ec7990579 0x29e03784f108a6 0xedc2988a871125 0x3d64446806f09e2) (w 0x1a6420140a7814e 0x974361432598fe 0x28c33a85fb0412 0x1bc27f86530712)) (q (w 0xfac1f24209811e 0x90c02783f884bb 0x1a6c12c81b700ca 0x9fc4e781f70346) (w 0x194c1c4825d0dda 0x8244da8715011e 0x76c51182ac809f 0x8244da87150346)))) (q (q (q (w 0x1bc278804f0f4e 0x76e19283ca836f 0x714121c79918a9 0x76c1fc81dd057a) (w 0x273c37286ed055a 0xe2402787a7036e 0x1bc27f84f10ca6 0x8244da8715011e)) (q (w 0x273c0ed83f8809f 0x13c004802b003e 0x1bc27886530712 0x13e10489b5011e) (w 0x82402785dd06c5 0x1bc26086530e02 0x227461a8886809f 0x76e5398290836f))) (q (q (w 0x6da192c893073e 0x1624192835110f2 0x13c406c80ef1126 0x227c338818300de) (w 0x19d40d183b7009e 0x273c01583890bee 0xac00787010ca6 0x238a0dbc653139e)) (q (w 0x76c48b8283056a 0x6dc03283f9073e 0x227c33886750346 0x273c2fb81830056) (w 0x23c32983890e02 0x13c26080d9076e 0x224a0dbc06f09e2 0x68a0edc06f09e2)))))) (q (q (q (q (q (w 0xca40808e3f07c2 0x1dcc3bb894d0d0e 0xa4436481db0b12 0x6dc06c808f0ca6) (w 0x13c44f802b0306 0xca412e41db876e 0x221c0778777001e 0x1bb436f80d90dea)) (q (w 0x6dc04786530e5a 0xe240ed8f81113a 0x1bc27888930b12 0x13e027889f076e) (w 0x13c07a86f5110d 0x3e0406c83b7113a 0x23ba027c38903b6 0x3be194809d1ce6))) (q (q (w 0x101c09982c51005 0x18c429a854505fa 0x230476d8e7f1d5e 0x227c4f789171226) (w 0xe7c63f8457174e 0x2a6c004802107f2 0x198c33886750872 0x124416c817d0336)) (q (w 0x17dc1ea86e10dce 0x13c7128dc3139e 0x13c432983890e02 0x29c1db808f00de) (w 0x1a1c578889c8013 0x227c07e804308c2 0xee419489b507f2 0xb64338800f04ba)))) (q (q (q (w 0xf5442886e10946 0x1c047128dc30bee 0xfec053808f09f6 0x2413c83890ca6) (w 0x3062027c06f09e2 0x19c47c085f70536 0x29c32983890e02 0x13a053c04f0012)) (q (w 0x22da07ec0090532 0x384c077893d1c96 0x3c12e8329136a 0x29c44e80fd0f9a) (w 0x13c36e80f101f2 0xedc00483fb04f2 0x13c43298389011e 0xf344b1400980de))) (q (q (w 0x260378009095a 0x26ea027c79719bd 0x2f9c3dc85830eba 0x19b42c6885910ba) (w 0x16445a2406f8ea2 0x29e2b98c52811f 0x171c5be843d1c95 0x3be2a487570e5e)) (q (w 0x25ca078c5311505 0x1c242d940fd8e1e 0x6de387830e82fb 0x1ba0edc70f0cad) (w 0x39fc20b82c1040a 0x1cb449e8ddb0a82 0x1f4079814280df 0x188446e83c681e7))))) (q (q (q (q (w 0x1e5212ec70d09ee 0x1b3c4f5428381ca 0x3b7a14cc0e51502 0x1d3c24b83df0756) (w 0x19b425e84b716ee 0xa6e3178e7f0596 0x2f9c3e9844917b5 0xb1619987228583)) (q (w 0xb2e2cb859f080d 0xc3e5a7821f1de5 0x972192c16d1641 0xfda12ec0cf081a) (w 0x1a2c5784351833a 0x16142c7832486c7 0xda642789a6864b 0x362a0edc7a903b5))) (q (q (w 0x150417980e3040e 0x30ec34c876c840f 0x11d43e187688713 0xede2b7878f0112) (w 0x2cc20c8c0e70321 0x158c2d587691076 0x2c1c58589af081e 0x81410043b98f1a)) (q (w 0x816747896a8403 0x20a436281870765 0x2d5c405811b0bda 0x213c42d411b8a7e) (w 0xf642f683a50cde 0x46c22284650d8a 0xaa4276411b8a7e 0x12545ab41878c4a)))) (q (q (q (w 0xaa659184bb05e6 0x12542588a4d16ad 0x1b442888b56874b 0xa241d284b716f2) (w 0x80e10182a90516 0xaa61ef843b130d 0x17943a58289177d 0xe9631d852a8513)) (q (w 0x22421e3c56b1359 0xdcc44b43e18a2e 0x1bf42b3894487cb 0xf9c1f88aaa87f7) (w 0xfc6158882c87cf 0x2d7a206c7671139 0x207c18e44538582 0x112a22ac83316c2))) (q (q (w 0x112e30d86890b32 0x682206c40d113d 0x686268840d000e 0x18bc206c009111d) (w 0x11fe44c847781fe 0x11fc1f8c02d07e1 0x1d9439587768943 0xcfc57683290f4a)) (q (w 0x227c01888950b22 0x27433f86fb0682 0x12fe00f8a8c8947 0x1b147ac861912f5) (w 0xd2c01e83730eee 0x227c01888950b22 0xf604588971122 0x1cac3628da30ec9))))))) (q (q (q (q (q (q (w 0x226c0c5882d0eee 0xadc7ac82b512f6 0xc444a85910696 0xf437e8897113e) (w 0xca457684a30f4a 0x225201ec33f0682 0x16742c88893150a 0xa94153893d0afe)) (q (w 0x22741a0889f0652 0xf0c44842a7807a 0xa9c1a0889f056b 0x226a19fc03d113a) (w 0x128e1e682b7003a 0x12941ee82a51871 0x2224207805f0afe 0x120c23c8877127a))) (q (q (w 0xfb4313865508c6 0x2bc434386bb0d7e 0x223c3d68c370cea 0x227c01e84a3113a) (w 0xca419d809d0682 0x224401988930e36 0x22c19f8895054e 0x2761b388548117)) (q (w 0x18d47ac897b0316 0x22441a5801d06e6 0xcee44b82b71136 0xcec19fc3c31129) (w 0x227415388910116 0xf61a0889f007a 0x1bac24484f50741 0x18dc31a897d111e)))) (q (q (q (w 0x1ca045c8930c06 0xdcc1d940738c92 0x2f1c2398073111e 0x202c4b4882b107a) (w 0x165c34386651066 0x2bc473f857f0b3e 0xcc449808b127a 0xa9e30186af112a)) (q (w 0xa9a19dc16f14ad 0xd9e01e888d0652 0x1b443fd80bf0971 0xb9c3fe8ab10a2a) (w 0x1a2c332866705e6 0x24f45788e7f12b2 0xca41b388990bb2 0x2fe396803d111a))) (q (q (w 0x173405a83f30cc1 0x95424781c70d7a 0x198c122823d10ee 0xd5c1a4816102d2) (w 0xc2415f8baf1e62 0x202c20387cf100e 0x1a1c344868b14c2 0x176449e8af10afe)) (q (w 0x1c74194889901fe 0x14c42f0876f111a 0x150444a85390a96 0xdcc4fd83b2816b) (w 0x25a4447882b178e 0x1a1c22480731ef6 0x22c49e8af10afe 0xcc44980b50c06))))) (q (q (q (q (w 0x15042a58539112a 0xf44468329017e 0x180c255802c80e7 0x222452588768117) (w 0x3c43a8adb00d2 0x13d42448e4f077a 0x3cc456c40b58ca6 0x1ff442f829a817f)) (q (w 0x8f617387510612 0x2564061854b17cd 0x2d444780bf047a 0x1dd42bf86890d16) (w 0xcc44987230eee 0x225c04588990e5a 0xca4039833f0117 0x223a039c03d111a))) (q (q (w 0x2dac1cf85830e9e 0x15fc15284ed112a 0x24f438d849f0d1e 0x221c0d0847f1126) (w 0x1d5c40082f905e6 0xf4446832916ea 0x1cc448872d0ede 0x8f63018476816b)) (q (w 0x4cc449868f1129 0xbcc17388870342 0xa6e3b7888d05f2 0x107c2de81650aa5) (w 0x143c14d83591d5e 0x1a2c3918689016a 0xca4301893d15e2 0x2244396803d111a)))) (q (q (q (w 0x27d444440b580e6 0x2d3c11582b10ee2 0x1c144438be90dba 0xb8417c82e705ee) (w 0x2bc430284490956 0x8ae396888d127a 0xa6e44b8635111d 0x2d411584ab0941)) (q (w 0x223419480731122 0x13d41684073807a 0x8ae1588888816b 0xb9c5ba84b50fcd) (w 0x224c2618894857f 0x223c5d08027067f 0x177458b88890c76 0xeec19f43499122))) (q (q (w 0x176c031888f0db2 0x225c41686350376 0x2252031c8910692 0x176c44786d91a96) (w 0xcfe44b882d0c6a 0x2c5c447863b1111 0xbcc031833f0412 0xf9c007406387e2)) (q (w 0xe3415181e700ca 0x225434e82b08413 0x22444478209004e 0x176c0cb80a30cea) (w 0x298c07f823d0c5e 0xca431380631132 0x26d41a2803d111a 0x21da031c073113e)))))) (q (q (q (q (q (w 0xac44448a4b0676 0x28e33a819d0616 0x21dc247879714d9 0x5b40b48245112a) (w 0xbcc1ac835702c2 0x367444386750146 0x16a429886468147 0x25c120866b01ff)) (q (w 0x20453780b70086 0x225443b848f0f2e 0x5840b68169048a 0x3674443835906ae) (w 0x90407f8142833b 0x2dc02180ed012e 0x123c07fc79714de 0x2040b0816d112a))) (q (q (w 0x5e407f4143910e 0x3fe4438081091e 0x11c2104cc630a5d 0x2c9a151c5c716e6) (w 0x317c19dc6b118c6 0x1a443a8809a867f 0xcfc2ec8b850546 0x201412a80ff112a)) (q (w 0xc243dc884110d2 0x21dc0a1895306b6 0x225c2ec8d9d03f2 0xb9c17083450146) (w 0x18c44c819d05e6 0x227c38a8347136a 0xf4446832900e6 0x2224525887702de)))) (q (q (q (w 0xca40ce82f30562 0xd1c38a803d111a 0x1cc44f89b5068a 0x150451d847080c7) (w 0x36436e889114be 0x150410484708137 0x28e41f889114be 0x956324848d1c7d)) (q (w 0x223c10485450675 0x28c382829d04aa 0x2fcc123883f0136 0x50c07f835b112a) (w 0x2224525887702de 0x221c15882e105ce 0x22341948d9d033a 0xd141a38715007a))) (q (q (w 0x227c34989b503f2 0xb444b827900e6 0xbcc0ce406380c6 0x1c541a389b500c6) (w 0x22341948073113e 0xe47074063807a 0x4e1ef83d90026 0x292201cc543110d)) (q (w 0x168452940738a82 0x32243958a8a8137 0x238c3d181751232 0x15bc36d40a38062) (w 0xc447180a301ff 0x9144fc40a38afe 0xc458088e28287 0xb843d181751232))))) (q (q (q (q (w 0x120c05182c6833b 0x5bc38340a3833a 0x1cfc051840f0e42 0x238c3d18c890e7a) (w 0x3fc0ce86710062 0x94401888e3033a 0x5d448c803111c6 0x1a1c3ba40a38f46)) (q (w 0xccc0a180ff8d7e 0x1cac455847902ca 0x3564565856f1c02 0x5d433889190146) (w 0x28e01888e30f46 0x22220a1c2671111 0x150c45341758332 0x9ec16f419991e2))) (q (q (w 0x8265868856833b 0x21e4456816310fd 0x94632e888882c7 0x28c2133c6750d7d) (w 0x204c349845f15ca 0x10a213dc63f0f32 0x15e2151c7810bce 0x81442a42c78316)) (q (w 0x360c1b98e6f0962 0xb7e131821a840b 0x244219fc44917d1 0x75a1a3c6350146) (w 0xde0c58a17006e 0x103a0e4c1c903ad 0xf3a1a4c51d0862 0x12145c34017802e)))) (q (q (q (w 0x3c842d185a9081e 0x32dc0e2823b0472 0x71638a8279055a 0x18c11cc9dd1135) (w 0x71644381c50477 0x13c2478a0f081d 0x28bc0fb819d0232 0x1340df830b015a)) (q (w 0x71411d82ad008e 0x11e443871504f2 0x7c411b852d174d 0x3dc09e894b15fa) (w 0x15a400680ab090a 0x2bf430e404d8dba 0x2aec02680af0106 0xcc11c404d8ad2))) (q (q (w 0x114449804d1122 0x11c44381090096 0x1dbc4e3816910ee 0x5840b6889502ca) (w 0x2044e48074808b 0x2ba025c1f30636 0x1a94230404d891e 0x103c16d847b0b52)) (q (w 0x4fc69484fb0616 0xcc44885690bd6 0x33406889dd1136 0x224203ac1071126) (w 0x1be4382889b0066 0x3c083889300ea 0x136026808300fa 0x1be438280271135)))))))) (q (q (q (q (q (q (w 0x2ae27d85ea80eb 0x1d405580270471 0x22540078071020e 0xa74254830a80eb) (w 0x2b436a8076815b 0x2a9403e80210b4e 0x1c5413c804d00ea 0x8602589b5112a)) (q (w 0x1d045178093081d 0x2142d38ba7009b 0x2bf45d34075954a 0x3c0668d75009a) (w 0x12c010824100ea 0x584023804501da 0x5b43b789c7112a 0x5a443b8165110e))) (q (q (w 0x263c57e40218562 0xd143bf831b18ea 0x189456786e5136a 0x1e5c085805100a6) (w 0x1c540b0869303b2 0x16a43c440458042 0x4fc36a877b0d3e 0x35d42aa40478efa)) (q (w 0x3c842d185a9081e 0xa94023830b0d42 0x11406380cd0562 0xb438a816104f2) (w 0x1e22022cce30042 0x1dec090869f0e86 0x11e03e80f30276 0x11c18586a11e41)))) (q (q (q (w 0x271c076887700c6 0x5840b4889b001e 0x8406787150ede 0x42408385a70b72) (w 0x1160228ce302ca 0x114023c16d1129 0x308c055800e808b 0x12e2b4870505ea)) (q (w 0xcc44985a71b79 0x704185804b1122 0x18c43b82ad0386 0x16e444d89c702d2) (w 0x1c543b7816104f2 0x114158802d019e 0x11c67181230042 0x1160b682168043))) (q (q (w 0x26e2025c1a11125 0x20b2026c6650832 0x226c1588a63005a 0x22c44e405193ba) (w 0x224444f83330fbe 0x277444d804b0d1e 0x11c671834b0042 0x169420740538bc2)) (q (w 0x1e8c4d780758b42 0x226203bc31f0f82 0x2dd41538665023a 0x1cb456e83331cfe) (w 0x4c13a86d080fb 0xecc76085d9023a 0x20ac447837307a6 0x27ec2a58f7b016a))))) (q (q (q (q (w 0x15fc2cf807d0a62 0x2274396893d15ba 0x21dc029889700ee 0xccc34781691122) (w 0xd2c44f804b0342 0x5b415888890042 0x226c0b28ce3008e 0x61a010c05113ba)) (q (w 0x1c6c2d286950782 0x1463d183c68097 0x2222029c7971a41 0x1c6c6a6407d982e) (w 0x22e2ba8b50810b 0x292049c65f1111 0x3d429340a5885a 0x2b627d88be8157))) (q (q (w 0x1932057c7130e15 0x1bcc0be40b5890e 0x3461a18242818f 0x2212076cbed10ad) (w 0x1bec2f140f3804a 0x466253836081ef 0xfda090c32117d5 0x1c54793413b8f2e)) (q (w 0x5960128bd2827f 0xb72064c0cb0191 0x77c42b40cb8c6a 0x2a636980a882fb) (w 0xb0a0c3c225061d 0x1b84433419d8c52 0x6fe39687368343 0xaa20e1c78d0415)))) (q (q (q (w 0xeb422541c58c6a 0x7ce0ff8be683bf 0x10aa0ffc4050e69 0x984444420b841e) (w 0x85e32a8888841f 0x222211cc64b1111 0x9a4444405580aa 0x90612c88888477)) (q (w 0x2222036c06d1111 0x194444406780ce 0x7960f2888880cb 0x22220dcc1b91111) (w 0x6ec44441bd837a 0x65e0cb88888377 0x22220cdc19b1111 0x774444406b80d6))) (q (q (w 0x79e0f3888883bb 0x9b20d1c1c70345 0x71c0384243838e 0x71e0e382bc80e3) (w 0x96617e835f1d5d 0x68a130c5351655 0x84e2fe85f70426 0x4a134c68b0be5)) (q (w 0x30417c80e91956 0x28ec3938d8b031a 0x15041b9896b1d92 0xa2c51d40e99282) (w 0xdcc2a0896b1b16 0x71e1a581c684db 0x1b3413ac7510bdd 0x33da14ec2910526)))))) (q (q (q (q (q (w 0xa9e0eb81d3175a 0xa3419e86cf0289 0x10f40618524828b 0x8e40f342a98b8e) (w 0x24820f3c23b0376 0x12cc51e42b18912 0xaf60c58c9b095e 0xb0e107824103ed)) (q (w 0x2602071c54101c5 0x97420742db8f1a 0x1ea42e78abd1982 0x13dc2c942dd89ee) (w 0x2dc02180b285eb 0x7e00f80708087 0x2f9205bc1571139 0x1fcc12f800100ba))) (q (q (w 0x55e07a894e8003 0x131a12fc3330955 0x127c2788bff129e 0xc3e4d58cd48617) (w 0xc3c6368561022d 0xbcc21541179286 0xe3c263431f8c6e 0x2db420743218ae6)) (q (w 0xefc0de89b2867b 0xd0e64c8cae837b 0x2a321afccc91151 0x8ec0224361872a) (w 0xe1432989e4808b 0x42467a8d0886cf 0x1e7440d849f0e1a 0x144c07a800e870b)))) (q (q (q (w 0x127c1a1438d8a1a 0x8e01184be8687 0x1f9a1cac637142d 0x110c26a43a185d6) (w 0x56c0a743ad89ae 0x1f4a0a7ce071272 0xcc41b1415b883e 0x75c30381ce86c7)) (q (w 0x313c77b884a839f 0x1764558877512c2 0x63c2f743b38e5a 0x13741fc43bf8cce) (w 0x109c37843c187fe 0x19dc6d48763061a 0x28f21e1c6ff0e76 0xf1e0c580e50a86))) (q (q (w 0xf06049806b0781 0xf1c11c82c3120d 0x1a4c1a282db114a 0x2db447083c31b5e) (w 0x1a4c0fa8b0711ce 0x1a4c0de43cf8e26 0x113c36041bd8126 0x37bc1d743d38d32)) (q (w 0x28f417081831caa 0x24ac33886fb0f2a 0x12b41e3854301ca 0x8e40dc80a081cb) (w 0x103c40684368143 0x2e2c6ee41b986da 0x1b9416185f7144e 0x19c44c88c8905aa))))) (q (q (q (q (w 0x2d9a16ac2170df6 0x1a5c05082410bae 0x90c35f43df8472 0x68a121c6a71782) (w 0x68e2a6802f805e 0x85c33a820f0d85 0x22d4436828287cf 0x169c1e88d468507)) (q (w 0x2a5c0ce43ed8e26 0x8ca0cecadf12c2 0x1a4c5278233944a 0x67c1c983c487e3) (w 0x115c1f6419f8d02 0x127c277860d0f0a 0x5ec70d43938b4e 0x1e0c3a0840e878b))) (q (q (w 0x1c4c2d383f3809e 0x1b041338d4087ef 0x2ae2133c4790d32 0x168c2e843f982f6) (w 0x10a40f144058ab2 0x76411c814311fe 0x19ec35f41e38d26 0xfac70c442d8906)) (q (w 0x35040cf800f0212 0x1ba409d867b163a 0x2abc66881190dce 0x103c24187150b4e) (w 0x42658a8341009e 0x46614080fb0cf9 0x2af4463899f081d 0x2bec2e9419f89de)))) (q (q (q (w 0x13ec0568489080a 0x1d04219840e815b 0x10163c287831542 0x245437086e70f01) (w 0x13c3c285a3081e 0x19fc0cb85f88863 0x1acc47044338df6 0x150415485c2887b)) (q (w 0xb6c443444385e6 0xb6e16d88a68897 0x2c1c057844b081d 0x142c77e80051126) (w 0xf0c207444b8e3a 0x1e343898b07015e 0x1c74285844b1126 0x110c44e444b800a))) (w 0x2262227c44b008e 0x15042e18a5f064a 0x112c227889d0042 0x64b)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,982955827027461095863823540265),(2,66527433515093),(3,139102516093015),(4,15369674953),(9,257515709381282297887949234194),(10,468412297619251205),(11,3099219652964123844614),(13,8781695140107338227888),(14,123708011126856),(15,900801848285380649),(16,4362502177),(17,9002984003701568512133),(18,123709488275657),(19,1013427578131259513),(22,15504023604),(23,887303695665373225),(24,16980385985),(25,123703179010133),(27,727940178934704265738620092457),(28,85768417288277),(29,468425493705203782),(30,1581247),(31,252568181091784311385539313736),(32,1144053406526021704),(33,7674638256168252833927),(34,1008903627672453153),(35,15032918049),(36,8560262142083443753095),(37,8523413699279086829775),(38,4612235524109293625421),(39,140202833731774),(40,139103322087612),(41,9408852908468806017232),(42,12952436776),(43,3099219652963989602310),(48,77380661434359821083853020),(49,12818817145),(50,110510113611816),(51,79723788017704),(53,110510113595432),(54,110510650499112),(55,38388006909196199044751433),(56,900795251014271017),(57,563009333559468052),(58,123710025162956),(59,9335065929421228744756),(60,1013428127350202515),(61,140204712960213),(62,8560329651540653170728),(66,968371787560828991),(68,1148557009174143191),(69,77380587467212049937047700),(70,139103723774005),(71,8523620411),(72,702631367368253493),(73,15638011944),(74,85770430586972),(76,524340),(77,74055008477141535223668893),(78,2535558722513143382652662464192548),(79,563000536124137532),(80,1108012517094187048),(81,1139536614907363414),(82,1139537163924963430),(83,64382863906313925882445969),(84,633902378175055679450502586568),(85,8043753310768690602117),(86,9445881507353623863456),(87,9408875425917187055816),(90,923344037020311688),(91,68177841807444),(94,9445746393866841956512),(95,309521886043722883689515171884),(97,68725852823612),(99,1148557009912316124),(100,609140252142318316026823090323),(101,4464598510128979419209),(103,2040039),(104,1148555360443310255),(105,4990007617582904262690735348285575),(106,76473634987712128990503090),(107,8449626711987856973876),(110,633901773380059439514267467926),(113,4612172460519162650677),(114,2854841154338090539936641102396162535261020189),(116,2535558722513586158556376606343209),(118,436900846740611104),(119,4612122903329397538845),(120,121504558489629),(121,74357424422003927749927046),(123,9335092958719869878472),(124,117107988668468),(125,702643465285042229),(126,140754200207561),(127,77379960255384546129690686),(132,42540468493654020131059607058859294761),(137,562985691106353184),(139,77077101647232625978974365),(140,65289853495501716074823733),(141,95044010263270186369496879459540368856171323561705493),(142,38388006922695450907066412),(143,6571800324508520073554724399644681),(144,9334845229950213267601),(146,571992889958408224),(147,47834259333127),(149,572025874367619093),(150,29319882571365127322697757),(151,1148544912062988454),(152,418870503634346005),(153,314474553005990655443782287404),(154,9445872500154973249752),(155,1139547610023682263),(157,140202833797292),(159,1153061709118554284),(160,9445872500154771898583),(161,12953460776),(162,17282012684000832248559776867069272100),(165,3837251565841264443409),(167,3800421137436625084476),(168,139095066730549),(169,8818548027131586863177),(170,238715522013962260),(171,117108525670534),(172,436891499951816733),(173,4021840619162602684460),(174,1819489987679658030),(177,123155772473377),(178,76473118393303623680966832),(183,12483698833),(186,125905154768936),(190,544985588530061384),(192,1143983031338934325),(195,572014334193311791),(200,55531041890309),(201,27203967239142594794635270),(202,69827377356839),(203,125905692565544),(204,7822320292946741272648),(205,125905155432488),(206,2555883222985489329609869976092716),(207,1153045214095122592),(208,9408911450314413629510),(209,42540427889220429376047691204699529257),(210,1013428127350202503),(211,1153060607123234868),(212,1026915284114505781),(214,77380661416337724717850824),(217,563000534983155748),(219,139104932765897),(220,71334925383008069220401221),(221,15503515688),(222,1148544912062472232),(223,572025876515356719),(225,77078356160950272977076413),(226,36573732668494825799581704),(227,136343804354601),(228,88859885123836129285840932),(229,103916332499085),(231,3800349061148741763080),(236,140203236532443),(237,136904567431369),(238,11208302632),(239,572025879065714767),(240,609138438975003871660595593416),(241,9445881510652963987496),(242,15637487656),(243,1040421683607961640),(246,1139536614571647133),(247,175375997321260),(249,4021840617514677665841),(250,1153061708313092311),(253,38388006927186405009727526),(255,38388006918200099294650412),(256,468429891147636781),(257,18112780208601387838662921077018501157),(258,5192923292768549451969755915657257),(259,4612140935321771057205),(260,53332153114692),(261,534854476883351222128501760041),(262,348491185552484628286462855077694815780917),(263,11879686184),(264,1153061709118496958),(265,604184865318429929678664278057),(266,8486403079601895841820),(267,15638241320),(268,119688342051743856322674717),(273,1139532216055480524),(276,85768417280087),(277,426024),(278,468430990793498671),(279,27203708975713964821717033),(281,633902378396452642630600884401),(282,1148552610657673382),(284,15638257704),(285,11879456808),(286,117106109390951),(287,71335183677961896652873934),(288,11879702568),(289,2854841154338334020475166817121331364936941609),(293,222853690697250034379781521457),(295,1139534415213011132),(296,16712015912),(298,8781690621112198930577),(300,38388006927186405009727496),(301,35738289086493),(302,1121520016971981000),(303,572025878998425653),(304,68725987041312),(306,69823350775825),(307,42540468493654020131023578260699455529),(308,4686022491058282971183),(310,37782769240641387679522869),(314,37782769240641937972109348),(315,311992023466418580665611681865),(316,1466420),(317,9408879935014238224577),(318,12013690932),(321,76168082578369572420198453),(324,309517956776590751757267935253),(330,1044962122311327879),(331,12684795956),(332,77380587539208612488847389),(333,125357748330601),(334,37782769240639186508480532),(335,4612140928722553610269),(336,1044962121573064870),(337,5192928283521803768453551821955104),(339,2535558722512368551832727704436744),(340,37782510959200007860224032),(341,77077322990138862961893481),(343,8449599695888791928980),(344,8560329705424642711688),(345,53332153114644),(346,116556756394081),(348,117662039375993),(349,572025875709927444),(350,36573806527532013881565225),(351,4612068862333228113973),(352,2576135920818977133846715372519468),(353,12483698728),(354,572025880340602925),(355,37782916828106973918961705),(356,1035953272043544681),(357,224308895670348),(359,436895898267099168),(360,68010268698602296885616785),(361,633901471517561934779009015964),(362,633901773121827542679292543016),(364,117112150016204),(365,9408979001010960269340),(366,1121520017173307552),(367,8707732500884695056524),(372,1819487788119474205),(374,68725651234845),(378,1121520017039089871),(384,9445795941160532385968),(385,110016861721360227189096492),(386,9445746394416463192209),(387,986394433817002141),(388,1842040971433844782),(389,66498853138133534419165316),(390,139100905914420),(391,7969952819826344042629),(392,106115556941876),(393,139101174472756),(395,1044958823038181577),(397,103915459944500),(398,802216581217963559589350285382),(399,534854476883409767271974215721),(400,8449581680390233628820),(401,17281992426353354334483322461829537862),(402,42373807874514251380538918635146223681),(403,9445746397715198877729),(413,309514329076704617347842146336),(414,1148557007831867598),(415,4095636603756207259692),(417,609136020532996767301737037958),(419,76472860089295312356294729),(420,130307094978766),(423,572013783363952705),(424,77380661326261883208245300),(426,140203236565158),(431,4949452702198146668771154420998197),(432,73752924578173869939130501),(433,572025879065534511),(434,9408884439714182652111),(435,1031443075682607240),(436,119989282180510362326441990),(445,116556286443604),(450,5152358512251300075353120095928455),(451,8486515701484524347494),(452,633902377178868445226508845257),(454,76473745542069733964357766),(457,5192928282312287594472423474921662),(458,4464566958540355608614),(459,9150598488138068787264),(460,1134976931595821109),(462,117656268021825),(464,68723436593172),(466,4464440855001540378631),(468,38388006931717495716503634),(470,47834259382294),(471,9335083933376794034340),(472,126457259958377),(473,2576175536109455283082613892792364),(474,77379554463061319026475165),(475,9408979018055069393053),(476,140204712845469),(478,999917878962102407),(479,4612154448320548741165),(480,67405547480326508163145768),(481,9445881522749001277492),(482,9445746397714998370461),(483,3726679198785985650717),(484,77077507516126396958646406),(487,42540468506033722866048780656112836672),(488,9408852906269715611783),(489,77380661339767734288375984),(490,1099004218328064201),(495,633899657575204949612581912616),(496,116558701961237),(497,604181237950603220591673122964),(498,125350030417989),(499,1153047412648288296),(500,1139528367697264668),(501,1107994922492248199),(502,631418941572179510276503748808),(503,77380587521266241588404369),(504,77380661425344924375326928),(505,77380661402823077343625406),(507,9445881507353758105790),(508,77379554359468629979152541),(509,633901773084934052332917293244),(513,1148548762098712766),(514,2854842514304666340885296707169825369265381540),(515,224306412503116),(518,15369674824),(521,4538394495273078022217),(522,9445872513899338244253),(523,563017030140936269),(524,68727664648261),(526,468430992873914404),(528,1153061709118423233),(529,9445746396616426447049),(530,9445777926760680521892),(532,1153052362061488304),(533,534854476883333206077973372969),(534,9445804946159421489325),(535,4624934147632914851794180778467380),(536,633902378138198221749168447678),(537,9335097462319832473640),(538,136904567431383),(542,7896161332229927927872),(545,4612122914324849532960),(546,38387896246746154290192452),(547,1148544913673625793),(550,1031445275377049801),(552,140204712779965),(553,21103969156959247079961815770043105324),(554,17281992423875962987930555386316767248),(556,126457260597391),(557,14363033724),(558,562985690569449504),(565,563003284902903825),(567,1099008066954502340),(568,101553347930352102320373776),(570,1148557008301646014),(597,4686036000755103023157),(613,1130522268021588116),(615,1148557009912430812),(621,572025878327337013),(623,13429792686745225437225),(627,127008962699471),(628,37782510923160765480796201),(640,2039848),(641,1121517267924459716),(642,534854476883319679885928472617),(643,1013431426824708302),(651,85767611654165),(652,140204712976436),(655,123709890928846),(660,9002997515050206601364),(675,122610378350624),(678,77380587552798587014054061),(683,436900845800923153),(685,562979093835259945),(696,140203303690433),(699,9445746397716004708497),(702,85770296074293),(705,1824027674583752780),(727,9445872513349582594261),(728,9445881514501724569791),(730,468429892288651341),(731,1139528367697559616),(736,436900847076114449),(740,563017027187785773),(756,9445746396616225120463),(760,454917443333464069),(762,495452590638293065),(765,1062977070777794724),(767,1148540514956067020),(768,1071984270166614182),(770,4686036000755103023164),(772,4464607518428148318249),(773,3837386693624248025165),(774,9076811516241478590662),(778,468430990793383983),(779,9335174032859749687512),(781,69827377635407),(782,9408852909568585605265),(785,1148545463832068262),(789,486445391383535689),(798,562985691710398481),(800,69219305198682468769243342),(802,122602056753181),(812,436884902009708561),(825,626472923960237088604745900097),(833,1581096),(834,1130524467044843668),(838,2535529008627654552108231844962350),(839,1013428127953821748),(846,70126146709437536547643445),(849,1148541614467752086),(852,486445391383175204),(853,1071983719337238694),(855,8523620417),(859,9408979005957957517398),(876,1148544913673625776),(878,117108525670452),(881,1153061708313116883),(887,1139534415682797773),(890,563003283292266516),(895,16980549684),(897,16443547700),(898,16443416628),(911,5192923331458898618152138460274888),(913,563017027993190445),(914,563017029201076269),(924,1004359347591594057),(930,968378385436033159),(931,309517654139239919536956620844),(935,4686036001855420047430),(940,140204712902708),(943,9445872506201683009693),(947,105561640116311),(948,1153060608667254972),(949,140204712501300),(957,123709890871453),(962,1153061708313116862),(963,69827377684542),(968,572025876515299360),(970,414377898989232148),(979,117657878831238),(981,9445602264932789231649),(983,213856219611140),(984,53332622876701),(985,968391031362986036),(986,218254266122244),(987,9298167940976811319452),(988,213858904293420),(989,222652312633348),(990,224851335888900),(991,572025878663061551),(992,1139534415682314385),(995,633901772789241148365995319316),(997,46733271146501),(1001,4021840609816753848364),(1002,309513120224685469469543284740),(1003,66498779337646440899985460),(1004,85770296336469),(1005,468430991934496847),(1006,3318043),(1008,1139544860908855470),(1009,117107988676660),(1010,864795044049289269),(1012,1148557008301629492),(1013,7379400237759766896661),(1014,1139536614907257008),(1015,3763342978061292322820),(1019,1148554809748267224),(1020,216057927548972),(1022,217707194990636),(1023,213861052039244),(1024,222105241501740),(1025,224854020571180),(1028,123709689569486),(1031,139103724937380),(1032,3837359656632313847816),(1033,140203236565190),(1034,544758907138607916221928480809),(1035,574473095154568256077478568134),(1036,382843356084346909),(1038,9445872501254350430382),(1039,3252549),(1040,51133398310982),(1041,3318085),(1043,32946770778245046251143196),(1047,222657145061452),(1048,3837386691974577856580),(1050,127007486189734),(1051,1148557008771539137),(1052,9445872510600199495868),(1055,3318097),(1057,140204713025767),(1058,77380587633854573407871029),(1059,140204712960188),(1060,557140121105158536195325821085),(1063,1787975784867209222),(1065,3984965149812410720297),(1066,3837377668281373466665),(1067,8322211925),(1072,50583239294995),(1073,50583239565331),(1074,959377234770149510),(1077,2250741493063529701382),(1078,1134992872366907445),(1079,1026930674324283433),(1080,18135842856281024290144260),(1082,8449622214435878797445),(1093,270245117720600596),(1104,7084410015748688412725),(1108,702644564997996597),(1117,140754602934444),(1118,1035942826683719814),(1121,53332488618063),(1122,990910679572701236),(1125,8117540287063797563444),(1126,972894630654926900),(1127,9298194951023394496617),(1128,9408879935006385561682),(1129,40546078795684046724134849727345754165),(1131,563009333156831302),(1132,85771907293237),(1133,983104),(1151,9408884439712974512304),(1153,1824011181775077452),(1166,67625804152854),(1169,1148557008301646037),(1180,463922444504809545),(1181,463924093772251215),(1182,69827377741886),(1183,51682885672982),(1184,68726255427661),(1185,1148536116775346377),(1188,1148545463832322223),(1194,50583374045204),(1196,69827377725500),(1198,4612140932571314167849),(1199,35738154770449),(1201,119305065365576),(1202,119305065463880),(1203,3800484196078147936288),(1205,3837377681477190885412),(1206,563003284903239712),(1207,1099005318041018564),(1213,524328),(1217,968384434159108228),(1220,9445881522748867313852),(1224,1153060608197492924),(1225,139104663568468),(1226,3320765255823988736044),(1232,3689691127350883926025),(1234,31131979875570177766735876),(1236,1135035214705164388),(1237,121510330744989),(1239,1153060606586618013),(1240,7969952819276588228755),(1242,17114325164),(1243,1153060607592603709),(1244,544994935452770372),(1246,9335124485567065891024),(1247,1139534415481462938),(1254,563017030140600349),(1256,454896551270359060),(1257,1121518367771648213),(1258,74357940935342691024519315),(1259,1153049061915877565),(1261,121504424476732),(1262,2039860),(1263,1144031959606591520),(1264,126451958226985),(1267,8560262144832491298952),(1268,562985690300915729),(1270,9076811514592278274198),(1271,572010484829143110),(1272,140204444524760),(1273,1139547610493419735),(1276,69823350833184),(1278,109960826789897),(1279,9445881522749001547998),(1280,2039872),(1284,139104932782281),(1285,30226466255621554296102916),(1288,139100905914525),(1290,463926291520200745),(1291,3837377660034230853670),(1292,9224471042172615540923),(1293,54431530385428),(1294,1139548710005170348),(1295,14905261979071758606377),(1299,1139538264443338916),(1300,1153058409375523029),(1303,140204578291884),(1310,414377898519330836),(1312,138001393885276),(1313,11953868503918762827785),(1314,27203930345656096844718101),(1317,35738288988177),(1318,68725651431484),(1320,141303955308668),(1322,382843355278901268),(1324,1139534415213011077),(1325,69825297104947),(1327,563003285440143392),(1328,4686036001857030864941),(1336,563000534983155732),(1338,572025878662783005),(1340,68914527372429977790414868),(1341,69827377766462),(1343,1040437078246555688),(1345,69825498677277),(1346,9076811516241478590614),(1347,53332488675393),(1350,9002984003701568995476),(1354,9445804950009323200717),(1356,4058752127208035762198),(1361,139650863194285),(1365,118761685827731),(1368,38387490413869084560539692),(1370,8560302678878136598664),(1371,9408852909568586064073),(1376,463922444504735766),(1378,981901830581199045),(1380,1035937873579024425),(1381,1153060609606852796),(1382,3099179116718851145732),(1384,1153061709118496990),(1385,1040457422433992870),(1386,4058752127208035786790),(1390,563017030409134125),(1392,463926292795432998),(1393,69827377684545),(1394,140203236270257),(1395,8523409190730717003911),(1396,1139534415213011092),(1397,69825498677313),(1400,69827377872958),(1401,9445881518899099844780),(1403,1148555359436914881),(1404,4949492321115697447272464794386473),(1406,140202833862860),(1407,1031444175731146949),(1408,69823350931488),(1410,76775202269755489650253956),(1411,140204712845519),(1413,140204712632477),(1416,123315045737117300424278060),(1417,1148541614803321039),(1420,9445602264933595324561),(1421,77078024051996352979517612),(1423,4612172464368527310884),(1425,382843355748802580),(1430,549493036112060435),(1431,572010485097168925),(1434,53332421550112),(1435,2515276312909971341079932716826660),(1436,123314270987379752888311884),(1438,1139528917520589001),(1439,8301940153461960220805),(1440,633901772789443812001715757097),(1441,1148557009711014095),(1442,8523595835),(1444,68725651234869),(1445,9408965508355497582782),(1446,14429642884),(1447,69827176046639),(1451,4575283472122610548780),(1453,8449599695888791535749),(1454,2361444477154332344336),(1455,314473646016437503046470606892),(1457,3320778767723590647824),(1458,1040453574143418569),(1460,1148544913472233662),(1462,140204712829133),(1463,1148557008100319422),(1464,68725651152941),(1466,68725651284027),(1467,68725181653069),(1469,60451604111439185205297193),(1471,3837386676580475330592),(1473,3837386691975651647561),(1476,69825498521617),(1477,1139538264174731440),(1478,9408979023552426246357),(1479,468429892825489444),(1480,5192928265382676990855906528378902),(1481,9335174023512558469308),(1483,69825297129531),(1484,141295700901952),(1485,127558852821167),(1486,631424986976031819071848169606),(1488,1148544913740849353),(1489,544992186538844167),(1490,9003002018100078477460),(1492,3800484189480675614761),(1493,9408979005958091751510),(1495,572025876515348512),(1496,1040437073750261812),(1497,436900846203305999),(1501,68723839295520),(1502,2576175535504770962805170025103432),(1505,1148555359436914878),(1508,1148557009576755388),(1509,563003285440184340),(1510,77076142299432356880294033),(1511,887265758219247657),(1512,110016271425549869557055508),(1514,1035953266741813289),(1515,4021840607618468773892),(1516,3763397025106856566790),(1518,5111771402567281864138860839272596),(1519,68725181423645),(1523,4021840617514677665836),(1524,4095636594410358423596),(1527,68725584339004),(1529,1819489987478298665),(1530,9445872510600199127197),(1532,515045322516465967765447049350),(1533,436900846203641888),(1535,972895731106521223),(1537,4949442797771027061301771655233544),(1538,314465183056012789434441646124),(1539,2854811205668108802202594430148474839740260388),(1542,138001461330070),(1543,1148553159809441964),(1545,9445881510651621875888),(1546,1148544912331448513),(1551,572025879400980509),(1554,138552693456949),(1557,73752518749803148616515732),(1558,1121517267924459668),(1559,1148554809748152533),(1562,563003286043754525),(1563,12953534641),(1565,981902929958609095),(1573,65289669010057028514799751),(1575,69827377872990),(1576,9408974512256620175567),(1584,1067478469435760772),(1585,53331616145440),(1591,42374132388109497791028127430919815206),(1592,563017030878896181),(1597,436900846606229533),(1602,9335178535360133865692),(1604,1153060609606852828),(1608,1026935627428962436),(1611,85768417058849),(1616,53332488675408),(1619,53332153073729),(1630,563003285842878496),(1636,9003002018649834406021),(1637,9187469459386929922181),(1639,3837377684772436910085),(1641,9445746397716005183689),(1649,10469515297),(1652,70126220946839223790018693),(1655,9076770979996205965462),(1657,1148554810553467081),(1660,9002984002601856114836),(1661,9408960992110882447510),(1662,1153061707239252158),(1666,9076798002144061571207),(1667,53330676531248),(1677,114905475432540),(1679,9445881507353758081184),(1689,562985691106394148),(1697,9445881511201579065520),(1705,1148557008301646017),(1706,1067409743313969188),(1709,968378385436033174),(1710,140204712960220),(1715,69823350874141),(1717,8781713156154913759408),(1721,586853704731496090487578239174),(1733,563003285440069692),(1735,563017029805056045),(1736,53332622778385),(1742,68723839320093),(1743,3837377684775725768740),(1747,1148544913942175945),(1751,140204712976574),(1755,572025879535558743),(1764,1153058409375604949),(1773,563017030140862524),(1777,139101979811997),(1778,544996034964398118),(1790,9408979022453182972082),(1792,139103322218702),(1794,1013427027637182621),(1795,463918595878494230),(1798,563017029335531597),(1803,1148557009912447198),(1806,1139534415213011140),(1810,1022438075987951764),(1811,53332622811168),(1814,136903760986196),(1816,69825498456124),(1817,3837386691974174941191),(1825,247606143699950350403966746630),(1831,122060287959187),(1835,454892702778335252),(1845,563003286044188737),(1847,3726625148993387438100),(1855,69827377856604),(1856,589329282504707858800415850583),(1858,69823350931504),(1867,1842007985816510510),(1868,8117414157133615939717),(1869,31131795439656287464644612),(1879,69827377856572),(1883,4058752127208505663561),(1885,463922444504735795),(1886,454896551270432809),(1888,454910297112125460),(1890,68723436593188),(1891,572024229798355023),(1892,563005484866117705),(1893,572013783632502857),(1894,14905261978522338271264),(1901,68726724976693),(1905,1819524072808636460),(1907,139104127500494),(1913,554003234286264358),(1916,240187571441019951737509085201),(1918,436895897461628957),(1931,572025877991931983),(1938,1010190507854859483463891394592),(1944,68726725025851),(1958,3726535066004918345748),(1964,1581108),(1965,468400752277233669),(1968,292763115857453076),(1980,1148522370530853014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749552 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x275c63d857f15e5 0x1054213821507ce 0x35744238b07081e 0xb24313873b0f1a) (w 0x23ca10ac0af0e26 0x215c10a89130c5e 0xb24313869d119e 0x1c7428583250456)) (q (w 0xb265f38746842b 0x230a10ac2151121 0x854446432588ca 0x7bc19c4215912a) (w 0xce6377840e83df 0xca41db825b110d 0x4ec44e84750cf2 0x96e194825a876f))) (q (q (w 0x105622d83b70429 0x2c1c33c8e010ed1 0xb5c4df44278f2e 0x109c34d840f03ee) (w 0x11d40448b0700a2 0x10741448b2285af 0x6e43ab8c71112e 0x15b4043872b07ce)) (q (w 0x1e0c20584830cf6 0x18c443804f07ee 0x1c4c2d382f30f2e 0x105444c813b17be) (w 0xaac09d41b9842a 0xcc44982150372 0x350a0dcc22b042a 0x5d4212840f08f2)))) (q (q (q (w 0x22420bac797042e 0x6e6341888d0372 0x2272018c0311139 0x221c22182158772) (w 0x22544468efd008e 0xaae5838e008513 0xc5c5ef877b110d 0x334c1558093113a)) (q (w 0x22721fbc5a70f2e 0x169c3cb8cd30556 0x6e41fb82888817 0x1444942899122) (w 0x2274585884687ef 0x105648888ab0d3a 0x215c07685410551 0xaa60b68efd082a))) (q (q (w 0xbcc42b86b71139 0x24c154441585c2 0x2492154c629082a 0x29449782070d3a) (w 0x24c1fb88950552 0x224a052c2890372 0xa2405282a98066 0x282c5bb8ca0814b)) (q (w 0x824159893b0032 0x150424983cd02fa 0x238c4728629113a 0x23a41cb843d0b6e) (w 0xa240dc871d014a 0x9e406a40a59122 0x29411540d5881e 0xff42ae8848814b))))) (q (q (q (q (w 0x122c03682d102f2 0xe2420741b989ea 0x334c27a856d0aba 0x2272104c5a70f2e) (w 0x292144c88717be 0x9b447640a58d06 0x3572159c8df11ce 0x6ec1aa42d181ee)) (q (w 0x1141514389814a 0x1e340fa840f0852 0x1c4444e873b160e 0x11605282390d26) (w 0x180420184e11ab5 0x6ec03186230c3e 0x8e43498711008a 0x70c4c44045814a))) (q (q (w 0x1a4c388878d1086 0x29453f83548387 0xe5e0fa840e8547 0x23b45cc8b07079e) (w 0x18d413686930ede 0x237c47282a311ce 0x1aaa022c0a5008a 0x29402286930376)) (q (w 0xd2440e81e0808b 0x8ec36086bb08fa 0x18d41ef855710fa 0xb442bf891106e6) (w 0x23cc3c68daf13fe 0x1c4442b889d121e 0x78605282390d26 0x12151c2390d39)))) (q (q (q (w 0x224c44788970c6a 0x7860f080a50546 0x141c486351235 0x1140f088f5121e) (w 0x6ec11a81c2808b 0x786052889d0472 0x22541518207112d 0x2234052804503c2)) (q (w 0xfc41b28808808b 0x1e5c2d38ad10dca 0x83c21641e183b2 0x1b943bf813f15fa) (w 0x1a4c38881bb0c3e 0x29402287970472 0x1cac2bf8af6808b 0x22742a087530b7e))) (q (q (w 0x1aec41b84630cc6 0x1a4c11c889511fe 0x11405281430f32 0x4fc3cd81e2827f) (w 0xe5a022c0a5008a 0x296583878d0786 0x11644880450455 0x4fe1ad8a1f06b1)) (q (w 0x21c20a1c1b10749 0x1cc46ed41e3909e 0x2d243fe420f85d6 0xcea151c8630f6a) (w 0x318c417434992da 0xdfa167cb35059e 0x9cc25d8e570a7e 0xc06f849710c6)))))) (q (q (q (q (q (w 0x39c00a8a548007 0x2eac44e43658312 0x2dbc322888686ff 0x224c10a8895113a) (w 0x221a1c4c8570652 0x1ec4207888d1bc6 0x2dbc583857f0b56 0x225444e88571126)) (q (w 0xf3e1dc88ae872f 0x297c73582611205 0x5b41ae82f71002 0x103a1f8c32b065e) (w 0xfc41c443d587aa 0x29041b543f1912a 0x2f9a1fbcae50422 0x106c0c28bd7064a))) (q (q (w 0x362c5f7875b0366 0x64a1fec5410f96 0x2f5c24a8325074a 0xa2c0398bcb097a) (w 0x7bc11381d10312 0x218c1fe82fd05d6 0xbf40f743a58a82 0x285c4ae8ec5044e)) (q (w 0x7be2a083a50316 0x15c44738da711bd 0x18ec31b8899044f 0x7bc1d2c6270c62) (w 0xfc404c80450ede 0x53407641ef8712 0x7bc449858b127e 0xf0c2ff40ed912a)))) (q (q (q (w 0x1c4c3c68b6f160e 0x7be20d87d2829b 0xc0e2a083031b15 0xe262a08bd100e5) (w 0x5600a8f5b0979 0x15040398bd70979 0x1d542a587d280e7 0x11d444e43f18eae)) (q (w 0x105622d80ed0652 0xe8c2bb836d16f5 0x2264447888701ae 0x14c466980bf112e) (w 0xfc43a98c7105f2 0x1044195832f0fa6 0xd741938756817f 0x105405f804481af))) (q (q (w 0x1a4c39586e515e6 0x1e0c3a0840f0f0a 0x13c3cb85a70e26 0x223a05fc0ed0652) (w 0x1d4466988990c56 0x2cb443043278a62 0x17646f289a5092e 0xb9c1938899002a)) (q (w 0x103c05f848301ae 0x1cac3a086870d26 0x1c4c2d387830f0a 0x3b402780450f2e) (w 0x3b200ac4150652 0x8ca00ac0150552 0x1a4c10886d90c92 0x42205fc4890f2e))))) (q (q (q (q (w 0x23b400e8263079a 0x35e3cb80450e3a 0x22347ac83c51849 0x1e0c3a0840f0f2e) (w 0x1e5c38985a7009e 0x224c194810988ea 0x5607680150066 0x1b54372874107a9)) (q (w 0x7843c18bd51592 0x1e5c02287130b4e 0x23ca119c627009e 0x18ec1198387017e) (w 0x2bca119c0450c62 0xc9e3cb87130b4e 0x8cc00a81f91126 0x5619480ed0066))) (q (q (w 0x82076cd071129 0x5407643d585e6 0x10644d0861281db 0x12e425e86c70d96) (w 0x7440ea8c6f0516 0xd9410789a5072a 0x26420ac54110c6 0x2be220dc713008a)) (q (w 0x1d4c31f83550cc6 0x15043a480450566 0x1b543958ba10132 0x23a43498bc30806) (w 0x3b41cb88e50836 0x11420a88988567 0xacc44a809916d2 0xace07683970e26)))) (q (q (q (w 0xa2c25e83d700e5 0xe540e881d507fa 0x218c1b2820f134a 0x3b444640738a82) (w 0x114039889883a3 0xfdc2bf85410b7e 0x1e642bf85c302c2 0x74444a80990a82)) (q (w 0x1ce07683970566 0x22320e8c34111d9 0x1cc076820f8682 0xd6c1ea835680e7) (w 0xd5602d81928567 0x224a1b2c0a51139 0xe5a039c00500e6 0xbf40d94397841e))) (q (q (w 0x1140c283970a82 0x1cc07688950132 0x2d0c09a833880e7 0x4d62d387130f2e) (w 0xd6a19cc3b700e5 0x116c00a83390042 0xede17983568673 0x169c389879707e5)) (q (w 0x1e14349889887ab 0xce21ebc5a70f2e 0x35a00ac0150566 0x2dbc19387850d26) (w 0x223206bc5a70f2e 0x74406b42b39aa6 0x42444940d78566 0x1ce0398015000a))))))) (q (q (q (q (q (q (w 0x1cc1a080151119 0x369c16888fc802b 0x2e8436b81c280e7 0x189c039886f1252) (w 0x1ce02286370c76 0x1120e8c5191139 0x278402242b3874a 0x239446888e685a3)) (q (w 0x11431b86270ae2 0xb4415988930926 0xc9e2b88bb08567 0x3b600a80ed0565) (w 0x3c0bf806910e9 0x347c00e83bd1c9e 0x2b242d3820909ea 0x18ec318838717aa))) (q (q (w 0x3b400a8797008a 0x23cc24485b08673 0x189c19c869303c2 0x8cc3cb80450c76) (w 0x5607680150066 0x3b65b785471ab9 0x3b210ac2151169 0xb3c09f40ed82da)) (q (w 0x3b444e413f808a 0x2dd40f740ed912a 0xbcc2a080e31b16 0x7341d183da81c7) (w 0xafc762841f17ce 0x2fbc1268f3116ea 0x1b1471941ef85e6 0x7bc3fe83f103c6)))) (q (q (q (w 0xbcc3e5824d048e 0x1784071889483c7 0x852071c24d048e 0x5b41ac82e1108e) (w 0x22540768efd0652 0x38e022801501c6 0x3b62c78bb302bd 0x536071814d1139)) (q (w 0x5344da876b1139 0x119458840e381c6 0xd4c52f85c708e2 0x200c41f88590606) (w 0x15045ba88010f72 0x91c1268895029b 0x5402282530bc2 0x1640e940e381c6))) (q (q (w 0xa2c4278899134a 0x21641c4830301ce 0x218c3fe87b916ba 0x1145a4801516e2) (w 0x3bcc44c40598a82 0x74a0afc5410eae 0x383425b828b1342 0x3bcc30a86cb1796)) (q (w 0x87c2a088630c22 0x2f3447441ef844a 0xb840f788831162 0x87c112824902be) (w 0x2f7c00a824500b2 0x7bc1fe415f808a 0x57c1a0805911d2 0x26402cc015008a))))) (q (q (q (q (w 0x225407183970bc2 0x57e1e7892881c7 0x1b341388379166d 0x7be0c58ebd10aa) (w 0x4540768f25105d 0x4fc00187dd166a 0xd3477e816d0007 0x3a5c412815d05c6)) (q (w 0x54022824703de 0x352076cefd02be 0x1e3458386ff0786 0x1c4c44a80ed113a) (w 0x11c206ac0e30bbe 0x3a45f9883f02da 0x5345ba82071282 0x93412382530a82))) (q (q (w 0x3a625a829281c7 0x11406a80e31129 0xaf436840d5802a 0x1d3414388990bb2) (w 0x62c58f81b3147a 0x2642a0804500b2 0x16606a8397112a 0x3bf463d857f0eb1)) (q (w 0x1402c889281ab 0x1a6c186405985a2 0x2963898847014a 0x2dc412982470299) (w 0x1bec0e140ed8a82 0x16431f889d022b 0x121c1028880827f 0x19dc60986bf05b6)))) (q (q (q (w 0x1e3458381f5081e 0x1a4c00a8245008a 0xd4c1a68002829b 0x5744118e9705c6) (w 0x3bf40a6892903de 0x91c09f805904a6 0x1c441b28015008a 0x23ca001c0590d26)) (q (w 0xfa4102812104aa 0x24444da878d01aa 0xdfc44e81d110fa 0x114129813f0006) (w 0x1a4c3018015048a 0xe5c44a800500b2 0x1d044b7840e8007 0x118c00d40d58daa))) (q (q (w 0x15fc2d585bf081e 0x103c33a8d6a8037 0x2f0c3a08a2f01aa 0x18fc273801b1292) (w 0x91402c86930a82 0x16141aa401b802a 0x118c2df83dd07b2 0x89c33a86bd064a)) (q (w 0x914431801b136a 0x38c44985410d26 0x1402280150006 0x204c1cf863f0bc2) (w 0x178431f832700b2 0x5400180e300b2 0x1eac1fe401b808a 0xd045b4857f0b86)))))) (q (q (q (q (q (w 0x3562a088e70f32 0x1e6435d8649111d 0x62c58f8663111a 0x1a4c12280d504da) (w 0xc071854100b2 0x26400d8045002a 0xc00a804501c6 0x257407488548007)) (q (w 0x225200dc2f30316 0x7340e240038006 0xdcc4b58ec90d1a 0x244206ac941048e) (w 0x189c039889d022a 0x215c039c0450c6e 0x3b202cc00300b2 0x11400a80030c6e))) (q (q (w 0x225400182b300b2 0x1666ae889c8007 0x14c4155877b0505 0x91438e826700b2) (w 0x4ec00a80450f2e 0x166001840b0006 0x24a40af825b08e9 0x227202cc00300b2)) (q (w 0x169c02c80e38eb2 0x2244d440598006 0xc02c869303c2 0x2444051889c80b3) (w 0x166001803300b2 0x24bc1048ba911f9 0xb8417882d7116a 0x114071824703de)))) (q (q (q (w 0xc2d38059002a 0x10b4025840e80b3 0x1e1437186e5136a 0x16434981d915a2) (w 0xc3cb82450b4e 0x224a025c45b002a 0x166001803301ae 0xe1c49282ab1ab9)) (q (w 0x18c431b8073125e 0xcc02280590096 0x1dec2bb404b8006 0x21ec13388a700b3) (w 0x5412280450e3a 0x1ce00185a70f2e 0x78c44180591161 0x91438e826700e6))) (q (q (w 0x169c00a82530f2e 0x12c5ef80450006 0x1ce33a830080b3 0x4ec02c8209115e) (w 0x1e5c00a824517be 0x21da02cc0030096 0x22618d821b0102 0xbb417c872b07e1)) (q (w 0x18c44387830a9e 0x1c4c12682470112 0x4ec33a85a706a2 0x1e5c025825300b2) (w 0x1140018015048a 0x18744434059912e 0x354298854f10ee 0xc025801504a6))))) (q (q (q (q (w 0x1a45fc4089808a 0x21dc727800f00fe 0x122427a83bd05a6 0x7c4044888f0412) (w 0x1d243cb82450276 0x5402282530096 0x16400185a70e26 0x1e14031804a80b3)) (q (w 0xc3cb85a70d26 0x1cc09d404b80b2 0x18dc0f088f9124a 0x12c31386310c76) (w 0x1e5c00a8245008a 0x5600182a90006 0x54449820f0211 0xcea001c0030066))) (q (q (w 0x62c0a240158656 0xe0018890808b 0x2e32025c8230639 0x1c4c5b68b070446) (w 0x1a617c80ee80b3 0x1b5439589db1991 0x227403182f31696 0x1a2039c003093e)) (q (w 0xe44342406982e2 0x28e21c840e8113 0x45c4c189b11875 0x3564a184f1061e) (w 0x1f5c13e89d517b9 0x177c4c187e301aa 0x243d98d0509c6 0x38e07a8b5a81af)))) (q (q (q (w 0x3a600180591139 0xd741ac82210029 0x25b400ac2f30226 0x3b60748047111e) (w 0x3be0f58be71db5 0x3b644a80ed12f5 0x118c2e38549110d 0x12340b1889d112a)) (q (w 0x3541c5806b07fe 0x34142718e4f001e 0x1c4c076809309e2 0x8ac0018059093e) (w 0x3d611c81e081db 0x234c03f80670161 0xd0416183e702fe 0x67c3518345136a))) (q (q (w 0x11643cb83930152 0x1c4c30683d1117a 0x3d41f68b130ad2 0x19e2778025093e) (w 0x7941cd80290161 0x2a340bf817507a6 0x1543a187e30586 0x2c4c3bf856900ce)) (q (w 0x116445e84090d32 0x3d41f680f30152 0x13bc1e8860d033e 0x1c4c0768797004a) (w 0xd82014c003093e 0x25b411740558e02 0x318c1308bbb06ba 0x3a444682f3008e)))))))) (q (q (q (q (q (q (q (w 0x2652033c88f0052 0x20440e78ec50492 0x21dc0c18c6304c2 0x2c6416f816113fa) (w 0x221c18a808706d6 0x7e43cc8899139a 0x2b2433d841104c6 0x1d0434c840f111e)) (q (w 0x10845b487850e56 0x19c3cc8c0f0682 0x19e014871301d2 0x223403fc069110d) (w 0x2a618f8896810f 0xb8453840b1911a 0xac29889e7080a 0x33240118c3b01b2))) (q (q (w 0x108436a87410996 0x2c43cc8c0f0682 0x393c007838b113a 0x250c0048d0509c6) (w 0x127c389806709e2 0x225400180590052 0x13c45b280d68047 0xae382849f0e26)) (q (w 0xd741ad832f0611 0x318c203882f17e6 0x1664b682611776 0x8c014888d0042) (w 0x223c0118f5901d2 0xc07487490056 0x2232011c8950046 0xfb41e4845700e6)))) (q (q (q (w 0x183401283d70c06 0x41c00789230e26 0x13bc24f83d10d46 0xa600180630046) (w 0x1c143f18cf907a9 0x127c1e880630052 0x2274001802309de 0x8e01180031246)) (q (w 0x16ac2078b6d0005 0xaba014c0230b5a 0xa444e402b95fe 0x189c14a83b08053) (w 0x2234023801480cf 0x16ac20784110b4e 0x5601480230b5a 0x5401185a71129))) (q (q (w 0x29a00ac22b0d06 0x21dc44386dd0622 0x22341798ecc80e7 0x1ffc417885909be) (w 0x16b42d5840f0822 0x170c29a85c508ca 0xa4011857f002a 0x7c04480d0814f)) (q (w 0x2cc021809700e2 0x2d40bb8083003f 0x29c443887704d6 0x30d4231846d0a62) (w 0x1c4c00185c50b86 0x16b42d5840f0afe 0xa400a83cd0046 0x10e023888c8053))))) (q (q (q (q (w 0x2d40418573003d 0x21dc443848704d6 0x5840218d9102ce 0x169c2bf87130052) (w 0x16ac2078015079a 0x7e00180230b5a 0x10ba014c0591119 0x3644015887702ee)) (q (w 0x152444386dd0622 0x127c01485c30a62 0x227400a83cd0afe 0x16ac2078b6d003e) (w 0x5600180230b5a 0x5ac0b380731119 0x7c00a8161008e 0x16ac20785a70006))) (q (q (w 0x169c44a80230b5a 0x2cf444740158046 0x7747bc401f913a 0x221c6ce83290232) (w 0x279c1fa84e101aa 0x13c41c184810782 0x7c447888d0126 0x16b42d5840f0006)) (q (w 0xa634180150046 0x13c400f80090151 0x16ac2078015111e 0x223400180230b5a) (w 0x2ac185402b8052 0x10ac17f88870ae6 0x7c0148009112e 0x54447838309e2)))) (q (q (q (w 0x8c2d685ab081e 0x305444c401f8006 0xac447801f0c62 0x16b42d5840f0052) (w 0x34a00fc0150046 0x1b743f189830f6e 0xe0c67c88cd1196 0x223c27887b3167a)) (q (w 0x127c389801f0e0a 0x16ac20785a70006 0x5600a80230b5a 0x22da00fc1bb0c45) (w 0x8e477890d1dfa 0x2c62014c015113d 0xa2015c7a50632 0x11e4bd80438d5e))) (q (q (w 0x1c6137808514b5 0x1822039c18b12d5 0x3b1c34483a30d8a 0x16c0d881d28107) (w 0x46c1008854810b 0x14cc2a083731cde 0x225c0f6888c8113 0x2243578097913a)) (q (w 0xaa044c5310a82 0x22744468877007a 0x1bc2df846d0057 0x22403986af0b22) (w 0x223c26880470052 0x392044c03900df 0x2f7c77e89371732 0x1abc2dc88b70046)))))) (q (q (q (q (q (w 0x8e023801500de 0xdb40c182e1075d 0x225c1d7888c814f 0xdb40c182e10512) (w 0x145c25e8a3d0f2a 0x1bc04480730046 0x29c46f4023808e 0x28f43ca88f711fa)) (q (w 0xf1c5ef8efd097a 0x8c45381990fd6 0x1112011c04700de 0x6245f388230702) (w 0x137c7628ebd10ba 0x7ac1388edb05d6 0x1be29a85450e5a 0x2652039c5011135))) (q (q (w 0xb8417789af0146 0x87417082e31072 0x3b9a044ce3117ea 0x2c1c26780c70b56) (w 0x29e12889f28147 0x2a620785df0191 0xd0c6778b3d089a 0x127c45488d901f6)) (q (w 0x225c4f881808157 0x140c1b68899142a 0x38b444880b1819e 0x14c426885411136) (w 0x194458240b380e6 0x140c2798ccb1452 0x28243ce849f13a6 0x22445840b58146)))) (q (q (q (w 0x1bcc29f85330a86 0x14c405189310f3a 0x24bc05a837b019e 0x33c05985b90a62) (w 0x28c48640899136 0x57c49540b59216 0x28a41b68651142a 0x48c52880b50a06)) (q (w 0x3646168890816b 0xbc2fb40c78a62 0xbe64486e5144e 0x3264858bcf0a05) (w 0x2244068c3850719 0x34e50484d11c5a 0x14c4064879d0f8d 0x18b4059889b018e))) (q (q (w 0x342063c08900e6 0x2412068ca0909e6 0x227450480d10ce6 0x22405a876f0b72) (w 0x14c403980b31136 0x332c05540b5818e 0x33c24f84f3185a 0x7da063c6f30e1a)) (q (w 0x1f94372873f0a9a 0x24145c986511912 0x3463ce8a09018e 0x2446c88a90685) (w 0x127c2798c2d1996 0x33c068890b1252 0x3561a580d18e1a 0x32429880c71121))))) (q (q (q (q (w 0x1cc05a853101aa 0x2d6044889b0166 0x1bcc3288671005d 0x2fd40f888970f3a) (w 0x227429886f30f3a 0x31e737888e805f 0x282406384b51429 0x2d401c802f113a)) (q (w 0x1cc059889b0112 0x225421a8896805f 0xbcc61680d913a2 0x1ea4211825c8073) (w 0x140401c88908113 0x62c0a54039913a 0xc14447889710ee 0x185c053840f0c4e))) (q (q (w 0x10d427b82f5026e 0x1c343ce8a09112a 0x2252053c02f0a62 0x1e4444f40b3805e) (w 0x120c02985d502c2 0xbd43d48089081e 0x29c44e84f70a62 0x1cfc0e540538166)) (q (w 0xdb464287e5086e 0x285433b848300a2 0x1bcc17a80d1081e 0x2a2044c34b026e) (w 0xd0c677844d0706 0x1bdc46c88a901f6 0x140c2798c2d1996 0x224438680cf093e)))) (q (q (q (w 0x1a9c0b7842c814f 0x1f94121873f03ee 0x19dc2418051190a 0x1bcc06782f5081e) (w 0x227409b879f0146 0x28e44a834b0a62 0x153c179843514f1 0x140444a85170146)) (q (w 0x14c0178531014e 0x1e8c09c819e805f 0x226a029cae9049e 0x2a8c450402f805e) (w 0x5042f4840e8147 0x1322053c7a30dde 0xbc50040a986be 0x2ce17e888a805f))) (q (q (w 0x1902017c02f1135 0x224205ac5a10b4a 0xbf43fe40c78fb2 0xdbc5f340c985d6) (w 0x12e425e8753092a 0x3562d68cfc81a3 0x13bc2b380b5014d 0x14c3d182d4814f)) (q (w 0x30ec0b240d78ade 0x13d43d181411716 0x8dc18b86a681cb 0x61c0ea40e9937a) (w 0x141c05a40ed835e 0x2c1c19e40f38b4a 0x3541528cfa81eb 0x2bac44a40d58f26))))))) (q (q (q (q (q (q (w 0x22207dc435113e 0x12b43a480530ace 0x226c2b480388113 0x34c0484039895a) (w 0x226c256889f11b6 0x236c44f83990b72 0x227443689588123 0x24444a80890072)) (q (w 0x227c06788990a02 0xe6017889b11b6 0x2261f08f4d110d 0x225c01c8ba91121) (w 0x3ec2808899111e 0x236c44d80cf005e 0x2463c981ac8073 0x1bd444385730161))) (q (q (w 0x30ac207889501b2 0x3d406a889d07da 0x1bdc61780af04a2 0x2be067849f09e6) (w 0xee417083e10f29 0x2c605788911726 0x1944058869d1139 0x225a058c0af1122)) (q (w 0x226428080b11752 0x2bc448888f019e 0x221c0bc88768163 0x22740c5829f0296) (w 0xb7444b862704a2 0x169c21a8091026a 0x2244058889509ee 0x236c01c888f015e)))) (q (q (q (w 0x227201cc89b005e 0xbc446889f09b6 0x226c01c82b71412 0xbcc4ae80728123) (w 0x1fdc446889d112e 0x196c27c82b70122 0x226c01780391412 0xfac3728b9c805f)) (q (w 0x2f2201cc61f0c02 0x209c3aa40919616 0x242057c72d12b2 0x2c64c980918aea) (w 0x187c37583e31c49 0x1a4c0dd812f046a 0x2c2069c0930e2a 0xbcc27440b1895a))) (q (q (w 0xa34435829081ab 0x1ac032800e81eb 0x18434c822280cb 0x2db438486f71c2e) (w 0x1ae603885480c3 0x226207dc5f11349 0x224a084c89b019e 0x236c084802f069e)) (q (w 0x4562dd83228213 0xf62084c109113d 0x19d423185fb06da 0x45e1d383e7032e) (w 0x1ec06ac0d51139 0x2f2203dc02f1126 0x170c16c853108a2 0x15fc75e826f1bfa))))) (q (q (q (q (w 0x2db40308c97108a 0x1bdc3c980b10e76 0x225c44d80cf0bbe 0xbc44980d500f6) (w 0x16042c3827680c3 0x236c030810880f7 0x225a030c89100e6 0x2272058c88f0012)) (q (w 0x18444d888f036e 0x3540c08a0081ab 0x33cc44740d59136 0x258c44d86f701aa) (w 0x3722030c89100c2 0x226c44a87a904a2 0x4263d485ae81ab 0xfec1708815112d))) (q (q (w 0x159c084871f0c4e 0x226c27e83cd0f52 0x225a084c895113a 0x1c3c39486510a0a) (w 0x223417984fd0dee 0x42444d87a9056e 0x356030889501aa 0x1ea406a80fd111d)) (q (w 0x224444d8061112a 0x1b3474d861280c3 0x2c8c1478f6106ea 0x18442b88db05e6) (w 0x18cc0178893074e 0x1cc44d80cf1132 0x3f62cd893881ab 0x37c07381270faa)))) (q (q (q (w 0x215c249854b01aa 0x2264017889300c2 0x18206ac89b019e 0x39e017889312aa) (w 0x22640c985951271 0x39c06f889b019e 0xbc4498493096e 0x49c07e806101aa)) (q (w 0x33c44c88930926 0x35601780611136 0x37e44781db1135 0x225c06f869d1129) (w 0xadc446888f0cb6 0x18442b889b01aa 0x215a06fc02f1126 0xadc44680df040e))) (q (q (w 0xbc44980611136 0x33c017806a81cf 0x18b40c5889b0cb6 0x22544b287a90912) (w 0xbcc06f807301ce 0x33c44c888f111a 0xbc449806110ae 0xbe44d80d5056e)) (q (w 0x1261fa80490795 0x8e01780231121 0x1861d38b911581 0x2d1419a81490599) (w 0x1ae39682eb04e2 0x2ac44ca822d15e1 0x77c765874f0576 0xbc1d083a70c5e)))))) (q (q (q (q (q (w 0x234c051820c80e7 0x93c2b38a590dfa 0xf343d180a700a6 0xb0a051c49f09de) (w 0x324464286c30e7e 0x159c52c80a718c2 0xd1c37e87a31c3a 0xb52067c627079a)) (q (w 0x3aba06ac7a301ee 0x75206fc2fd0cce 0x39e3968b4f032a 0x3de76d88271691) (w 0x2bc200fc039003d 0x3da01cc68b066e 0xbac5a280c30b3e 0x1eb40bd819e8187))) (q (q (w 0x160c5fd882e81ef 0xba07ec159165e 0x26dc2f640438086 0x3b041b986cb1646) (w 0x28c44880d5112e 0x1c5c1e687a31c02 0x6ec150802f002a 0x10c44a40a38472)) (q (w 0x28e1a580a30213 0xbc00a825f113d 0x464051889c8233 0x129c50c40a39132) (w 0x66c50e81f7001e 0x227440786fb0866 0x28411c80670232 0x25ec051829b0bba)))) (q (q (q (w 0x224c38b802f079a 0x157c3f040679132 0x1abc44a40a1847e 0x5444f8ae90147) (w 0x25ec03380d91126 0x26c2074119805e 0x19e40fb81bb0542 0x28445fa80510ed2)) (q (w 0x15bc44b837307be 0xf8444a80d50f46 0xf3408c8891008e 0x19c44c87170472) (w 0x2272033c02f1126 0x5444f806704be 0x19e017897b1126 0x46402380d51129))) (q (q (w 0x19c14d88931132 0x31c204dc02f079a 0x12ac198832d02b6 0x227439682f312b2) (w 0x25ec03386350136 0xbc4498015113e 0x227406780d48137 0xccc71884ab112a)) (q (w 0x19c14d809b05de 0x224c00a889f12f6 0x19e44c83cd005e 0x25ec0a88ae31139) (w 0x18c00f409b80ce 0x1a4c38882390376 0x54444e809b113e 0xbc44c806709a2))))) (q (q (q (q (w 0x13bc055401f879a 0x2ba4029856714b2 0x180c08480538dfa 0x19e38d889d003e) (w 0x26e40c829907c9 0x2e5c166814906b1 0xda43dd87fd1dc6 0x1b1c06083d90756)) (q (w 0x107c591821d0d9e 0xb84508860b0b6a 0x198c41887690406 0x18ac0c883731b3e) (w 0x35c2b788970bb2 0x22543d1809b110e 0x22740338891008e 0x224c00a889f079a))) (q (q (w 0xbc00f862f12f6 0x26542de8bae80cf 0x1cb47638535180a 0x359c061811c8157) (w 0x256420f84ad0666 0x227c3968c7105e6 0x80a060c02f002a 0x17641b98d9f1706)) (q (w 0x22445f78b5f0582 0x31c420f80ab0182 0xd8c39682f312b2 0x7c317897b00ce) (w 0xbc4498015113e 0x30e2ec83be80cf 0x1c6c30180530145 0x5444f897b003e)))) (q (q (q (w 0x1072067c893005e 0x35c44b818f06e6 0x22543d1809b110e 0xf340678891008e) (w 0x18bc4bd80671126 0xb12023c02f003e 0x25ec023889d0e5a 0x224c00a889f00ce)) (q (w 0x4c40574047805e 0x1cc41780ab1dc6 0x1d3c765895906c6 0x18bc00283a703be) (w 0x452033c2f3005e 0x2b047038a4d0076 0xbc3178005074e 0x35608a8eba819f))) (q (q (w 0x141d38a71051e 0x6ca06bc02f0c5e 0xe9c00b8e4301aa 0x2ec017862f000a) (w 0x300a00bc0cf01ae 0x1a6400b81a1006a 0x3641908529081e 0xbc31783a701ae)) (q (w 0xf6200bc0cf0e02 0xd62348545013e 0x18c4488017112d 0xd2c0438067113e) (w 0x1c742dc850900d2 0xbcc01a84d1079a 0xe9c00280b712f6 0xbc00f862f008e))))))))) (q (q (q (q (q (q (q (q (w 0x34cc02b828e802f 0x2b04367849b1746 0xd400b807b1272 0x19c17983a700d2) (w 0x18bc00280b712f6 0x5e00f8047005e 0x3adc20786871529 0x45c45d857f0b46)) (q (w 0x1e0201ac797042e 0x2b8434381ab181a 0x40401a88970bea 0x22543cb804f00c2) (w 0x19c44f8715002e 0x11c00280b700c6 0x25ec017801f0c5e 0x1cb439289ee802f))) (q (q (w 0x5c0b6811280af 0x7c3178005016e 0x19e017897b008e 0x3b2c039812b015d) (w 0xbc317800503be 0x1b1c56e406985e6 0x15fc01a8939112e 0x1e5c03188bb009e)) (q (w 0x19c44a8069113e 0x25ec00b81f90226 0x18bc0238005016e 0x28200bc02f003e) (w 0x177431f86711736 0x25200fc6fd09ce 0x2e9404580358a62 0x2154149836d01b2)))) (q (q (q (w 0x227c00f88970316 0x8c37e87a5002a 0xf3401780170c76 0x26441c78222803f) (w 0x1bf4273867108de 0x87407e82e8808f 0x18ec3e387e10252 0x227c07887a5005e)) (q (w 0x11c44b86fd002a 0x18ec011801f05c2 0x1e941e6802f002e 0x221c5c4802a808f) (w 0x22340188895008e 0x22740178015113e 0x11bc70081a2808f 0x18fc40786710df6))) (q (q (w 0x19e3d184e70bba 0x22442b38b4115d1 0x1e8c0338897040a 0x1a601780170c76) (w 0x11e44e80470212 0x313c1b6844517d1 0x29ec2c88213066e 0x1c044d580e3011e)) (q (w 0x1cb427385dd0c7e 0x29d444383cd0046 0x5c31d8899008e 0x1ce0178015113e) (w 0x16c3e880e70f71 0x9cc00c8acd01d6 0x3b14146829310aa 0x1ee017863b0316))))) (q (q (q (q (w 0xbc5a781950729 0x36445ae408b8e5a 0x1fe43f88591006e 0x225c0c58ec50116) (w 0x18ec00a889f00e6 0xbc44c8047002e 0xcb42a287d2806f 0x31c44ac81bf00f6)) (q (w 0x12b401b82f30c0a 0x18ec1e6802314ea 0x2264023872d002e 0xde0178015113e) (w 0x147c05480b51509 0x127c27780f70e02 0x2b4c26e83b480e7 0x103c0d58483078a))) (q (q (w 0x30dc4fe830703aa 0x2e6c1fc824504d6 0x2244144817b007a 0x139c2ee863f00e6) (w 0x5c31d83cd112e 0x11c3a48717005e 0xdc44a87ad1132 0x3dc2be850480e7)) (q (w 0x27203dc01709de 0x62c03d889106e6 0xbc00b863b00e6 0xdc44a8899008e) (w 0xdc12f888c806f 0x5444f8899008e 0x4b45414037805e 0x3c43f0821d011e)))) (q (q (q (w 0x1e943af88870dfa 0x20c1e680230ce2 0x224c00a889f006e 0x11e01780170c76) (w 0x1ebc134827301e9 0x1d7c42c8733110e 0xddc331866f16ae 0x176404286a906e2)) (q (w 0x11c44b818b142a 0x1e9444a80230106 0x5444f83cd0062 0xdc01780170c76) (w 0x1f02023c89d1126 0x257c3bb88770afe 0x1da439582e10666 0x19c437d856f190a))) (q (q (w 0x2ea404d8897110e 0x22543d180531122 0xdc38d86030086 0x5c0178015113e) (w 0x224c44e8047111a 0x18ec0378b48808f 0x3ec1ca4053805e 0x146c3e986cb093a)) (q (w 0x2d7441781331cfe 0x20046278417028e 0x29ec2c883491b22 0x5c04180530072) (w 0x227c023872d006e 0x1be0178893002a 0x9c419a810f0599 0xe44ac841f0fa6)))))) (q (q (q (q (q (w 0x1ec44382ff183e 0x12b4037889501ee 0x227c023872d006e 0x22340178893002a) (w 0x3140868e9880df 0x125c2988101001e 0xa8c15687450172 0x62414281ab134a)) (q (w 0x75c0ea827f109e 0x27f41228c370286 0x1ff41708b1906d6 0xf439683cd07e2) (w 0xdc31d8ba90e36 0xbc00a889f002e 0x14e42cf8be6807b 0x2d2476d8b450a96))) (q (q (w 0x5ec3d68039007a 0x8c6128ba9112a 0xf34446806f1122 0x5c31d8015113e) (w 0x1d244498037005e 0x2fbc2294039808e 0x2ac06088911752 0xd8c6388959083e)) (q (w 0xdc00b803905e6 0x5444f80470e5a 0xaa01bc02f1126 0xbec0eb888700be) (w 0x10c446801f03fa 0x224c31d8069112a 0x5c01b8185005e 0x59c10c401f913a)))) (q (q (q (w 0x38406d87b50b22 0xdc0c2808502aa 0x5c31d8015113e 0x25a015c893005e) (w 0x221c2ba875f1aaa 0x1e9444a80230056 0x224c1e6888d0062 0xdc0c2802f0c76)) (q (w 0x7c44c889d002e 0x9341778e84803f 0xbc4498015113e 0x7e00f8017006e) (w 0x1f540da8689189d 0x1ef433487f50596 0x9cc6c787550f76 0x1cb417e805b00ba))) (q (q (w 0x2cc12c855b03f6 0x227c01b81e9003e 0x5c31d8893002a 0x43fe401f805e) (w 0x1e1c2ce8337066a 0x18ec00f8005016e 0x1afa000c02f002e 0x141433187511a36)) (q (w 0x1c742dc85090416 0x2dc44884d1079a 0x5c31d801f000a 0x10b458d4023805e) (w 0x13c740840f0382 0x1ba43a08023112a 0x15fc36a86e50dce 0x2b943c28781112e))))) (q (q (q (q (w 0x1a4c13d87990682 0x7c26883cd0e22 0x16c02e87ee8047 0x7a412c81fb04e6) (w 0x227c39680010b92 0x1405b888d0046 0xbc00b863b003e 0x5c38e81c71132)) (q (w 0x14c4004001805e 0xbc31d80050f7e 0x17c07689948047 0x18ec3a7845501de) (w 0x3b141d9402b805e 0x20bc011802b0316 0x1476581df0e9e 0x8e1d3802f0c76))) (q (q (w 0x1f4c18e88d71671 0x20941d3802f000a 0x1f6c025402b9006 0x208426f8be710ba) (w 0x145a48edb0076 0xde1d3802f0c76 0x1a1c36587390f09 0xe61d38ad50c26)) (q (w 0x303421081530f01 0x40401c81ab0e2a 0x7c3cc834100c2 0x401780170c76) (w 0x15c02f8454807b 0x1d3c01180c304b2 0x18ec0028ecb03be 0xd5a011c3a7005e)))) (q (q (q (w 0x104a021c247045a 0xec43487570d22 0xdc01588030802 0x8c1d3802f0c76) (w 0x3af41bb8e9a8057 0xae0158a1515c2 0xac2ad86cf029d 0xf444682f30086)) (q (w 0x41d38023113e 0x18ec00f8005016e 0x34a000c02f002e 0x20d40de89ab02ae) (w 0xc48640178376 0x161c3ed85c4803f 0x1242d18ac48047 0x2adc628851e8057))) (q (q (w 0x11201bc0930012 0x18dc163895d083e 0x11201dc2f3005e 0x18dc0c5895d171e) (w 0x31c4ac403d805e 0xac455580648087 0x24c27a88990776 0x2ac2022c001111e)) (q (w 0x2bc42a5853900d6 0x18a41df89591602 0x9444880450bb2 0x227c000888f0666) (w 0x1d2022c02f002a 0x24c03681b906ce 0x18f443b404789ea 0xccc0228897008e))))))) (q (q (q (q (q (q (w 0x444780250086 0x1160178015113e 0x1eb40bd80bd0769 0x10c022888d008f) (w 0x940178015113e 0x4447848909ea 0x223402388868087 0x122402182f305fe)) (q (w 0x10e000888f09ea 0x225401780150301 0x10e449897b0086 0x5444f8e851119) (w 0x1442074045805e 0x5042b78a110bd2 0xbc402240478f46 0x9141208047110e))) (q (q (w 0xc427a80e5111a 0x2274000888f0126 0x116020888c8063 0x227402280310211) (w 0x224c00a80010086 0x2b9c4324031805e 0x13ec0498065156a 0x1b40d481e68087)) (q (w 0x338c09e88770102 0x1e9c066816102d2 0xccc17983590a3e 0xa044468835055a) (w 0x7438c81bb00c6 0x24021800b001a 0x44478895004e 0x23444e802f09a2)))) (q (q (q (w 0x223c049807d0062 0x5fa005c0310002 0x103c056823b1362 0x1b6427d804318a2) (w 0x24c0ec8797088e 0x5c043400d8012 0x3444a889d0d06 0x4447808d0006)) (q (w 0x2c44f8031005e 0x400e87668017 0x22540178033016e 0xdc628802a801b) (w 0x1c004800d113e 0x2254013848909f6 0x24c01884d1005e 0x1e0058001111e))) (q (q (w 0x25ec17980ab12b1 0x1cb453087bf082e 0x2c411e80b70bb2 0x2c44c8001095a) (w 0x1c0188589005e 0x1424983a8801b 0x34448401790ae 0x2c44c8589002e)) (q (w 0x360178031000e 0xd745dd85450495 0x2a1c653802304c2 0x444682f302da) (w 0x2c44c823d000e 0x227c00184ad016e 0x1a0c018802f001a 0x2e42b80b6800f))))) (q (q (q (q (w 0x3601786370035 0x107c29c859f03e5 0x3abc4ac893d076e 0x1c179800d0666) (w 0x444780251122 0x360178015113e 0x2241f7826510ed 0x223c27a8025000e)) (q (w 0xbc00a889f0002 0x1fb432980e8802f 0x1e8c00b889700ce 0x1224446800d113a) (w 0x1c000888f003a 0x3644a802f002a 0x2234702857d0855 0x1c0588637063e))) (q (q (w 0x9c27d88930016 0x4447802f001a 0x170412b400d912a 0x20145f481c90c36) (w 0x22c3fc87f10f72 0x313c0c58ec501be 0x1c31b800d0b22 0x41c0384017805e)) (q (w 0x74c0078e570356 0xdf452180110032 0x1d442c88017142a 0x10ac1058bff0cca) (w 0x12b4278849f063e 0x20940068001111e 0x62c762808b1006 0x1c44b863701be)))) (q (q (q (w 0xad40178015113e 0xbc00a889f001a 0x1abc44640119126 0x6e00080410033) (w 0x3444e8015113e 0x464498011005e 0x223c00880090569 0x5444f800d0002)) (q (w 0x32004c02f1126 0x224c00a889f0036 0x26004889d005e 0x2ef400b86cb04e9) (w 0xf417e818b03fe 0x431b80050076 0x340038589082e 0xbc004800b0e5a))) (q (q (w 0xa9c0b589de8023 0x207c008811f0266 0x1dbc3df8db70192 0xec0c58ec509a2) (w 0x18dc002803d05fa 0x2c0008007001a 0x214a008c02f0012 0x1d4414e8467148a)) (q (w 0x11ac13085c30b8a 0x2c6443b858b02d6 0x18c008889f0f32 0xec44682e10316) (w 0x1401e82ff110e 0x4003800d0c6e 0x4601780090016 0x18c478b8e0d007d)))))) (q (q (q (q (q (w 0x1424985890e5a 0xc448889f02fa 0x2400580110162 0x3401780070002) (w 0x1637e80908003 0x2642003c0010455 0x1e9418981a7006a 0x5444f86af111a)) (q (w 0x47ac40098002 0x26004889c801b 0x227400480a71129 0x3e402a40098572) (w 0x26004889a8023 0x2400bc00113b9 0x4600080108013 0x13bc54289ed01e5))) (q (q (w 0x6600c88948037 0x224c00a8f59113e 0x2d3400d40158002 0x5427780110e36) (w 0x5b402c40119126 0x2dfc65e82c8802b 0x8421c896d08ba 0xc84294888d081e)) (q (w 0x1c0c2f08f590dba 0x22641d3863b0012 0x4206802d000e 0x221c2a482288037) (w 0x10341e685090036 0x2400884d1112a 0x1d3c5d789948037 0xe9c5bf81df1d96)))) (q (q (q (w 0x6ac3cb8038803b 0x117400e889f1ef2 0x18c31d82790042 0x226404c80238002) (w 0x227a013c001005a 0xf6c00e89fd0c3a 0x1334010836d08ba 0x3d6436e8569111a)) (q (w 0x41d3863b079a 0x1d5c2a88454803b 0x18ec44682f913d2 0x126400e8f59110e) (w 0x24742bf84490922 0x4045608e071532 0x18ec44c83a7004e 0xb400d85b9081a))) (q (q (w 0x2425687030bc2 0x226c0008011000e 0xa5a004c00113ba 0x437f40118002) (w 0x7600087048037 0x1fa2013c00104f1 0x4347402b8002 0xc600088c4805f)) (q (w 0x4a016c0010059 0x403b40138002 0x860008020806b 0xb02000c0010149) (w 0x2c441848eaf17de 0xb9c17b833e806f 0xe6302893d15e2 0x4a007cb3f001d))))) (q (q (q (q (w 0x10645bb80d1092e 0x1a2401b854b1c1a 0x1cb4578893d0e46 0x1254088851a8027) (w 0xde39985970a76 0x227a00fc01f1211 0xf644d803b8006 0xea01fc0091121)) (q (w 0x24d201dc0a30012 0x28c01d89330002 0xee39580fe8003 0xb8443b8acb091e) (w 0x27e45808a4b048a 0x19c43d180210666 0x6000889d000e 0x4020c0090079))) (q (q (w 0x1c01689e08003 0x1e40d2800e8087 0x914208888f10ee 0x27e408e80131496) (w 0xbe444388990666 0x1cb42f0845d07e2 0xfc0168125175e 0x1c05180430042)) (q (w 0x5c44d80010082 0x215c357801e8003 0x444a88930012 0xf4000839c801f) (w 0x2600b8009001e 0x224c01f80331135 0x600b80090002 0x4004c00d1119)))) (q (q (q (w 0x3e00680188003 0x93a009c00b1135 0x372008cae90022 0x33a46b98817169a) (w 0x13d424483bb0c92 0x225a00cc0010f46 0x3674443402d8002 0x227400888928067)) (q (w 0xbc19980328023 0x3c0088893001e 0x6c01d87648023 0x226200dc00f0f46) (w 0x32c4dc888f0032 0x17a44ca853106f2 0x22440a0840f0872 0x4c450d40198f46))) (q (q (w 0x223c1b980cb0bda 0x6c331801909ea 0x144443803705ca 0x9341708035091e) (w 0x27e45808877048a 0x224400783331496 0x1c31b8021024a 0x44016889d1126)) (q (w 0xe40268994801f 0x24f45a784490b2e 0x2ebc19989f915e2 0x84016872d15ba) (w 0x5c44d400f801e 0x3e004800f0023 0x2e0078ae30016 0x2f640c68ccf03a5)))))))) (q (q (q (q (w 0x22007c8010f76 0x2e00b889b0016 0x6600580291125 0x226a00dc00b113d) (w 0x98477c40298032 0xb9c0b9846b194e 0x2d8a016c0070cb2 0xb465382611c4e)) (q (w 0xcbc118402d8b16 0xab400781ab048e 0x40408281030d96 0x10fc21d84d909a6) (w 0x329c01689670882 0x1c013858b1776 0x18c446802108ba 0x225c009800d0c6e))) (q (q (w 0x1c5444a80291136 0x5c00080070036 0xe0c625810a801b 0x6ac1cf840f1ef2) (w 0x17646f2860f0b46 0x226434380310b96 0x13c05f84310a3e 0x4c31b802700c6)) (q (w 0x1e5c67988931136 0x225c01284fb0912 0x3400e801b111e 0x364488001000e) (w 0x2272007c017003d 0x1c44a8005002a 0x6403f80b6800b 0x340088895000a)))) (q (q (q (w 0x2c00780090036 0x40424d83ac800b 0x8c2f8819d134a 0x18e42ec83a715c2) (w 0x6444b802108ba 0x2e000800b000e 0x9140b789fd03a9 0x6ac0e081f7085a)) (q (w 0x1b943a1857f1d02 0x7641088785081e 0x13c3cb80270d26 0x2eec005400f800e) (w 0x18e400c800f1132 0x227444b889b00c6 0x6c448802b002e 0x1400683cd0042))) (w 0x12b40048001000e 0x6c001889a8003 0x170002 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h44 h58 h59 h64 h76 h91 h92 h120 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749552 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3524,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1081 21),(R u37 Z1873 37),Z2593⟩,⟨⟨Z287,Z3910,Z287,Z287⟩,(R u121 (R u91 Z1277 91) 121),(R u120 Z2049 120),Z2798⟩,⟨⟨Z512,Z4114,Z512,Z512⟩,Z1520,Z2266,(R u121 Z2980 121)⟩,⟨(R (R Z825 u76 76) u79 79),(R Z1737 u33 33),Z2383,Z3259⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3637,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1131 21),(R u37 Z1914 37),Z2644⟩,⟨⟨Z372,Z3943,Z372,Z372⟩,(R u92 (R u91 Z1369 91) 92),(R u121 Z2096 121),Z2850⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4139,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1546,(R u101 Z2310 101),(R u92 Z3088 92)⟩,⟨Z929,Z1770,Z2409,Z3303⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3696,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1171 85),(R u37 Z1962 37),Z2675⟩,⟨⟨(R u1 Z415 1),Z4024,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1449 21),Z2147,(R u120 Z2910 120)⟩,⟨Z721,(R u91 Z1586 91),Z2341,(R u121 Z3143 121)⟩,⟨(R u91 Z980 91),Z1808,(R (R Z2457 u44 44) u176 176),Z3351⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3820,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u120 Z1221 120),Z2009,Z2697⟩,⟨⟨Z476,Z4068,Z476,Z476⟩,Z1500,Z2214,(R u121 Z2937 121)⟩,⟨Z777,(R u92 Z1643 92),Z2362,Z3204⟩,⟨(R u92 Z1029 92),Z1845,Z2541,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3547,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1103 85),(R u101 Z1889 101),Z2606⟩,⟨⟨(R Z296 u69 69),(R (R Z3922 u12 12) u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1296,(R u120 Z2054 120),Z2823⟩,⟨⟨(R u91 Z558 91),Z4121,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1530,(R Z2274 u76 76),(R u121 Z3026 121)⟩,⟨Z897,Z1752,Z2388,Z3263⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1141 21),(R u101 Z1934 101),Z2649⟩,⟨⟨(R Z379 u136 136),Z3950,(R Z379 u136 136),(R Z379 u136 136)⟩,(R u92 (R u91 Z1375 91) 92),(R u121 Z2109 121),(R u120 Z2886 120)⟩,⟨⟨Z683,Z4146,Z683,Z683⟩,Z1553,(R u101 Z2317 101),Z3099⟩,⟨(R Z934 u81 81),Z1774,Z2416,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3747,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1188,(R u37 Z1972 37),(R u120 Z2679 120)⟩,⟨⟨(R u65 Z440 65),Z4031,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1464 21),Z2166,(R u57 Z2925 57)⟩,⟨(R u15 Z728 15),(R Z1603 u79 79),Z2345,Z3158⟩,⟨Z990,(R Z1815 u97 97),Z2466,Z3375⟩⟩,⟨⟨⟨Z180,Z3825,Z180,Z180⟩,(R u120 Z1227 120),Z2022,Z2773⟩,⟨⟨(R Z480 u12 12),Z4072,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1506,Z2220,(R u121 Z2941 121)⟩,⟨(R u15 Z785 15),(R u92 Z1650 92),Z2368,Z3208⟩,⟨(R u21 Z1044 21),Z1849,Z2553,Z3493⟩⟩⟩,⟨⟨⟨⟨Z35,Z3601,Z35,Z35⟩,(R u85 Z1108 85),Z1905,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R Z323 u5 5),(R (R Z3929 u12 12) u76 76),(R Z323 u5 5),(R Z323 u5 5)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2064,(R (R Z2830 u53 53) u56 56)⟩,⟨⟨(R u15 Z622 15),Z4125,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1538,(R u37 Z2284 37),(R u121 Z3036 121)⟩,⟨Z903,Z1756,(R u15 Z2392 15),Z3294⟩⟩,⟨⟨⟨Z87,Z3663,Z87,Z87⟩,(R Z1154 u151 151),(R u101 Z1939 101),Z2656⟩,⟨⟨Z402,Z3954,Z402,Z402⟩,(R u92 (R u91 Z1422 91) 92),Z2124,(R u120 Z2896 120)⟩,⟨⟨Z690,Z4153,Z690,Z690⟩,Z1562,Z2329,(R u57 Z3112 57)⟩,⟨Z946,(R Z1788 u33 33),(R Z2431 u79 79),Z3318⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3769,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1196,(R u101 Z1986 101),(R u120 Z2684 120)⟩,⟨⟨(R u65 Z447 65),Z4038,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1478 85),Z2170,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u15 Z733 15),Z1614,Z2349,Z3178⟩,⟨(R (R Z1011 u28 28) u148 148),Z1821,Z2485,Z3412⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3870,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u57 Z1242 57),(R Z2034 u56 56),(R u120 Z2790 120)⟩,⟨⟨Z495,Z4103,Z495,Z495⟩,Z1512,Z2251,(R u121 Z2945 121)⟩,⟨Z793,Z1724,Z2372,Z3231⟩,⟨(R u85 Z1060 85),Z1859,(R (R Z2565 u58 58) u178 178),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3610,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1112 85),(R u37 Z1910 37),Z2636⟩,⟨⟨Z354,(R (R Z3933 u12 12) u76 76),Z354,Z354⟩,(R u92 Z1328 92),(R u57 Z2076 57),(R u120 Z2840 120)⟩,⟨⟨Z654,Z4132,Z654,Z654⟩,Z1542,(R u37 Z2296 37),(R u121 (R u91 Z3040 91) 121)⟩,⟨Z924,(R Z1760 u97 97),Z2399,(R u120 Z3299 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3670,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1167 85),Z1958,Z2663⟩,⟨⟨Z406,Z4017,Z406,Z406⟩,(R u92 (R u91 Z1429 91) 92),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z2906 120)⟩,⟨Z709,(R Z1575 u27 27),Z2335,(R Z3129 u53 53)⟩,⟨Z969,Z1798,Z2435,Z3323⟩⟩,⟨⟨⟨Z147,Z3810,Z147,Z147⟩,(R u120 Z1215 120),(R u101 Z1997 101),Z2689⟩,⟨⟨Z459,Z4047,Z459,Z459⟩,(R u85 Z1488 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2933 121)⟩,⟨(R u15 Z741 15),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2356,(R (R Z3183 u58 58) u190 190)⟩,⟨Z1016,(R (R Z1839 u44 44) u164 164),(R u57 Z2490 57),Z3420⟩⟩,⟨⟨⟨Z262,Z3896,Z262,Z262⟩,(R u121 (R u91 Z1265 91) 121),(R u120 Z2045 120),(R u120 Z2794 120)⟩,⟨⟨Z505,Z4107,Z505,Z505⟩,Z1516,Z2257,(R u121 Z2976 121)⟩,⟨Z818,Z1729,Z2377,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z1076,Z1867,Z2589,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3525,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1083 21),(R u37 Z1875 37),Z2594⟩,⟨⟨Z288,Z3911,Z288,Z288⟩,Z1288,(R u120 Z2051 120),Z2799⟩,⟨⟨(R u15 Z525 15),Z4115,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1524,(R Z2271 u76 76),(R u121 Z2981 121)⟩,⟨Z883,Z1749,Z2385,Z3260⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1132 21),(R Z1931 u166 166),Z2645⟩,⟨⟨(R Z375 u136 136),Z3944,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u92 (R u91 Z1372 91) 92),(R u121 Z2100 121),Z2851⟩,⟨⟨Z671,Z4140,Z671,Z671⟩,Z1547,(R u101 Z2311 101),(R u92 Z3091 92)⟩,⟨(R Z930 u81 81),Z1771,Z2411,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3742,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1180,(R u37 Z1969 37),Z2676⟩,⟨⟨(R u1 Z420 1),Z4025,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u21 Z1455 21),Z2154,(R u120 Z2911 120)⟩,⟨Z723,Z1588,Z2342,(R u121 Z3144 121)⟩,⟨(R u91 Z982 91),Z1811,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3352⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3821,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u120 Z1223 120),Z2011,Z2753⟩,⟨⟨Z477,Z4069,Z477,Z477⟩,Z1501,Z2217,(R u121 Z2938 121)⟩,⟨(R u15 Z779 15),(R u92 Z1644 92),Z2365,Z3205⟩,⟨(R u92 Z1030 92),Z1846,Z2547,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3557,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1104 85),(R u101 Z1891 101),Z2610⟩,⟨⟨(R Z297 u69 69),(R (R Z3923 u12 12) u76 76),(R Z297 u69 69),(R Z297 u69 69)⟩,Z1305,Z2055,Z2824⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4122,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,Z1532,(R Z2275 u76 76),(R u121 Z3027 121)⟩,⟨Z898,Z1753,(R u15 Z2389 15),Z3291⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3645,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1142 21),(R u101 Z1936 101),Z2650⟩,⟨⟨Z395,Z3951,Z395,Z395⟩,(R u92 (R u91 Z1376 91) 92),(R Z2112 u97 97),(R u120 Z2887 120)⟩,⟨⟨Z684,Z4147,Z684,Z684⟩,(R u15 Z1556 15),(R u101 Z2320 101),Z3105⟩,⟨Z936,Z1775,Z2420,(R u120 Z3308 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3749,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1190,(R u37 Z1974 37),(R u120 Z2680 120)⟩,⟨⟨(R u65 Z441 65),Z4032,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1467 21),Z2167,(R u57 Z2926 57)⟩,⟨(R u15 Z729 15),Z1606,Z2346,Z3166⟩,⟨Z992,(R Z1817 u97 97),Z2482,Z3385⟩⟩,⟨⟨⟨Z183,Z3854,Z183,Z183⟩,(R u120 Z1228 120),Z2026,(R (R Z2774 u53 53) u56 56)⟩,⟨⟨(R Z481 u12 12),Z4076,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1507,Z2221,(R u121 Z2942 121)⟩,⟨(R u15 Z786 15),Z1656,Z2369,Z3209⟩,⟨(R u21 Z1046 21),Z1851,Z2560,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3602,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1109 85),(R u37 Z1906 37),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z336,(R (R Z3930 u12 12) u76 76),Z336,Z336⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u57 Z2067 57),(R u120 Z2837 120)⟩,⟨⟨(R u15 Z634 15),Z4126,(R u15 Z634 15),(R u15 Z634 15)⟩,Z1539,(R u37 Z2285 37),(R u121 Z3037 121)⟩,⟨(R Z906 u17 17),Z1757,Z2394,(R u120 Z3295 120)⟩⟩,⟨⟨⟨Z88,Z3665,Z88,Z88⟩,(R u85 Z1156 85),(R u101 Z1940 101),Z2657⟩,⟨⟨Z403,Z3958,Z403,Z403⟩,(R u92 (R u91 Z1424 91) 92),Z2126,(R u120 Z2897 120)⟩,⟨⟨(R Z695 u142 142),Z4165,(R Z695 u142 142),(R Z695 u142 142)⟩,(R u15 Z1563 15),Z2330,(R u57 Z3117 57)⟩,⟨(R (R Z957 u17 17) u27 27),(R Z1791 u33 33),(R Z2432 u79 79),Z3319⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3773,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1199,(R u101 Z1987 101),(R u120 Z2685 120)⟩,⟨⟨(R u65 Z449 65),Z4041,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1481 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2930 121)⟩,⟨(R u15 Z734 15),Z1620,Z2351,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R Z1013 u28 28) u148 148),Z1822,Z2486,Z3415⟩⟩,⟨⟨⟨(R Z192 u76 76),Z3871,(R Z192 u76 76),(R Z192 u76 76)⟩,(R u57 Z1245 57),(R Z2035 u56 56),(R u120 Z2791 120)⟩,⟨⟨Z502,Z4104,Z502,Z502⟩,Z1513,Z2252,(R u121 Z2973 121)⟩,⟨Z797,Z1726,Z2373,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u85 Z1062 85),Z1864,(R (R Z2567 u58 58) u178 178),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3613,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1128,(R u37 Z1911 37),Z2639⟩,⟨⟨Z359,(R (R Z3937 u12 12) u76 76),Z359,Z359⟩,Z1331,(R u57 Z2080 57),(R u120 Z2841 120)⟩,⟨⟨Z663,Z4133,Z663,Z663⟩,Z1543,(R Z2299 u173 173),(R u121 (R u91 Z3041 91) 121)⟩,⟨Z925,(R Z1761 u97 97),(R u15 Z2400 15),Z3300⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3689,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1168 85),(R u37 Z1959 37),Z2667⟩,⟨⟨(R u1 Z408 1),Z4019,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u92 Z1431 92),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u120 Z2907 120)⟩,⟨Z718,(R u91 Z1580 91),Z2336,(R u121 Z3132 121)⟩,⟨(R u91 Z971 91),Z1799,Z2437,Z3325⟩⟩,⟨⟨⟨Z151,Z3813,Z151,Z151⟩,Z1216,(R u101 Z1998 101),(R u120 Z2690 120)⟩,⟨⟨Z465,Z4048,Z465,Z465⟩,(R u85 Z1490 85),Z2198,(R u121 Z2934 121)⟩,⟨(R u15 Z743 15),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2358,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u92 Z1017 92),(R (R Z1842 u44 44) u164 164),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3445⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3906,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u121 Z1268 121),Z2046,(R u120 Z2795 120)⟩,⟨⟨(R Z506 u76 76),Z4111,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1517,Z2260,(R u121 Z2977 121)⟩,⟨Z819,Z1732,Z2379,(R (R Z3237 u59 59) u191 191)⟩,⟨(R u21 Z1077 21),Z1868,Z2590,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3545,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1085 21),(R u37 Z1879 37),Z2600⟩,⟨⟨Z291,Z3917,Z291,Z291⟩,Z1293,Z2052,(R Z2804 u117 117)⟩,⟨⟨(R u15 Z530 15),Z4116,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1525,(R Z2272 u76 76),(R u121 Z2982 121)⟩,⟨Z894,Z1750,(R u15 Z2386 15),Z3261⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1133 21),(R u101 Z1932 101),Z2646⟩,⟨⟨(R Z376 u136 136),Z3946,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u92 (R u91 Z1373 91) 92),(R u121 Z2102 121),Z2852⟩,⟨⟨Z677,Z4141,Z677,Z677⟩,Z1549,(R u101 Z2313 101),(R u92 Z3094 92)⟩,⟨(R Z931 u81 81),Z1772,Z2413,(R u120 Z3305 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3745,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1182,(R u37 Z1970 37),Z2677⟩,⟨⟨(R Z429 u137 137),Z4026,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u21 Z1456 21),Z2164,(R u57 Z2923 57)⟩,⟨(R u15 Z725 15),(R u91 Z1592 91),Z2343,(R u121 Z3150 121)⟩,⟨(R Z985 u81 81),(R Z1813 u97 97),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3353⟩⟩,⟨⟨⟨Z177,Z3823,Z177,Z177⟩,(R u120 Z1224 120),Z2016,Z2770⟩,⟨⟨Z478,Z4070,Z478,Z478⟩,Z1503,Z2218,(R u121 Z2939 121)⟩,⟨(R u15 Z780 15),Z1646,Z2366,Z3206⟩,⟨(R u92 Z1035 92),Z1847,Z2548,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3560,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1106 85),(R u101 Z1895 101),Z2613⟩,⟨⟨(R Z298 u69 69),(R (R Z3925 u12 12) u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u120 Z2056 120),(R (R Z2827 u53 53) u56 56)⟩,⟨⟨Z618,Z4123,Z618,Z618⟩,Z1533,Z2276,(R u121 Z3028 121)⟩,⟨Z899,Z1754,Z2390,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1144 21),(R u101 Z1937 101),Z2651⟩,⟨⟨Z400,Z3952,Z400,Z400⟩,(R u91 Z1393 91),Z2117,(R u120 Z2888 120)⟩,⟨⟨Z687,Z4151,Z687,Z687⟩,Z1557,(R u101 Z2322 101),(R u57 Z3106 57)⟩,⟨Z942,Z1782,Z2425,(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1193,(R Z1983 u167 167),Z2681⟩,⟨⟨(R u65 Z443 65),Z4033,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1470 u157 157),Z2168,(R u57 Z2927 57)⟩,⟨(R u15 Z730 15),Z1608,Z2347,Z3167⟩,⟨Z1001,Z1818,Z2483,Z3388⟩⟩,⟨⟨⟨Z186,Z3866,Z186,Z186⟩,Z1229,Z2029,(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z491,Z4077,Z491,Z491⟩,Z1510,Z2222,(R u121 Z2943 121)⟩,⟨(R u15 Z787 15),Z1712,Z2370,Z3210⟩,⟨(R u21 Z1050 21),Z1854,(R (R Z2562 u58 58) u178 178),Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3604,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1110 85),(R u37 Z1907 37),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R (R Z348 u69 69) u79 79),(R (R Z3931 u12 12) u76 76),(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,(R u92 Z1325 92),(R u57 Z2070 57),(R u120 Z2838 120)⟩,⟨⟨(R Z643 u5 5),Z4130,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1540,(R u37 Z2287 37),(R u121 (R u91 Z3038 91) 121)⟩,⟨(R Z908 u17 17),Z1758,(R u15 Z2395 15),Z3296⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3666,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1157 85),(R u101 Z1941 101),Z2661⟩,⟨⟨Z404,Z3959,Z404,Z404⟩,(R u92 (R u91 Z1425 91) 92),Z2135,(R u120 Z2899 120)⟩,⟨⟨Z700,Z4166,Z700,Z700⟩,(R u15 Z1569 15),Z2332,(R u57 Z3118 57)⟩,⟨(R (R Z962 u17 17) u27 27),Z1796,(R Z2433 u79 79),Z3321⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3774,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1205 u56 56),(R u101 Z1995 101),(R u120 Z2686 120)⟩,⟨⟨(R u65 Z450 65),Z4042,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1482 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2931 121)⟩,⟨(R u15 Z735 15),(R (R Z1627 u28 28) u160 160),Z2353,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R Z1014 u28 28) u148 148),Z1824,Z2487,Z3417⟩⟩,⟨⟨⟨(R Z193 u76 76),Z3872,(R Z193 u76 76),(R Z193 u76 76)⟩,(R u57 Z1254 57),Z2042,(R u120 Z2792 120)⟩,⟨⟨Z503,Z4105,Z503,Z503⟩,Z1514,Z2254,(R u121 Z2974 121)⟩,⟨(R Z803 u12 12),Z1727,Z2374,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u85 Z1066 85),Z1865,Z2586,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3632,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1129,(R u37 Z1912 37),Z2641⟩,⟨⟨Z364,(R (R Z3938 u12 12) u76 76),Z364,Z364⟩,Z1339,(R u57 Z2083 57),(R u120 Z2842 120)⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4134,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,Z1544,(R u101 Z2304 101),Z3052⟩,⟨Z927,(R Z1763 u97 97),(R u15 Z2401 15),(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3690,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1169 85),(R u37 Z1960 37),(R Z2670 u56 56)⟩,⟨⟨(R u1 Z411 1),Z4022,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u92 (R Z1446 u76 76) 92),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u120 Z2908 120)⟩,⟨Z719,Z1583,Z2339,(R u121 Z3137 121)⟩,⟨Z972,Z1800,Z2439,Z3327⟩⟩,⟨⟨⟨Z157,Z3816,Z157,Z157⟩,(R u120 Z1217 120),(R u101 Z1999 101),(R u120 Z2691 120)⟩,⟨⟨Z466,Z4049,Z466,Z466⟩,(R u85 Z1493 85),Z2201,(R u121 Z2935 121)⟩,⟨(R (R u15 Z745 15) u143 143),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2359,Z3194⟩,⟨(R u92 Z1023 92),(R (R Z1843 u44 44) u164 164),(R u121 Z2516 121),Z3447⟩⟩,⟨⟨⟨Z284,Z3908,Z284,Z284⟩,(R u121 Z1271 121),(R u120 Z2047 120),Z2796⟩,⟨⟨(R Z508 u76 76),Z4112,(R Z508 u76 76),(R Z508 u76 76)⟩,Z1518,Z2261,(R u121 Z2978 121)⟩,⟨Z823,(R Z1734 u33 33),Z2380,Z3257⟩,⟨(R u21 Z1078 21),Z1869,Z2591,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3546,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z1102 u150 150),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2604⟩,⟨⟨Z293,(R (R Z3918 u12 12) u76 76),Z293,Z293⟩,Z1294,(R u120 Z2053 120),Z2806⟩,⟨⟨(R u91 Z554 91),Z4117,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1529,(R Z2273 u76 76),Z2998⟩,⟨Z896,Z1751,Z2387,Z3262⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1140 21),(R u101 Z1933 101),Z2647⟩,⟨⟨(R Z377 u136 136),Z3949,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u92 (R u91 Z1374 91) 92),(R u121 Z2106 121),(R Z2858 u117 117)⟩,⟨⟨Z678,Z4145,Z678,Z678⟩,Z1552,(R u101 Z2316 101),(R u92 Z3097 92)⟩,⟨(R Z932 u81 81),Z1773,Z2414,Z3306⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3746,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1187,(R u37 Z1971 37),(R u120 Z2678 120)⟩,⟨⟨(R u65 Z434 65),Z4027,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1462 21),Z2165,(R u57 Z2924 57)⟩,⟨(R u15 Z727 15),(R u91 Z1597 91),Z2344,(R Z3155 u117 117)⟩,⟨Z989,(R Z1814 u97 97),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3359⟩⟩,⟨⟨⟨Z179,Z3824,Z179,Z179⟩,(R u120 Z1226 120),Z2020,Z2771⟩,⟨⟨Z479,Z4071,Z479,Z479⟩,Z1504,Z2219,(R u121 Z2940 121)⟩,⟨(R u15 Z781 15),(R u92 Z1649 92),Z2367,Z3207⟩,⟨Z1038,Z1848,Z2551,Z3491⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3598,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1107 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u15 Z308 15),(R (R Z3928 u12 12) u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u120 Z2057 120),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨(R u15 Z621 15),Z4124,(R u15 Z621 15),(R u15 Z621 15)⟩,Z1536,(R u37 Z2278 37),(R u121 (R u91 Z3029 91) 121)⟩,⟨Z901,Z1755,(R u15 Z2391 15),Z3293⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1145 21),(R u101 Z1938 101),Z2655⟩,⟨⟨Z401,Z3953,Z401,Z401⟩,(R u92 (R u91 Z1421 91) 92),Z2122,(R u120 Z2889 120)⟩,⟨⟨Z689,Z4152,Z689,Z689⟩,(R u15 Z1561 15),Z2325,(R u57 Z3111 57)⟩,⟨Z943,Z1785,(R Z2430 u79 79),Z3317⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1194,(R u101 Z1985 101),Z2683⟩,⟨⟨(R u65 Z446 65),Z4035,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1475 85),Z2169,(R u57 Z2928 57)⟩,⟨(R u15 Z731 15),Z1609,Z2348,Z3168⟩,⟨(R (R Z1010 u28 28) u148 148),Z1819,Z2484,Z3390⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3868,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1235,(R Z2032 u56 56),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨Z492,Z4078,Z492,Z492⟩,Z1511,Z2250,(R u121 Z2944 121)⟩,⟨Z791,Z1723,Z2371,Z3211⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1855,(R (R Z2563 u58 58) u178 178),Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3609,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1111 85),(R u37 Z1908 37),Z2630⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R (R Z3932 u12 12) u76 76),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u92 Z1326 92),(R u57 Z2074 57),(R u120 Z2839 120)⟩,⟨⟨Z651,Z4131,Z651,Z651⟩,Z1541,(R u37 Z2290 37),(R u121 Z3039 121)⟩,⟨Z922,(R Z1759 u97 97),(R u15 Z2398 15),(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3668,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1159 85),Z1957,Z2662⟩,⟨⟨Z405,Z3960,Z405,Z405⟩,(R u92 (R u91 Z1427 91) 92),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u120 Z2903 120)⟩,⟨⟨Z701,Z4167,Z701,Z701⟩,(R u15 Z1573 15),Z2333,(R u57 Z3124 57)⟩,⟨(R u91 Z967 91),Z1797,(R Z2434 u79 79),Z3322⟩⟩,⟨⟨⟨Z141,Z3794,Z141,Z141⟩,(R Z1206 u56 56),(R u101 Z1996 101),Z2687⟩,⟨⟨Z455,Z4043,Z455,Z455⟩,(R u85 Z1487 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2932 121)⟩,⟨(R u15 Z736 15),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2354,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R Z1015 u28 28) u148 148),Z1831,Z2488,Z3418⟩⟩,⟨⟨⟨Z261,(R (R Z3895 u12 12) u76 76),Z261,Z261⟩,(R (R Z1256 u17 17) u27 27),(R u120 Z2043 120),(R u120 Z2793 120)⟩,⟨⟨Z504,Z4106,Z504,Z504⟩,Z1515,Z2255,(R u121 Z2975 121)⟩,⟨Z817,Z1728,Z2375,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1866,Z2588,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3635,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1130 21),(R u37 Z1913 37),Z2642⟩,⟨⟨Z370,(R (R Z3939 u12 12) u76 76),Z370,Z370⟩,(R u92 (R u91 Z1368 91) 92),(R u121 Z2093 121),Z2849⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4138,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,Z1545,(R u101 Z2307 101),(R u92 Z3085 92)⟩,⟨Z928,Z1765,(R u15 Z2402 15),Z3302⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3694,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1170 85),(R u37 Z1961 37),(R u120 Z2674 120)⟩,⟨⟨(R u1 Z414 1),Z4023,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1447,Z2144,(R u120 Z2909 120)⟩,⟨Z720,(R u91 Z1584 91),Z2340,(R u121 Z3138 121)⟩,⟨(R u91 Z979 91),Z1801,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3328⟩⟩,⟨⟨⟨Z160,Z3817,Z160,Z160⟩,(R u120 Z1218 120),(R u101 Z2000 101),(R u120 Z2692 120)⟩,⟨⟨Z469,Z4067,Z469,Z469⟩,Z1496,Z2205,(R u121 Z2936 121)⟩,⟨(R (R u15 Z748 15) u143 143),(R u92 Z1638 92),Z2361,Z3198⟩,⟨(R u92 Z1026 92),(R (R Z1844 u44 44) u164 164),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3449⟩⟩,⟨⟨⟨Z285,Z3909,Z285,Z285⟩,(R u121 (R u91 Z1274 91) 121),Z2048,Z2797⟩,⟨⟨(R Z511 u76 76),Z4113,(R Z511 u76 76),(R Z511 u76 76)⟩,Z1519,Z2263,(R u121 Z2979 121)⟩,⟨(R (R Z824 u76 76) u79 79),(R Z1735 u33 33),Z2382,Z3258⟩,⟨(R u21 Z1080 21),Z1870,Z2592,Z3522⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
