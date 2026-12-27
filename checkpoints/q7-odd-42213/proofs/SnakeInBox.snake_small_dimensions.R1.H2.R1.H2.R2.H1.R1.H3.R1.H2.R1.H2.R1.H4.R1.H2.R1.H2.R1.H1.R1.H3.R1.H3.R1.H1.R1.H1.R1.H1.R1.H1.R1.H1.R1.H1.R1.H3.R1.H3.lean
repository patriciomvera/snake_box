import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3506557) (lf 286725) (lf 286725)) (lf 1532077) (lf 15906513101) (lf 140203773452463)) (node (node (lf 927837191354310790) (lf 12080021539) (lf 927837191354310790) (lf 927837191354310790)) (lf 33538661834773) (lf 12544200348022960848916) (lf 8389615707)) (node (node (lf 118209782210711) (lf 123157516910646) (lf 118209782210711) (lf 118209782210711)) (lf 12685107357) (lf 9298167940976811344076) (lf 3293443)) (node (node (lf 53328528793629) (lf 15772450916) (lf 53328528793629) (lf 53328528793629)) (lf 97926681079912863791333380) (lf 1099008066820260036) (lf 3547567))) (node (node (node (lf 2617434119) (lf 9664225296) (lf 2617434119) (lf 2617434119)) (lf 11879686285) (lf 7449731087) (lf 679987)) (node (node (lf 14161191059) (lf 15301640227) (lf 14161191059) (lf 14161191059)) (lf 1098977826827436180) (lf 122609976533143) (lf 1711436586065690684)) (node (node (lf 87421711769747) (lf 15301640259) (lf 87421711769747) (lf 87421711769747)) (lf 1564735) (lf 69825364418591) (lf 3277079)) (node (node (lf 55528894308389) (lf 139654620758136) (lf 55528894308389) (lf 55528894308389)) (lf 118211393167559) (lf 1108016365720617126) (lf 3375445))) (node (node (node (lf 92918464454791) (lf 10469531676) (lf 92918464454791) (lf 92918464454791)) (lf 11879702671) (lf 6510223437) (lf 1728691)) (node (node (lf 10537312403) (lf 11274838056) (lf 10537312403) (lf 10537312403)) (lf 1107989974220161174) (lf 16846119067) (lf 1720444884832075838)) (node (node (lf 33537319477269) (lf 126457259802696) (lf 33537319477269) (lf 33537319477269)) (lf 17114325167) (lf 140202699514015) (lf 3309863)) (node (lf 56628540137479) (lf 5436416071) (lf 8120999977) (lf 3318163))) (node (node (node (lf 112711552868493) (lf 98966650126366) (lf 112711552868493) (lf 112711552868493)) (lf 11879653521) (lf 1728595) (lf 17114783975)) (node (node (lf 47832446984199) (lf 109963242962996) (lf 47832446984199) (lf 47832446984199)) (lf 12819325083) (lf 123709890978005) (lf 141304359002337)) (node (node (lf 34636831121435) (lf 125358687682646) (lf 34636831121435) (lf 34636831121435)) (lf 17181425840) (lf 1153045214564942032) (lf 3408183)) (node (lf 2751782949) (lf 1925325) (lf 8389501005) (lf 3506547)))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 1204359) (lf 1204359)) (lf 1925295) (lf 13758931085) (lf 1076488969238724782)) (node (node (lf 792713258540826760) (lf 548899) (lf 792713258540826760) (lf 792713258540826760)) (lf 11363464596172608782372) (lf 1098999269653364932) (lf 114248139091603012690067514)) (node (node (lf 10067542152) (lf 15772074038) (lf 10067542152) (lf 10067542152)) (lf 139100906021021) (lf 9298154428528259072156) (lf 3416479)) (node (node (lf 1335331) (lf 15435915366) (lf 1335331) (lf 1335331)) (lf 125908377247941) (lf 9003074083391570215076) (lf 3342661))) (node (node (node (lf 10134560903) (lf 117657408552976) (lf 10134560903) (lf 10134560903)) (lf 15906218149) (lf 16040730831) (lf 2007267)) (node (node (lf 12013756563) (lf 876579) (lf 12013756563) (lf 12013756563)) (lf 34638441930775) (lf 1108003719927611542) (lf 141304224653533)) (node (node (lf 102815008776339) (lf 1925187) (lf 102815008776339) (lf 102815008776339)) (lf 34638307647519) (lf 123710025162959) (lf 3490077)) (node (lf 125905692598437) (lf 118210990497927) (lf 6913040457) (lf 3490133))) (node (node (node (lf 110512261111943) (lf 117658213859356) (lf 110512261111943) (lf 110512261111943)) (lf 16040452263) (lf 6510223377) (lf 16712114389)) (node (node (lf 117108525670547) (lf 117659019165736) (lf 117108525670547) (lf 117108525670547)) (lf 31339772813353) (lf 68725987057755) (lf 141304358953199)) (node (node (lf 85837127663781805736280084) (lf 138551887888456) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105015642808479) (lf 9371950412022486253726) (lf 3195179)) (node (lf 127005338443943) (lf 114912455598217) (lf 598057) (lf 3514795))) (node (node (node (lf 112161730035853) (lf 109961766567966) (lf 112161730035853) (lf 112161730035853)) (lf 3959857203) (lf 6107619411) (lf 16577781943)) (node (node (lf 12282159251) (lf 125356405981236) (lf 12282159251) (lf 12282159251)) (lf 9224227824150620029082) (lf 121510733455517) (lf 17249067233)) (node (node (lf 86441664369572614550798358) (lf 136353804124246) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 581699) (lf 140752589668560) (lf 3522871)) (node (lf 97318121824393) (lf 1794243) (lf 139104127590573) (lf 3424633)))) (node (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 8707854109071898083468) (lf 909393)) (node (node (lf 936845489248239752) (lf 13422362659) (lf 936845489248239752) (lf 936845489248239752)) (lf 11363464596172608667668) (lf 9003002017000365523092) (lf 17114816731)) (node (node (lf 1228936) (lf 13422362691) (lf 1228936) (lf 1228936)) (lf 12684992669) (lf 69825498701915) (lf 3383707)) (node (node (lf 811043) (lf 139653412798566) (lf 811043) (lf 811043)) (lf 1630279) (lf 7449927751) (lf 3490121))) (node (node (node (lf 11208351879) (lf 138548129792016) (lf 11208351879) (lf 11208351879)) (lf 8707709976289488437388) (lf 13893165199) (lf 2023651)) (node (node (lf 29139004465171) (lf 16643981347) (lf 29139004465171) (lf 29139004465171)) (lf 11437233557518980268054) (lf 8255152219) (lf 9445872513900345131196)) (node (node (lf 981871590655615122) (lf 16912449603) (lf 981871590655615122) (lf 981871590655615122)) (lf 11732696719070832476190) (lf 123710025097375) (lf 3244321)) (node (lf 1026915284316102818) (lf 127007486173319) (lf 843817) (lf 3424599))) (node (node (node (lf 13490266249) (lf 10469859356) (lf 13490266249) (lf 13490266249)) (lf 8781505959783715618958) (lf 114912724066449) (lf 16980549813)) (node (node (lf 14295670933) (lf 11275165736) (lf 14295670933) (lf 14295670933)) (lf 1405189058262892584) (lf 68725987057749) (lf 140204578824383)) (node (node (lf 121506572230797) (lf 125358553464916) (lf 121506572230797) (lf 121506572230797)) (lf 12819341489) (lf 1585320401457348688) (lf 3326251)) (node (lf 100617059360903) (lf 110514207752328) (lf 876643) (lf 3342691))) (node (node (node (lf 96216999387271) (lf 125354929586206) (lf 96216999387271) (lf 96216999387271)) (lf 12282405043) (lf 14295916691) (lf 140754200477940)) (node (node (lf 14429708439) (lf 136351522422836) (lf 14429708439) (lf 14429708439)) (lf 68723570860061) (lf 123709890928797) (lf 17249018081)) (node (node (lf 122608365592727) (lf 126458870415456) (lf 122608365592727) (lf 122608365592727)) (lf 1630403) (lf 1876069) (lf 3391803)) (node (lf 92919873962120) (lf 5436448837) (lf 1135037413930401964) (lf 3162491)))) (node (node (node (node (lf 4630814725) (lf 10939924496) (lf 4630814725) (lf 4630814725)) (lf 7315365933) (lf 7449747535) (lf 1007715)) (node (node (lf 82814444134824463330082835) (lf 14362001443) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 134702859460773) (lf 1540282755446358038) (lf 2072701)) (node (node (lf 32437673631771) (lf 14362001475) (lf 32437673631771) (lf 32437673631771)) (lf 139100905971885) (lf 69825498701903) (lf 3490067)) (node (node (lf 1859747) (lf 16913358972) (lf 1859747) (lf 1859747)) (lf 56630687948871) (lf 1108016365720846534) (lf 3293515))) (node (node (node (lf 13356032135) (lf 10940022812) (lf 13356032135) (lf 13356032135)) (lf 7449468967) (lf 1712209) (lf 2056403)) (node (node (lf 46732801187861) (lf 17046683683) (lf 46732801187861) (lf 46732801187861)) (lf 135802505322663) (lf 16846135515) (lf 9445872510601273245884)) (node (node (lf 1286173) (lf 116561655005256) (lf 1286173) (lf 1286173)) (lf 12819292335) (lf 140202699612319) (lf 3309861)) (node (lf 30239724216359) (lf 8486466154191170060422) (lf 991333) (lf 3391835))) (node (node (node (lf 24740957921293) (lf 139648446742556) (lf 24740957921293) (lf 24740957921293)) (lf 11879702673) (lf 941365585509941392) (lf 17114800375)) (node (node (lf 30238650327059) (lf 139649252048936) (lf 30238650327059) (lf 30238650327059)) (lf 94905178124558541550665754) (lf 68725987057693) (lf 9445881521099733975230)) (node (node (lf 990895282651873428) (lf 136353669906516) (lf 990895282651873428) (lf 990895282651873428)) (lf 12752224432) (lf 1585320401457250336) (lf 3424565)) (node (lf 6715398561535624495238) (lf 12175328519692063703106) (lf 1925347) (lf 3457393))) (node (node (node (lf 113810124955783) (lf 138549069316126) (lf 113810124955783) (lf 113810124955783)) (lf 12282388627) (lf 1744981) (lf 17181909238)) (node (node (lf 118208171532435) (lf 13087719478) (lf 118208171532435) (lf 118208171532435)) (lf 68723570745373) (lf 139103053717709) (lf 3195139)) (node (node (lf 999903581552459918) (lf 138553498501216) (lf 999903581552459918) (lf 999903581552459918)) (lf 46734412161093) (lf 59930162274341) (lf 3211583)) (node (lf 483363) (lf 7315628109) (lf 8523735087) (lf 3391869))))) (node (node (node (node (node (lf 155655) (lf 3539325) (lf 155655) (lf 155655)) (lf 1925293) (lf 14027432077) (lf 131407143362735)) (node (node (lf 1187857) (lf 12080930868) (lf 1187857) (lf 1187857)) (lf 33538930286629) (lf 1531274456545656852) (lf 8389615675)) (node (node (lf 118209782145159) (lf 125356540198966) (lf 118209782145159) (lf 118209782145159)) (lf 16980091067) (lf 8265136760400524181660) (lf 3326211)) (node (node (lf 53328528793617) (lf 136354743648356) (lf 53328528793617) (lf 53328528793617)) (lf 117111747322053) (lf 1099008066820260004) (lf 3178821))) (node (node (node (lf 4764917767) (lf 13087408144) (lf 4764917767) (lf 4764917767)) (lf 15906250925) (lf 100949364644900102929432590) (lf 1666398938913718322)) (node (node (lf 10403111059) (lf 15302156388) (lf 10403111059) (lf 10403111059)) (lf 9002857884217955877012) (lf 1108007568553951430) (lf 1711436586065559612)) (node (node (lf 102815008792731) (lf 15302418532) (lf 102815008792731) (lf 102815008792731)) (lf 34638576148511) (lf 123710025195735) (lf 3326231)) (node (node (lf 55528894275589) (lf 139654889193596) (lf 55528894275589) (lf 55528894275589)) (lf 127007486189767) (lf 9076870067985174806694) (lf 3391829))) (node (node (node (lf 110510650499207) (lf 13087506460) (lf 110510650499207) (lf 110510650499207)) (lf 16040468655) (lf 6510223433) (lf 9224480056518695862450)) (node (node (lf 12147925139) (lf 13087604776) (lf 12147925139) (lf 12147925139)) (lf 1107986125593821334) (lf 9224371956933029675162) (lf 1720444884831944766)) (node (node (lf 51131384602653) (lf 13422649416) (lf 51131384602653) (lf 51131384602653)) (lf 17114325151) (lf 9371954918371161194702) (lf 3326247)) (node (lf 88859811084653856798556166) (lf 5436416069) (lf 6778593321) (lf 3375457))) (node (node (node (lf 112711552966797) (lf 100066161770526) (lf 112711552966797) (lf 112711552966797)) (lf 797232803100295312) (lf 5839167571) (lf 17114783959)) (node (node (lf 10256632915856606773254) (lf 116560312827956) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 16845889723) (lf 139103322218715) (lf 17249067261)) (node (node (lf 34636831121431) (lf 126458199326806) (lf 34636831121431) (lf 34636831121431)) (lf 17181409456) (lf 123709958095056) (lf 3424567)) (node (lf 89462576903014139050622984) (lf 1695939) (lf 8389500973) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 3441023) (lf 1335431) (lf 1335431)) (lf 1532067) (lf 15906611405) (lf 1144045712696787118)) (node (node (lf 936828446616682632) (lf 1597475) (lf 936828446616682632) (lf 936828446616682632)) (lf 11363464596172608782356) (lf 990909030104334484) (lf 17114833147)) (node (node (lf 10067542152) (lf 136351656640566) (lf 10067542152) (lf 10067542152)) (lf 12685058221) (lf 9298167940976408625308) (lf 3449251)) (node (node (lf 303139) (lf 15772467302) (lf 303139) (lf 303139)) (lf 954875284611965122) (lf 1099008066820014244) (lf 3227975))) (node (node (node (lf 11208302727) (lf 125353990062096) (lf 11208302727) (lf 11208302727)) (lf 12684992653) (lf 14027448463) (lf 2007251)) (node (node (lf 14161240211) (lf 1925155) (lf 14161240211) (lf 14161240211)) (lf 34638307680279) (lf 1108007568553853078) (lf 141304224653501)) (node (node (lf 120407194820755) (lf 1925315) (lf 120407194820755) (lf 120407194820755)) (lf 69823216672815) (lf 140202833862871) (lf 3522845)) (node (lf 125906229469349) (lf 127007083520135) (lf 6913040425) (lf 3539285))) (node (node (node (lf 11342585993) (lf 123155772080156) (lf 11342585993) (lf 11342585993)) (lf 12819226767) (lf 123709085573321) (lf 16712114357)) (node (node (lf 117110136283283) (lf 123156577386536) (lf 117110136283283) (lf 117110136283283)) (lf 66524279136309) (lf 53332555816989) (lf 141304358887647)) (node (node (lf 85837127663781805736230924) (lf 139651399532616) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 140200551833775) (lf 1843297) (lf 3244331)) (node (lf 100616656707719) (lf 114362699792580) (lf 8120770601) (lf 3539297))) (node (node (node (lf 25840603766799) (lf 116558836432926) (lf 25840603766799) (lf 25840603766799)) (lf 3557187603) (lf 5839151123) (lf 16577650871)) (node (node (lf 14429642899) (lf 126455917625396) (lf 14429642899) (lf 14429642899)) (lf 1548349) (lf 139103053766813) (lf 141304224751841)) (node (node (lf 86441664369572614550765582) (lf 138552827412566) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 680003) (lf 140752589652176) (lf 3227961)) (node (lf 97318121808009) (lf 1925339) (lf 130307497500845) (lf 3449251)))) (node (node (node (node (lf 106663500726406) (lf 85771570872336) (lf 106663500726406) (lf 106663500726406)) (lf 4094009381) (lf 1695823) (lf 909361)) (node (node (lf 1204243) (lf 13423108168) (lf 1204243) (lf 1204243)) (lf 103915996995749) (lf 1098999269653250196) (lf 17114816699)) (node (node (lf 1212552) (lf 13423370312) (lf 1212552) (lf 1212552)) (lf 16980091053) (lf 53332690001999) (lf 3375377)) (node (node (lf 1351843) (lf 16643981419) (lf 1351843) (lf 1351843)) (lf 47834058006599) (lf 6912794663) (lf 3162443))) (node (node (node (lf 13355835527) (lf 139647641436176) (lf 13355835527) (lf 13355835527)) (lf 1433647) (lf 16040845519) (lf 2023635)) (node (node (lf 46732801122323) (lf 16644333688) (lf 46732801122323) (lf 46732801122323)) (lf 11437260579666835849238) (lf 104576584825608357357961242) (lf 9445872513900345000124)) (node (node (lf 981886983952629915) (lf 16913031292) (lf 981886983952629915) (lf 981886983952629915)) (lf 12819325111) (lf 140202833862815) (lf 3178789)) (node (lf 1026919682362613922) (lf 127008023044231) (lf 8121016393) (lf 3473751))) (node (node (node (lf 900812294115631238) (lf 15771861020) (lf 900812294115631238) (lf 900812294115631238)) (lf 1450033) (lf 123709085556881) (lf 16443547861)) (node (node (lf 117110136348821) (lf 15771959336) (lf 117110136348821) (lf 117110136348821)) (lf 4228358203) (lf 53332555767837) (lf 140203773386943)) (node (node (lf 121506572181645) (lf 126458065109076) (lf 121506572181645) (lf 121506572181645)) (lf 17248542909) (lf 12986944728738600452128) (lf 3506477)) (node (lf 127005875364007) (lf 114362699792520) (lf 1007723) (lf 3424613))) (node (node (node (lf 96217938927759) (lf 126454441230366) (lf 96217938927759) (lf 96217938927759)) (lf 12550840499) (lf 14698602707) (lf 140754200477940)) (node (node (lf 12282159239) (lf 138550545711156) (lf 12282159239) (lf 12282159239)) (lf 33538661785629) (lf 139103322218701) (lf 1157564759124410592)) (node (node (lf 855771350710796430) (lf 15033262176) (lf 855771350710796430) (lf 855771350710796430)) (lf 1728707) (lf 59930162520133) (lf 3178813)) (node (lf 96768366002312) (lf 7315529805) (lf 1957999) (lf 3187075)))) (node (node (node (node (lf 78582687194285503361908741) (lf 92368640737296) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 90673421238059478307602444) (lf 6375989319) (lf 1007699)) (node (node (lf 10134659219) (lf 14362632278) (lf 10134659219) (lf 10134659219)) (lf 846776247694688404) (lf 1540278906820018198) (lf 68727732019261)) (node (node (lf 50029859676187) (lf 14362894422) (lf 50029859676187) (lf 50029859676187)) (lf 139100905971869) (lf 69825498701855) (lf 3178773)) (node (node (lf 1351717) (lf 17046683755) (lf 1351717) (lf 1351717)) (lf 47834057990151) (lf 1108016365720846502) (lf 3342667))) (node (node (node (lf 7305658333200028598407) (lf 92369446043676) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449600047) (lf 53331750412361) (lf 2056371)) (node (node (lf 46732801122309) (lf 17046986878) (lf 46732801122309) (lf 46732801122309)) (lf 135801968320663) (lf 14832853147) (lf 2089087)) (node (node (lf 33537051025429) (lf 117661166649416) (lf 33537051025429) (lf 33537051025429)) (lf 12819292319) (lf 140202699579599) (lf 3211559)) (node (lf 30239321546759) (lf 8486466157489704943750) (lf 827465) (lf 3440987))) (node (node (node (lf 42333143965709) (lf 10603487262) (lf 42333143965709) (lf 42333143965709)) (lf 11879686313) (lf 1008921229322190992) (lf 16712130791)) (node (node (lf 47832446984211) (lf 100067638165556) (lf 47832446984211) (lf 47832446984211)) (lf 12819341499) (lf 68725718556749) (lf 9445881521099197104318)) (node (node (lf 990895282651873420) (lf 138552693194836) (lf 990895282651873420) (lf 990895282651873420)) (lf 140750240579760) (lf 1585320401323032608) (lf 3506485)) (node (lf 8486285992611741450374) (lf 1695949) (lf 2056427) (lf 3482023))) (node (node (node (lf 113811198828687) (lf 139648580960286) (lf 113811198828687) (lf 113811198828687)) (lf 12550824083) (lf 1531274456545771588) (lf 17181909236)) (node (node (lf 118209782145171) (lf 109963377180726) (lf 118209782145171) (lf 118209782145171)) (lf 11658617006051033448476) (lf 121510330736797) (lf 3227907)) (node (node (lf 999903581552427150) (lf 139653010145376) (lf 999903581552427150) (lf 999903581552427150)) (lf 55531042054213) (lf 13134568224772871192612) (lf 3244351)) (node (lf 10994736881380318609442) (lf 100344827939109294114897932) (lf 69826438291535) (lf 3416479))))) (node (node (node (node (node (lf 286739) (lf 3359103) (lf 286739) (lf 286739)) (lf 1433763) (lf 14832738501) (lf 140203773255855)) (node (node (lf 82209907429036952849055752) (lf 12214255651) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 33538930286613) (lf 117112149942421) (lf 8523833435)) (node (node (lf 7896026205551422750854) (lf 126456051843126) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 103916399665309) (lf 9298167940976811344028) (lf 3350935)) (node (node (lf 53328528777233) (lf 138553766936676) (lf 53328528777233) (lf 53328528777233)) (lf 125907840344261) (lf 1062975421309026468) (lf 3227973))) (node (node (node (lf 4765048839) (lf 109960827043856) (lf 4765048839) (lf 4765048839)) (lf 12684992677) (lf 14027448519) (lf 2023669)) (node (node (lf 12013723795) (lf 15435874339) (lf 12013723795) (lf 12013723795)) (lf 1098981675319459988) (lf 999917328870719638) (lf 14020088513050138345532)) (node (node (lf 120407194837147) (lf 15435874371) (lf 120407194837147) (lf 120407194837147)) (lf 69823216705591) (lf 140202833862875) (lf 3293467)) (node (lf 88255274378863047984037892) (lf 113812943986823) (lf 843877) (lf 3424597))) (node (node (node (lf 11342520455) (lf 109961632350236) (lf 11342520455) (lf 11342520455)) (lf 12819226791) (lf 53331750363153) (lf 16980582645)) (node (node (lf 14295408787) (lf 109962437656616) (lf 14295408787) (lf 14295408787)) (lf 1107989974220062870) (lf 1810525) (lf 1720444884026638398)) (node (node (lf 51131384569877) (lf 15772221512) (lf 51131384569877) (lf 51131384569877)) (lf 140200551866551) (lf 8265145767599913156766) (lf 3375401)) (node (lf 100617059377319) (lf 12101424440460528091144) (lf 991305) (lf 3408225))) (node (node (node (lf 94568470151309) (lf 10603749406) (lf 94568470151309) (lf 94568470151309)) (lf 1466419) (lf 6107603027) (lf 17114783927)) (node (node (lf 10256777031044682629126) (lf 117659824472116) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12550824091) (lf 123709890977949) (lf 141304358969569)) (node (node (lf 34636696870935) (lf 14362173526) (lf 34636696870935) (lf 34636696870935)) (lf 1597507) (lf 140752589668572) (lf 3473719)) (node (lf 97318121824421) (lf 1794255) (lf 68726792429645) (lf 3375481)))) (node (node (node (node (lf 1597575) (lf 3473791) (lf 1597575) (lf 1597575)) (lf 1925307) (lf 14832738445) (lf 909421)) (node (node (lf 936845489248256140) (lf 1335363) (lf 936845489248256140) (lf 936845489248256140)) (lf 11363446580124630417428) (lf 1098999269653364884) (lf 16980599003)) (node (node (lf 1228948) (lf 138550679928886) (lf 1228948) (lf 1228948)) (lf 12685058205) (lf 1826911) (lf 3514795)) (node (node (lf 319523) (lf 136354877866086) (lf 319523) (lf 319523)) (lf 1026932878649893058) (lf 1892455) (lf 3293511))) (node (node (node (lf 13355786375) (lf 126453501706256) (lf 13355786375) (lf 13355786375)) (lf 15906349229) (lf 14966972615) (lf 2007219)) (node (node (lf 7748434236364146507923) (lf 1335403) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11437260579666835947558) (lf 9076798001593970114710) (lf 141304224522429)) (node (node (lf 120409073901723) (lf 16643981379) (lf 120409073901723) (lf 120409073901723)) (lf 69823216672799) (lf 123710025162911) (lf 3522847)) (node (lf 125906229502117) (lf 127008023109831) (lf 991335) (lf 3359063))) (node (node (node (lf 13490069641) (lf 125354795368476) (lf 13490069641) (lf 13490069641)) (lf 16040583343) (lf 123709085573265) (lf 16980549861)) (node (node (lf 12147990677) (lf 125355600674856) (lf 12147990677) (lf 12147990677)) (lf 66524279136297) (lf 68725718605909) (lf 141304358887615)) (node (node (lf 103914386186389) (lf 117661971955796) (lf 103914386186389) (lf 103914386186389)) (lf 140200551833759) (lf 53332690051153) (lf 3260715)) (node (lf 127005875314855) (lf 936859236700815496) (lf 893035) (lf 3228003))) (node (node (node (lf 43432789811215) (lf 117658348077086) (lf 43432789811215) (lf 43432789811215)) (lf 3959873587) (lf 14430150867) (lf 2039929)) (node (node (lf 10671546503) (lf 12080472116) (lf 10671546503) (lf 10671546503)) (lf 33539064504349) (lf 123709890928845) (lf 17249050873)) (node (node (lf 86441664369572064459407374) (lf 139652339056726) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 811075) (lf 106993846205060452603936802) (lf 3309881)) (node (lf 792726454291169416) (lf 1053962173398220994) (lf 139104127393965) (lf 3506553)))) (node (node (node (node (lf 2483200005) (lf 86871082516496) (lf 2483200005) (lf 2483200005)) (lf 3020201997) (lf 5436465223) (lf 893009)) (node (node (lf 1543675923) (lf 14227767331) (lf 1543675923) (lf 1543675923)) (lf 103915996995733) (lf 1761367) (lf 16846119099)) (node (node (lf 1269787) (lf 14227767363) (lf 1269787) (lf 1269787)) (lf 16980091037) (lf 69825498701911) (lf 3522833)) (node (node (lf 1368227) (lf 16644923512) (lf 1368227) (lf 1368227)) (lf 56630687899719) (lf 56631493189671) (lf 3195211))) (node (node (node (lf 11208417415) (lf 86871887822876) (lf 11208417415) (lf 11208417415)) (lf 4228243495) (lf 14966972559) (lf 2023603)) (node (node (lf 29139004465157) (lf 16912449571) (lf 29139004465157) (lf 29139004465157)) (lf 11437260579116744491030) (lf 14967087323) (lf 9445872513899808129212)) (node (node (lf 981886983818403986) (lf 17046683715) (lf 981886983818403986) (lf 981886983818403986)) (lf 12819325087) (lf 140202699612375) (lf 3195173)) (node (lf 1026919682631049378) (lf 7896134315035445444742) (lf 8121016361) (lf 3490135))) (node (node (node (lf 1155085) (lf 136349911810076) (lf 1155085) (lf 1155085)) (lf 3288670225) (lf 123709085524113) (lf 16443547829)) (node (node (lf 954862087519248530) (lf 136350717116456) (lf 954862087519248530) (lf 954862087519248530)) (lf 4094124083) (lf 68725987057741) (lf 9445881521099734106334)) (node (node (lf 846763051944411276) (lf 14227955796) (lf 846763051944411276) (lf 846763051944411276)) (lf 17248542897) (lf 1585320401457348640) (lf 3375413)) (node (lf 127005338427527) (lf 114362699776136) (lf 1941739) (lf 3285391))) (node (node (node (lf 113810124972175) (lf 10604077086) (lf 113810124972175) (lf 113810124972175)) (lf 12148170899) (lf 14430134419) (lf 140754200477940)) (node (node (lf 14429642887) (lf 139650057355316) (lf 14429642887) (lf 14429642887)) (lf 68723570810925) (lf 123709890863261) (lf 3162371)) (node (node (lf 999886538786652302) (lf 15772418144) (lf 999886538786652302) (lf 999886538786652302)) (lf 1859779) (lf 55531981545509) (lf 3244349)) (node (lf 96768365985928) (lf 6241755205) (lf 8523735143) (lf 3219847)))) (node (node (node (node (lf 1105927) (lf 98965710602256) (lf 1105927) (lf 1105927)) (lf 11879686309) (lf 7449731143) (lf 1007667)) (node (node (lf 10403094675) (lf 15033172003) (lf 10403094675) (lf 10403094675)) (lf 1098981675319574692) (lf 1540282755446259734) (lf 68726792364093)) (node (node (lf 10404224882845128286226) (lf 15033172035) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 139100905906333) (lf 69825364451415) (lf 3227925)) (node (node (lf 29140078370853) (lf 17047576702) (lf 29140078370853) (lf 29140078370853)) (lf 56630687883271) (lf 1071983720075411622) (lf 3457357))) (node (node (node (lf 1122313) (lf 98966515908636) (lf 1122313) (lf 1122313)) (lf 11879702695) (lf 5436465225) (lf 1859795)) (node (node (lf 10182836931262867980292) (lf 98967321215016) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 855784546461073558) (lf 14967070875) (lf 69827243532351)) (node (node (lf 51129237069845) (lf 123158724870216) (lf 51129237069845) (lf 51129237069845)) (lf 17114325175) (lf 122609976598687) (lf 3227943)) (node (lf 56628540153895) (lf 1646665) (lf 827433) (lf 3490139))) (node (node (node (lf 95118293082253) (lf 10940039198) (lf 95118293082253) (lf 95118293082253)) (lf 97318390276241) (lf 1008921229322158224) (lf 16712130775)) (node (node (lf 30238650327047) (lf 12080144436) (lf 30238650327047) (lf 30238650327047)) (lf 12685107355) (lf 68725718556701) (lf 9445881518900173848766)) (node (node (lf 990895282651824268) (lf 139652204838996) (lf 990895282651824268) (lf 990895282651824268)) (lf 17181425852) (lf 141302345490641) (lf 3522869)) (node (lf 8486322024707295297670) (lf 1679555) (lf 1941613) (lf 3359091))) (node (node (node (lf 927828394321764486) (lf 11274616867) (lf 927828394321764486) (lf 927828394321764486)) (lf 6863008549520194945170) (lf 1531274456545771540) (lf 2056315)) (node (node (lf 100615985488007) (lf 116560447045686) (lf 100615985488007) (lf 100615985488007)) (lf 11658900734477227884572) (lf 139103053717661) (lf 3252619)) (node (node (lf 8191210140077751713934) (lf 126459138850916) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 46734143692805) (lf 125909316706469) (lf 3277119)) (node (lf 1433773) (lf 14027432133) (lf 69826438291503) (lf 3441021))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3383707) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1532079) (lf 15906480325) (lf 1144045712696983758)) (node (node (lf 97316511015053) (lf 12215148598) (lf 97316511015053) (lf 97316511015053)) (lf 31339638464533) (lf 121510330671253) (lf 8523833403)) (node (node (lf 10134659209) (lf 12214689846) (lf 10134659209) (lf 10134659209)) (lf 139100906021045) (lf 9298167940976811278492) (lf 3391749)) (node (node (lf 1297054836638056464) (lf 139653278580836) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 125908377215173) (lf 1099004218327990436) (lf 3260741))) (node (node (node (lf 9597689991) (lf 116557896908816) (lf 9597689991) (lf 9597689991)) (lf 11611185293) (lf 14966989007) (lf 2056437)) (node (node (lf 14161207443) (lf 15436374118) (lf 14161207443) (lf 14161207443)) (lf 1499191) (lf 1108007568553951382) (lf 1711436585126035516)) (node (node (lf 102814874558611) (lf 15436636262) (lf 102814874558611) (lf 102814874558611)) (lf 69823216705567) (lf 123710025195679) (lf 3326235)) (node (lf 99517413531813) (lf 127008023060679) (lf 8121016421) (lf 3473749))) (node (node (node (lf 13490004103) (lf 116558702215196) (lf 13490004103) (lf 13490004103)) (lf 11745419407) (lf 5436416017) (lf 16712114405)) (node (node (lf 99516339626131) (lf 116559507521576) (lf 99516339626131) (lf 99516339626131)) (lf 9076653868811560468630) (lf 53332555817045) (lf 141304358985967)) (node (node (lf 85837127537679366701088780) (lf 136352864600136) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 140200551866527) (lf 9371954918371161129118) (lf 3408169)) (node (lf 96218610196615) (lf 114912455614601) (lf 991273) (lf 3490145))) (node (node (node (lf 112161729937549) (lf 13087522846) (lf 112161729937549) (lf 112161729937549)) (lf 3691421747) (lf 5704933395) (lf 16577781975)) (node (node (lf 10671546515) (lf 123157382692916) (lf 10671546515) (lf 10671546515)) (lf 16845856923) (lf 139103053766869) (lf 17249067257)) (node (node (lf 86441664234464075638292494) (lf 15772336214) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 565315) (lf 1153045214564942032) (lf 3506487)) (node (lf 92919941079177) (lf 1925327) (lf 139104127590605) (lf 3408249)))) (node (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (lf 1053944579064430754) (lf 15906480269) (lf 7449976913)) (node (node (lf 936845489248256136) (lf 1597603) (lf 936845489248256136) (lf 936845489248256136)) (lf 11363464594523139899412) (lf 1098995421161226388) (lf 16980598971)) (node (node (lf 10067542152) (lf 139650191573046) (lf 10067542152) (lf 10067542152)) (lf 16980091061) (lf 53332690034775) (lf 3547567)) (node (node (lf 417827) (lf 138553901154406) (lf 417827) (lf 417827)) (lf 1026937276964839618) (lf 6913024039) (lf 3342663))) (node (node (node (lf 10134610055) (lf 136349106503696) (lf 10134610055) (lf 10134610055)) (lf 15906218125) (lf 16040714439) (lf 2056439)) (node (node (lf 1220629) (lf 1925283) (lf 1220629) (lf 1220629)) (lf 11437260579666835947542) (lf 6376104027) (lf 9445872513900345131228)) (node (node (lf 837756402579759250) (lf 16644595832) (lf 837756402579759250) (lf 837756402579759250)) (lf 69823216607263) (lf 140202833862863) (lf 3211553)) (node (lf 810742502202319010) (lf 118211393151111) (lf 843849) (lf 3408215))) (node (node (node (lf 110512261177481) (lf 126454307012636) (lf 110512261177481) (lf 110512261177481)) (lf 16040452239) (lf 123709085556937) (lf 16980549845)) (node (node (lf 14295474325) (lf 126455112319016) (lf 14295474325) (lf 14295474325)) (lf 66524279119913) (lf 53332555767885) (lf 141304358756543)) (node (node (lf 121506572230805) (lf 123159530176596) (lf 121506572230805) (lf 121506572230805)) (lf 9371806279240076607646) (lf 53332689952801) (lf 3309867)) (node (lf 127004935774343) (lf 936859236700815496) (lf 909419) (lf 3309923))) (node (node (node (lf 87420906365063) (lf 123155906297886) (lf 87420906365063) (lf 87420906365063)) (lf 3691405331) (lf 14698586323) (lf 25233924152)) (node (node (lf 12282224791) (lf 15772057652) (lf 12282224791) (lf 12282224791)) (lf 68723570860085) (lf 139103322218709) (lf 17249050849)) (node (node (lf 122606218076303) (lf 125359358771296) (lf 122606218076303) (lf 122606218076303)) (lf 1614019) (lf 15504023779) (lf 3326265)) (node (lf 96768366002340) (lf 1679437) (lf 1067481769849749676) (lf 3539321)))) (node (node (node (node (lf 4630683653) (lf 9663963152) (lf 4630683653) (lf 4630683653)) (lf 7315234853) (lf 6376005711) (lf 1657385143260282928)) (node (node (lf 1812111379) (lf 14228414548) (lf 1812111379) (lf 1812111379)) (lf 103915996881045) (lf 1540282755446358086) (lf 9372081034554964132026)) (node (node (lf 17044376608787) (lf 14228676692) (lf 17044376608787) (lf 17044376608787)) (lf 103915996946589) (lf 53332690001951) (lf 3358995)) (node (node (lf 1466531) (lf 16912449643) (lf 1466531) (lf 1466531)) (lf 47833655336967) (lf 131407143297191) (lf 3244363))) (node (node (node (lf 13355901063) (lf 10469269532) (lf 13355901063) (lf 13355901063)) (lf 3154436111) (lf 16040714383) (lf 2056419)) (node (node (lf 46731190509573) (lf 16912769148) (lf 46731190509573) (lf 46731190509573)) (lf 105015642742935) (lf 14832853203) (lf 9335178535360133824700)) (node (node (lf 981886983952621714) (lf 17047249022) (lf 981886983952621714) (lf 981886983952621714)) (lf 17114325179) (lf 122610245099679) (lf 3227941)) (node (lf 1368103) (lf 8486430125394151096454) (lf 6912811049) (lf 3539287))) (node (node (node (lf 15944059559941) (lf 138548935098396) (lf 15944059559941) (lf 15944059559941)) (lf 11879702697) (lf 1008921229322191048) (lf 16443416757)) (node (node (lf 1237015) (lf 138549740404776) (lf 1237015) (lf 1237015)) (lf 8254890043) (lf 53332555702301) (lf 9445881521099734106302)) (node (node (lf 990878240020267148) (lf 15772319828) (lf 990878240020267148) (lf 990878240020267148)) (lf 17248526513) (lf 12986944728738600452128) (lf 3391797)) (node (lf 127005875298439) (lf 647245) (lf 1958123) (lf 3375473))) (node (node (node (lf 96217938911367) (lf 136350046027806) (lf 96217938911367) (lf 96217938911367)) (lf 12550856883) (lf 8043744303020015894674) (lf 16712122612)) (node (node (lf 14429905047) (lf 12214362166) (lf 14429905047) (lf 14429905047)) (lf 68723570810909) (lf 139103322218653) (lf 3187075)) (node (node (lf 999903581552459926) (lf 136354475212896) (lf 999903581552459926) (lf 999903581552459926)) (lf 1613893) (lf 7315693637) (lf 3277117)) (node (lf 368675) (lf 7315497029) (lf 8523735119) (lf 3375485)))) (node (node (node (node (lf 2617368583) (lf 100065222246416) (lf 2617368583) (lf 2617368583)) (lf 12685025453) (lf 5302181903) (lf 811091)) (node (node (lf 12013707411) (lf 15033720928) (lf 12013707411) (lf 12013707411)) (lf 1098981675319574676) (lf 12617996332616565440534) (lf 1711436586065690716)) (node (node (lf 10404369013426366930962) (lf 15033983072) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 9298010295745849426076) (lf 69825364418639) (lf 3211543)) (node (node (lf 29139809902597) (lf 138555109113976) (lf 29139809902597) (lf 29139809902597)) (lf 98531217785703672605851654) (lf 1108012517094375590) (lf 3359055))) (node (node (node (lf 9731907719) (lf 100066027552796) (lf 9731907719) (lf 9731907719)) (lf 12819243183) (lf 6510223439) (lf 1859763)) (node (node (lf 10182981046450943836164) (lf 100066832859176) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1107989974220161190) (lf 14698569883) (lf 1720444884832075870)) (node (node (lf 51131384569883) (lf 125357748158536) (lf 51131384569883) (lf 51131384569883)) (lf 12819226783) (lf 140202699579551) (lf 3260711)) (node (lf 56628540203047) (lf 4899528773) (lf 8121000009) (lf 3178845))) (node (node (node (lf 112710479126669) (lf 92369580261406) (lf 112710479126669) (lf 112710479126669)) (lf 11879686289) (lf 1008921229187940496) (lf 16712130743)) (node (node (lf 47832447049751) (lf 13087703092) (lf 47832447049751) (lf 47832447049751)) (lf 16845873339) (lf 105181121531399715726917660) (lf 9408965512754617893054)) (node (node (lf 1302559) (lf 123159664394326) (lf 1302559) (lf 1302559)) (lf 140750240579760) (lf 141302345474257) (lf 3359031)) (node (lf 1384489) (lf 1794253) (lf 8389501029) (lf 3391859))) (node (node (node (lf 927837190414786694) (lf 11275624488) (lf 927837190414786694) (lf 927837190414786694)) (lf 1482805) (lf 1531270608053633044) (lf 8523849851)) (node (node (lf 118208171532423) (lf 117659958689846) (lf 118208171532423) (lf 118208171532423)) (lf 12685107381) (lf 139103053652125) (lf 3260675)) (node (node (lf 18144022470673) (lf 15301697636) (lf 18144022470673) (lf 18144022470673)) (lf 55531042086981) (lf 130307497435301) (lf 3350935)) (node (lf 1417379) (lf 14832771277) (lf 140203773452495) (lf 3473789))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x125a344c5d30d11 0x16b448249a5872a 0x26a601f8012934f 0xaf615e86350589) (w 0xa6e14d862d0549 0x1b0a162c2710581 0x26b619689ab8cfe 0x5524d7c4630931)) (q (w 0x11ea4d8c225044e 0x83a4d9c69f0c36 0x1b0a19bc3370682 0x11c00949b58c36) (w 0x26e6374856a936f 0xe3a4ddc40900cd 0x1ad24dec6550cae 0xa7a35ac6b90c4e))) (q (q (w 0x14ec25146b9861a 0x201c3d649bf8cc6 0x270e403875e9383 0x1fe24e2c51b1359) (w 0x27263e289c78ff6 0x27362aa89cb8d3e 0x16162c286290b15 0x7ec19581b90559)) (q (w 0x1bf4399874b034a 0x1c37a86fb0dee 0x1cce127807e8b17 0x273e31a863f0b35) (w 0x1b524e8c5f50d81 0xaba4e9c6330c72 0x1d9c4eac6c30c3a 0x1ed4385870d1016)))) (q (q (q (w 0x188424c49d78f62 0x14bc29283ec93b3 0x124c315848a93b7 0x1abc31c848c8917) (w 0x99c15744938c9e 0x1aba4efc0df13bb 0x11f24f0c64f0d16 0x198c25349e388c6)) (q (w 0x4a4f3c0f113cb 0x201c40249e98186 0x1b0c4f6c7f713d7 0x19fc29089ef8d46) (w 0x39c076801293e3 0x27d606f849a93e7 0x275c24c49f788c6 0x27e623180df0a42))) (q (q (w 0x129625286330955 0xa7a4fdc5290742 0x1f5439f49fd8c4a 0x192c328899e8e7f) (w 0x280631786ae93ff 0x280e19a833f041d 0x281634586e30d65 0x1e82503c0d10919)) (q (w 0x282e3d68a09900e 0x283637386ed1345 0x19ee33d86250cf1 0x2812507c34302e5) (w 0x1f0a508c30f0ca2 0x28564028a13900e 0x282c23f4a178ab2 0x188a50cc463092e))))) (q (q (q (q (w 0x15923eec7110fba 0x1fac3ac4a1b8dd2 0x267c37189a0943b 0x270c3aa4a1f941a) (w 0x288e1a682bc9443 0x2896332834d0581 0x1f14513c7fb0f45 0x28ae1c383d09453)) (q (w 0xa32509ca130f59 0x284c24b4a2d8596 0x28c61d3859e945f 0x12a2519c7c90f8d) (w 0x191433a4a35874e 0x28e63f587a4946f 0x125c51dc61b0d7d 0x28fe1c18488947b))) (q (q (w 0x281a520c68b0d61 0x26041074a078cae 0x290e0c981a70356 0x25ba522c3a90949) (w 0x1c7c0714a478b4e 0x20f4068884681c7 0x292e12d820e9493 0x1ada526c3830915)) (q (w 0x99c5164a4f881e 0x196432e896c945b 0x231c06888bc94a3 0x24e406888e094a7) (w 0x192c32288f294ab 0x236c06888fc94af 0x296e32f867694b3 0x297647880d112b1)))) (q (q (q (w 0x1ca252fc0d1021d 0x193c4ac47298e1a 0x3444ae4a618c8a 0x1c343f64a6391ea) (w 0x1e623e3c7c70cde 0x7ec1ec874f0f82 0x299e32e867494cb 0x29a6328864511e1)) (q (w 0x19d2535c1cb0585 0x9d414f4a6d8cbe 0x29c6065801294df 0x107e20f84211479) (w 0xa6a210c3a90025 0xc3c3594a3d834e 0xd0c1b04a738ca2 0x7ec382875094eb))) (q (q (w 0x1d5c3fd87e68ea3 0x28b453cc66f14ef 0x29f6236848c94f7 0xaf253fc6650581) (w 0x2a0e19d8a818396 0x5ea53dc2cb14f5 0x19443594a858686 0x1a3c1074a878636)) (q (w 0x279e29f89e69513 0x2a2e2ab8a151359 0x292406680cf11c5 0x13f4327848c9493) (w 0x2a3e138829e951b 0x2a461e883fd07a5 0x83a391c7050e45 0x1fec3ab4a93843a)))))) (q (q (q (q (q (w 0x22cc49780128eaf 0x1ea43e4875a952b 0x156a54cc28d152f 0xea42544a9b9452) (w 0x2a7e18d829e953b 0x83a550c1c50579 0x2a6c2414345868a 0x2a963e487a89547)) (q (w 0x7c2210c3710841 0x1fa2553c193032a 0x289c3f34aa98fd6 0x2ab6337847f1557) (w 0x148c5224aaf88c6 0x2ace111820e9563 0x1b0a55ac52d0949 0x19041614ab78d0a))) (q (q (w 0x2740b94ab98c66 0x2af633282c29577 0x19d23a7c74f03f5 0x14cc2b44abf8cb2) (w 0x2b0e25d85649583 0x2a1a562c1cf03e5 0x4940ba4a8789ee 0x1b641268608958f)) (q (w 0xfb44ed86910daa 0x7d2564c44b089e 0x2a12565c25b034e 0x189c36c4a858a66) (w 0x2b3e4da8498959b 0x2b4638887ad100a 0x4a569c5590f86 0x7ca56ac0f501d6)))) (q (q (q (w 0x3340894ad784ae 0x2174433801295b3 0x3c407a80eb10bb 0x246c4f9886c90cf) (w 0x52a433c8671136 0x27cc4354adb89b2 0xb0a56ec917112e 0x6540cb88870cd6)) (q (w 0x9c43288a9e95bf 0x3cc0748012953f 0x2b4e28a8ad295c3 0x2b8e49b8ae1121d) (w 0x1ff2572c31506c5 0x1fac3fe4a1d943a 0x2ba626c86a295cf 0x42a575c4fb1499))) (q (q (w 0x6142ab4aed809a 0x21b44f9811095df 0x1440e688ff138a 0x1340884af1832a) (w 0x2bd6324867695e7 0x1a8257bc4c50d45 0x19fc4f74af993da 0x13442ef895095f7)) (q (w 0xd6257ec6a30d42 0x4a57fc245047a 0x2c0e0868b018182 0x43a582c6e712b9) (w 0x2c2606b8b07815e 0x26da585c2eb15fd 0x2b84088810d0182 0x10b425e8542961b))))) (q (q (q (q (w 0x161a587c17b02e6 0x1fac3d84b11870e 0x125c58ac80b1627 0x2c6634586d4962f) (w 0x1d8e40587eb0ec5 0x1bea58dc6c3055a 0x1c3a58b1d8fc6 0x161c11485f0963f)) (q (w 0x8a40fa4b218b02 0x190a591c5f10446 0xc641074b258d2e 0x2c743cb4307860e) (w 0x1a7a58ec3d9000e 0x1542593c7110fee 0x18ec36f49cb9396 0x1c243fc86a29653))) (q (q (w 0x2cb64e486a29657 0x99c1444b2f8ab6 0x2cce3f187969663 0x125a59ac2710541) (w 0x179c2c04b378a2a 0x9ec34786429673 0x2cf613382ac9677 0xc26184831d041d)) (q (w 0x1c0a18eca150d85 0x9d405647038e0a 0x2cfe13b86428e0b 0x2d064078a330aa1) (w 0x16025a1c9c50a36 0x1afa5a2c47b06ee 0x202c2a8869f0c1e 0x1c4438587c30fee)))) (q (q (q (w 0x125c388c7ad0f62 0x2d263e487b4968f 0x31c5374b4b8ece 0xc8433e86c294df) (w 0x2d3e13b820e969b 0x11f25a8c67f0d3d 0x1a8a5a9c4d30172 0xcb458d4b558cfe)) (q (w 0x156a5abc67f0a36 0xccc1ae4b599392 0x28be517855496b7 0x240a5aeca290aa9) (w 0x118c24b4b5f8bbe 0x2d8e596855496c3 0x83a5b2ca130aa9 0x2d2c1584b678d26))) (q (q (w 0x1e463e487909697 0xd8c1b083111405 0x2dae224855896d3 0x23fc5b6c3a711f5) (w 0x11f4241846306f6 0x2dc6325867296df 0x120c5b9ca390ff9 0x161c2ee83770d3e)) (q (w 0x186c23e4b758b06 0x1ff43d48b778d46 0x1d643ad870b0e1a 0x2dbe5b789028eb3) (w 0x1bee37e86fb000d 0x188438587a508f9 0x1d64351828b0ffa 0x2de632385808dfb))))))) (q (q (q (q (q (q (w 0x118c23e8a0b166d 0x91411e835a96f7 0x2dfe091817696fb 0xb025c0c3f70d3d) (w 0x2e0e0ca81d3169e 0x1da25c2c2710539 0x9d40094b878e1e 0x2e2e0e4820e9713)) (q (w 0x1d725c6c5df1199 0x1ff434f470f8e1e 0x2dbc3d28b5f0e16 0x1d7613083588e17) (w 0x23823d2cb1f03f5 0x1d641454b1f8b76 0x2e3e2dd898696df 0x2e4e3738b919296))) (q (q (w 0x11f23a5c74b03f5 0x2e5e34f8b9596e6 0x11f45ccc61b0d3d 0x18743108b969737) (w 0x23140e688fa973b 0x1e5e3cb83d8973f 0x21125d0c2ff041d 0x83a5d1c84d0b76)) (q (w 0x1a8a182c317060a 0x1fe423d83178c36 0x1f623d1c7090f46 0x11d459d47d98fb6) (w 0x2e96112829e9677 0x2092054c0a904f9 0x160a13ec4430892 0x18743614ba78bd2)))) (q (q (q (w 0x1bdc37a80069753 0x1bde09081768deb 0x15525d5c4d308f9 0x2d2c24d4bad89a6) (w 0x2ec619e86d6975f 0x11ea5b3c5db16cd 0x2de65bc8bb386ee 0x2ed628a8b65166d)) (q (w 0x2cda5dbc68b0dad 0x13142464bb988c6 0xac25dec0af1777 0x27c25dfc49b0c42) (w 0x188424d4bc1865a 0x1d7c3d68bbe9787 0x1c3638688008ebf 0x177c38487f90d3d))) (q (q (w 0x2efe1a686de8e13 0x2c3a5e2c62d0581 0xab4158832101ae 0x2f260908158978f) (w 0x1a8a5e5c05d0119 0x2f3e1458bcd8c3a 0x15625e8c25f0119 0x23625e9c49d1426)) (q (w 0x190a5eac8c90a2a 0x2f3a5ebc47104f2 0x19da5ecc8010eb6 0x2f7652b8bdb8cb6) (w 0x224047805f08ad 0x2f862698b7a97bf 0x191c4a485bb1309 0x196c33b8be38c8a))))) (q (q (q (q (w 0x2f8605c8be097cb 0x215a5f3c0d70211 0x201c3d08b53161a 0xe445068bb90f5a) (w 0x256c4b5846306e2 0xe9c33b867b0c8a 0x196c57a8bdd032a 0x2fae322867697d3)) (q (w 0x115a5f2cbe917c9 0x2fa604780890806 0x27e25f6c4fd0919 0x2a6c5a949f9865a) (w 0x19e254dc46309a6 0xe9c5f146798cb6 0x27cc43c4be397b6 0x43406b82b5065a))) (q (q (w 0x1d9c5a988571602 0x1ed440387c90f42 0x1b9c4d18bb90f5a 0x19e45f1896b08c6) (w 0x1924486895b04ce 0x2f745f28bdb0c8a 0xdc41c88195036e 0x1444a547b58072)) (q (w 0x1a8c353867f171a 0x11f423d828506f6 0x4325eec7f70f42 0x1445c84be3815e) (w 0x201c3d68bb911b2 0x118c268864717ba 0x35c0884bdd8592 0x2fbe231849b17cb)))) (q (q (q (w 0x11f414285df0d4d 0x1eb440387f70f42 0x118c2688bdd17de 0xbdc05c8b6e97bb) (w 0x2fc6581885897df 0x2fbc5f88be316f5 0x6540db8baf01ae 0x99c01c83710722)) (q (w 0x2bf25d7c46309a2 0x1eb414288070fee 0x261c33f8bb916f6 0x191c1c88baf17ba) (w 0x24ea5d7c4d10c92 0x1fec4048af10b76 0x23242ef869f0ff2 0x258426883710592))) (q (q (w 0x2bc63da867f0c8e 0x2d5c42488671605 0x2ebc4b68af117de 0xdc40ca81b709a2) (w 0x2bc613387b50072 0x4440ec80510769 0x2f1c06b82470862 0x1fec40387610ebe)) (q (w 0x6540db87f90fee 0x1d7e01c83710722 0x76458081e90225 0xbdc5858359108e) (w 0xc843af8afd05d6 0x6dc5ab8b1b10d6 0x152c01c8371032a 0x145433f82670c8e)))))) (q (q (q (q (q (w 0x1d7e324894d12ba 0x211c3d684d9164d 0x44c06b8b01093a 0x2740ba4b0b8222) (w 0x27cc2168431021a 0x2c2c02883b50026 0x2c2e4a683710722 0x37c4088b870569)) (q (w 0x2c2c43589ad065a 0x1d7c16488c70bbe 0x25744a8867f0a2a 0x6540db8af1129a) (w 0x192432387b50072 0x16ec49c475f84ce 0x1924323895115e3 0x1fc02581d89617))) (q (q (w 0x1b0c1908173048e 0x1fe404e87fb1012 0xbdc57e8b930026 0x191c0888ba3021a) (w 0xdc401c8b030c92 0x19fc5c94b1b832a 0x3c4253850d1636 0x2e4258dc6470c56)) (q (w 0x191c5c94b278cfe 0x12c58088129723 0x60c06b8111021a 0x155415a82f7171a) (w 0x1f0c3b48afd0d3e 0xb2440387810fee 0xcb45ab88051022 0x6540db851b138a)))) (q (q (q (w 0x1924323803906e2 0x16ec434476984ce 0x2e443b48afd90e2 0x2c6c3238b2709a2) (w 0x1d7c1d383ad1616 0x2db23afc7b50cb6 0x2ee42a888ff0886 0x1fe43fd87af0f8a)) (q (w 0xe4428d8b5f0d3e 0x2ee23b4c67f09a2 0x1fe447f87fb0f5e 0x2d7c086869f01e2) (w 0x191c1c8870b015e 0x19fc32488fd09a2 0x23f4487876910c6 0x192432387b50ebe))) (q (q (w 0x3bc19d8bc48e17 0x1d64147475f8cb6 0x21645ce82f70ed3 0x43458685df015e) (w 0x191c4c383711722 0x684324895d09a2 0x252a580c647130e 0x11ec42c837b161a)) (q (w 0x1eb440387a116a6 0x25b42318517093a 0x134458080d701ee 0x261c4ae887b11b2) (w 0x192432383710722 0x2c2e1b88ae09603 0x136458dcb03108d 0x6045b14b2789a2))))) (q (q (q (q (w 0x2dec4244b5f85ee 0x2e8c08683a7015e 0x2c9c5af8b1b1606 0x192432383710722) (w 0x2c04585851b0cfe 0x2c6e2ef869e9617 0x12743d688070fee 0x35c07b886d0a2a)) (q (w 0xa3a3d6c4d10cfe 0x2e42ef8759173a 0x21c4581883505ee 0x1eb443881a109a2) (w 0x2c2c435887110be 0x1c2c0e6875f1602 0xe440ca86470c92 0x2f6c3da803906e2))) (q (q (w 0x19fc3888bb88e17 0x11b4253471189a2 0x1eb632d8af48ebf 0x2c0617382e50c85) (w 0x1a82388c5150e21 0x1542581c5e305ea 0x91c03f4b0b9426 0x2e460288112964f)) (q (w 0x1c2a5c9c61b092d 0x192c33b470b8dce 0x191c58f88e8973b 0x238a58fcb9d0cee) (w 0xe9c58f4ba395ea 0x2d1a58fc70b0cb6 0x1b9c47a867f0a2a 0x239447184d108c6)))) (q (q (q (w 0x2c7c38587b50722 0x2e82385c65b15ea 0x2e7438547b58616 0x29c23b470b8cb6) (w 0x13640c28b62963f 0x211c41385150cfe 0x1c2c33c4b4792ba 0x1c2e510828a8cf3)) (q (w 0x2fba510c46d091d 0x3bc1604ba189ba 0x278c5b986a2975f 0x2f1617b80b909ba) (w 0x190a5e3c2470101 0xfac2ec892b163e 0x9643da4b1f8bb6 0x278a5eec36106ba))) (q (q (w 0x17a419b4bef89ba 0x1a2c18786b106ba 0xd8c12f833697e3 0x18fc2c44bf386ba) (w 0xcdc0d68223053a 0xa725fac35d06c6 0x88c358863b043a 0x2fe62fa86be97ef)) (q (w 0x29925fdc4dd08f9 0x182a08cc1190236 0x87c131411b8896 0x2ff61b0835d0486) (w 0x192c5ffc6f114cd 0x11cc29184a29803 0x301623a84a89807 0xa6a603c66b01f6)))))))) (q (q (q (q (q (q (q (w 0x2682604c363043a 0x302e37486a30cfe 0x2a52606c5211341 0x282c23e4c0f88e2) (w 0xc441074c11935e 0x14cc36c4c138602 0x305e1bb8588982b 0x13745cacb950d45)) (q (w 0x6c414e4c198cfe 0xb0a60dc20104e6 0x2a5260ec0370072 0x307e138829f0136) (w 0x572610c42f0c15 0x17f45324c23844e 0x303c24745fb8bf6 0x19544598a71070e))) (q (q (w 0x29c62b7859a8bfb 0x442607c24503b5 0x30746074c258056 0x3dc25482c30582) (w 0x91461281da981f 0x126a613c2c30582 0x118c1ca89e31416 0x30ae29089ac9853)) (q (w 0x304a616c6f10cf5 0x30be1b083630672 0x13cc618c44f0ad5 0x12045b986a49867) (w 0x1f4e3f587d2986b 0x2b7a504ca091009 0x303e6078adf81ee 0x1ec63f587b10931)))) (q (q (q (w 0x27c23f5c06b0231 0x1a8261bc2f709ba 0x1ec44054c398bbe 0x17cc1c885a28f63) (w 0xb0c01580529877 0x191c33b4c3d8222 0x26a2620c65b187f 0x310e088810d0186)) (q (w 0x280c622c23d06c1 0x280a623c30b0f6a 0x31261ae836304be 0x280c12c807304a1) (w 0x312418587b5188e 0x1acc31d829e988f 0x11ec23f84c5015e 0x313611183629897))) (q (q (w 0x1fa2627c1d3057d 0x2b9e35187e995ce 0x4a628c9c10fc9 0x83a629c48d014e) (w 0x48c1744c558666 0x316658a89ae98af 0x316e332833d057d 0x12ac0508c1d0025)) (q (w 0x3cc62144ab894e 0x317613181db001a 0x75c62fc5c71529 0xa7c10e80c318ba) (w 0x31760ef8271170a 0x118c6158a0908f9 0x242c4b4887709ba 0x267c4d08a5d10aa))))) (q (q (q (q (w 0xd46124a09815e 0xd6462e81d918c3 0x2a5262ec1df15fe 0x318e06185c7184a) (w 0xd8432186e90d2d 0x1ed447c823d0576 0xdcc1ba83e9059a 0xd44f48a951256)) (q (w 0xc3c061829518c6 0x2c9214acc5d05fe 0xaee1b9837507d2 0x2c962e585b51281) (w 0x17f4034808d00a5 0x314c0d884ed0abe 0x44c4978b890542 0x21dc615896898a7))) (q (q (w 0x318e49789f315aa 0x26dc632c5c9128d 0x1fec4048c6298cf 0x256426e8c0b0ff2) (w 0xc2c17581df18a6 0xc3442a830f133e 0xd43fcc6e91342 0x26543da8247047a)) (q (w 0x1ed411e8361021a 0x16c44c64c53932a 0x314c48581d318c7 0xa542e389950f6a) (w 0xac0ec429598ba 0x314e14f810904e2 0x6b462ec5bd1305 0x31ae61289e898d3)))) (q (q (q (w 0x91415b803503b1 0x91461281d8856f 0x31aa612c1df056e 0x8741078c6d9256) (w 0x31be6298b8506c6 0x1ed44958c6b0219 0x17d44a94c6f98de 0x254c231896298e3)) (q (w 0x31b415d8c6a98e7 0x31bc377835318a6 0x9c419e83330572 0xa5412282b7184a) (w 0x31a45c2429583be 0xccc4ca820f0f6a 0xb3448442b78672 0x1bbc54342b9932a))) (q (q (w 0x2a1e11f8a928577 0x37c2908c591855 0x3345fd88549527 0xb42cf4c25815e) (w 0xd8c10e82a498a7 0x9cc5434c598616 0xa961b1829f054a 0x22a634c0d1091d)) (q (w 0x1a40178263089a 0x88c08389e907da 0xa9427984e3047e 0x1acc358836306ba) (w 0xaee377830f0576 0xb8c15d8c4304c5 0xd8c11f8bf7041e 0x243415dc30f06ba)))))) (q (q (q (q (q (w 0xaec4cf4c6b91f2 0x77c63582cd125e 0x267a15dcc2d0572 0xaec377890d059a) (w 0x2b5450442bb985a 0x24bc34c827f13e6 0xa41ab87f898d7 0x2e2414f47f98226)) (q (w 0x112c28485629713 0x17f41ed83e5086a 0x26dc02680e700fa 0x2e22636c029125e) (w 0xc340668ad90052 0x31d61a7835898df 0xfb4103812f0985 0x15742af844b0236))) (q (q (w 0xf4c548862f0c66 0x27cc01b859f0b3a 0x2b6408980c313d2 0x1fe208dc6e90222) (w 0x4345c486b918da 0x11c4db89e904ea 0x15bc32a82950236 0x16f44a3898d1306)) (q (w 0x24bc48585c90b62 0x171c34c8c2d0572 0x168c31b86d68237 0x2a441c7455d8cc2) (w 0x18fc14e455f87a2 0x19842cf47f98c52 0x16243188ac898db 0x18dc36d4ac9879a)))) (q (q (q (w 0x2b241c289db0b06 0x113c20589b893b7 0x90c2ae89db0be2 0x1ed414b833706c2) (w 0x160a4edc6550616 0x6b41118ac98ff2 0x276c1ae8363066e 0x18042ae49db8caa)) (q (w 0x157618587b5066e 0x24bc4f480370abd 0x157e089811101a2 0x260c2af85c3128d) (w 0x1a644ed8c6a8abf 0x27a401b803515b2 0x276e089892f0222 0x1b4c1c583fd0ad1))) (q (q (w 0x15742d1835d17ea 0x30a44c6856f0cc2 0x19544ed89471412 0xd401b89690abe) (w 0x27a44f98ad509ba 0x215405780d114ba 0x44456c811301ae 0xae4497869904fe)) (q (w 0xd822aecc2d0236 0x11b4634455f8486 0x90c36b46d38cae 0x15aa4edc33706c2) (w 0x1c0c0034a098802 0x52c02c81188e07 0x166a08cc17f0292 0x26345fac56f0cc2))))) (q (q (q (q (w 0x26841b082430b62 0x268419b84dd1782 0x17f44ac84dd1782 0x21dc4b48c65125e) (w 0xbac3da89f315aa 0x31bc5c48c5910aa 0xa462e8655052a 0x24bc08d82b9020e)) (q (w 0x46e2ae8c2d1216 0x260a14ac5230949 0x30644d045fd8b86 0x4340618c6693e7) (w 0x1574616892f0236 0xbac190835c8237 0x46e2e3811a8abb 0x19444ff82cd1219))) (q (q (w 0xafa08dc11b0576 0xada15dc339188a 0xac61e82bd0c4a 0x2b840888c43136e) (w 0x9c40ef80c313d2 0x3a463342b7925e 0x24bc15b810d0226 0x2ec208dc11b185a)) (q (w 0x46a15bc6270c4a 0x27c443b411b8b8e 0x2b56549887693d3 0x1a8a1a2c34b0689) (w 0x92415f4b8989ba 0xb1412282c29763 0x19a46274c3d84e2 0x313e33482c49887)))) (q (q (q (w 0xa8262cc3ab07a5 0x17cc36f4ba5974a 0x31be11e82bc98d7 0x31de33283450589) (w 0x31e619e86650589 0xa8424783870361 0x192c3788a6c98f7 0x31fe501836098fb)) (q (w 0x2b7a640c035057d 0x2dd44514adf854e 0x34444b84dd0b82 0x64c0cb82a1015e) (w 0x17044514b758332 0x19fc5ba8c838caa 0xc3c18688b71072 0x6540cb8c5b1176))) (q (q (w 0x2dd46418b8496eb 0x31f44594b758326 0x118c60c4b7596ea 0x20e444b88bb1833) (w 0x34444d8659116e 0xbac187830d015e 0xa741508a670cea 0xb34459864b0de2)) (q (w 0x64c0cb8b75110e 0x13bc246411b8236 0x2dd61218b668ceb 0x83a641c02b0025) (w 0x4a642c3130606 0x190413c84a9005a 0x320c0884c878cd6 0xb0415e82791907))))))) (q (q (q (q (q (q (w 0x1842298bd09913 0xfb45e383a700a6 0x14a41078c0703b6 0xce4641802b0a46) (w 0xb0c255833b0666 0x4340888c870582 0x2fea255c66b01ee 0x81c18f4bd18172)) (q (w 0x90c5db4c8783fa 0x18ec36b4c8b990a 0x323e2b78598991b 0x2b862e3892f15c1) (w 0x31be19c8c6f06c1 0xb04190833b13d1 0x11e426e80d504f2 0x267c609885505d6))) (q (q (w 0x4344ca8c6f190a 0x25640628c6693d3 0x43408889e918cf 0x171c08d8ae1125e) (w 0x87c13b831e93d3 0x30462318c109923 0x16f42cc856f1305 0xe8c22585690866)) (q (w 0x2413c8053184e 0x13cc27180d507da 0x77c35a84ef09ee 0x83c12f8223125e) (w 0x2654637835d0666 0x44408689e906c6 0x309e57085c70236 0x30dc42a8b0d18c9)))) (q (q (q (w 0x309c4cf892f161b 0xd74190833b10ee 0x171c08d88f113d2 0x24bc086811118ce) (w 0x32424f4c5c715c2 0xd841608c13190a 0x27a44d0833d06ba 0x171c08d899518de)) (q (w 0xc8458649e995c2 0x8c2586c92f1912 0x2142ee819b00aa 0x95422386a1051e) (w 0x251c17b817f04ca 0x26dc42a82c3105e 0x3140678c831352 0x1c4c3aa8b0d12b2))) (q (q (w 0x1b0c40288070fee 0xd5443b820f0a42 0xcec199833906a6 0x2bc01e8c890642) (w 0x24bc4ca810d0222 0x1ba44cf89a10cfe 0x23c457089e90dde 0x318a223c5c70236)) (q (w 0x111e2e384470cd2 0x2f12389c33b0579 0x12ac4b448058cfe 0x77c4ca892f088e) (w 0x1c3435344478b8e 0x30b422344ab8f52 0x1c363c0872c888f 0x19fc2ef8af91355))))) (q (q (q (q (w 0x1ea6077810c8e5b 0x24be47882cd11b5 0x26a616782c91215 0x111c616892f925e) (w 0x30b445944478236 0x46c2238883059e 0xf6459987848237 0x177c2f084478702)) (q (w 0x9c40778a248f0b 0x27a631b8588936f 0x17543584ae18d5e 0xd7414f82a50c76) (w 0x18bc36e42a5861e 0x37c48246db8db6 0x9d408246dd90e6 0x14844d54af984e2))) (q (q (w 0x2cce11381b0961b 0x2f1a399c4370e65 0xc45934bc78062 0x2cce0c98b32984f) (w 0x181a34bc5db0d2d 0xdc41dd46078bae 0x18262eb86088777 0xed21dbc371076d)) (q (w 0xdcc23b43b586e2 0xe3e1b7838e88ef 0xe2a4dec36f1379 0xdbc1c6438b86de) (w 0x7660ca81d8871b 0x76a0eec19503b9 0xdc41dc41db832a 0x182e2eb860a8773)))) (q (q (q (w 0x17c22f7c5d50bdd 0x64c0d845f18baa 0x6be0c981ae8363 0x6d20d9c1930365) (w 0x197c16241b58326 0x2cd63258b3498cf 0x2bd2054c2e50151 0x64c5434c838cba)) (q (w 0x30862eb8c20950f 0x27f235cc0cd0d71 0x6340e149fd8c6a 0xe061b383808387) (w 0x15b21cfc369073d 0x62c0d2456d8ba2 0x2a0e07e8a82834b 0x2b8a644c0491589))) (q (q (w 0x194c5884ae39176 0x2e9e3268ba69623 0x31a25d7c65f175d 0x19345704c698cae) (w 0xc6618c8bf695c3 0x2c8a5c1c6691705 0x82c60d4b238baa 0x107e28f841e97ef)) (q (w 0x302a5afc4d916bd 0xd5c6454c0b8de2 0x1e162e687849837 0x2fc22fdc5cf0bf5) (w 0xa9c6074bf18c9a 0x312e3288c4a981f 0x1a2c5c18b0b15 0x1be400347018e02)))))) (q (q (q (q (q (w 0x1e37f80068df3 0x26200dc7070035 0x1c6404c46ff8e2e 0x1c1e3a481fa8133) (w 0x86a0fdc74d03f5 0x1dc416c421b8ea6 0x1c5e3c983d885b3 0xf6238cc79507b1)) (q (w 0x1e6c1ec47498f32 0xfee3ce83fa87b3 0x12ca211c79f0845 0x1ef4259474d8f72) (w 0x12ce3dd84b28ea7 0x15b23b8c7cd0ad9 0x1f3c2b647938fa2 0x1e563ef86228adb))) (q (q (w 0x1a22311c7e10c45 0x201c37f46898fe2 0x108e40384228dff 0xb6200dc7fb0035) (w 0x1fec3a642d98ff6 0x1e563fd87948e9b 0x2621fdc7db07f5 0x1f243a940998f92)) (q (w 0x1cae3c0872a8ea7 0x1c5a38ac7810e29 0x1fcc34447178fe6 0x1cd63fa87348d13) (w 0x1c1a37cc7f50df1 0x1fd438c47078fea 0x1c763f1871c8e33 0x1cf239bc7e30e6d)))) (q (q (q (w 0x1f8c3b5473d8fc6 0x1e063f1878a8ed7 0x1e1a3b8c7e30ee1 0x1f5400347878faa) (w 0x7ee3ea81fa800f 0x1e32392c7c10e49 0x1f04380478b8f82 0x1d263e087488e03)) (q (w 0x1d0a393c77f0e4d 0x1dfc3b747438efe 0x1dfe49580128edf 0x4a1f1c3e30025) (w 0xdbc009437386e6 0x1e36445801286df 0x4a1b2c3650025 0xdd4009437186e2))) (q (q (w 0xf761ee801286eb 0x4a1f4c3e90025 0x248c00947999186 0x1e7648980128f37) (w 0x4a3cfc9170025 0x24dc00947b99266 0x1ef648d80128f77 0x4a3e0c8f90025)) (q (w 0x247c00947c9924e 0x1f3e46f80128f9b 0x4a3e8c8230025 0x441f640139086) (w 0x1f5644783ec8023 0x1f52006c00d07d9 0x22bc3bf43ed915e 0x2a60cb80a88eff))))) (q (q (q (q (w 0xd923c6c1890f19 0x6641ba4365911a 0x1e4e0c8879286eb 0x1dc22b6c1910ad9) (w 0x21fc3cc47718322 0x1e6e451879a8f33 0x1e7a3cec8930f39 0x22dc3dc479f912e)) (q (w 0x1eee45d87ba8f73 0x1f023dec89b0f79 0x229c3e447c1910e 0x1f3644f87cc8f93) (w 0x1f423e7c8830f9d 0x20e400947d19032 0xc6632883188027 0x306a3eacb830579))) (q (q (w 0xd9c3c247db86a2 0x1f7e3718bf08f0b 0x1e923f0c66b181d 0xa2c0cf826b04d2) (w 0x2e940d847e38522 0x4454a47f18542 0xdba3f9c995001a 0x2a523fac0f301d2)) (q (w 0x167a3fdc0f301d2 0x20660e688078cd2 0x2044411cb87055d 0xcb461582cb1073) (w 0x32421c0df04ce 0x1aca445c5250a5e 0x22ee2f7888f845a 0x123424584070c72)))) (q (q (q (w 0x124e27784930c9e 0x230e0f8821d0369 0x277a46fc1cf1912 0xa8247cc32d0596) (w 0x29fa489c1ab04ea 0x3143cc4917868a 0x1fd41b883d09237 0x23a23fac0e901e6)) (q (w 0x16e44c3491f8b72 0x249e2dc89029247 0x24ae2dc85c5127d 0x24ce4a885bf1271) (w 0x254249bc5b91309 0x72c1b94b838b72 0x22ec3574bf19572 0x303e238836e9177))) (q (q (w 0x306e24484071175 0x13bc32789e10d16 0x23842df88e89917 0x9ac08b86fe9923) (w 0x5a43f5816a822f 0x277a036c16b00da 0x1e62135c2670e16 0x26ba37fc0f301d2)) (q (w 0x3a43e7470b93ae 0x7342cd47eb81e6 0x2dd610f8b749927 0xd041b04c958db6) (w 0x31523edcc850fb6 0xd8c1ae825904be 0x326619c8360992f 0x326e64b8c8504b2))))))))) (q (q (q (q (q (q (q (q (w 0x2223edc7db06b9 0x83a64ec23f0496 0xd7418c823f17ee 0x2ccc0ae4c9f86c6) (w 0x119458e4ca18536 0x8a42f74b1d88ce 0x88c5444ca38816 0x2dba544c6b50d66)) (q (w 0x1b6237ec6fd0c3a 0x194464f4b6f8d16 0x9641074c9f861e 0x144455b4ca584be) (w 0x10fc22083d8956f 0x32a631c84a8994f 0x22cc4ca8ca5105d 0x133c28c83d89957))) (q (q (w 0x329e653855b0ab2 0xb02656c26f055d 0x171c62e4caf8676 0x131c28885549963) (w 0x32d63318b6e9967 0x32de487834310c5 0x32dc19d833d10f5 0x27ac4da847c996f)) (q (w 0x15543e287c3144e 0x32ee29a87f29973 0x329a65ec68f0d65 0x1bc0bd4ca79966) (w 0x14fc1a18cb49967 0x8740d84cbf8dc6 0x330e12f80689983 0x1b12662c40900d1)))) (q (q (q (w 0xf32663c32d0a36 0x102c3594cc9874a 0x33361d089be9997 0x1acc20584e70fe5) (w 0x28fa667c68b1482 0x14dc3f94cd189f2 0x35c2534cd38a7a 0x335e0dd82b099ab)) (q (w 0x22266cc6e316dd 0xc9c3614cdb80ba 0x21141d3884e864f 0x337e386816899bb) (w 0x17342e986a1132d 0x338e33f8c3899c3 0x1bca17dc77305f5 0x1dce1b18359067a))) (q (q (w 0x1df217dc71705f5 0x3396169833103f6 0x1a7a673c4090719 0x14f42524ce98ba6) (w 0x33b634186a299d7 0xd9c23d42f185e2 0x1b8c5204cef86d6 0x33a62e68ce899e3)) (q (w 0x33ce328830f151d 0x33d6328830f1481 0x33de328830f1709 0x33e62e985cf0d7d) (w 0x1e6a67dc3a70b31 0x28d267ec011001a 0x19ac1624cff88da 0x340e0c9836e9a03))))) (q (q (q (q (w 0x141a682c6870d81 0x232683c48f080a 0x441b8415182a2 0xfc41f989b29a13) (w 0x4400687bc87e3 0x2e9463d49b392ce 0x31ee32b82750196 0x19ac1d481030951)) (q (w 0x343634786b69a17 0xf4a687c32b0e9d 0x10141c64d11874e 0x32c689c48d091e) (w 0x11ec2bb869e8197 0x2d8a68aca27138e 0x346628d8d178cfe 0x346e28c85110e91))) (q (q (w 0x144628c85110f2d 0x311c5ee824d0f69 0x64c14e4c479892 0x18ec1504d1d832e) (w 0x3486268890c9a3f 0x255c4358c47104d 0xea46844d23912e 0x10c1e94d098742)) (q (w 0x2a441c783d09a4b 0x166412481d89a4f 0x28a42414d298b3e 0xf4c548845a9a57) (w 0x34be21383d29a5b 0x1a9a698c38f0795 0x28a423e4d3385d6 0x9343044d358aaa)))) (q (q (q (w 0x32d665a8b191a6f 0xf3269cc0290799 0x11d41b94d3b88a2 0x155450a86be9a7b) (w 0x350633f86be9a7f 0x24526a1c4290c15 0x71415f4d4599de 0x352629a84a29a8f)) (q (w 0x15426a5c0a3026d 0xf7c2824d4d8886 0x145c42f45058a16 0x353e068829e8a17) (w 0xa7a6a8c04d1189 0x11142ac4d53861e 0x355e376867a9aab 0x112c2b44d5991ae))) (q (q (w 0x1fa6aec5311ab7 0x149c0bb81750496 0x1bac51b407f87ca 0x20244e38c388dd7) (w 0x357e3728abe946f 0x10d4125802f0101 0x10340a980689ac3 0x54e045808f0442)) (q (w 0x15ac08981111ac2 0x358622a804d0ad2 0x23326b1c649091d 0x30b446a8d658b72) (w 0x35a602387989acf 0x35ae08681110186 0xd8c11f831904c5 0x18dc2c14d6d861e)))))) (q (q (q (q (q (w 0xd8c2f4821d0d62 0xce41998c85041e 0x35b445e82cb117e 0x1bbc6b38d610c9a) (w 0x30b446a887f11a6 0x4440608d689ac3 0x301a6b3c6ff021a 0x30dc46487e1074e)) (q (w 0x246c13c80a1118e 0x43408880470f32 0x236437f8d671076 0xc8416588bf067a) (w 0x349c4de8582986f 0x88c10e87f907a2 0x15a4185844f06c6 0x148446c86e9066e))) (q (q (w 0xdc4648c110a1a 0x20ec3cc84dd01ea 0x33406880c3020e 0x21fc46980af14a6) (w 0x26f645e8d6b01ae 0x1ba419b830b1811 0x302454988d89813 0x3ac63d88c9118e)) (q (w 0x44c0238799014e 0x35ac37f88bf137a 0x358446b8c37117a 0x30b446a887f11a6) (w 0x194415249bd90be 0x233261bc6ef054b 0x16b42dc88cf17ea 0xd843da8243047a)))) (q (q (q (w 0x2a4c46c86e906ba 0x31ec4638c3711ae 0x3ac16588c9117a 0x1bfc3cc88bf014e) (w 0x234c0868113008e 0x217c61688d510fe 0x90c3da4bf5937a 0x1ba436d835d06c2)) (q (w 0x2a4c60888d90a1a 0x22fc26e80f51192 0x1bfc06b883b0f32 0x294c6b580cd0186) (w 0x217c43f88d3117a 0x2fd65fa80af137a 0x19a40ed8c8715fd 0x11c3cc82790582))) (q (q (w 0x359c37f8111057a 0x2fd413f82cb117e 0x26f461688d50d32 0x23343348a7095ff) (w 0x22fc2d685b9119e 0x8f412188bd0596 0xd741b08c85061e 0x26f457f88d70dde)) (q (w 0x30b446a887f11a6 0x5dc21a8b26937b 0x27419d8173057a 0x444023804d0f32) (w 0x1e6257fc0ef021a 0x35ac593c0e701da 0x2bfc45f82cb117a 0x26f661688d5137a))))) (q (q (q (q (w 0x125a57fc02b0f31 0x197c3754bf58a1a 0x3586277848a8dd7 0x44406a800900a5) (w 0x32141ae4d6d821a 0x35be077833b18de 0x1f6e19e86650fb5 0x30d26b8c6ef0cf5)) (q (w 0x43230cc6190c3e 0x30b446a461f81ee 0x26f64de88c50b8a 0x12a4294802d076d) (w 0x9e457f4c35894e 0x3dc16082bd15ff 0x314e0158c529ae7 0xa3a6bac5c51189))) (q (q (w 0x5d26bbc19b0e1e 0x5242ab81150a1a 0x231440d8185088a 0x4440238027007e) (w 0x28cc4e2885f01da 0x1fdc400872b13d6 0x136433f86a31006 0x2afe3738abe9af3)) (q (w 0x235c6bcc2f71af1 0x192455f88d90dda 0x232c16588d50cf6 0x20ec48d80af137a) (w 0x19a46294d7b819e 0x16fc46788cd0ade 0x197c57a4d7d8b66 0x23146be88d51aff)))) (q (q (q (w 0x22fc37f8111008e 0x1e926bdc91b1af6 0x1540df81c10036 0x20ec5c38155056a) (w 0xa0c14288111012 0xbac17782f505ee 0xcb446b89f11356 0x39c051885f0dda)) (q (w 0xddc26282670126 0x123445f88cf0f32 0x123c46c8bd51192 0x320c319865f0cb6) (w 0x19ec57a86490cb2 0x232c46888c110fa 0xa406b803d137a 0x6e6bd8113021a))) (q (q (w 0x43416586ff117d 0x6c46a40939af6 0x27242ab401b8126 0x6fe30d84988127) (w 0xa0e2aa8a130931 0x2d7a3d2c4451189 0x2bea4f8c51b0cfe 0x2d8a509c4d905ee)) (q (w 0x2f4417b8b5f8c36 0x13442aa87c5144e 0x3dc6b981109af7 0xefc23d4d738cd6) (w 0x35cc4648463092e 0x35ec41d8d67118a 0x1f143e18a271382 0x23226bec4d10aaa))))))) (q (q (q (q (q (q (w 0x1b8c3ed4d818a16 0x234c6b98bd51b07 0x1b8c5db4d8590fe 0x20ec6b38d749b0f) (w 0x23242248a9b1b13 0x231c4de88cb1ae6 0x134c6084d8b8036 0x44441d80af01ae)) (q (w 0x23140268d670226 0x35cc4648d850b8a 0x288c57f81109acf 0x145c42f80ef144a) (w 0x359c46b8d7d17aa 0x362c40d8d731192 0x6c46389bd1196 0xbdc5aa88d89447))) (q (q (w 0x2a9441d8a7f1002 0x1e6423e80c1013e 0x43415e802b015e 0x35cc46484630222) (w 0x76c0398172944b 0x614334885f1036 0x27c41d82c10302 0xac3cc80c1013a)) (q (w 0x1bfc088810d057a 0x26f44658a23013f 0x2bfe373867a9447 0x23245ea84630505) (w 0x289406b80f716ab 0x27e04f8aff09a2 0x197c04f8beb11ad 0x26f44658a2311aa)))) (q (q (q (w 0x32e204fc01b118e 0x19fc2688b63050a 0x289606087989447 0x4346b3c81b007e) (w 0x20ec37f81830222 0x6c46389f11446 0xcec42f851b0642 0x232c32f8beb11ae)) (q (w 0x27c19e88d9137a 0x60c6b3883a9447 0x134c6c44d678302 0x4340578d671972) (w 0x235437f851b0222 0xcec46c885f1446 0x232c04f8321067a 0x27e00d88c7137a))) (q (q (w 0x288e07b8ab90951 0x2b326b3c02d0f31 0x196455f86e70686 0x2d4a566c50d17aa) (w 0x134441d85df0956 0x233412182eb1826 0xd8436b835d11ae 0xd0c5f586270c8e)) (q (w 0x234c32c8abf0dce 0x1b0a255c46310fe 0x27044f584990552 0x1a8c142847c8553) (w 0x19fc15487f70f42 0x23646ac846309a2 0xb2c46a8acd0956 0x6c46389bd1196))))) (q (q (q (q (w 0x12ae04f88bf1192 0x235c4e28aff11b1 0x12645a4880f1aae 0x12ac42f80df0a2e) (w 0x26f446588c908c6 0xb2c46a801b118e 0x304a255c09f117e 0x28924edc31113b6)) (q (w 0x44408684a9005a 0x1c244044a2581e2 0x2b362dd88c48e13 0x233c62083a7119a) (w 0x129c28686bf0bea 0x35e43cc84750952 0x27ac4e2885f01e2 0x2e417b86a30fee))) (q (q (w 0x236433f88c709a2 0x2fac46b867b0dce 0x14342a84d738cba 0x289c01687c5094a) (w 0x11d4057847d06e6 0x2894088810d08c2 0x110c5a1885f01e2 0x231c268887f118a)) (q (w 0x35f602383729af3 0x3c4512811108ea 0x30fc5c64a2590fe 0x271440489c70d3e) (w 0x20ec6bc8a2510be 0x1b9c46c867f1ae6 0x2fac46b84d10cf6 0xb2c46a84ab0cba)))) (q (q (q (w 0x6c463809f117e 0x6c200dc9bd1196 0x28c35c89b10caa 0xa414d879904ea) (w 0x33456c830d021a 0x12ae1ca8bd2813f 0x289600d809f1179 0x2e36253842d076d)) (q (w 0x197423a8d738952 0x3616593810c9af3 0xfc6c4c0ed0221 0x36362fa86c49b17) (w 0x362c6c280c30f31 0x21fc46987de9b1f 0x21fc46986e3193e 0x364e19b835c9b23))) (q (q (w 0x61442f8d8f1035 0x3d40884d8f8302 0x365e28b89ae9b2b 0x3ac6ccc85f1192) (w 0x26ba6cdc0d701ce 0x366c0864d9d81be 0x3d46cc4d9b8f32 0x314a6ccc0d701da)) (q (w 0x16cc46786610ade 0x43c02388c51aca 0x1f0c4e08d9b1b32 0x366e4de88cb118e) (w 0x367e46285b3119d 0x198c25483a90766 0x1e6446484611b32 0x2bc0618bef17f6)))))) (q (q (q (q (q (w 0x1f0c51389c11b36 0x235c463883b0f8a 0x22f451288cb1b22 0x206a6c8c9bd0036) (w 0x44401f80470f4a 0x3666061810c8f4b 0x3ac6c04d9b8f32 0x3d46c04da181ce)) (q (w 0x2eb46d0879901da 0x20ec6c788c71b22 0x232c00d88bd144a 0x1e946cd4d81937a) (w 0x134c6c8855b1b02 0x22f4512883b1b1e 0x231c4de88cb0036 0x16cc33388ce8f4b))) (q (q (w 0x35ac01688c50952 0x118423188c90222 0x2eb43e28a2708fa 0x363c6cd810d015e) (w 0xb40884bad89a6 0x2f546c0c4a51ad7 0x2eb66cd8bad0a1a 0x3d46c8c0eb0f31)) (q (w 0x1e945d680d716aa 0x20ec6c788c709a6 0x232c00d88bd144a 0x17e469f47a5937a) (w 0xbe42f0874b1a36 0x271c17886a30d3e 0x19fc2698ca70f8a 0x363c46888c110fa)))) (q (q (q (w 0x231c3258abf11b2 0x1db43b7876b1ab2 0x20ec3d288d505a2 0x22f44de88cb144a) (w 0x18d46a942d18036 0x22f4168865701a2 0x11c08942f98036 0x171446a476b871a)) (q (w 0xe1c4628af50edb 0x281c68184f90ed6 0xa6c320827518d2 0xb4432b80d1053e) (w 0xc3c17c801b117a 0x1e6217cc01b117a 0x1dae08681130052 0x6c23b7c0d108e2))) (q (q (w 0xa845d286430afa 0x43401481128afb 0x15f413a876a8f4b 0x141c25c865701a2) (w 0xbe404f8c69080a 0xb443b78a07137a 0xa0a2bec01b117a 0x23243b7cb630c36)) (q (w 0xa43cc80eb1b42 0x4340898d8f01ae 0x1314175809f1076 0x18cc31a8a07053e) (w 0x3444de88cb0afa 0x6c45e82d10cae 0x43200dc2f911ae 0x19fc68a409f81e2))))) (q (q (q (q (w 0x1bd43c1838085f3 0x1e0e5ac86a68afb 0x156a512c3d7073d 0x20ea5aac1850892) (w 0x1a1c5324b59862a 0x1b14361841d0bf2 0x2eb64e089eb092e 0xa7a653c6870d85)) (q (w 0x196c3394d158cae 0x1cc21c808e9a37 0x166433c859a9aa7 0x36862b785829b37) (w 0x15426d1c9c10931 0x9345d843c38786 0x369623684a89763 0x9c432f8c8118cd))) (q (q (w 0x369e21986089903 0x316a6d4c3950939 0x32360e98601191a 0x36ae18a84fd1409) (w 0x366a18ec31d0aa9 0x1afa6d6c65b0ade 0x88c1ad4daf8bee 0xe4c20f84229b63)) (q (w 0x107e4f589c10bee 0x304a211c46d0911 0xd0c1ae86db0486 0x32941ac4db396d2) (w 0x36de37386d89b6b 0x2a1a6dcc3870911 0x5a26ddcb850666 0xbdc4f74dbd827e)))) (q (q (q (w 0x36924f7c67f09ba 0x11a41414dbf8206 0xab26e0c4c90a1e 0x19ba6e1c18d031e) (w 0x16e44904c5198a2 0x2aae555866e9b8b 0xd8c1ae82e1150d 0x24d433f89309b8f)) (q (w 0x15946e4c6e90dde 0x37364e187e49b97 0x2044386832d02d1 0x33ba0b4c9c50a36) (w 0x9d46814dcf89a2 0x24d26e8c29b053e 0x17cc6d64dd38dce 0x375e37689309bab))) (q (q (w 0x2daa6ecca970515 0x9d41b24ddb8306 0x2aac6e74ddd853e 0x145c0c082829bbf) (w 0x4326f1c0df1bc3 0x37961b2809d0146 0x379e3ee87e50cdd 0x37a625d84bd0ac9)) (q (w 0x27d61b5836913e9 0x16626f5c04d1041 0x37b633085ff0746 0x1eda6f7c1ab0535) (w 0x112c2b14cdf99be 0x199c67d4df18a52 0xda466f849e9be7 0xf41e24cdf86d6)))))))) (q (q (q (q (q (q (q (w 0x2bc3f6810b0f22 0xd9c1b48aaf0cde 0x1e462e588c0878b 0x1b6a6fac1e50b35) (w 0x282c6774df78a5e 0x14ac2b44df993ea 0x21946fc89191bf7 0x441b24ac19582)) (q (w 0x15a4215817a9bfb 0x24646fc88649bff 0x380e05c828a9c03 0x244a702c7e70cdd) (w 0xb2c3374e078caa 0x382e628849a9c13 0x12a2706c7911221 0x17144884e0f8cce))) (q (q (w 0x384e18a86b49c23 0x43a70ac0d70219 0x199c51a4e1780a2 0x372e2958dca946b) (w 0x37f270cc3150d65 0x159424583fd084e 0xa6a70dc9290ad6 0x15fc2484dc79b8e)) (q (w 0x387e1c3848e9c3b 0x388632784fd0d6d 0x193434583130d61 0x208c3db4e238bd2) (w 0x389632786749047 0x337e06f851719bd 0xd72713c44d0ad1 0x38ae16e8e2985c2)))) (q (q (q (w 0x38b6253842d0951 0xd741b1823f1565 0x126a559c929111a 0x129a717c36b06d2) (w 0x19145334e318cba 0x42271ac6ed1c67 0x10142474e378096 0x341c2464e39891a)) (q (w 0x38ee37386709a0f 0x1b6271ec64b053d 0x188a173c2e705c2 0x19fc1b6836b04ce) (w 0x3906276848a9c7f 0x129a721c70f0519 0x17ba722c4a3006e 0x8040d84e47880e))) (q (q (w 0xebe1d784a49c93 0x13cc098800d01fe 0x3912725c00909ee 0x12a2726c65d08da) (w 0x19dc088862b005a 0x393e6f2865d01ea 0x32728c4270019 0x12a4252842708e6)) (q (w 0xd432e83d31522 0xd42544e538056 0x395e56181369cab 0x13d400680791509) (w 0x2449481350aca 0x2b0c32d86e505ce 0x241738e570dca 0x2a16372865b1bca))))) (q (q (q (q (w 0x12f42998e2b026d 0x395a561c6e50012 0x2b0c1738a8501da 0x196c6f280090dca) (w 0x1b6431386708dcb 0x2a161a186718cb6 0x20843008c1317e5 0x337c26081830daa)) (q (w 0xc844328137025e 0x1b9c1738671150a 0x45447b8929111a 0x393c48c8de50012) (w 0xb9e372891d0cb6 0x24c45b08a0b1b9d 0xda43248645122a 0xb9c2868e3b0ce3))) (q (q (w 0x393c48c86e5123a 0x19c433b42e78cb6 0x2472372c65b0a2a 0x19ec49a86e50de2) (w 0xb9e727891905ce 0x44a372cc2d1239 0x1140884821808a 0x2a16076817a9417)) (q (w 0x1b62561c07905c2 0x160266fc6d51a6e 0x11c6c44d37870e 0x2fe433f8dd69c57) (w 0x2cdc58a8e3b8a2a 0xdac1b486e7126a 0x2c4c5f2849e962b 0xdac1b48e3b1016)))) (q (q (q (w 0x2c5433d4e3b8a2a 0x246417389250dca 0x1140f942e79c9e 0x393e50c8914962b) (w 0x1f944e08be51c5d 0xa7272bc0470cde 0x8f41ab820f05ca 0x19540f881f51596)) (q (w 0xb2c46088dd0356 0x37140238e57059a 0x37947088929111a 0xb9647b82e7125a) (w 0x334270fc6531c3d 0x39662368e578c9e 0xabc6e6cdcd0cdd 0x130409a4e5b8c3a))) (q (q (w 0x33c5f644c18d1e 0x11c0884bed8c9e 0x3d42e289111cbb 0x99c1658de69cbf) (w 0xd626f3c36d06d6 0x397c4964e619406 0xbdc1454e639232 0x37941728e629ccb)) (q (w 0x397c6f242e585ce 0xb4272fc2e7125a 0xb4607682cd1416 0x2372731c4790cde) (w 0xc5433782cb1896 0x134c51389311082 0x27d46fc87af09a2 0xd9c1b58e6310ca)))))) (q (q (q (q (q (w 0xf1402389109897 0x35c2a682d10222 0x27d4717849710ca 0x1f9451389c119de) (w 0xda423c8c4b0fce 0xb46496891906d6 0xf1602380451c19 0x12ec27c80790019)) (q (w 0x193c1a186b302f6 0x19f417582f71262 0x21041338de70516 0x2bc06880cf11ba) (w 0x245407689290216 0x24d41e287ef0e1e 0x270424b850d166e 0x19bc1b583690fca))) (q (q (w 0xb34505801a878b 0x4221e2c0ed078a 0x2e44708454d808a 0xb2c00d88dd01a2) (w 0x27043f2866f059a 0x24541e2886513ea 0x379472f891905a2 0xb9447b82e7125a)) (q (w 0xb961d583d085a3 0xcfc03b84bd1509 0xb746428135025e 0x13bc32786ef0d66) (w 0xb4448e8929111a 0xf166f280090982 0x32260c6ef0ac9 0x12ec27981351586)))) (q (q (q (w 0x27044fa88650982 0x11fc50c87a10a1a 0xd9c1b5892906d2 0xc3c6e34a858012) (w 0x2a1405780b911ba 0x245442089290dde 0x247447b8de5078a 0x2fd42b243c585a2)) (q (w 0xdac1b487e51382 0x15bc0e78c6c950b 0x38a45594ac38756 0x13dc37783150d6a) (w 0xf16168891d078a 0x15ac2b284071ca1 0x14b40984ab38d5e 0x282435a4bf5897a))) (q (q (w 0x13dc16e86ef1897 0x14a45fa8137001a 0x2449484bd0a5a 0x24a472584c097eb) (w 0x31b425d84c098db 0x37941e2891917ea 0x1e521e2c2d1123a 0x3447274bf584ce)) (q (w 0x99c1454c6d815e 0x1e46022879099df 0x35c07a8e2f1231 0x99c1658e649bf3) (w 0x33c46e88411c1b 0x289c23f891501a2 0x2bc3db87af0e1e 0x1e4408881131bf2))))) (q (q (q (q (w 0xd723c8c36706d6 0xabc097832105ba 0x2408880d701da 0x1f7433f89350dd2) (w 0xbdc14587551386 0x237442082670596 0xdac05780d1019e 0x1e44488804706da)) (q (w 0x1594227888a825f 0x4bc0894e299372 0x4be3c88911008e 0x32714c6e91c51) (w 0x131427a8ac10896 0x24a43748de91c52 0x24d433f8de69583 0x11c56c88dd1582))) (q (q (w 0x4bc48a87911222 0x3d40768e009583 0x2b0442084dd0222 0x2444023812f122a) (w 0xe141e6412f8f22 0x13c46a24791889e 0x4bc4984ac1898a 0x24b4168891d078a)) (q (w 0x4be47b8de505ce 0x122a168c0af155d 0xf1606882e7870e 0x30c13a84750159) (w 0x2ac40064ad981d6 0x11c42464ab193f6 0x379602883d49a8b 0xd826fec00d1bf9)))) (q (q (q (w 0x38a60f78e01848a 0xeba6fec9291bf9 0x1e4455843af81ea 0x1e4602380f50752) (w 0x270423f8df9160d 0xdac3f387e5144e 0xd40f84ab186ce 0x26f40d58b078222)) (q (w 0x11c558866f059a 0x37f42258cc89563 0xf1427084ed070e 0x2ac60238ab1122a) (w 0x2302664c22f0be1 0x9d415081ab0b8e 0x2ac432a83650186 0x11c470f4ab191ee))) (q (q (w 0x392e2b785869bf3 0xd8a558cab11b89 0x2ac47084e4f84c2 0xdac0578aac9563) (w 0x245446e82cb06ce 0x37f429189189ca3 0x14342018427092e 0xdac1b485650ad6)) (q (w 0x1f9449a89c10dd2 0x24c46f3866f0cfe 0x4bc0ac8157062a 0x2ac472888dd0596) (w 0x2aac5604e5191ee 0x237447b82cb1ca2 0x2e45564ac19562 0x2ab6165836706d6))))))) (q (q (q (q (q (q (w 0x24545568ac11081 0x2ab655888dd11ee 0x130a560c64f1b55 0x1b6a6d5c5250d22) (w 0x2462728c4270852 0x386a542ca851b96 0x122c33a846f1566 0x1acc175828b015e)) (q (w 0x24d433f89310c9e 0xb2c1338929150a 0x379c3f7870f0cfa 0x2ab46e482cb0cde) (w 0x23dc55888dd1bce 0x2a162258e108ceb 0x14bc5428dc90ad1 0x24c46fe867f126a))) (q (q (w 0x19d427784e109da 0x237447b8aad1bce 0x1441e946759562 0x122431c86ae950b) (w 0x2ab632783fd0802 0x2ac633a867b1259 0x2ac2559c22d0be1 0x19d633a892d0de2)) (q (w 0x2e9a558c4731c89 0x14471d4dc9843a 0x16bc2d889111182 0x19c433b865b124a) (w 0x247437389350a2a 0x374a338c67b0cea 0x373c46e8aa51c7e 0x320c33b89150c96)))) (q (q (q (w 0x19ec33a891d11ee 0x19c633889190cba 0x167a6e5c4751469 0xe9c32e8d291ca6) (w 0x285e50b86c49b9f 0x19c633d86711bad 0x16023bac71d0ee9 0x14342ac4dd38ade)) (q (w 0x386e2dc892c9baf 0x11c1e84e3b8ce2 0xe1c70f80c507c6 0x24441d08e3b1242) (w 0x19c4496888d0b8a 0xe1c1e54e3f88da 0x139c71f8dfc9ca7 0x10dc36d4e3f89f2))) (q (q (w 0x1b8c097834302fa 0x219449a850d01ae 0x27d459b84971c5e 0xda433787e51382) (w 0x19d448e88f706d6 0x38fc48c8671125a 0x5f627c84e71bfa 0x83c12b81c703e5)) (q (w 0x377413981a7008a 0x344187829f0536 0xb3416588c111ba 0x24b4494888d02fa) (w 0x5f632788f70ce2 0x377607a80eb06c9 0x12a405683a906c9 0x129a71fc12f1bba))))) (q (q (q (q (w 0x397e23686631bba 0x35c731c34302ed 0x27d471788651ccb 0x4bc2868e5f1232) (w 0x24d433787e51382 0x19c44968de70cfe 0x37ac1ea4e5f91ee 0x397c2a884390892)) (q (w 0x24842e28911070e 0x131433a891d1c76 0x24c433787ed1466 0x5f6338892d02fa) (w 0x19c44968e1f1c21 0xd926f5c46d01a2 0x44c1c68e5f808e 0x1b4c71c8deb9bd6))) (q (q (w 0x125c48c846d15b2 0x344097836b06d2 0x11c0854e678cae 0x4bc56c8dea9cd3) (w 0x195c2368e390da6 0x11c43824deb81a2 0x219473289349cd7 0x24644fa8b371c5e)) (q (w 0x4bc1b583691bd6 0x399c2868675123a 0x24b433787e51382 0x5f446e88f70ce2) (w 0x37ae022836482fb 0x23dc1658a5f11b9 0x297e06b8671125a 0x35c52f8e6b1bd5)))) (q (q (q (w 0x34416688c1025e 0x24b447b82cb11ba 0x145c2aa4a5f8ce2 0x270443287c30302) (w 0x1ae471780e71082 0x11c413a89190e0a 0x19d448e812f15b2 0x44a382c65701a2)) (q (w 0x1c146f5884181a2 0x131416588dd14be 0x24b40be82cd1182 0x364a0bec8f70ce2) (w 0x171448880511596 0x2304494888d0dc6 0xb2c46e830f059a 0x11ec51387e70cde))) (q (q (w 0x24541b3836b098a 0x19c449688f702fa 0x297e6ee81108e0b 0x2cdc48c8ad91bd6) (w 0x23743d089c106d2 0xb34460812f0596 0x11ec51387e70cde 0x24541b3836b098a)) (q (w 0x24b433a891d02fa 0x1c1449a88f70ce2 0x364e6f78dc48e0b 0x1c14282830d019a) (w 0xb3416588c111ba 0x11ec51387e70cde 0xdac262817d122a 0x19c4496867506ce)))))) (q (q (q (q (q (w 0x3340ac417d91ee 0x19c46c9892c8e0b 0x399e0e781f09ccb 0x37142d681ab124a) (w 0x24b40618deb06ca 0x39967328e6b8ce2 0x19540fa89131bd5 0x95c7358dc50356)) (q (w 0x24a44468e650f6a 0x2452489c671125a 0x377c4888921078a 0x230416685cb0b82) (w 0x24b433a891d1226 0x24c40be88f70ce2 0x39963208a069227 0x5f4246862d1c7d))) (q (q (w 0x14347314e3f88da 0x125c731c86501ae 0x24b2735c9f51c5e 0xd92736c6710b8a) (w 0x38fc0628ddd153a 0x24542368e6d1222 0x244c46e82cb1bbe 0x19d448e893111ee)) (q (w 0x248254ec671125a 0x12241c38e3b9c76 0x5f42368a9d0c4a 0x23741658ddf122a) (w 0x247449888f71226 0x2444338892d0cea 0x27047354a9d9cda 0x19bc33f87e5126a)))) (q (q (q (w 0xb2c54e89191bce 0xda4498891311ba 0x19c4496812f06d6 0x398c49a491391ee) (w 0x2cdc4fa8e2f092e 0xda433787e51382 0x247447b812f06d6 0x4be338892d0cea)) (q (w 0x14541b3836918d9 0x23744898a11126a 0x19c449688f70596 0x364c33a891d02fa) (w 0xb2c46088dd061e 0x244c47b812f059a 0xac2097c671125a 0x34453e417d81ae))) (q (q (w 0x108e1c384228ceb 0x377451a85ad1249 0x19c449685c51222 0x129246ec12f1232) (w 0x34246fe80471a5e 0x22341c28ddd06ca 0x17144888e3b1252 0x11cc23a8671125a)) (q (w 0x2236097891911ba 0x37f41d08e5f07a1 0x11cc44685810bce 0x244446e863d08ea) (w 0x246471d864d0b8a 0x19c44968913025e 0x19c607b8110825f 0x9e423a8a350fc1))))) (q (w 0x297c028804706ca 0x129a446c12f01ee 0x18f42c048dd88e6 0x9e4015836491ef) (w 0x244e09782c1057a 0x37ac494c2790585 0x172c49288c1039a 0x4fac12f0b66)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372529668),(6,1053962173398220935),(8,1053962173398220947),(9,85771705958428),(13,11274756136),(54,26125523834744210752942738446213621525698821931025),(63,68010157743384189075587206),(73,14056855885013754445856),(76,129660319644891343849947155),(79,14429708436),(84,100067639189659),(101,73752887671172173986701459),(113,14462490564662384541702),(139,1022563257384520706310814203923),(140,25942836127355921462632720756362311845709443399697),(141,15099961385),(151,1491011),(168,66800826171962781559038094),(169,8154397711225463095432),(180,314474552489265612859512143894),(190,11437661400033671921702),(210,10773348923201055662084),(215,98967590600869),(216,125355869667493),(217,125356406538405),(218,125356406571173),(223,1540298698834763798),(225,10847144907794660253702),(236,819750800968704134),(237,1035923583082487942),(238,1035927981531652230),(253,14794766160564486242338),(269,129359047465727611898200076),(309,215420307399721715249061290004),(318,109960827248721),(321,29319919527919614859411478),(330,1013430327111630998),(333,103366241058964),(338,1153060604975792276),(340,1022576860345925811727336153143),(347,1153061708783009975),(348,1117021912418426921),(349,1153056756819443887),(350,104465886920854),(354,1107989974220185750),(360,5497674717354818830392),(364,126035017979635242799349786),(370,1040442027995627655),(371,1031445275242733716),(376,1711436584052023325),(380,126035202730825298622455890),(381,17614096554156082120650568836170743836),(386,8633927506343123763357),(387,9335106447525834768546),(388,9335106447525364908189),(395,1711436584052219964),(396,1153060604975915181),(398,38387896215219308503482400),(403,14093884496543291498527),(411,1148546560659128482),(418,9408893424920318804130),(434,9798991939),(439,108312768168070),(440,109412279795846),(441,116009349562502),(442,15234908294),(448,11953940561512800755716),(453,116561924391109),(454,125358017413317),(455,125358554316997),(463,12027736546106405347334),(471,122060220784775),(474,963883583378350214),(475,1035941177416278150),(476,1035945575462789254),(477,1035945575865442438),(481,12986944728738600394821),(482,1031445275242733749),(492,15053020595190753755202),(494,112710814679174),(497,113810326306950),(500,120407396073606),(502,119860593524899),(504,114860497212360430753292365),(509,128452353245149422426816524),(527,124826276771591383612514377),(528,968384434159239314),(529,9003042553245638238409),(547,2150183033198643116711202311913476),(571,981902380739747986),(581,120960574849172),(585,9445872501804441968788),(594,122060220711062),(597,255044968012293734397047472150),(601,126941712488478997090025498),(608,139103322226908),(642,1135030266232471708),(645,6198817630840223883304),(648,119688342092277903713206338),(678,92918800089223),(686,17180385341),(687,140753528930479),(694,1819510331262394434),(702,2028429149014349121198275170451460),(706,129757741613220),(709,231981141728482844655400983932343267865469223761395716),(759,130307430383788),(760,138554371571884),(765,2576140873485644109582156943425570),(766,1117018059967111209),(771,139654017630414),(772,131407076245678),(773,139654017433774),(780,309517654471344368206515503124),(783,14429905044),(785,1927607717301207090),(824,14429905032),(826,1098999269787607221),(828,1121523314164293729),(829,2097401),(836,14352134411077055889466),(843,1144052860663316666),(858,1153060608667254972),(860,134152566751389),(873,118211795779765),(877,1153061708313116862),(878,8486322015906839584791),(882,16710893635),(885,139104932864183),(890,14351864145614343290884),(891,8191210140077953040531),(892,14499438098204019703812),(893,14647012050793696116740),(894,37782326446705681700921364),(895,100616589467688),(896,14942159955973048942596),(897,15089733908562725355524),(898,990895284262510746),(899,14499618255385133416482),(900,1724947384947744860),(901,314465182945363842492390629398),(902,3547423),(903,3547445),(904,4686035998007800537158),(905,100616455315606),(906,3547409),(907,14352044320389790793794),(908,14499618272979467206722),(910,3252501),(913,3350807),(914,3318043),(915,3350811),(916,3514653),(917,3547421),(918,4686036000207293366332),(921,131401304367238),(922,3219749),(923,3252517),(926,3252519),(927,3285287),(929,3350823),(932,14942340130748496445506),(933,14610298719827390726178),(934,126035018123768025208995866),(935,14905446625006743552034),(936,15089914065743839068194),(937,129661795582611912733114394),(939,3416373),(940,11400650838089163833364),(942,104466222489745),(943,1108007568553975958),(945,3137847),(948,309512818251412942844479176724),(949,92368910041128),(950,136350716731432),(951,309514329740872988338164072470),(952,1787985133870800962),(953,9298276029015122174128),(954,2597141),(959,15771779206),(960,3252551),(961,37782916796576829731733536),(962,37782953658532082641051652),(963,3285317),(965,3318087),(966,9798991907),(968,8634107674520226177159),(969,1837524729771876418),(970,1878068121400131634),(971,14610298737421724516418),(972,92368775725096),(973,125354124558436),(974,109960961769544),(975,116558031536212),(977,15385147558010427047996),(978,1212551),(980,12282224788),(982,16711999701),(984,1724930340168548374),(986,1053946228801650850),(988,138548264091772),(989,139647775719550),(990,117657543163990),(992,100065357119542),(995,23690420280),(996,126453636186214),(998,123155101302880),(999,98965845491764),(1000,80274013601808),(1001,3449189),(1002,8634116662475879710870),(1004,3481969),(1005,9445881522748195791010),(1006,1860053722890649650),(1007,9408979016955825922210),(1008,8486470663287281696936),(1009,3434459051264638490172088500874364156452700166),(1012,3121529),(1013,100617394774068),(1016,9003038028203050729620),(1017,1117012568181407864),(1018,905324141288284296),(1020,124807187701924),(1021,136351724003448),(1026,4686035992510107918365),(1027,1040455772025577638),(1036,1040455772025577641),(1040,11342610567),(1041,12654745688531666354198),(1052,14130485214428430483478),(1056,14295670920),(1057,38388007003766291043885087),(1070,86871217586206),(1075,10134143006),(1093,9408893443614701092999),(1094,14430052419),(1095,77380587633871627382128813),(1117,77380587633871626778149068),(1121,8412526042862604042376),(1134,1108007568822427798),(1135,69823878703364938885300359),(1147,1099008066820137156),(1148,93696437038111870624899103),(1161,1107989972005232707),(1163,77077654900915705845399702),(1165,959359089606967336),(1167,125356406153268),(1169,139653278580857),(1171,125356540370998),(1172,1107986124788383891),(1173,15302459513),(1175,1116992775226073129),(1177,1026937276695781460),(1179,138553766936697),(1234,12618036868861838114889),(1235,126456051998774),(1236,1116992766971650089),(1237,1720444885033271358),(1238,14093884498192558907423),(1239,1540282755446382614),(1240,779213455781740692),(1241,981902380337037398),(1242,1720444882952806462),(1243,140200014946463),(1244,140202833838288),(1245,108313439240333),(1246,123706332880936),(1247,1148536116574019782),(1248,3383639),(1249,3383607),(1250,14093884498192760234015),(1251,3416445),(1252,3121505),(1253,37783433354953239219109968),(1254,37783433354953239219109920),(1255,130857387319462),(1256,1720444884832018494),(1257,1153061708313116883),(1258,945879886450947030959788580886),(1259,103670074928321627548999702),(1260,1540282755446104086),(1261,633902378359595184376893423773),(1262,11437260579666835972118),(1263,93694961032856553415680031),(1264,9445881522748330311893),(1265,1531274456680013844),(1266,1148539965200285846),(1267,140202162667679),(1268,9261364533069014925476),(1269,3383679),(1270,3137917),(1271,38388006882168002063015965),(1272,4686035998005518393373),(1273,5152346095370369300684856124219412),(1274,9076473699533872242755),(1275,12617964806318856790047),(1276,4685864854622810071071),(1277,1013428127551529110),(1278,135802303979668),(1279,134702322122872),(1280,9445872512251077689564),(1281,1053947327709200543),(1282,1148557009576755388),(1283,120960574963893),(1284,1153051811836035277),(1285,11342626951),(1286,141303955308668),(1287,1148505326489878670),(1288,140204712886453),(1289,38388006895683748747452445),(1290,3137889),(1291,38387453493361538668937248),(1292,3468379745758919294996),(1293,140202833854684),(1294,3121461),(1295,141295700902008),(1296,1098996520874180756),(1297,1108003719122182310),(1298,12027736545556649533446),(1299,3416405),(1300,2892117),(1301,1031441426146705544),(1302,11363739315200122454036),(1303,29319919527919614859722784),(1304,9076838540038265970854),(1305,3514721),(1306,1040449725517078678),(1307,1724947384947744828),(1308,3449173),(1309,1720444884026638419),(1310,846776247359185044),(1311,9003002017000365596873),(1312,9445881522748867313852),(1313,6863004042621361627236),(1314,999917328266346631),(1315,1026943868463800416),(1316,81919253839900),(1317,8633913993345218453666),(1318,990909029768831124),(1319,76473782561661419192287373),(1320,136905774579798),(1321,756686656652083240),(1322,900801844728102964),(1323,136905640345652),(1324,819737051435286580),(1325,16712106167),(1326,1116974629257904180),(1328,139104663568468),(1329,1143996227424780340),(1330,2150158270771006118241827568320546),(1331,140754200461527),(1332,139104663568436),(1333,9076622340864785694855),(1334,140754200461495),(1335,1098981675319402643),(1336,1108016365720871078),(1337,1153060609606779061),(1338,140754602557599),(1339,3088693),(1340,20737630264),(1341,544965795038658580),(1342,1098999269787607188),(1343,1148522370866495638),(1344,855784545856962695),(1345,100616656642183),(1346,114362699792553),(1347,1053947328648847525),(1348,5192923329947815094563755007525026),(1349,2576175533993503016825790451154975),(1350,1139527817807241364),(1351,1098981675453816980),(1352,112713432350856),(1353,4686035992510107934751),(1354,136349240836216),(1355,2793781),(1356,12580931688989460824084),(1357,29319661241973535297241117),(1359,1139511323186667668),(1360,855784546259771542),(1361,29319845709414273399390228),(1362,3514709),(1363,11342733448),(1364,3449209),(1365,22885113912),(1366,9445872497405590118605),(1367,4464503925739100766228),(1368,1108007568822427783),(1369,138554371571901),(1370,1013428126947205270),(1371,1720444883154198590),(1372,116010759012502),(1373,7010478902823754031246),(1374,1148518522240155798),(1375,17114800372),(1376,140204712829085),(1377,9408879935013365555335),(1378,1040428282288341127),(1379,8191340744467146784910),(1380,9003074083389019955364),(1381,99517413531784),(1382,109962437894184),(1383,115465033918152339079282710),(1384,15237582613719651172374),(1385,38386973832971928157290518),(1386,614066016741459404854550765623),(1387,96218610188424),(1388,118209647952019),(1389,703187724824897537175839735820),(1390,116558366670878),(1391,14429905059),(1392,77380587570812985120686244),(1393,139648111198262),(1394,140754468339869),(1395,1697925787183448124),(1396,14020088513049399885853),(1397,959379434061930644),(1398,110510986133649),(1399,106389051217826614903808017),(1400,116561655144532),(1401,13490110609),(1402,16712122581),(1403,1711489362825265212),(1404,7896021713497137275014),(1405,4686035996358868451388),(1406,125357748633630),(1407,2089209),(1408,9076897086833086128283),(1409,1711436586065240109),(1410,1157562007659987028),(1411,92919739515015),(1412,9126993941),(1413,1544788004811014224),(1414,14093884498192089202719),(1415,628941247698974383220349649038),(1416,1031448573777617060),(1417,3449175),(1418,96768366002311),(1419,1724930340168548422),(1420,9445881522749001547998),(1421,1711436586065633372),(1422,2150145892881844370974053398265860),(1423,74357940975871238910394519),(1424,76171329700797830322028740),(1425,1135037411916849288),(1426,126457259958313),(1427,92369648279592),(1428,9408947493956987895987),(1429,1878069772278267964),(1430,1589839396126556220),(1431,37783433305410893599178784),(1432,11363464596172743024676),(1433,125355601207437),(1434,1121496924677243028),(1435,12618144956902162448454),(1436,9335151505515361181892),(1437,76473634987712128721838227),(1438,11437260579666835972134),(1439,75566940623001156505264311),(1440,1724931989905834064),(1441,38388006895682650443800607),(1442,841872979896949730667626405970),(1443,5152256973057601479186210794143804),(1444,3514711),(1445,12654718666383810674710),(1446,1720513059183648862),(1447,8633900483645847994530),(1448,1711437685778645084),(1449,12544222866021097578525),(1450,1585320401322614801),(1451,314474552489270129104798400543),(1452,1139514620848177180),(1453,140750106353847),(1454,1535780805556273184),(1455,37782510954696409440813088),(1456,1540282755446382662),(1457,37783433305411993916112928),(1458,1544788004811014176),(1459,1148555905367113890),(1460,9445786904819991306397),(1461,1585320401456857105),(1462,8523364145387318870070),(1463,9445881522749001416894),(1464,140754200477877),(1465,3121493),(1466,9408970012502665863330),(1467,114860497212360430753120276),(1468,841874491054224248954094788690),(1469,38386973855493776128655380),(1470,140750106255527),(1471,8191210155471250104470),(1472,14020088513049064480837),(1473,125358553636948),(1474,1098981675453816996),(1475,3547447),(1476,14020088513048594579485),(1477,70730683680981960566825122),(1478,609136020496080754009288392838),(1479,139653278580809),(1480,13490266260),(1481,1540298698834763846),(1482,37783433282889047305846804),(1483,37783433354950489835978772),(1484,1711436585126035539),(1485,114860497212369227316109332),(1486,16712122549),(1487,8523296573793340145704),(1488,4612068855185597153309),(1489,1121531559225753652),(1490,1098977826827509908),(1491,1139536614974136484),(1492,1720444882952634419),(1493,12544222866021097381908),(1494,4605276764553147228974948024151162194055495714),(1495,1121500773102272671),(1496,1108016912255041711),(1497,1531332181376016466),(1498,38386973855493775927328800),(1499,9445881522749001547966),(1500,12618144956902162473030),(1501,1098995421160833117),(1502,1098995421160382485),(1503,77078245480485829779841183),(1504,38388006873161902185701407),(1505,1540278906014556182),(1506,4612235505416387600413),(1507,113260906135695),(1508,8117414156583860076691),(1509,7674638263315883761806),(1510,1711436584052031539),(1511,940927521757099717952000139284),(1512,12544348966810663952413),(1513,29319919505397767626555414),(1514,9371909852130196578344),(1515,75566940623001156706558099),(1516,129359674799147903906914324),(1517,16712106215),(1518,9445786912517847793809),(1519,554659404659050865896937603208),(1520,38386973832974677473402909),(1521,1228821),(1522,1114135),(1523,9933226007),(1524,67707446857794294348103816),(1525,16980582646),(1526,139102516822173),(1527,12544348967910376710164),(1528,7785350250756844994706),(1529,9445881512299748147345),(1530,15385134050509878386741),(1531,9003038032051945513128),(1532,1720444884832018526),(1533,12544348966810663755796),(1534,1153052908998426768),(1535,136905574064343),(1536,136904298913973),(1537,1108009218089869510),(1538,1108003719121911955),(1539,118210789040275),(1540,77077655090074037624520852),(1541,114857435503222301995532348),(1542,9372062948129113825311),(1543,959382732328419462),(1544,3468402264857574031380),(1545,1053946228331790493),(1546,77380661420849020926410911),(1547,9003074083391569952837),(1548,38388006850642804537008148),(1549,5192923331761572835450359744471250),(1550,1107994922022486151),(1551,614092010897345138692159750264),(1552,139654017376430),(1553,8117414164280978415764),(1554,841874186793267153695102640210),(1555,113260906021007),(1556,31133234447846165530722324),(1557,14093884498192089145375),(1558,2040033),(1559,9445786908669221552285),(1560,1153045214430601417),(1561,1153060607928934601),(1562,609136020865038158979241525385),(1563,1139534412930891924),(1564,1711436586065633340),(1565,9076838540034976899143),(1566,1107986125795221654),(1567,16712122597),(1568,16711999717),(1569,1040435979809603759),(1570,140750240473255),(1571,9445786907568770375825),(1572,9445786911417061073041),(1573,9445872500154838917308),(1574,140753394696365),(1575,1040435979809628310),(1576,23019331640),(1577,1108012517093875847),(1578,8633936514641890214050),(1579,75564874335441879278280861),(1580,1040445876621869191),(1581,140200014921894),(1582,136354743648297),(1583,136349240836137),(1584,1368199),(1585,136354877866025),(1586,136352864600105),(1587,1121500773102297238),(1588,117112082825397),(1589,9408965512753543889007),(1591,140749770711190),(1592,1035944471051493460),(1593,1035945576267300947),(1594,76773726359070265446875294),(1595,77077654900917355112841366),(1596,140200014946454),(1597,64383048432313003744182419),(1598,136904298651829),(1599,9445786904820662419615),(1600,1121500773102297223),(1601,16711868629),(1602,1139539361270186146),(1603,1135011022027219100),(1604,1040442026653720711),(1605,77380661434349924204060882),(1606,77380661402826373730853039),(1607,1108016365720871110),(1608,1026930678283837492),(1609,9076870067985174683817),(1610,633902378396380561943999946914),(1611,9445786911418470383761),(1612,140749770719407),(1613,9445872505100157862033),(1614,860283745827127432),(1615,77380587561805233492656290),(1616,68916889132202542184505492),(1617,130307430523045),(1618,1053944579265675409),(1619,1720444882952634427),(1620,1130538760830238870),(1621,1116994974048518160),(1622,11437260579666835718163),(1623,1107986125593763990),(1624,16644866089),(1625,8191210140077483237511),(1626,633902378470275646622342504654),(1627,105011816611870),(1628,314466089898014508338383159316),(1629,77078171589914098054824056),(1630,9445872510600199241915),(1631,140204712845471),(1632,125356205211813),(1633,918831641232810125),(1634,108313439338637),(1635,14093884489946423025695),(1636,138554371571853),(1637,77380587633871627382005948),(1638,1148536116574019785),(1639,5192928284428571947151971013066872),(1640,9335151496718194417865),(1641,9150589481488032718968),(1642,1108007568553951255),(1643,93693817303195486557224967),(1644,1148557009710989502),(1645,6494033123002691993736),(1646,7932996253789706584092),(1647,77380661420849021262217422),(1648,208924121587772),(1649,1711437685778587708),(1650,311992928758700115104102629406),(1651,125357748953229),(1652,208915598762076),(1653,968387732626989206),(1654,1711436584052031547),(1655,11363464596172743024660),(1656,1148557009576886460),(1657,139100503318676),(1658,1153061709319864501),(1659,139100503318692),(1660,210015244607582),(1661,9076870067985174945993),(1662,8634103167071704154212),(1663,9076838533990817800342),(1664,968378385771700374),(1665,108312969494662),(1666,1720444884026376251),(1667,623995532539951397781544075412),(1668,70730204196258027646017698),(1669,968389382095954055),(1670,9335151509363249086651),(1671,1000293939048353528887267131426),(1672,1040449725382860936),(1673,9003038045797384519828),(1674,959370086871089300),(1675,38388006895683750760775712),(1676,38388006895682649101434911),(1677,140754200461543),(1678,134153036538019),(1679,1130537659036631188),(1680,9297978721614351212598),(1681,9445687828371732676624),(1682,936859236700397703),(1683,1026937276763521160),(1684,74357461319984127709347974),(1685,1589821251701473300),(1686,8265069197059324772488),(1688,8412670175095459225798),(1689,1711471770639106140),(1690,29319919527918515347783700),(1691,9003074083391570354377),(1692,7674750867053080666247),(1693,7564070402610823307400),(1694,118211661283462),(1695,38387896273767753061204000),(1696,1720444885033402462),(1697,139654017458350),(1698,1098999269652856979),(1699,9076653868811560542377),(1700,9408947483511157833926),(1701,981886983952621719),(1702,1585320401457348681),(1703,1098995419684708530),(1704,756684461185761320),(1705,6494042131301458313297),(1706,12986944728737324990481),(1707,2072825),(1708,136900472963112),(1709,1153045214564835529),(1710,1153045213558153375),(1711,140204444647649),(1712,1139534415078654100),(1713,1121513419298078868),(1714,125355600846888),(1715,896308694622478376),(1716,905315893877219368),(1717,13355892871),(1718,64080447947945132453707920),(1719,9445872505100157862047),(1720,16980582625),(1721,74357424376962982666748038),(1722,109962438058024),(1723,15975623494759893843988),(1724,75264118741668453634171014),(1725,37782510954692559136620573),(1726,950370033166598281),(1727,16711852215),(1728,122060220317831),(1729,1148557008905363618),(1730,92369648255016),(1731,1148557009711120574),(1732,10671423623),(1733,10671497351),(1734,1720444883556876350),(1735,6678478012749254500381),(1736,968366288995926056),(1738,14429520007),(1739,12618009843415648559126),(1740,12147933331),(1741,9187586565073077551201),(1742,12617996332616766644255),(1743,1035937876733272104),(1744,1099008066954502308),(1745,1860038328989663254),(1746,1108003720128938134),(1747,131407076384942),(1748,12618036868861838041110),(1749,9408852908469007302810),(1750,1121527164602982497),(1751,1720444884831944783),(1752,1153051809486962861),(1753,77380661348778228520837277),(1754,8633932013791847137425),(1755,9408965514404422205630),(1756,9003042553245503996105),(1757,73753108933009770930413745),(1758,5801001907481576369783034735730710),(1759,9076766475296261464199),(1760,4612122917624860639254),(1761,1396149973103861795),(1762,15301812291),(1763,9445786911418336108692),(1764,1139536614974169261),(1765,1040449724912681107),(1766,20871847992),(1767,616564870247980526487073112232),(1768,9002898420463094104198),(1769,1099008066954502340),(1770,1121523316177100897),(1771,1585389670891126816),(1772,12580949705037439189012),(1773,1585320401456848913),(1776,29319845718422569682706454),(1777,29319845718422571293335581),(1778,114362699776169),(1780,140752589643931),(1781,92918531563587),(1782,1148544913740783817),(1783,1031427680908943508),(1784,1013430876867518665),(1785,1071983720075550921),(1786,74357719596934550607175845),(1787,9445881514501254799550),(1788,1031441426146295955),(1789,1153061707440644304),(1791,77379554490082365961134230),(1792,140749300949159),(1793,93090424327065744601137181),(1794,27918278712),(1795,1031423831812767891),(1796,206716306645045),(1797,4464503924089967542294),(1798,93091900341310668878880788),(1799,1040449725517054102),(1800,13422764099),(1801,1153060608667254941),(1802,1212439),(1803,110512261218452),(1804,9445872513900345000093),(1805,16643825731),(1806,604186376475677435718452682900),(1807,1031441426750709908),(1808,9335178530960543547549),(1809,1153061709319807149),(1810,1139534415078768788),(1811,1153045214564835473),(1812,1153018273375527076),(1813,13490184327),(1814,1108003719927685270),(1816,1121518367436062870),(1817,140754468937943),(1818,16980582615),(1819,92918800089233),(1820,1098995421161300116),(1822,1121499673456427156),(1824,1013427027905642644),(1825,15975132598552018321428),(1826,1108007568553951367),(1827,130307430326444),(1828,125356876300453),(1829,1099005318040944804),(1830,1121518367436087431),(1831,140750106206353),(1832,1153061706366836926),(1833,1031441426616492230),(1834,9076766473646993891463),(1835,1139527817807634633),(1836,1139528917520589001),(1837,4538444011776080535574),(1838,13490110599),(1840,8633922999994583105695),(1842,120960574726323),(1843,1040424433662099591),(1844,110510986133639)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30fc496888d1c21 0x442446c12f0cd6 0x32dc33280ef1226 0x145428b893510ca) (w 0x223448c812f054e 0x244e074836490cb 0x43408989358052 0x4bc1b38a19015e)) (q (w 0x246448e836910ca 0x24d40974865911a 0x11c2e58910911b 0x3146f583651182) (w 0x2454446810d1433 0x3cc1b2488d90ca 0x22340898111018a 0xd960978865122a))) (q (q (w 0x44409780f31225 0x11fc50c891490cb 0x1f9c513810d015e 0x2236432836706d6) (w 0x16cc4fa86691249 0x46c4de80511222 0xd94097888d0cde 0x4bc432893510ca)) (q (w 0x21960e681f086cb 0x3972446c0c51bf1 0x197c61f491181e6 0x4bc1b2892d1227) (w 0x24565f1847e86cb 0x159a49ac0af1c29 0x1b9c61049bd8dd2 0x366c40c8bb113eb)))) (q (q (q (w 0x249446086290c5a 0x16942de86770cf6 0xd94097865f1242 0x24861b289211c36) (w 0x442492c33d0579 0x24843724a1980a2 0x24b41b28dc48dcb 0x190416043658dca)) (q (w 0x13bc32784888dcb 0x13bc37089e09243 0x2a760e682c294bf 0x31b606886570541) (w 0x19ac015802d1445 0x1d7a697c1111447 0x36c4520475f8cd6 0x371626286b69b27))) (q (q (w 0x377613886550541 0x19540d580c30541 0x2efe3328bbe9bbf 0x37726f3c12905d1) (w 0x49c1744ddd8356 0x37e64ec82b09bd7 0x255c00680110f3d 0x3846061879e9bfb)) (q (w 0x129425383b31a79 0x3043cf4d3d8cce 0x38be121860a9c37 0x38ee0d582730539) (w 0xafa525c2571495 0x196c5f54e3f8cd2 0x382e2318e0a9cbf 0x2d72243c487071d))))) (q (q (q (q (w 0x2d762698b530302 0xf62731c6610b31 0x33fa1fcc3f9095e 0x19a459f44af8cce) (w 0xc941958a64967f 0x134433f89cc99ff 0x39ae2b78818939b 0x39b6268867f1a7d)) (q (w 0xc2610783091a19 0x343605980bb0e05 0x4d2737c4d10f45 0x113c006413585c2) (w 0xb6c1074e718896 0x1acc357822d1ce7 0x5438183f89ceb 0xa24351828b0d42))) (q (q (w 0xbc077807c87f3 0x108a03ecc27057a 0x11cc6a444238ca6 0x3b40854d498cc6) (w 0x4d609a81749cef 0x2ba633f82f715d1 0x39e622281830ab1 0x69251fc4ed147d)) (q (w 0x1c0439b80e119ae 0x1a9a66bc74f0e96 0x10dc3044e7b842e 0x39ec1444e7d849e) (w 0x39ee4e3875705ea 0x304c4ed863b0575 0x199419e86e906ba 0xac4012849a8577)))) (q (q (q (w 0x1fbc3f28b871382 0x10541cf4e7f81c2 0x3a0e073878c9d03 0x37c3b38b49135d) (w 0x3a43c6476793be 0x6345ab88851d0b 0x216a5abc029031e 0x44c0148b571d06)) (q (w 0x3cc7424b57821a 0x22745ab88b49d07 0x1b9c37886ed1172 0x21f46ee88a096af) (w 0x351a742c5b50b4e 0x146c2aa4d478672 0x3a2632f8b9c9d0f 0x29aa745c0f70951))) (q (q (w 0xa5c6dd4a6b8206 0x11415e81f303e2 0x22ac061878d0396 0x3a244588e850c4a) (w 0x36ee7418669114a 0x22ac0c487b50535 0x3a366dd8e83187a 0x62474681a718a9)) (q (w 0x3a0c1628c3d1156 0x30c3c64c559b76 0xb0c0e58c551d1b 0x31561388dbb1d06) (w 0x22c43348e851149 0x3a0c61e4dbb9d12 0x74c5384c3d9b76 0x74c19c82be94e3)))))) (q (q (q (q (q (w 0xe4401d4dbb8cd2 0xce474182bc9d0b 0x3a3c0e88e8c9d1f 0x145c42d4c3d987a) (w 0xb0c0eb8e8c9d1f 0x195474187b5151e 0x170445288a10cd2 0x9c445581890b6a)) (q (w 0x315443e8e891162 0x60465c4c3d987a 0x28ec24c4c5589a6 0x13cc2f786b09477) (w 0xc1c7468dd09d13 0x7c42c381c9039e 0x6ac5884e918ade 0x292c0e481ee9d27))) (q (q (w 0x22940d58e3b041e 0x17a42e385ad10fa 0xc3c32888ab0312 0x3a5e0d68ba69d2b) (w 0x22c274cc46d1c3d 0x6ac7484e9b8cde 0x21f445288a100a2 0x171c2d685b91122)) (q (w 0x194445581890b8a 0x331a748c67b1162 0x6ac5644e9d8bea 0x33ee2b78cfa9593) (w 0x7ba74fc18516d5 0x3a545644ea1834e 0x171c2dc887d1142 0x194418786ed1162)))) (q (q (q (w 0x3a4c4504ac99d22 0x299a748c8951122 0x101c1c54e938c96 0x1b7c31c84ac9d2b) (w 0x3a9632e8b9c9d47 0x6440c784630f29 0x19fc28a8bf89d4f 0x196432d88b9114a)) (q (w 0x19fc28a86be9d53 0x2dc63738b709d57 0x16947538e9110f9 0x229440485b10b5e) (w 0x2e74318865b1d52 0x226456488b50cfe 0x3a46616889d1d4a 0x22e45b8c65916e1))) (q (q (w 0x13444f14e919d22 0x3abe2688d4c9d5b 0x3ac674885c51161 0x28d407a80eb0f19) (w 0x32759ceb11122 0x12945488eb58866 0xa7c74680f5008e 0x16642cf82490f6a)) (q (w 0x18ac33388ab0312 0x3acc239863d0c82 0x17144484e8d874e 0x3a444588e8d1d67) (w 0x3ade0688b909d1b 0x33444a8bef106d 0x2b2445a80af01a2 0x31ee2388c7a9d73))))) (q (q (q (q (w 0xac406b8eb90219 0x1fbc3f38b87144e 0x22140c7818d0cde 0x22c47468899187a) (w 0x101c5914e8d9d22 0x2282591c5830b0e 0x3a444588eb98b72 0x15bc0d58b229d77)) (q (w 0x22440288ebb0caa 0x3a34166887d1d62 0x22c45648c3d110a 0xbfc71d4ac99d22) (w 0x16b44584b238caa 0x2b2656488a51d22 0x33c14782f7106d 0x22040c5818f015e))) (q (q (w 0x1eb44584c3d9592 0x3a362d585c1114a 0x30f47468b9110f9 0x228444888950eae) (w 0x1d5c61e88911c3e 0x2bdc2464e8d912a 0x30f44e3864915ef 0x194c57b4e918eae)) (q (w 0x2bdc2df88a095ef 0x22c43ab8c3d138e 0x118474688951d22 0x2bde0c781910f2a) (w 0x3a462cd842f0769 0x1e322a6c0f30a99 0x7342a682c304f2 0x3aee7418eb18cd2)))) (q (q (q (w 0x15341de84950772 0x3aee75d88a48773 0xb3c442887d0b66 0x2b24440818b145a) (w 0x205a75ec757187a 0x21f45a1804b088a 0x221407382c910b6 0x13c444e8e830f1a)) (q (w 0x44c45c8029098a 0x192455f810d091a 0xa1441b8ebd1162 0x1d5c61e8af705ee) (w 0x1e542308e8d112a 0x63c0c88ac91102 0x2bde5ab867a902f 0x63c0c68dcd0561))) (q (q (w 0x2bde57b88b11c2a 0x3a0c75885cb10f9 0x29b2758c5b3114a 0x3ac4458864916ae) (w 0x3a3440b8af7110a 0x11843ab8895187a 0x205e0c781910f2a 0x2bde32983870921)) (q (w 0x22725abce911031 0xeac2cf4e8d9d52 0x30f45c84e91839e 0x3aa63248abe987b) (w 0x21f475485c71161 0x30f633f88b9187a 0x22442e28ea91161 0x30f633f88b9187a))))))) (q (q (q (q (q (q (w 0xaf413c81cb0f19 0x205a758c33d14fe 0x205e3ab8895187a 0x2c3442d4c3d9c0a) (w 0xc8419e833b1172 0x160420083d49c0b 0xe1c2b780511642 0x10042c04ebd8ca6)) (q (w 0x228475e88a49d7f 0x17142dc85ad1122 0x30f4167887d1156 0x225456488810d32) (w 0x2bd46168e8c987b 0x205c4048c3d1162 0x18442a84817912a 0x20243e285151d56))) (q (q (w 0x3a3640b84d1187b 0x3a3475ecaff1171 0x3af2746cc2d113a 0x205c7468ea70cfe) (w 0x21f40578e169d7b 0x35c0c585c714f6 0x3af445882cb0562 0x63c0c68ac91102)) (q (w 0x3b0675e88b11d66 0x1f9475e8e091161 0x2b244408ec11386 0x3b0613b82be9d7b) (w 0x21f44528a4b039a 0x22ac0c485c70b5a 0x381445c83590cca 0x1f9475389eb0cfe)))) (q (q (q (w 0xa24175866f0fce 0x2b24440818b031e 0x29e440b8ebd110a 0x21f47418eb09d87) (w 0x22145648881059e 0x2292741cec31d7a 0x3b160e68eb18b5a 0x3bc4d7852110b5)) (q (w 0x381476282bd01ae 0x19fc3ca87af1012 0x6440c78e831172 0xb3c43e881708c6) (w 0x3af44428ac91102 0x13743b44e059d86 0x62c0c782f70172 0x7ca3b4cac91102))) (q (q (w 0x276c1ae4e8384c2 0x19fc45c833d0dce 0x1da475388370cfa 0x205c45581891d1a) (w 0x221470288b10cbe 0x2d6c52547699d7a 0x22ac0c48ae5102f 0x205e40b836293b7)) (q (w 0x2d6e455818905d6 0x13dc23e80b9106d 0x38165648881098a 0x19343598c6f1909) (w 0x22d445581891142 0x16e406b88850cfa 0x1da42b2850d135e 0x22040c580b914f6))))) (q (q (q (q (w 0x29dc1464e8d9592 0x27043778e8c94ef 0x38140c8818f0fba 0x3a363b488b508c6) (w 0xc84377831506b9 0x1c5c2fb851f0d8a 0xfd426f87bf0d12 0x7e423e847f0962)) (q (w 0x152c4f588a91112 0x118c0c8818f0fba 0x3a3441b8769116a 0x221418a89da8963) (w 0x220416782cb10fa 0x8bc2f744df9592 0x5743268689881e 0xa2417586b30d6a))) (q (q (w 0x137c33787ef0e1e 0x2b24440818b031e 0x20dc25880af0dde 0x1da445a8e051d1a) (w 0x6440c787dd0cfa 0x39ac45044b188c6 0x16fc1dc8717914a 0x3a3c4d743b98b66)) (q (w 0x14408480d701de 0xac21dcc3b91122 0xee444282cb1c2a 0x2b24440818f031a) (w 0x21f21dcc89d1162 0x22c41dc87bf8b8e 0x22c425889c11386 0x63c53b866e8773)))) (q (q (q (w 0x222656488810316 0x22241678a0b10f9 0x29ec3c6888501e6 0x20dc1dc80af0182) (w 0x62c258889d16a6 0x22c4564888108c6 0xe043c387768773 0x2d4c2e285b905fa)) (q (w 0xfd45ad86ef113a 0x63c23e847f051e 0x7e40fb818b0002 0x2214167887d116a) (w 0x12c656488810596 0x12c405785ad1d75 0xb3c165887d110a 0x220423187690cde))) (q (q (w 0xee43aa87e51592 0x62440b43b99162 0x2214167887d1156 0x12c656488810596) (w 0x16b42dc83910e2d 0x1b8c44e88b91772 0x2e414747178dde 0x137c258883705d6)) (q (w 0xb2c43e88850e2e 0x27043f3866f059e 0x1eac3d08a270e1e 0x62c0c788b10772) (w 0x2b244408769116a 0xee4376867b0773 0x22d21dcc769116a 0x2b2258c7691aae)))))) (q (q (q (q (q (w 0x1e3413d84710252 0x4241ac80451496 0xbac3df88ab0312 0x1fbc057870f0512) (w 0x62c0c7866f1112 0x12c445883b9112a 0x37c42d8ac91102 0x370c158832101ae)) (q (w 0x3a6a0c6c18f031a 0x37340c644df8962 0x2fa0c6c4b11162 0x1400082fd0eea) (w 0x22e2000c1f903ee 0x5042aa85150fb6 0x22ac0c48001028a 0xa343b488b50772))) (q (q (w 0x1fb43878a330512 0x62c0c784df0fde 0x6344428ac91102 0x7de213856a800b) (w 0x11bc3468db91175 0x2ab421384590a92 0x13046b7856b0fb6 0x193c45581891936)) (q (w 0x1254002889d09de 0xee444a8769116a 0x22d2002c18d110a 0x63600287690dde) (w 0x50445c85150aa9 0x22d400086e3028a 0x28cc14483b90ed2 0x19bc3f787ed0e1e)))) (q (q (q (w 0x140c6889d1112 0x12c4458818b031e 0x29c2000cac91102 0x139c24440058cd2) (w 0xeec079800d17e2 0x22341e883d5084a 0x16cc4488051070e 0x125445581890b1a)) (q (w 0x22d41dc88950c9e 0x2214167887d0ed2 0x12c445880010596 0x1e320a2cac91102) (w 0x292a0c6c88d0756 0xed460e8b1504ee 0x7342cd842f031a 0x6243348e6b0ade))) (q (q (w 0x23dc66841899156 0x16cc1c485e71122 0x12540c488a5028a 0x22d41dc88950c9e) (w 0x2214167887d0ed2 0x12c445880010596 0x22c475c8ac91102 0x2a5c23e40018962)) (q (w 0x46418898828b 0xe9c1bb83d08313 0x2244452857b00a2 0x16ec2d287d310fa) (w 0x19fc34f87fd0b7a 0x134445088b90bbe 0x22d444e86470dce 0x2fac61686770cf6))))) (q (q (q (q (w 0x226432e81910316 0x6260c488950002 0x3ad20c5c0eb1b95 0x28d42528a9108e6) (w 0x62c3c680f518a6 0x199c2b783a70b32 0x3ac400088991156 0x22c475c81891162)) (q (w 0x6244588eb30312 0x6262798c4a8003 0x574245865319cd 0x1a5c321418d891a) (w 0x2a658080a9024a 0x15b20c7c33d14fd 0xdb43b8419186da 0xdb61b6879283f3))) (q (q (w 0x121a1dcc40f1991 0x192453e440f880a 0x12c62368e30890f 0x384226fc6e31c45) (w 0x195c33a456d81a2 0x19d632d8d9a8af7 0x2ab238bc6531b71 0x19646db476987fe)) (q (w 0x1dd63358dbe8ee3 0x1c123c3c66b14d5 0x195471d4705861a 0x45e05881168f1b) (w 0x31ea065c6570195 0x246bc4793801e 0x1f4e3708c8a8f7f 0x32d23edc64f199d)))) (q (q (q (w 0x95c71448178cc6 0x216e3348c8c906f 0x107a43ec6ef1935 0xf6c22e441f8a3e) (w 0x18c42d0445d88be 0x9d46ef445f8b3a 0x32e23880ca8b3b 0x216a2d0c04911bd)) (q (w 0x136c1f8485b8696 0x107e21e841e87e3 0x10f62da85c112f9 0x29ea440c09b1809) (w 0x133c1ec48858342 0x2c946cf4889898e 0x1a26344815c9123 0xb4c3a585fb03f1))) (q (q (w 0x26ac35f82190476 0x1d344078ce90d3e 0x1ebc5a489c70f2a 0x9bc06d8097135e) (w 0x423182a7025e 0x8ec169874a812f 0x1a7c4d586bf0432 0x2d244e3880f19d2)) (q (w 0xe5c070849b0f5e 0x4bc38d871d0dea 0x343a2fdc001054e 0x1a7c4d5821905a6) (w 0x2d244e3880f19d2 0x1d2a44ac0010f5e 0x1fdc67c869f0432 0xcac3ca87dd1012)))))))) (q (q (q (q (q (q (q (w 0x226600082ab05a6 0xf6405e813b0ea5 0x271c3ca8ce90502 0x22643618809101e) (w 0x125c1c9839506da 0x1bec3808703112a 0x17ec153812f01c2 0x4ec08e45fb8002)) (q (w 0xb4c2fb87490966 0x1c9467489ab0d7e 0x2c4c44a89c7101e 0x17ec4d787af1692) (w 0x118c153812f012e 0xde41be837b1526 0x4ee1b687dc812f 0xe5406d82ab0e06))) (q (q (w 0x125c24c89ab072e 0xa9c09789c113d6 0x25c23e45fb8002 0x17ec3fb87a10d46) (w 0x25e231837b06fa 0x188c3a885df06d9 0xaac169832b0432 0x33e434f86a3072a)) (q (w 0x200424b84991356 0x1e8455289c113d6 0x4231809708f6 0x68e0d1828c812f) (w 0x2c621bdc0010af9 0x101c35a457d8dc2 0x270c4e08df88bf7 0x1a8c5b98bfa8c47)))) (q (q (q (w 0xdca3a9c61d0c42 0x64c32087f1008a 0x22661218d42912b 0x190a44ec98119f9) (w 0x7c2450c68b0cca 0x1eea452c0450396 0x11ea454c0f501d6 0x1c0c1bd83d9099a)) (q (w 0x9bc15848ab8002 0x2e0423d426f81b6 0x22c64e38a2709b6 0x437a871b0179) (w 0x22d60758d98817b 0xfa41b785070921 0x145c4b648b987ba 0x145443d48df8a36))) (q (q (w 0x22e246fc8df10da 0x64c0688657112a 0x1b243638642912b 0x1b260c2882e8d8f) (w 0x2b3a47bc0df0505 0x276e06f8521065a 0x1f32535c1c703d9 0x29de0768a7181ce)) (q (w 0xe3253ec59d0195 0x190471c848f1722 0x34432b8def053e 0x7cc58a8894952f) (w 0x22560d5830d061e 0x32a556c1eb0225 0x6ac0f9889500a2 0x44a44ac0d1155a))))) (q (q (q (q (w 0x2a5c068889503ce 0x292c535820e912b 0x341c45c83eb008a 0xa840cb864104ea) (w 0xc3c17f830d112a 0x34432b8a970616 0x22e63d2836e912b 0x29ae40a81851069)) (q (w 0x29ac0c081831025 0x7de0fb85649027 0x29ae06d80e10179 0x305254bc61b1b5d) (w 0x14944d94aad8686 0x257c37185651866 0x73462d4ac99276 0x2b9e573866e9603))) (q (q (w 0x564125822b1ce5 0x8ae0bb817502ae 0xabc156802101c9 0xa401684a481cb) (w 0x199c1d38c02964b 0x1a1428e86be96b7 0x2e063c7839e96e7 0x2fc608d8a190035)) (q (w 0x300e45d85e90d5d 0x1f8a08cc0010231 0x437a47e38002 0x1e00080068deb) (w 0x2c7237cc0010df1 0x43814b1d8002 0x1bee00086fa8e07 0x1d3a380c0010e01)))) (q (q (q (w 0x4036474f8002 0x1d46000875080db 0x1c1a3a5c0010e95 0x40fd47078002) (w 0x29960008a6483f7 0x2eb2602c00119c9 0x467f4bad8002 0xfe600083f8982b)) (q (w 0x335a625c0011a19 0x30454a40018002 0x1140e581f298f7 0x19dc32d89049917) (w 0x12c4164c8d94b6 0x32d63fd82c29937 0x332648185a71209 0x324a667c7010e9d))) (q (q (w 0x12c0f64c938ade 0x694380873899a3 0x335e28f86c48e73 0x2a5265cc5151971) (w 0x343e64ce59416 0x2f2673c9750022 0x25401187950502 0x26bc00b81410ae6)) (q (w 0x11ec351869f092e 0x289c4e38b1308fa 0x39b475588091016 0x145423183650cfe) (w 0xa0638183d88283 0x129a2b9cc1306c5 0x33f623a866b01f6 0xa322fdc4050bf5)))))) (q (q (q (q (q (w 0x8b40ae4cff8342 0x6545c54d0d845e 0x3d4592810a9717 0x18cc07b82c09a1f) (w 0x3dc3af4d6f8c82 0xa2c00a87388ebf 0x8b46d847398512 0x38e37c80e29af3)) (q (w 0x199c0e783b30b3d 0x2f604a80bc9b33 0x366e289850f0f2d 0xaf448b81c5169d) (w 0x137405c8bce969f 0xa025e7c9c70eae 0x19a454e428186f2 0x367e01b877e953b))) (q (q (w 0x5526d7c3550cf5 0x1dfc02680a300ce 0x214c3d28113021a 0xf8410180af0172) (w 0x36bc2dc89949b63 0x9842e388d29b6f 0xf440e7836e9b73 0x26c24d839108be)) (q (w 0x2e44028811101ae 0x259c45787a11382 0x22be2eb85d91be6 0x16040f286250b35) (w 0x22bc23f83770b0a 0x259c2318db904c6 0x175c1018db11be6 0xd442ec85d50412)))) (q (q (q (w 0x36bc4ca8db71302 0x22be2e2894483cb 0x7960f28daf132a 0x324a6d8c1b70b35) (w 0x194c69b4db78cd2 0xed269bc5d90baa 0x34dc4574db9805a 0x255c6dfc5b91302)) (q (w 0x7966d7899503ca 0xa7c6e8864118d1 0x370e32b80d10f4a 0x372e2ec85d71be9) (w 0x377e2cd80390b31 0x1dfa6fac5d90bae 0x176c14f86430142 0x16e444e45db8bb2))) (q (q (w 0xf846fa85db0caa 0x26541a883eb07ce 0x176e0f288ef1b5e 0x1e063cb8781073d) (w 0x3b42e28e5d1289 0xa7c1a780c30efe 0x176c31286690cc2 0x26541a8820d0412)) (q (w 0xd460f288ef1b5e 0x1dfc1a886351be9 0x794477835104ea 0x19fc28a809683cb) (w 0x7942d6898a86a3 0x176e2d7894483cb 0x36be088809b0225 0xd540f2867b1329))))) (q (q (q (q (w 0x37d60de8b3c83cb 0x30fa4e8c67f13a1 0x16c44694e058cba 0x38562f18a649c23) (w 0xaf2711c0eb0219 0x16b44ca4e2981ee 0x34b271dc67b1c63 0x1446d781111b3e)) (q (w 0x16bc4ca89450de2 0x384413083e70b5a 0x198436b4d9f9c76 0x2e063818b809c23) (w 0x339a71dc19b0b05 0x372a673cc2d0cea 0x17542c285810c4a 0x2bc0894e738bb2))) (q (q (w 0x39cc1bb847f1d1b 0x262c69b895700a2 0xb2c4844e739b3e 0x372c521866911de) (w 0x23ba104c20d0412 0x160c48486550596 0x1754028820910ca 0xb12104c9810bb2)) (q (w 0x23bc32a8271163e 0x234c15c82cf0cd2 0x251469b866f0412 0x7942dc89810b8a) (w 0x12543368d9f1316 0x794673899483cb 0xfac1f383e10bae 0x7966cf898b0bb2)))) (q (q (q (w 0xfac2ec85d719cd 0x367c4c583e107ce 0x171467d89448413 0x199c2eb85b91302) (w 0xf841f383eb1366 0x8244ca8d9f1316 0x6bc2c141e583ca 0x17642ea82030413)) (q (w 0x39cc23189668407 0x260446989571be6 0x16e42e38dbf128a 0x7943f38a270b8a) (w 0x367c4c58ce7132a 0xf841f383eb0bb2 0x36c24c41e58bae 0xae63308d86841b))) (q (q (w 0xb1601b803302f5 0x6a1f0c0e70219 0x31408643e78236 0x3ac062810e90cb) (w 0x27ac5d482ac9213 0x25163f787e5170e 0x2482521c6610dbd 0x3bc0884b1f88da)) (q (w 0x34de13882be99cf 0x1e3a6cfc62d057d 0x39c71b4dbf8e06 0x133434f4dcb8182) (w 0x18d414e4df38d02 0xe472a4e378c4a 0x39ce01c83b69cab 0x2602747c4d10aa9))))))) (q (q (q (q (q (q (w 0x80e46982030b7a 0x341a74dc67f0d41 0x34431986350d72 0x289c5bc4ea795ea) (w 0x3aac0a088091302 0x262c2fa85d508c6 0x26742ec85d70cea 0x1bc44ba84d10dce)) (q (w 0x50633d86ed1332 0x176a2eac65d0ced 0x214c06782031722 0x271c75388ef15d2) (w 0x3aac0a0880912ae 0x26641f585d512ce 0x19d44c585f50dda 0x17642eb86f112ea))) (q (q (w 0x50633d86e7133a 0x50432385a51301 0x1bc44ba86751316 0x50633d85d90bae) (w 0xa42101c05107a1 0x28dc36043eb8336 0x15422eac5f50cfe 0x176622185d78a2a)) (q (w 0x4322edc0cf0a0d 0x35c6d14853819e 0x255e4ec883891df 0x34f24b3cb1717f1) (w 0xfc088497581e2 0x266601983b69303 0xa224cec2eb0515 0x2a5c24b4a3784d2)))) (q (q (q (w 0x6ec37d4b17882a 0x19fc5fc4b798e96 0x3a9e1bb8aae9b47 0x3ac60e187070e75) (w 0x572458c4631161 0x13dc7094eb380ce 0x171c4ca4e138dde 0x5047184eb58282)) (q (w 0x32246d7877e9c63 0x38c44c581e500a2 0x26544578eb511a6 0x2bc5c841418282) (w 0x1dfe0678b9083cb 0x562457c04d011d 0x38437d48d3898a 0x39400387209317))) (q (q (w 0x1c8605d86fa800f 0x3a024cac19b14f5 0x10746a04dbf9b7e 0x3ad628f84971c63) (w 0x167a740ce81092d 0x1a0c3504eb9836e 0x240c67989849d77 0x3b0e09181729d7b)) (q (w 0x7ee17e81fb0eed 0xbf6066830d1941 0x6423bbc0cd153d 0x1bbc1b14a9f8f16) (w 0xb5c3ee4ca1861e 0x3b160eb859e85af 0x2d363598b4d06b9 0xccc19c8195041d))))) (q (q (q (q (w 0x3b1e0a082c10586 0x3b262e985d10fb9 0xf62193c687064d 0x1b14361841d0d0a) (w 0x3b3619d835c9d97 0x162a653c325194d 0x162e0d08267033a 0x1b0e34382d30d85)) (q (w 0x20fa767c7490321 0x13343cb4ed1862a 0xbbc51b4ed389b6 0x11fc1fa837a946f) (w 0xf5c1bd4ed588fa 0x5ec21b86de9daf 0x199419e8cd89db3 0x1b8c377897a9db7))) (q (q (w 0x67417982909dbb 0x3b7e11183588523 0x161a04cc0db0131 0x1af409d4ee18c9a) (w 0x4ee15882af037a 0x1af6332833d0db1 0x1602771c0f30f71 0x36c6564ee58c6e)) (q (w 0x504604835c995b 0x3b9e2f481ae9813 0x83a19bc141066d 0x504501420f8282) (w 0x1f560a087d49407 0xc125b4c14116d1 0x50459043058282 0x1ed60a087b49643)))) (q (q (q (w 0x1f7a609c1411825 0x50461747df8282 0x2a1e0a08a86985f 0x31221a2c1410689) (w 0x50463f4c498282 0x32160a08c8498ff 0x31da183c141060d 0x5045ee4c778282)) (q (w 0x245e0a0891697bb 0x325a64fc141193d 0x5045f94c978282 0x2a260a08a8897e7) (w 0x32652c1411949 0x504008400d8282 0x222e0a0888a8023 0x360a623c141188d))) (q (q (w 0x5046844d838282 0x1e460a087909a13 0x371a6dac1411b69 0x5046d94dc78282) (w 0x21f60a0887c9b67 0x39d215dc1410575 0x5046e74e758282 0x292e0a08a4a9b9f)) (q (w 0xc22738c1411ce1 0x50411543098282 0x39860a08e608457 0x2e2a2b9c1410ae5) (w 0x5045a74b8b8282 0x2d3e0c2855a8283 0x38a16bc26d05ad 0x1ee2071c365012a)))))) (q (q (q (q (q (w 0x90c3da4ee981ce 0x3bae3748c0906c2 0x1ae2776ce7d02f5 0x316c3e04eef8caa) (w 0x194468e8c9e9de3 0xb2c73f4c9f861e 0xc2c19b4ef384ce 0x3bde1b083631deb)) (q (w 0x96c3da833706b9 0xcda77bcef704ae 0x3be61b083630622 0x1f3a77dc1c50f69) (w 0xcda77ec011001a 0x3bfe1ae836304b6 0x3c060d588370f69 0x3bc2781c33f06c1))) (q (q (w 0x3c0cb800b032a 0x280c52583589de3 0xfee02d83fa9e0b 0xd82783c0110f31) (w 0xc0c784c3371496 0x3c2e3718eff0626 0x19441878d1d1dfd 0x6a40fa4f0d8dc6)) (q (w 0x1a3c7444f0f9cc2 0xc645258a891646 0x19441878ca104ae 0xd741998a4a9d13) (w 0x292c64c4f1186c6 0x32667888303190a 0x3b403c813502f5 0x3c4e30e8288826b)))) (q (q (q (w 0x1a8a78ac75106d9 0x64c1504f139e26 0x17c2f74f17832e 0x3c660ae86b700ba) (w 0x392a78dc6e91ded 0x28f278ec6550356 0xd2e1a58345060a 0x3c2251ec0a302b1)) (q (w 0x1ba477f83010622 0x2a060798a808603 0x360a784c0c10f99 0x227c7854d839de2) (w 0x19540d58b849de3 0x18ec0d58f189e3f 0x194418d829f0536 0x3c8605d80e29e33))) (q (q (w 0x1512791c4490aa1 0x3c965b78bb70866 0x4320a0c3450281 0x11240c34f278182) (w 0x3cae224881e9e53 0x221a115c1210455 0x2af60cb8195157a 0x24323a6c6810e99)) (q (w 0x9e454e4ee39dc6 0x3c1e0068f069e5b 0x2a72797c333041d 0x18fc40c4f3184e2) (w 0x8d40e14f33953a 0x3cde1378cad1e6b 0x69c033863b149d 0xa6c0ae829f1e32))))) (q (q (q (q (w 0x73471f4a4f8ca2 0x5e401781769e33 0x3c160918f049e73 0x3ce67828a031e71) (w 0x19a79dcf0502b1 0x5541ac840d04c2 0x3cee7828a031e76 0x5da744c6ef1d11)) (q (w 0xba4107409d813a 0x36260228d889e7b 0x7d279fc1b70569 0x3d060d58b231496) (w 0x8aa7a1c0451ced 0x96c501422b81ce 0x31fa7a2c35d06c6 0xc4c1818f479496))) (q (q (w 0x3d2e3778f499e8a 0x3a22797c3391e5d 0x7b27a6c6511a3a 0xa020e3c1c7008a) (w 0x1d0c0e1428186fa 0x3d3e18282a28e87 0x23ea7a8c5f90d81 0x3c1154f539722)) (q (w 0x39ac6108c928457 0x14c477e4c938cd2 0x221c7a54f558a4e 0x3d660da81ee9eaf) (w 0x1e5a7adc4390ab1 0xcac7654f5d8e7a 0x84c38186fb0e96 0xa2c1fa86c30032)))) (q (q (q (w 0x4bc133847f051a 0x35c06d8be3054e 0x30cc6868eb287eb 0x2bb470986ef09ee) (w 0x95c6094aed862a 0x3ace7888c2f1c27 0x64c4418b351165 0x3b2e610859a966b)) (q (w 0x273c15e824d1841 0x3cce0e68f33153a 0x3b1a63bc7fb18ed 0x60443b4f5f8ff6) (w 0x9c46a387b49ec3 0x3d9673e81789ec7 0x2fe435f8dd511d5 0x3da60d48ba69ecf))) (q (q (w 0x3dae07380ed1529 0x3db622684530fe5 0x365a7b7c261105d 0x2f8c6084d9781be) (w 0x3dce6f188769ee3 0x3dd64a38f6b1431 0x1fa7bbc5310fe5 0x3dac086407f8256)) (q (w 0x3dee0228a949ef3 0x25da7bec5390fe5 0x293a7bfc8b31d12 0x22227c0c30f019a) (w 0x17dc2fc82b50e86 0x1d0e3628ba91b1a 0x13142698f8110a9 0x3e06047882e9753))))))))) (q (q (q (q (q (q (q (q (w 0x11245258045005e 0x15441398af90872 0x1f0c14f8f79021a 0x26bc60889c1015e) (w 0x26827c1c8b3092a 0xc3c7c185151e1a 0x267c7bf89ff1752 0x3dfe5d3820e9753)) (q (w 0x3dfa7c2c3ab1a4d 0x8f4183878d0ff2 0x1443c6c1f103ea 0x39c3e04f7f8356) (w 0x3e26501835c9f0f 0x1eea1a8c4d106a1 0x1143dc4f8b808a 0x1e6c07388709f1b))) (q (q (w 0x160c20385f09f1f 0x3a5674a85829f23 0x282645d8a090d5d 0x17627c9ce2f0b31) (w 0x2a9c3c64f959452 0x3a542c3478d8356 0xf6c1c783ce9f2f 0x117c1218e2f1a86)) (q (w 0x1240e78c890756 0x9cc0d3820e871f 0xc16182829f0536 0x38527ccc6e71321) (w 0x39c3e74e158bc2 0x139427a80109f37 0x230e46181f29f3b 0x1f3a3b8c3430ee1)))) (q (q (q (w 0x8e43604f9f9b5e 0x17fc330857c8473 0x149429787f28afb 0x3df62a08f7c9f43) (w 0x3e5a7d1c4b50a05 0xe940064fa58ff2 0x138c2798efc9f4f 0x3ba60768ee89f53)) (q (w 0x1ee27d5c5f308bd 0x39f45944fad806e 0x3ebe2ff83b49653 0x3ec60bd8e7d0dbd) (w 0x161a594cb2902f5 0x3e1a7d9c6250c62 0x39c3dd4f8781da 0x30741b84fb581da))) (q (q (w 0x77611e81dc983b 0x3ce27dbc1f503e2 0x339279cc25b06ae 0x56a672c10d0182) (w 0x56e12d83571e0a 0x136e26d84cd14c9 0x3ee615882351809 0x2c2e2218b0b1349)) (q (w 0x19fc755860f172d 0x1f142a884d108c6 0x11f43d08a2713d6 0x183e28a84d108c6) (w 0x3b0652583551d81 0x36e21a3c34716fd 0x3a042a84b7f885e 0x324c1a482c69d03))))) (q (q (q (q (w 0x2b544854349839a 0x3d963308f6495ab 0x28a623e8a290aa1 0x2ab254dc1851535) (w 0x1fcc3488de91eca 0x15942b483ff1ca2 0x37a61a185330db6 0x19ca7b2c5250fe5)) (q (w 0x384c5b44fbb8c8e 0x7146d34e139e8a 0x189c62d86bd056e 0x29b43168b010c5a) (w 0x160c0cd828e856f 0x369e616897a9603 0x3eaa7decc2d12dd 0x2a0c54a4fab8722))) (q (q (w 0x2a0e077810d0182 0xa3476a801908fd 0x322a76ac757144e 0x4327dfca8106aa) (w 0x19c0ad4fc198f6 0x10d42a183df09d6 0xd5479c8f0502e6 0xc54787825b04c2)) (q (w 0x2e1c407874282b7 0x26bc60887b71692 0x56c43b80df065a 0x3f04086801d015e) (w 0x22cc49681df092a 0x3c164bb85150d76 0x25da411c823135d 0x1a6450f86ef0a2a)))) (q (q (q (w 0xd2633483489e73 0x1fca760cec103e5 0x21da7e1c4e309e6 0x22cc7a58f0b181a) (w 0x357427187f2981b 0x3f164a38c330aca 0x251a7e3c3b50b45 0x1fca7e4c9771866)) (q (w 0x242a6aecd5d0a4e 0x22227e5c87701be 0x376c43b4fcd9896 0xc541308f45105e) (w 0x1f0c5a9885515ca 0x26bc3d789c1144e 0x31ea7e7c8b308c6 0x25da7e8c10d0b42))) (q (q (w 0xbac0ae4fc59f8a 0x3f147e48d5c9fa7 0x2a226aec977128e 0x3f16572831504ae) (w 0x2eb26dec1431b79 0x3f5655b85510882 0x3f3a7ebc8b31931 0x1aba7ecc87701be)) (q (w 0x19342f383851dca 0xb4c10981fa9dcb 0x3f6e07687ba83f7 0x5b27e6cfcd08f5) (w 0xc00f8727023e 0x17dc15a87431112 0x131c663832d064e 0x47e381836c803f)))))) (q (q (q (q (q (w 0x331a0b6c1830aa5 0x154e28a80df0f62 0x12622c5c19f0b15 0x8fc54447039696) (w 0x162a3a1c35d0e4f 0x1eac3d08b8705ae 0xa340cf811f0592 0x99c3d5870f0516)) (q (w 0xcc1da411f8592 0x118c7ca847c833f 0xcda3d8c4d305af 0x3e5636c8b4b89be) (w 0x2dba7eec3151409 0x3f7e34586d70866 0x2a22626cc4d0bdd 0x2a645a94fe1898a))) (q (q (w 0x2e43d84a998172 0xa061b382808f63 0x208e290832d1045 0x1822148c2910fc5) (w 0x1f0c79147e38492 0x28bc39789c1030e 0x118c5c086f916c2 0x68a0c3c51506ca)) (q (w 0x61a0d1c0bb028a 0x1c0c60880b30376 0x61a397c26708c6 0x61e39780e101b6) (w 0x13fc0d187f30826 0x2a6442a84c509d6 0x355c23181a104ce 0xd9444481868347)))) (q (q (q (w 0x61e1b280bb1896 0x5ec397c077041d 0x1fcc2a1806307ba 0x5740918121024a) (w 0x47a031c8b302b2 0x2f84608802301b6 0x150e05c8b5309a6 0x281420584b50fe5)) (q (w 0x3f7c3008c851482 0x137c19b8b6f0572 0x18a26fc64d1166 0x125405781870826) (w 0x150e231854280c7 0x1c0a411c0df1045 0x1ad2444c0e10376 0x21dc50182230346))) (q (q (w 0x2b9445988230a2a 0x2a6442a831506ba 0x118c16481a104ce 0x75c54a41a39aae) (w 0x137e33084de8447 0x1d0e18a874315c9 0xa9254ccdc91e5d 0x280c7b94dc9819a)) (q (w 0x22cc1ae83630632 0x22cc6e48855061e 0x1f0c477810c9e47 0xb5c2a888ef815e) (w 0xd7411f8a89098a 0x110c42a831515ca 0x193445984630f62 0x3dce26f89a10a2a))))) (q (q (q (q (w 0xd8a411c2671045 0x1254cc35d1532 0xc4c6428f2f0abe 0x304254cc56f1532) (w 0xd74057823f1fc2 0x23c41878ca1186e 0x2a6448580df1046 0x22cc6ae88770a42)) (q (w 0x25dc26f89a10c9a 0x75c13c8a94986f 0x3f8633482bd0582 0x10fc7f1c5f914c9) (w 0xc9c55b86c506fe 0x1f0c407847b0aa2 0x1ebc4e08b49144e 0x2ade0c28d3486ff))) (q (q (w 0x3f527f2cddb105d 0x1e8451389eb0f8a 0x39a27eac46308f6 0x3345378a951ed6) (w 0x60c1414fe7861e 0x9cc4858cab01be 0x273a3bbceef0eee 0x3bbc5c382651e7e)) (q (w 0x26bc2f988550f6e 0x21dc06f85531bc6 0xc847978a031216 0xb5a4e7c8b308c6) (w 0xb5e23185d911de 0x61c3e1843f0aa1 0x208c4d78c111382 0x118c28a82671112)))) (q (q (q (w 0x2ec76b818691df 0x208c5138ed508f6 0x36c23182671112 0xd9428a854311de) (w 0x18445b98780830f 0x23be2a88441162e 0x1ebc3e28809166e 0x99c4448365030e)) (q (w 0x61e2de84630a2a 0x22242a586bb00c5 0x21dc231851504ce 0x390a031c8551046) (w 0x26bc38187b703c2 0x161a0f0c26708c6 0x3f6258bc5811dce 0x68c5b9c8d51e92))) (q (q (w 0x68e28a8d571166 0x3d247e78fd71f95 0x3b5e64c890a9c87 0x22cc2de81a311aa) (w 0x13143a141a39aae 0x24bc2a1818710aa 0x242c326827f06ca 0x14540d189831532)) (q (w 0x2dcc6ab88b3131a 0x68c4c18a991216 0x14546ab898d1166 0x1d0e7b58fd08347) (w 0x27044f587c511dd 0x1e84513802311df 0x2e45a98be11822 0x86a5b9c51508c6))))))) (q (q (q (q (q (q (w 0xa14306861300aa 0x154c1bf8155050e 0x304051832d1046 0x118c3a1810510ee) (w 0x26bc5a48c111216 0x15c42d08fc101ae 0x12542de88d504fe 0x2dcc42a83150a2a)) (q (w 0x28f210dc947131a 0x3f043a181050182 0x13142698855062a 0x23542d084950436) (w 0x9fc2b889470b7a 0x734760421b931a 0x14410d82878cd2 0x263445985bd11aa))) (q (q (w 0xc84031421b928e 0x131428a81e10e16 0x193458b4063830e 0x2bc08f847e830f) (w 0x36c0c38377021a 0x21dc18a8f6b00c6 0x150c411888910aa 0x145413f88d5125e)) (q (w 0x86c4c1856f08c6 0x99c4c683650346 0x1542031cd571216 0x1f0c4078611003e) (w 0x2d242a98b870e1a 0x26bc43b87b71382 0x4e478280d71ed6 0x77c28a854b08c6)))) (q (q (q (w 0x134c5b9411f80a2 0x99c08f806283c3 0x86c4c189471216 0xd940d181e110aa) (w 0x2eb43d040639aae 0x3f5423f84cf098e 0xddc0868211015e 0x3f840c383211e5e)) (q (w 0x15bc03187fb1e66 0x14540d1821b1306 0x2634459836508c6 0x18e35d8d5704fe) (w 0x23541f38c371961 0x168208fc9770dde 0x41427b8fc50c9a 0x286464c8daf01aa))) (q (q (w 0x357408f80511722 0x11e403189770dde 0x9fc4c688b3092a 0x2352031cd57128e) (w 0x268426f8cb11e16 0x22cc34c8063143e 0x17f2031cd57131a 0x145472188d51ee6)) (q (w 0x13dc7e241a39166 0xa3c0cd8e4a8437 0x304423f8dbd06ee 0x289c10d88550172) (w 0x1edc3d7870d0e1e 0x37c1968267135e 0x303432688771216 0x23544c18f491932))))) (q (q (q (q (w 0x68c4bb85c90b76 0x68e6ab88b308c6 0x242a00fc267003d 0x1c34407801f0ff6) (w 0x21dc3db8b49170e 0x339406b8f6b135e 0x1ec446a885505ae 0x1bbc79c89770b92)) (q (w 0x7e6ab83650346 0x137c0d1c5bb1305 0x18c00f8a1f1342 0x7e6ab898d0d32) (w 0x242a031cde31215 0x134c2318f231532 0xb5e4598dc910aa 0x35c43b8f3100c5))) (q (q (w 0x32c446a8f831e92 0x118c28a84d305ae 0x22cc6e48855061e 0x25dc744811e80c7) (w 0x2b2a031c8b300c6 0x102c46a85ef00a2 0x284426f8a411962 0x251c18780631342)) (q (w 0x3f9c3bb887680c7 0x2a5208fc6ef12ee 0x42413a82d7808e 0x289c477437f853e) (w 0x2bc5bd847d0f42 0x118c7b880e106fe 0x21dc7b58977128e 0x137e4bb84631bc6)))) (q (q (q (w 0x137c48587fb189d 0x273c1ac811f10aa 0x1bbc4bb830f08c6 0x32c44c6856f1d2e) (w 0xd42cf411f928e 0xdfc54a83ab09bf 0x1ae40668a6f0c6a 0xc3c08f84d310aa)) (q (w 0x26342b786ef12ee 0x2a5208fc9471962 0x2ea21bfc0c3071e 0x3dfc1bf810d01ae) (w 0x1b8c79c811f11aa 0x11e44a38063143e 0x263445983650d32 0x355c00f88f114d2))) (q (q (w 0x15bc0d58f9680c7 0x17242dd88d51306 0x29a44788063077a 0x355c23c898d003e) (w 0x18e1658822803f 0x11f47408c4b0f1d 0xb3c00d411f88c6 0x18943148f9286ff)) (q (w 0xc8433e86b306be 0x104c20e8cd70d7e 0x131426784c70f02 0x26bc1c88023023e) (w 0x27044f58a33166e 0x1f9c3f287ed144e 0x1aec23185150cde 0x133e2e38d64898f)))))) (q (q (q (q (q (w 0x2bb22a1c5c71189 0x2bc05c883b01ae 0x99c7798ed5055e 0x2a6419088bf195a) (w 0x1fbc3f38b8706ba 0x171c337887f1196 0xdfc1b28463098e 0x7c2a184cf0ae2)) (q (w 0x18462e3883a8bfb 0xddc38783eb0b0d 0x2e43378aaf0fde 0x17f417583150c22) (w 0xdfc267864d0ade 0x24d465c43eb803e 0x11240c184c515a6 0x95c326881f1512))) (q (q (w 0x249c431832104c2 0x3d24788835d06c6 0x184e13b8e3e8bfb 0x2ec22fecaa70bf9) (w 0x324c6db82790cd2 0x114495879d11f6 0x131c16585fd00a2 0x193410d44c78d76)) (q (w 0x16e46d7887101aa 0x2a9c7a4886f1722 0x86c06a470b80a2 0x249c326821b9b5e) (w 0x1c2c03189011ea6 0x2a9c13f84791e22 0x18c47d470b80a2 0x224c7a488691e22)))) (q (q (q (w 0xfac1b284c70e16 0x292c0f944c7803e 0x2a6447d4743954e 0x224c7a4886900c6) (w 0x2e2c3a180511256 0xfac26383130606 0x171c46743eb803e 0x18c64c8904898f)) (q (w 0x229c2638f4910e6 0x23621f5c01f07d6 0x171c43f47778b8e 0x441b781868f63) (w 0x2dbc7ef84b5001a 0x290420587b11696 0x15bc3bb8661140a 0xae2477c4cf0c9a))) (q (q (w 0x2d2c64282b98c02 0x23bc26787770f62 0x23be2dc896e8f63 0x1d9a4e7cf0b1245) (w 0xd7448783210596 0x237c5ae88591d66 0x1d9e231849510f6 0x28145b784b51e49)) (q (w 0x1d9c32686611696 0x12d67a484950a96 0x2e423b3cdaf01a9 0x1444bd821b8436) (w 0x193425a8f0b1296 0x12d613f8479139e 0x28f64498051154d 0x1984534c6010b35))))) (q (q (q (q (w 0x6d4028856f1296 0x292c5c581ef03e6 0x12d41898303190a 0x12d613f87b1147a) (w 0x229c2e38f0b119d 0x7c1f584b51322 0x12d62e388bc87d7 0x2a6442f89f9117d)) (q (w 0x3a5c2e3801b1f12 0x12d468e84cf0ade 0xfac00f84cf0c9a 0x27e418784b493f3) (w 0x236a4fcc3eb003e 0x23da54cc4d31bc6 0x2a240c188db098a 0x98412b881d1926))) (q (q (w 0x3cbc54c48f78c9a 0x23dc572835b107a 0xd6e7a4886108c6 0x14841ad821b11cd) (w 0x19342b788611ed2 0x238448f8f4900a2 0x7ba1adc6bb08f2 0x6ac7b48a4b1716)) (q (w 0x3af247bc56f1646 0x6046f18d35015e 0x16e4438884d09a6 0x2a2634c84630a2a) (w 0x3a247a48dc911de 0xfac00f835b11ee 0x1d0a1adc9f9147a 0xc3c5c588e100a2)))) (q (q (q (w 0x27e41ad83130606 0x2a244b8435b87d6 0x233c7448f491efe 0x25044758dc90b8e) (w 0xfac00f835b114e 0x133c3ef877686b7 0xc3c3d886511a3a 0x23d23d8c4c70f62)) (q (w 0x3c3449147df9e16 0x25f23efc7df11ee 0x25044758f7f0b72 0xd6c3d88a3d0fbe) (w 0x1f521adc01f07d6 0xd6a1f5cf2f01d2 0x24521adc01f0b8a 0x26bc06b818706ee))) (q (q (w 0x27042e388cb0a2a 0x19bc3f387e5144e 0x1bbc231827f06fe 0x1ec63718777099e) (w 0x25405b80231b7d 0x11f459b89af0aa2 0x1fb451389c11466 0x145423187e70fca)) (q (w 0x39a43cc40b789a6 0x26bc0668a6f01ae 0x1f9405b89c11076 0x6c465866f0a2a) (w 0x15bc3d884b50b8e 0x1b8c3bb85430dde 0x82205bc4cf0c9a 0x2dc189830f0d56)))))))) (q (q (q (q (q (q (q (w 0x133c32684c70ade 0x2de1ad801f06ca 0x2cdc4d783f5023d 0x289c4e089eb1466) (w 0x1f9c3f287ed0e1e 0x99c3378e7f0fde 0x47e28a84630596 0x25bc08f8287124d)) (q (w 0x82649580510b72 0x3c240adc0ed02b5 0x125408f886f1e76 0xa1e03186e30dde) (w 0x3b54145813f0131 0x99c23180b908fa 0x47c4254099944e 0x1fb438782870132))) (q (q (w 0x19bc73f87ef0fce 0x1bbc23182cb04ce 0x371414140998ae2 0xec0c1857f01ae) (w 0x10dc317881f079e 0x95c4318d430c16 0x56c22f859f04c2 0x399c1d581cf1912)) (q (w 0x193437186ef092a 0x2d1201dc0510ade 0x1ebc26286a9144e 0x35c05189af02b2) (w 0x193423180c1021a 0xa1e01d87c0827f 0xa1c7df83711cd5 0x15bc2318515027e)))) (q (q (q (w 0x3efc1f587cc850f 0xfac00943cf9202 0x784143883f1f7e 0x1bbc0288099079e) (w 0x1e7204cc56f1ed2 0x47c09f88fb1f7e 0x24f428a81e1108a 0x1bbc104856f0132)) (q (w 0x21842f985528133 0xeac0e7815b08be 0x1254143813f0f9e 0x15bc02886e308c6) (w 0x82637788e70a2a 0x61414189351a69 0x118c7878261103a 0x3cca1e7c8e709a6))) (q (q (w 0x378c6f088db01ae 0x20f426983cf10c2 0x239c02885150412 0x118c04c88e1123e) (w 0x367204cc6e30dde 0x82624a887b11be 0x3cec0ad80c10f75 0x8220adc6e30dde)) (q (w 0x3efc01d82cb18a2 0x56c46f813f0f76 0x1443718463092a 0x3cca01dc56f1ed2) (w 0x19bc165890f15c6 0x21645a98a270fce 0x252c47a89230076 0x1b8c23180991dba))))) (q (q (q (q (w 0x30c2dc879a8077 0x266495829f071e 0x9cc09fcb8b0e85 0x24ac0288acb0132) (w 0x11e401d865111ee 0xd6c371801f06ca 0x43201dc0b7147a 0x3efc3e480c101d2)) (q (w 0x784427811f120a 0x1444be8f4111d6 0x25042dc89711322 0x211204cca3d06ca) (w 0x24f44a588e103c2 0xc3c5c581f300a2 0xc4c1ab8303062a 0xd9405b80990076))) (q (q (w 0xd6c37186ef003e 0x17f200fc01f0b8a 0x266c476870b00c6 0x16e44bf8f0b11ee) (w 0x23440288f4910ea 0x264c4c488ad0b8e 0xee00f89431aae 0x2d4c133828710a1)) (q (w 0x23dc513879511da 0x33e4468897f1012 0x266c2e385b90a2a 0xec37786e312e6) (w 0x17442e988ad08c6 0x250c6ab89931312 0x14409f403b803e 0x18c2e388d080c7)))) (q (q (q (w 0x250c01d83130606 0x355c00f89931312 0x355c00f89930b8a 0x6b4797835c803f) (w 0x3f3c10d89768077 0x251c02884790a42 0x3d2443b80df11e2 0x3bfc4d040999166)) (q (w 0x3dfc76b88b30132 0x23542d289830c9a 0x251c459801f0b62 0x131418440999aae) (w 0x185c2a888550bba 0x289c3ec87c316a6 0x22cc3d787b31382 0x3c1454d8854816f))) (q (q (w 0x112405b849901ae 0x98412b825b105e 0x154c43b8f0f04a6 0x25dc459899308c6) (w 0x3f9205bc64d0dde 0x2a0c1ac887704c2 0x2d4c6c688550642 0x2d2451387c3101e)) (q (w 0x118c4bb87af1382 0x6147b78f0e823f 0x134c5ae8d3510ee 0x35c5f18fc110aa) (w 0x242c7df811f0932 0x1447bf88f1016e 0x16c42d288d51306 0x287c79c89770bea)))))) (q (q (q (q (q (w 0x22cc4a380990dde 0x7c6ab869908c6 0x31ba04cc01f0b5a 0x38043a140b781de) (w 0x16c446a8a4b00a2 0xc0c00f89471166 0x355c04c88b3190a 0x15440268d52823f)) (q (w 0x289c0c287c5105e 0x134c5a988771a6a 0x3ce41ab897716ba 0x321405c811f0dde) (w 0x22cc4a3885511e2 0xc3c18a8d5708c6 0x16c08c40998132 0x16b404c405b8296))) (q (q (w 0x16bc00f4099803e 0x90c002401f8132 0x466765859e8133 0xae208fcca500cd) (w 0x56e6428313066e 0x1e720f0c33b10dd 0x25f2104c011001a 0x8cc148421b8b5a)) (q (w 0xa462988dfe850f 0x33ba15cc1ab1f49 0x2e2c53443098596 0x2ce21adc661041e) (w 0x35c705438f870a 0x1260248f84879f 0x5521f5c1b71f55 0x18245db422f845e)))) (q (q (q (w 0x1eec5718f2687eb 0x3c1a2a1c90f1222 0x1d8c6c645d18a72 0x8c07145fd9bea) (w 0x182620088ba81c7 0x1aba1facfdf07e9 0x180400246098c12 0x3bc7768bbe8e17)) (q (w 0x3d942b2434d869a 0x5640768c7a8f63 0x1f7e25e81368f67 0x2ae05584bf08ed) (w 0x1ec03b824f1f8d 0x1ee0678e1a80ef 0x3e1a25fc66719f5 0x1ba4556487581de))) (q (q (w 0x23b61b58b1c915b 0x2f21bdc36706f5 0xda45c040bd86ca 0x24d61538d82922b) (w 0xc1203fc00900fd 0x1b9c15b43059e2e 0x27e628d8dda856f 0x111a3a9c4dd0ea5)) (q (w 0x14b44ba436786ce 0xda61b48780888f 0x22fa3c0c6e91811 0x2409a4a699eae) (w 0x17362e68e14826b 0xae2541c6e91bd1 0x91c03b42b98caa 0x25e33f809680ef))))) (q (q (q (q (w 0x3cda527c31b149d 0x5fc03640038006 0x162e164858a80db 0x391a455c8ed1155) (w 0x1904248857f0452 0x13f414f863b0d6e 0xc6c069829b0ca2 0x23b61878f4c8637)) (q (w 0x4d2544c2f7179d 0x304115413587ca 0x17f616485fc8457 0x282254cc4250b31) (w 0x1ac254dc68d09c6 0x18ec16346b1989a 0x149c7bb4aad8c5e 0x17dc2fa8914955f))) (q (q (w 0x16a62d4898295db 0xba2520cccb1481 0x4940bb412d825a 0x44c20783cc962f) (w 0x1ec60fb87b0881f 0x3f0c58ec52f1ab5 0x1b844a38fc90f62 0x2e9463b47b192ee)) (q (w 0x20fa59cc8b304e2 0x2e44264b458172 0x222c00887ce9693 0x169c4674b6f8a4a) (w 0x25c221ec43d119a 0x232a2dac8cb0b6a 0x171c42f4b738b8e 0x2e062e38d7496f7)))) (q (q (q (w 0x2cdc4a283eb0d89 0x1f944f589c10a2a 0x2ea62e388be974b 0x149e27185270ac9) (w 0x26425d6c3ab06e1 0x25c25dbc9870b4e 0x164424b4a47948e 0xc1c65e820e8b23)) (q (w 0x16fc51e4bbf8ca2 0x16e410d4bcf9146 0x18dc31486b28437 0x30262dc884c97c3) (w 0x38fc31f827706b5 0x228a606c1cd068a 0x93464948a38b72 0x31362d688ea986f))) (q (q (w 0x3e6a63bc27b05d1 0x16b44a04cb981da 0x22ee34688ba997b 0x332e27384f91e0d) (w 0x2a3606484711519 0x281266bc33d1fbd 0x2abc2b24ce582b6 0x25dc37788771866)) (q (w 0x1a2c44789e099f7 0xa1c642488f8c9e 0xb0a143c2eb1da2 0x2326a1c197032a) (w 0x994163408d994a 0x32141458f2f03a6 0x354e33482eb0626 0x37f26aec07502f5))))))) (q (q (q (q (q (w 0x2c426b2c4e309e6 0x109c0474b118ade 0xa1a6bac07502f6 0xa1e4838887025e) (w 0x1c9e1ae872706c5 0x360e27384f90fe5 0x2d5a6c6c23f041d 0x20625abc1cd0cd2)) (q (w 0x36da6dec37506e2 0x1a142594c37986e 0x1d3a259c51d08d2 0x38fa342c2ed05e6) (w 0x17cc19085a30c7e 0x127451d89b50722 0x19a44e089eb0932 0xfae1f58a3a8e9f))) (q (q (w 0x2e925e4c0c91791 0x14543f289eb136a 0xac4012849c974b 0x341da4dbf81c2) (w 0xe242cf859b085e 0x1a3c34684911716 0x15bc327862f0c72 0x10cc21685a29b8b)) (q (w 0x18bc31b868d0a92 0x37a623785489b93 0xdba6fac0d70e9d 0xe241f6800d0022) (w 0x6840ce80009bff 0x6863778726833b 0x16f449f4e01862a 0x99c0ce4e158b92)))) (q (q (q (w 0x277a0cec2a7025e 0xf7c2a24e1b8642 0x11a424c454587b6 0x38e071849688d3) (w 0xd9437a871b017d 0x836235820c8deb 0x1c6e19581b91679 0x3cb261dcc3b092d)) (q (w 0x32143934e3f81d2 0x2d32721c6ef18de 0x14346378d43190a 0x392e3dd84c10dde) (w 0x2c3778d530e4d 0x1f9438789eb1c96 0x19a4327866f0fde 0x354e06280af09de))) (q (q (w 0x193c6a988b31c85 0x6541f44d5389de 0x7dc3f2874f0a92 0x1304377866f0a42) (w 0x3bc3fd8ae310ba 0xa9c24a80d701e6 0x217627780c51aa6 0x1fea6a9c50d0981)) (q (w 0x12644e087e50cde 0x118408680d71aa6 0x2176277885d1c4a 0x30ee4da8c3b0d89) (w 0xc8419d886f0a42 0x19a416182bd0c7e 0x399e06287cc9c97 0x270472581d7021a))))) (q (q (q (q (w 0x392e33787e513d6 0x14843a781cd16e5 0x392c06b80ef10de 0x25dc4bd866f0fca) (w 0x193c721485d90ba 0x217447384ef1106 0x282242ec85d0fd6 0xaf431d8c370dde)) (q (w 0x734277864f153a 0x18241028c929c87 0x13042b58c991b92 0x734277864f0dde) (w 0x12541f38e4301de 0x171449e4dc990ba 0x3ccc07987cc9c97 0x37244bb837f1c7e))) (q (q (w 0x17144704dc990ba 0xf9c3f58e429d03 0x217642e8dc911ce 0x2226e4c06f0115) (w 0x14345a64e4380e2 0xc2437784c105d6 0x6825a6c7c10f76 0x1c3c1848e8985d6)) (q (w 0x682759c66f0fde 0x11475988bf050e 0x19bc3f7870f0222 0x27ac5a6801d0016) (w 0x19bc3f787e50e1e 0x2bc277885d0c9e 0xbac1354287818a 0x1a3419686b3169b)))) (w 0x1da455787f310ee 0x1bbc260856b03ee 0x2bc14389a11216 0xa1e277885d0c9e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,231979223440663917566649083371293077455485437705601028),(1,767611684168205080676144578579),(2,1071983720276615343),(3,421964425521710937873090705925288419704836),(6,119860593524871),(8,119860593524883),(9,85771705958428),(13,11274756136),(15,16979255381),(29,77379701910899373563486370),(36,8523422699330576130183),(45,3166850113202627106908418604445470220431294481),(49,1040442027324833961),(54,389300641935232441916208542080267184160785),(59,609136323133382041685091147919),(61,86321663098964),(62,927845989125062799),(63,8302021208908934307984),(70,7674683293264038183052),(73,14056855885013754445856),(75,314474552378751811843661570103),(76,1040457420286337199),(78,8191210140077483270291),(79,14429708436),(84,345768760463617649278324521429855204778139),(85,117661972979867),(91,140749770711199),(94,1918587497101152796676),(101,1026937826452086931),(113,6936816843473419022338787987595268),(114,6288235297788053273067978110517266),(139,124824616379946375282081811),(140,9372054001961546399910),(141,15099961385),(143,7527109348922511081613),(150,75565944255605904046964895),(151,1491011),(154,999912927401312391),(157,4605659275829549600601374758637742513631600662),(159,1040433780048076936),(160,9408663730893022838934),(162,1391662868097286164),(168,66800826171962781559038094),(169,8154397711225463095432),(173,1148557008704086178),(180,314474552489265612859512143894),(182,106389051217826614903824401),(190,11437661400033671921702),(195,9335083949869669712040),(196,1153060607928934588),(197,127008023060627),(198,66498779337645890406162580),(199,140200014921878),(200,222108194734179),(206,3456759799952352037430425803351889702669139972),(207,963883583378350223),(208,9335151503315935133858),(209,136354743648329),(210,10773348923201055662084),(215,98967590600869),(216,125355869667493),(217,125356406538405),(218,125356406571173),(223,1540298698834763798),(225,10847144907794660253702),(227,792729753027379335),(236,819750800968704134),(237,1035923583082487942),(238,1035927981732978822),(240,1008911332173152286),(242,13490266133),(251,140752589652175),(252,218259904036963),(253,37480611401557445557133340),(257,110514207752361),(260,981897982156275784),(262,1540282755446136851),(263,102266259734690),(269,15436906617),(273,9150625492690382504056),(277,999920074226901139),(279,8744603462786566275220),(284,14093884496541143916583),(309,215420307399721715249061290004),(311,11437373169657520111635),(318,109960827248721),(320,262470492295739760873408970758),(321,29319919527919614859411478),(323,23204159874494191958329723874788185310739265159221),(328,9445746389467654250646),(330,1013430327111630998),(333,103366241058964),(338,1153060604975792276),(340,1022576860345925811727336153143),(347,140204444147881),(348,8449563658843757912233),(349,1148541612319850653),(350,104465886920854),(354,999908531435200647),(360,5497674717354818830392),(363,1117003218305491064),(364,126035017979635242799349786),(370,1040442027995627655),(371,1031445275242733716),(376,1711436584052023325),(380,126035202730825298622455890),(381,17614096554156082120650568836170743836),(382,1026941673467609245),(384,1148541611380326557),(386,9002826355171669549204),(387,1139514621721690274),(388,11363739317949035880468),(395,1711436584052219964),(396,1153060604975915181),(397,139102516584605),(398,38387896215219308503482400),(403,1720444882952609823),(411,140200551743650),(418,1148522920622260386),(419,9408839379524156366998),(420,628943363872488966842255401110),(421,631407152995754114171500994708),(422,9408965503957450809503),(424,38388006895679902000422967),(429,77077544414110445611589794),(434,67),(435,262473514794756239832910438404),(436,262474119257666047147497807878),(438,224307217989731),(439,108312768168070),(440,109412279795846),(441,116009349562502),(442,15234908294),(445,30225949719762040749342724),(447,92367097372725),(448,11953940561512800755716),(453,116561924391109),(454,125358017413317),(455,9335151505515361181897),(463,12027736546106405347334),(471,122060220784775),(474,963883583378350214),(475,1035941177416278150),(476,16913375373),(477,1035945575865442438),(481,12986944728738600394821),(482,1031445275242733749),(487,5571461693649657053240),(492,15053020595190753755202),(494,112710814679174),(496,10671521939),(497,113810326306950),(499,15100870713),(500,120407396073606),(501,7748727289401961281181636551303190),(502,119860593524899),(504,14021056788617746849869),(506,77380661434359820144066734),(508,284377893859581741964303672503540174671538277199265798),(509,1052281677784264068520481103889),(519,8412710707491904209032),(527,1860056470931497033),(528,968384434159239314),(529,1031445275377049801),(542,126459139391609),(547,1040455223410442399),(558,123159329702032),(559,130857387475110),(564,1540282755714834454),(571,981902380739747986),(579,1121517267924459668),(581,120960574849172),(585,9445872501804441968788),(594,122060220711062),(597,255044968012293734397047472150),(599,1040449725718405270),(600,1121518367436087446),(601,15495837029652341907482),(602,98967321780276),(607,1071983720276877513),(608,139103322226908),(611,126455112474726),(615,15302197369),(621,2535563671855448907461402672087084),(623,9076838540037124710535),(642,1135030266232471708),(645,6198817630840223883304),(648,119688342092277903713206338),(659,1153060607929049247),(673,1144024816807821366),(674,1008928926440464542),(678,100616656552071),(681,38387453493357690512400415),(686,17180385341),(687,140753528930479),(694,99515802632276),(697,1153018273308360861),(701,120960709206197),(702,9408979015306290381007),(706,129757741613220),(709,421971238626495623837783361260723659489286),(712,12618072902607129206866),(718,125906229469331),(720,8523422693281852891271),(724,1117018059967357001),(730,1035951070872805472),(742,37782953658532082238308398),(744,77077249176143169047486504),(746,4686036001307274756156),(747,12987079838376689066064),(748,12987079838376689066057),(749,76170591772482038597779605),(759,130307430383788),(760,138554371571884),(765,1153060606586691772),(766,38387195225416113989263401),(771,139654017630414),(772,77380587633871626778149073),(773,139654017433774),(775,4686035998007800537108),(776,92369446707228),(777,1040435980078080166),(780,309517654471344368206515503124),(783,14429905044),(785,124825059254940277282226198),(824,14429905032),(826,1121527164602957921),(828,1121523314164293729),(829,2097401),(834,14905446626656480772125),(836,8744783632612264747156),(843,1144052860663316666),(856,77380587633871626778017980),(858,1153060608667254972),(860,134152566751389),(862,1153061709118423223),(865,1720444882952626235),(867,77682892848727232232439986),(868,9150233644883486449693),(873,118211795779765),(877,1153061708313116862),(878,8486322015906839584791),(882,1108001519562055830),(885,139104932864183),(890,3099179116718851145732),(891,8191210140077953040531),(892,1769950938648330244),(893,1787965337157812228),(894,37782326446705681700921364),(895,100616589467688),(896,1823994134176776196),(897,232759024547746369773009944598),(898,120958427046042),(899,1769972931565568044),(900,1724947384947744860),(901,1148544913941913775),(902,3547423),(903,3547445),(904,4686035998007800537158),(905,100616455315606),(906,3547409),(907,1031445275242807497),(908,14499618272979467206722),(909,93696436745360302525505577),(910,3252501),(912,119989023840511190087385094),(913,3350807),(914,3318043),(915,9445872510600199241890),(916,3514653),(917,3547421),(918,4686036000207293366332),(919,6862963503626974257287),(921,131401304367238),(922,3219749),(923,3252517),(924,419244492735331102007930362238493387800582),(926,3252519),(927,3285287),(929,102265924141192),(932,14942340130748496445506),(933,1783483730447679532),(934,126035128804232467466305562),(935,1022608294668062850242652594198),(936,1842030525603495980),(937,4612068857384486019092),(939,3416373),(940,11400650838089163833364),(942,104466222489745),(943,122060220833975),(945,3137847),(947,954862087519248520),(948,1153060607123661005),(949,92368910041128),(950,136350716731432),(951,309514329740872988338164072470),(952,1148555360644874399),(953,9298276029015122174128),(954,968391031162069127),(955,139649252049017),(959,117111478624413),(960,9408852890874270728340),(961,37782916796576829731733536),(962,37782953658532082641051652),(963,968374537145360519),(965,3318087),(966,1139536611954204808),(968,1031448024156020871),(969,959377233696587923),(970,1878068121400131634),(971,14610298737421724516418),(972,92368775725096),(973,125354124558436),(974,109960961769544),(975,116558031536212),(977,15385147558010427047996),(978,1212551),(980,12282224788),(982,16711999701),(984,9408979024645091754056),(985,614084757342319351332116553848),(986,103915996954786),(988,138548264091772),(989,139647775719550),(990,117657543163990),(991,9187514494832574906515),(992,100065357119542),(995,23690420280),(996,126453636186214),(998,123155101302880),(999,98965845491764),(1000,80274013601808),(1001,9408979013657022865618),(1002,1040435979809554582),(1004,3481969),(1005,633902378470284644474674446456),(1006,1860053722890649650),(1007,1004404982089474194),(1008,8486470663287281696936),(1009,131407076245671),(1012,3121529),(1013,100617394774068),(1016,9003038028203050729620),(1017,1117012568181407864),(1018,905324141288284296),(1020,124807187701924),(1021,136351724003448),(1026,4686035992510107918365),(1027,1040455772025577638),(1033,711654512695975969),(1035,77380661434351023514378446),(1036,1040455772025577641),(1040,11342610567),(1041,38386604889070060102393887),(1051,140749233791140),(1052,14130485214428430483478),(1056,14295670920),(1057,38388007003766291043885087),(1065,14295474326),(1069,1153061707843035311),(1070,5152358511949326861338101452374103),(1074,14295416979),(1075,10134143006),(1082,10671546422),(1086,1139534413065109649),(1088,1108003719121903763),(1090,4464566959640202780692),(1092,232759024547746369773009969159),(1093,1148541615004549255),(1094,125908377215123),(1095,9445881522747256512685),(1096,126457260343417),(1098,123159597981865),(1100,139654017458353),(1102,1026940575633997924),(1104,77078356151936474907336882),(1105,15302156409),(1106,100616656683143),(1108,139652406370430),(1109,3791296842547965798876687812898302277837701124),(1110,1148555360443572383),(1111,936859235224002702),(1112,15385147574503235821645),(1114,14429888659),(1116,108312768184466),(1117,77380587606841232384024780),(1121,1026919682429730952),(1129,846763051944411229),(1134,1108007568822427798),(1135,1144031963700273247),(1142,139103321890985),(1143,125359358943328),(1147,9335092958717185171618),(1148,93696437038111870624899103),(1156,118211795378312),(1160,13490380935),(1161,16711983287),(1162,30830486416546749686530052),(1163,9408663734191759048854),(1165,959359089606967336),(1167,125356406153268),(1168,1139534415078768836),(1169,139653278580857),(1170,140200014823574),(1171,125356540370998),(1172,1107986124788383891),(1173,15302459513),(1175,1116992775226073129),(1177,1026937276695781460),(1178,17114833079),(1179,138553766936697),(1186,113945944395045975534002214),(1195,948365436718558074480762478614),(1203,38387896242240905932324934),(1210,1040453574143000735),(1216,10067517575),(1221,119989097627488584571437060),(1226,743160462661034004),(1228,1035941177416278159),(1230,11364045560524539576340),(1234,12618036868861838114889),(1235,126456051998774),(1236,1116992766971650089),(1237,1720444885033271358),(1238,14093884498192558907423),(1239,1540282755446382614),(1240,779213455781740692),(1241,981902380337037398),(1242,1720444882952806462),(1243,140200014946463),(1244,140202833838288),(1245,108313439240333),(1246,1148541614937571536),(1247,1148536116574019782),(1248,3383639),(1249,3383607),(1250,14093884498192760234015),(1251,3416445),(1252,3121505),(1253,37783433354953239219109968),(1254,38388006945224996063715360),(1255,9335079414931678806137),(1256,1720444885033345086),(1257,1153061708313116883),(1258,945879886450947030959788580886),(1259,103670074928321627548999702),(1260,1540282755446104086),(1261,14094852773211485429791),(1262,11437260579666835972118),(1263,93694961032856553415680031),(1264,9445881522748330311893),(1265,1531274456680013844),(1266,1148539965200285846),(1267,140202162667679),(1268,9261364533069014925476),(1269,3383679),(1270,3137917),(1271,38388006882168002063015965),(1272,4686035998005518393373),(1273,5152346095370369300684856124219412),(1274,1157562009472524462),(1275,12617964806318856790047),(1276,1585336894332592145),(1277,1013428127551529110),(1278,135802303979668),(1279,134702322122872),(1280,9445872512251077689564),(1281,105014904504479),(1282,1148557009576755388),(1283,120960574963893),(1284,77380587633871626778190044),(1285,11342626951),(1286,141303955308668),(1287,1148505326489878670),(1288,140204712886453),(1289,38388006895683748747452445),(1290,3137889),(1291,38387453493361538668937248),(1292,13490266262),(1293,140202833854684),(1294,3121461),(1295,141295700902008),(1296,1098996520874180756),(1297,118209782030471),(1298,12027736545556649533446),(1299,3416405),(1300,29319919527918515348176916),(1301,1031441426146705544),(1302,11363739315200122454036),(1303,29319919527919614859722784),(1304,9076838540038265970854),(1305,3514721),(1306,1040449725517078678),(1307,11363757331797856657444),(1308,3449173),(1309,115465033918161135642271766),(1310,11342733384),(1311,9003024534998502449353),(1312,77380661434362020106969276),(1313,9408965508356101619902),(1314,999917328266346631),(1315,1035953273654157408),(1316,81919253839900),(1317,102266461036706),(1318,990909029768831124),(1319,9335043392732199624852),(1320,136905774579798),(1321,756686656652083240),(1322,900801844728102964),(1323,136905640345652),(1324,819737051435286580),(1325,16712106167),(1326,1116974629257904180),(1327,1148557009039925461),(1328,139104663568468),(1329,1143996227424780340),(1330,262470492037476332793191841836),(1331,140754200461527),(1332,9335065911279420358696),(1333,215421516141055859897210675204),(1334,140754200461495),(1335,1098981675319402643),(1336,1008893737839935584),(1337,1153060609606779061),(1338,140754602557599),(1339,123155973857376),(1340,20737630264),(1341,544965795038658580),(1342,959376683940782227),(1343,1148522370866495638),(1344,104465886945415),(1345,1148554259522117752),(1346,114362699792553),(1347,105015844151461),(1348,15385147554160190070813),(1349,2576175533993503016825790451154975),(1350,139102516387987),(1351,1098981675453816980),(1352,112713432350856),(1353,4686035992510107934751),(1354,136349240836216),(1355,1720444882952806479),(1356,9076870067985174896847),(1357,9445872510600736415963),(1358,1040432131183288470),(1359,179776997064803),(1360,855784546259771542),(1361,29319845709414273399390228),(1362,3514709),(1363,11342733448),(1364,3449209),(1365,22885113912),(1366,1130507972356915350),(1367,9150598493085333971064),(1368,1108007568822427783),(1369,138554371571901),(1370,1013428126947205270),(1371,240188780772708477728842743825),(1372,116010759012502),(1373,7010478902823754031246),(1374,140198672515126),(1375,17114800372),(1376,140204712829085),(1377,9408879935013365555335),(1378,1040428282288341127),(1379,8191340744467146784910),(1380,631425892711165841502454333512),(1381,99517413531784),(1382,109962437894184),(1383,115465033918152339079282710),(1384,15237582613719651172374),(1385,38386973832971928157290518),(1386,614073271440084235149839622229),(1387,96218610188424),(1388,118209647952019),(1389,703187724824897537175839735820),(1390,116558366670878),(1391,14429905059),(1392,77380587570812985120686244),(1393,139648111198262),(1394,140754468339869),(1395,4612235524108555092024),(1396,14020097521897922011165),(1397,959379434061930644),(1398,38387490274247046858850308),(1399,106389051217826614903808017),(1400,116561655144532),(1401,13490110609),(1402,16712122581),(1403,8449599694789079015572),(1404,7896021713497137275014),(1405,4686035996358868451388),(1406,125357748633630),(1407,2089209),(1408,6247586343998958740045289142763540),(1409,1711436586065240109),(1410,1157562007659987028),(1411,92919739515015),(1412,9126993941),(1413,31133418946815949248544841),(1414,14093884498192089202719),(1415,628941247698974383220349649038),(1416,1040457422299799716),(1417,3449175),(1418,96768366002311),(1419,8191340761509711290518),(1420,9445881522749001547998),(1421,1711436586065633372),(1422,1153061707440578761),(1423,1139534415213011140),(1424,9298258017367942070468),(1425,125906632220841),(1426,122060220211335),(1427,92369648279592),(1428,631423777459952417382086205590),(1429,1878069772278267964),(1430,1589839396126556220),(1431,37783433305410893599178784),(1432,11363464596172743024676),(1433,125355601207437),(1434,824248351939559476),(1435,12618144956902162448454),(1436,77078171684472096365379704),(1437,76473634987712128721838227),(1438,11437260579666835972134),(1439,75566866777478066511241399),(1440,1724931989905834064),(1441,38388006895682650443800607),(1442,6715317451105015078933),(1443,5152256973057601479186210794143804),(1444,8412417914134711410709),(1445,1148557008569884834),(1446,467967631274098859055662751764),(1447,12986944727638283100177),(1448,1711437685778645084),(1449,12544222866021097578525),(1450,1585320401322614801),(1451,69823804974946435258982534),(1452,1139514620848177180),(1453,1040455223679312073),(1454,29319919496391666742583325),(1455,37782510954696409440813088),(1456,1540282755446382662),(1457,37783433305411993916112928),(1458,1544788004811014176),(1459,1148555905367113890),(1460,1153018272503029917),(1461,1585320401456857105),(1462,8523364145387318870070),(1463,77077323039681759478710324),(1464,17114800309),(1465,123156577591392),(1466,9408970012502665863330),(1467,114860497212360430753120276),(1468,17613609726801645310645872814238875652),(1469,92369580924958),(1470,140750106255527),(1471,1076477972109123721),(1472,13423149177),(1473,125358553636948),(1474,1098981675453816996),(1475,3547447),(1476,14020088513048594579485),(1477,1040433780048076967),(1478,609136020496080754009288392838),(1479,139653278580809),(1480,13490266260),(1481,1540298698834763846),(1482,37783433282889047305846804),(1483,37783433354950489835978772),(1484,1711436585126035539),(1485,114860497212369227316109332),(1486,16712122549),(1487,8523296573793340145704),(1488,4612068855185597153309),(1489,1121531559225753652),(1490,933476609773169363827777011767),(1491,1139536614974136484),(1492,100066833408054),(1493,12544222866021097381908),(1494,1040442028197167250),(1495,1121500773102272671),(1496,1108016912255041711),(1497,1531332181376016466),(1498,38386973855493775927328800),(1499,1144040764491153529),(1500,12618144956902162473030),(1501,1098995421160833117),(1502,1098995421160382485),(1503,77380587498728999716487330),(1504,38388006873161902185701407),(1505,1540278906014556182),(1506,4612235505416387600413),(1507,113260906135695),(1508,8117526762517597233299),(1509,7674638263315883761806),(1510,1711436584052031539),(1511,125355668299897),(1512,12544348966810663952413),(1513,29319919505397767626555414),(1514,9371909852130196578344),(1515,75566940623001156706558099),(1516,129359674799147903906914324),(1517,16712106215),(1518,1153025970359517329),(1519,554659404659050865896937603208),(1520,1153060608063275196),(1521,1228821),(1522,1114135),(1523,9933226007),(1524,67707446857794294348103816),(1525,16980582646),(1526,139102516822173),(1527,12544348967910376710164),(1528,123708548235321),(1529,1153061704957182097),(1530,15385134050509878386741),(1531,9003038032051945513128),(1532,1720444884832018526),(1533,12544348966810663755796),(1534,1153052908998426768),(1535,136905574064343),(1536,136904298913973),(1537,77380587633871626241147053),(1538,38085074311364760144543774),(1539,118210789040275),(1540,125354795540508),(1541,114857435503222301995532348),(1542,9408879909722651959458),(1543,959382732328419462),(1544,3468402264857574031380),(1545,103915527094429),(1546,2576128490155799620174094440783916),(1547,9003074083391569952837),(1548,38388006850642804537008148),(1549,5192923331761572835450359744471250),(1550,9076694401208206770322),(1551,614092010897345138692159750264),(1552,139654017376430),(1553,8117414164280978415764),(1554,841874186793267153695102640210),(1555,113260906021007),(1556,31133234447846165530722324),(1557,14093884498192089145375),(1558,2040033),(1559,1153022121733275805),(1560,1153045214430601417),(1561,1153060607928934601),(1562,609136020865038158979241525385),(1563,9371986446865275478185),(1564,1711436586065633340),(1565,63477573991950504935607605853692813374),(1566,15348263095205010047063),(1567,16712122597),(1568,16711999717),(1569,1040435979809603759),(1570,140750240473255),(1571,1153021021282099345),(1572,1153024869572796561),(1573,15089819494550180372486),(1574,126455917781044),(1575,1040435979809628310),(1576,23019331640),(1577,1108012517093875847),(1578,314466089897982970494527447060),(1579,75564874335441879278280861),(1580,1040445876621869191),(1581,140200014921894),(1582,136354743648297),(1583,136349240836137),(1584,1368199),(1585,136354877866025),(1586,136352864600105),(1587,1121500773102297238),(1588,117112082825397),(1589,9408965512753543889007),(1590,117110136520868),(1591,140749770711190),(1592,1035944471051493460),(1593,1035945576267300947),(1594,76773726359070265446875294),(1595,9224227824150619832467),(1596,140200014946454),(1597,1116979029250982008),(1598,136904298651829),(1599,1153018273174143135),(1600,1121500773102297223),(1601,16711868629),(1602,139100905914530),(1603,1135011022027219100),(1604,1040442026653720711),(1605,100617126486151),(1606,136905573056566),(1607,1108016365720871110),(1608,1026930678283837492),(1609,9371986446864738533545),(1610,633902378396380561943999946914),(1611,1153024870982107281),(1612,1153060605110067362),(1613,1035920832222511120),(1614,860283745827127432),(1615,1153060608130064552),(1616,139103321890992),(1617,130307430523045),(1618,102266460979345),(1619,1720444882952609847),(1620,1130538760830238870),(1621,1116994974048518160),(1622,11437373172956122243091),(1623,1107986125593763990),(1624,16644866089),(1625,8191210140077483237511),(1626,9150693046685531422840),(1627,105011816611870),(1628,98966718046260),(1629,77078171589914098054824056),(1630,126457259958344),(1631,140204712845471),(1632,125356205211813),(1633,918831641232810125),(1634,108313439338637),(1635,14093884489946423025695),(1636,1035953270835585078),(1637,9335047913926496157736),(1638,1148536116574019785),(1639,262463237744553761983627837444),(1640,792726454291169425),(1641,9150589481488032718968),(1642,1108007568553951255),(1643,9445881522749001294007),(1644,1148557009710989502),(1645,6494033123002691993736),(1646,7932996253789706584092),(1647,77380661420849021262217422),(1648,208924121587772),(1649,1711437685778587708),(1650,9408979022453518598306),(1651,12282224776),(1652,208915598762076),(1653,968387732626989206),(1654,1711436584052031547),(1655,11363464596172743024660),(1656,1148557009576886460),(1657,139100503318676),(1658,1153061709319864501),(1659,139100503318692),(1660,210015244607582),(1661,76473708666588282231717918),(1662,122060220588179),(1663,93091014604860055328464916),(1664,968378385771700374),(1665,108312969494662),(1666,1720444884026376251),(1667,623995532539951397781544075412),(1668,8043748802220925706402),(1669,968389382095954055),(1670,1067474069576982676),(1671,122060220301447),(1672,1040449725382860936),(1673,9003038045797384519828),(1674,959370086871089300),(1675,38388006895683750760775712),(1676,38388006895682649101434911),(1677,140754200461543),(1678,134153036538019),(1679,1130537659036631188),(1680,9297978721614351212598),(1681,9445687828371732676624),(1682,936859236700397703),(1683,1026937276763521160),(1684,74357461319984127709347974),(1685,1589821251701473300),(1686,8265069197059324772488),(1687,118209782136967),(1688,8412670175095459225798),(1689,1711471770639106140),(1690,29319919527918515347783700),(1691,1107989974220185766),(1692,7674750867053080666247),(1693,7564070402610823307400),(1694,1040453574143000726),(1695,38387896273767753061204000),(1696,1720444885033402462),(1697,135252212474006),(1698,1098999269652856979),(1699,1107986125593895081),(1700,140202431144134),(1701,981886983952621719),(1702,1585320401457348681),(1703,1098995419684708530),(1704,756684461185761320),(1705,139103322210399),(1706,12986944728737324990481),(1707,2072825),(1708,136900472963112),(1709,1153045214564835529),(1710,8191286718314182787217),(1711,140204444647649),(1712,1139534415078654100),(1713,1121513419298078868),(1714,9335065932723455115348),(1715,896308694622478376),(1716,905315893877219368),(1717,13355892871),(1718,64080447947945132453707920),(1719,118211661512887),(1720,16980582625),(1721,74357424376962982666748038),(1722,62568921720526025079791752),(1723,15975623494759893843988),(1724,140753394712749),(1725,37782510954692559136620573),(1726,950370033166598281),(1727,16711852215),(1728,122060220317831),(1729,9335169515514951745656),(1730,92369648255016),(1731,1148557009711120574),(1732,11342700679),(1733,10671497351),(1734,860289795288826018),(1735,6678478012749254500381),(1736,968366288995926056),(1737,77380661434358717948068013),(1738,14429520007),(1739,12618009843415648755743),(1740,1040455773166313607),(1741,119687567288493311217205314),(1742,12617996332616766644255),(1743,1108020211259728038),(1744,1099008066954502308),(1745,1720444885033345118),(1746,1108003720128938134),(1747,139654687866976),(1748,12618036868861838041110),(1749,9408852908469007302810),(1750,1121527164602982497),(1751,1204360),(1752,1108016365720846375),(1753,9445881505700933525661),(1754,855787295776981137),(1755,1071983720276615337),(1756,963883583378350217),(1757,127005875388591),(1758,8523220013705227026566),(1759,846844682090599971607034609671),(1760,4612122917624860639254),(1761,14295728309),(1762,344407464538161138240792276410020205502612),(1763,1153024870847832212),(1764,7674561686727914750087),(1765,761195758737318033),(1766,20871847992),(1767,75264155684704446714396840),(1768,9002898420463094104198),(1769,1099008066954502340),(1770,1121523316177100897),(1771,1585389670891126816),(1772,12580949705037439189012),(1773,1585320401456848913),(1774,1031424932129874068),(1775,1108016365720846471),(1776,29319845718422569682706454),(1777,29319845718422571293335581),(1778,114362699776169),(1779,75564874335441879278280851),(1780,76775017757273259461165214),(1781,75564874335441879278264467),(1782,1148544913740783817),(1783,1031427680908943508),(1784,1013430876867518665),(1785,1711436585126027349),(1786,1022608294668062863439006777431),(1787,9445881514501254799550),(1788,846844682090599971607034511382),(1789,1153061707440644304),(1790,981901280825409620),(1791,1031444175731146949),(1792,9335151503315934920861),(1793,93090424327065744601137181),(1794,16711983319),(1795,1031423831812767891),(1796,206716306645045),(1797,4464503925739234983958),(1798,93091900341310668878880788),(1799,1040449725517054102),(1800,9445881521099197178046),(1801,1153014424212332701),(1802,15302459433),(1803,110512261218452),(1804,9445872513900345000093),(1805,93698798068213875686678559),(1806,604186376475677435718452682900),(1807,1031441426750709908),(1808,9335178530960543547549),(1809,14429618323),(1810,1139534415078768788),(1811,1153045214564835473),(1812,118210252169382),(1813,13490184327),(1814,1108003719927685270),(1815,139654017433777),(1816,14093884498192559104071),(1817,140754468937943),(1818,16980582615),(1819,135802303979684),(1820,1098995421161300116),(1821,1099008066820259877),(1822,1121499673456427156),(1823,127005875314835),(1824,1013427027905642644),(1825,6494042123604541374599),(1826,1108007568553951367),(1827,130307430326444),(1828,125356876300453),(1829,123158725075040),(1830,1121518367436087431),(1831,140750106206353),(1832,1153061706366836926),(1833,1031441426616492230),(1834,1108003719927357575),(1835,1139527817807634633),(1836,1139528917520589001),(1837,4538444011776080535574),(1838,13490110599),(1839,16980582631),(1840,846773498512949407),(1841,1148548762367180998),(1842,120960574726323),(1843,1008923424519667808),(1844,110510986133639),(1845,1040457421293019305),(1846,38388006954232195318456352),(1847,15385147560759206117436),(1848,1013429776953188487),(1849,1035941177416278183),(1850,633901773896676362166604251298),(1851,87421107634311),(1852,12986944728737324982289),(1853,126035128795205474451865645),(1854,16040902799),(1855,113944468601473584639393799),(1856,109963243364404),(1857,92919873806472),(1858,6124994650490130194503),(1859,12987079838376688615455),(1860,9335151503315934920765),(1861,1108003719927611575),(1862,1114133),(1863,12987070831177568526368),(1864,9076838540037326184583),(1865,140754200223925),(1866,73752924623208216073380004),(1867,1139536614974202029),(1868,1031442526463664276),(1869,1711437685778645052),(1870,14093884486098132328479),(1871,1585320401456832529),(1872,815248301188522150),(1873,631423777755100336306609701014),(1874,16711868597),(1875,7268562148430935687188),(1876,17114800341),(1877,14093884498193632993367),(1878,12544348973408069525524),(1879,12987070831177568526409),(1880,262474118076930293647676858374),(1882,115465033918169381509677135),(1883,117111478722729),(1884,1108012517094375463),(1885,1711436585125773371),(1887,9003042556543770403012),(1889,7010605008561659625614),(1890,9076838540037124972679),(1891,1107986125593870486),(1892,227056332455986),(1894,140750106321055),(1895,262474119626695511910847709250),(1897,119688268305299409180672066),(1898,4649841500965114091481128195660325263075590150),(1900,631424986976067851716553597078),(1901,140204712902839),(1903,130304880115885),(1904,1139536614974324900),(1905,1134990129024172086),(1906,9445872502353862172873),(1908,138549136646268),(1909,77077839557514224964223124),(1911,125906229543069),(1912,1148557008234160224),(1913,113945723002602888676941831),(1914,1148522921024987298),(1915,1153061704487477410),(1916,1153061704151875741),(1917,6973693518111164391586),(1918,981897982156111924),(1920,9445764393969955184802),(1921,140749300949151),(1923,981897982156013608),(1924,1008892638194090080),(1925,140204712468642),(1927,69217939941435689066029192),(1929,940927521757099717952000139300),(1930,32040297805993102333558828),(1932,1040435979809603753),(1933,1148541612185690274),(1934,1040457421158785193),(1935,1031427681043259561),(1936,25691666153878105062809606),(1939,10537320595),(1940,10625761480152992432156),(1941,819734303528853558),(1943,105015642783906),(1946,10847144917140509089798),(1950,619027450555899340452879679642),(1952,1031423831812882568),(1953,92919404068999),(1954,1153024870042583199),(1955,9445570729839324053663),(1957,1139534412125585567),(1959,604169449632427742867517317268),(1960,1720444884831682607),(1962,8302039248048468779060),(1964,8412526042313049579686),(1965,1585381974309847072),(1966,10884056434532395089986),(1967,9150693046685531471992),(1968,9150296695278269636637),(1969,9076649365212134449314),(1971,7748497031952146794153034841309236),(1972,1139536614974136489),(1973,136350113390712),(1974,9150598490336890331256),(1976,5534446611061212356630),(1978,1116985626991722568),(1980,136350113366136),(1981,1116985626119446648),(1982,9408956492908697215096),(1984,74961075454353280875823120),(1989,1144007223883669630),(1990,1135000024628928636),(1991,1026903737161777182),(1992,76171329678278180971315364),(1994,633902378470293669817414828194),(1995,9003042556543971688612),(1996,1157562008867946598),(1998,1013431426018943123),(1999,98965174403124),(2000,9408956494009484279928),(2001,8265145769249046364316),(2003,981896882443313287),(2004,9335065932723052249140),(2005,127004733988935),(2006,1135016517638963324),(2007,77077839584549018143350918),(2008,631424986976103888759909769366),(2009,135805055565988),(2010,139648648274046),(2011,8486322021958314688646),(2012,421971072472988723989794803214458556760086),(2013,140754200477925),(2014,136904499298400),(2017,9335169517714511872120),(2022,462801633251024666592253287776828581388294),(2025,990878239617548349),(2029,1144001726661148798),(2030,1148557009576755357),(2031,9445881522749001294014),(2033,2576140874392338483305826174320684)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bbc24981f71bfd 0x38942378d6109de 0x3a12143c2871ac3 0x127403881d5007e) (w 0x37c642845913ae 0x21843598717065a 0x3d54346846f1536 0x7dc3b4850d1dfa)) (q (w 0x1f3c37784c10ad6 0x220c277864f018a 0x217414388db11ea 0x10a400640719ac2) (w 0x1c3c4ce428787fa 0x99c0b887ef06ba 0x1f0437784c10cde 0xa2a0b8c105152a))) (q (q (w 0x1c3c4e089d91d12 0x267633787ef0fca 0x21dc0d0832d1699 0x354c4ce89a11216) (w 0x3140b8800b01da 0x13bc3278495015e 0x354c24c417181ae 0x267606b87e51382)) (q (w 0x13bc4ce866f1529 0x2676712847108c2 0x242c43b832d13ad 0x27043f2866f1342) (w 0x26740768d530932 0x21740b88e2508c2 0x5c603880d709de 0x32744cec25906c1)))) (q (q (q (w 0x3214034810708b2 0x300c7128bed0e2e 0x1a342378a9b0d66 0x15ac0fb87691dfa) (w 0x1c40b888830dde 0x1d42038c64f09de 0x32b4106813b046a 0x162c23580db04de)) (q (w 0x27045c38267110a 0x1c3c18482130fca 0x4ee53d866f0fde 0xbb409d8a0b1195) (w 0xc24425801d01da 0xd9405780cf1cce 0x23e4437870f12e6 0x4ee33787ef170e))) (q (q (w 0x23e44378a71021a 0x5c633787ef170e 0x3b42e28e691279 0x23e4437813b02e2) (w 0x240433787ef170e 0x1c4473897712f6 0x15fc41b407190ba 0x11bc54d86af1242)) (q (w 0x32142a4813b8d1a 0x5c626081a103ee 0xb2c4438a690dde 0x84e277801b0c9e) (w 0x1da4642813b0fe5 0x1bbc2b581a103ee 0x193c27782131166 0x240209dc92f0036))))) (q (q (q (q (w 0x4ee09d89770596 0x13bc3778f4b02e1 0x6c09d888311ce 0x125442e8071125e) (w 0x3cbc3ea40718c9e 0x2c405a87008277 0x84e72f807082e3 0x3264235c5c7118d)) (q (w 0x5c4342457f912e 0x23e41658dcc82e3 0x3d2c64c886b11fa 0x11ac377801f112e) (w 0x257400f88e3129e 0x397c00f821312b2 0x1c067be81768b17 0x12223a8c66519ad))) (q (q (w 0x217632784e708de 0x3ac2442c1bd0c45 0x190415f48878652 0x37c44242bf8c66) (w 0x22141ca88c4910b 0x22164e080df093a 0x23e641684451281 0xa72534c54b1129)) (q (w 0x8041a74b4d834e 0xb2400d4cd783fa 0x193c27e8e189aa7 0x373631c84889ac3) (w 0x25ea6fbc3411bed 0xdcc4904e199de2 0x222c6ff83ed0022 0x179c27784c10a4a)))) (q (q (q (w 0xdbc244488b94be 0x3143b483ed001a 0x124c2b58a9b0c72 0x124e277864f1412) (w 0x37da504c03f1c85 0x13bc0fb46058c0a 0x32f62e28cbc9537 0x124a2b0c44b0ac1)) (q (w 0xdba249c4ef03ee 0x331406282591412 0x300c6b0848d190a 0x1a34237885d0d66) (w 0x15ac3b484590fe6 0x22cc277864f03ee 0x300e1f683729413 0x33162e485b11281))) (q (q (w 0x23146b0c5af119d 0x14bc2be4df7998a 0x275c4ab8ace8afb 0x15524abc32d01be) (w 0x35e42f747c78f8e 0x2b3e2d688ce93af 0x171c43f88d902b6 0x399e10686f49c87)) (q (w 0x332c7ef8661159d 0x21fc46c8b4b140a 0x133c72185c70c9e 0x37366e686b29c87) (w 0x206c1c3804d07a9 0x15645b588c50872 0x1fb451985150b8a 0x3c0a742c01b0cde)))))) (q (q (q (q (q (w 0x60440d885f04b2 0xc5441d8e85030a 0x3a162e3887f190a 0x1c4a4cecf2f1339) (w 0x3a14721471381de 0x13146e64e85899e 0x19bc3f68a330aaa 0x171446283870c9e)) (q (w 0x28cc5b54e898a2a 0x133c2e38e8896d7 0x6a744ce851c86 0x204a744ce890b8e) (w 0x1c9c64b8ecd09fa 0x193c6e64eb38c9e 0x387c2308b369b9b 0x1d41e681530722))) (q (q (w 0x10e4224881b009a 0x37342628ccb0aa2 0x217c2e288c5070e 0x21fc75988bf12ae) (w 0x28cc3f289c10a2a 0x133c33785c70fda 0x2cde7448e851c86 0xa9268ecd1d1105)) (q (w 0x3474759892f14b2 0xdfc00d82cd0c9e 0x19b400f8e89166e 0x3882497cb731d0a) (w 0x61a344c4fd0d12 0x16043548387078a 0x3e9c1e641878ade 0x131c1c38186878b)))) (q (q (q (w 0x24bc2d6864f1702 0x32120c3c4cf0a96 0x23c1b183610496 0x3212354c2610096) (w 0x296678781f30392 0x2cde0e780a30209 0x1f426e6c3871bc9 0x2c0c9819519a2)) (q (w 0xf945ef4cd1801e 0x12c1308a5897bf 0x390e44a88e094b3 0xe3a4c5c0db1315) (w 0x33c1734e858c7a 0x4446d78fda9d13 0x1e2c3a04eb380a2 0x1e2e78581868e83))) (q (q (w 0x61c3c585c51479 0x3af616589568f17 0x241447588731322 0x23d4704890e9d83) (w 0x37345198f5a9d97 0x3b2c491894b0fda 0x109407683ba9d97 0x1446e683d10222)) (q (w 0x86c65e8ec1070e 0x3e3c0884ec1892a 0x1684165805112ae 0x21a2768c91f1256) (w 0xf4275ece431d7a 0x1444468387175a 0x20945b587ec975b 0x3af41658a590cde))))) (q (q (q (q (w 0x152c7688bad1c86 0x2dae2e285b9030e 0x2dac4938bad11f5 0x171451e8ecb1d82) (w 0x2dae2d6878b030e 0x3acc721c5c51295 0x1e2c5b5851511be 0x23ea3c5c187092a)) (q (w 0x64c5d64b6b8b8a 0x29a40c34bad9622 0x3a1472b478b8f16 0xf4421283bb001a) (w 0x193c0288dcd10ba 0xeee10d8cbd070e 0x3b4242ec187092a 0x273c28a89270b72))) (q (q (w 0x21740c3854b112a 0x296443448a39146 0x6142e28893104a 0x171442249cf8302) (w 0x3c3c59b81f294b3 0x12c1308aa70212 0x56471085e700ce 0x33c18a8dc502ba)) (q (w 0x2eb44e78a5909fa 0x2174451856f1ed2 0x1e2e3c58187092a 0x228e4c885b31295) (w 0x273e47585b311c1 0x1443a183330c25 0x61c4958613839a 0x30da534c85d0f16)))) (q (q (q (w 0xed40058a81068a 0x15bc2178f69175a 0x21745348db71cd6 0x61e24a81870f16) (w 0x6323c5ca9b1115 0x1bbc249418d819e 0x131e2d684c68927 0x131a42ec0c51f15)) (q (w 0x1c21ddc4950776 0x61c1dd866d04fe 0xc3c7328d4e9117 0x61c327888b11ce) (w 0x222c6e188e694d3 0x24bc0c38a690d5a 0x3864356c92f0dc6 0x1aec038488b830e))) (q (q (w 0xeec33688951116 0x124c038c6ad030e 0x7343348d368927 0x25604a86f48d5b) (w 0x18ec3208e1d0d6d 0xc3c3278d4f0536 0x84c371878a8deb 0x61e24983bb030e)) (q (w 0x61c27780d10de9 0x4fa038c49300e2 0x1da422c83030096 0x263209fc56b0342) (w 0x6864a381878b5e 0x1e72109ca490225 0x14844ab43bb8f4a 0x1bd607b8a348927))))))) (q (q (q (q (q (q (w 0x128a3c5c62d157d 0x1b94253488b88da 0x24be31584a28dcb 0x2d8a4abc5df1399) (w 0x6e45bc49cd85ee 0x1c3c0ce828894d3 0x315a0cec267170e 0x1a92540c62f0c6a)) (q (w 0x2e426e828b143a 0x2b544cf46a585ee 0x37645e84aa7803e 0x9146224ad58172) (w 0xf7c1f28458848b 0x2cdc38b8608966f 0x298423784e30d1a 0x138c2604b3792b2))) (q (q (w 0x2de62e2893896c7 0x2d8a622c3130d69 0x7c4724d378a46 0x18946cf4d4f91c6) (w 0x25a400f8a609b3f 0x1c400f879e9b6f 0x37362e388c89b8b 0x34dc44d86ef1932)) (q (w 0x376437589689bb3 0x26746424dd99a6e 0x29b42b588b3166e 0x7c53086b30626) (w 0x1a3427186ef1bb2 0x1bbc5048958933b 0x2674038857e9413 0x15fe3778dd9003e)))) (q (q (q (w 0x267644d801f112d 0xee67b830f0075 0x158259bc3a10945 0x14a459b4cf78a52) (w 0x3b9467b87f2966f 0x1bbc65885c9128e 0x14a46ad4cf791aa 0x386656f889a9bb3)) (q (w 0x43470ec01101a9 0x2582710c0f71bb2 0x395e46489690b82 0x395c00f8b8312b1) (w 0x1bac2bf8c9f1c42 0x13dc27786ef1866 0x1bac23589589caf 0x23242e3896888d7))) (q (q (w 0xec7104e658dd6 0x11ac00f8e6515be 0x1bbc619857f1cae 0x1d9a235c4f709de) (w 0x11ac0288b9111da 0x3a2a235c4ef09ee 0x37f400f89b30cd6 0xdbc1b883731242)) (q (w 0x11ac0fb83ed0022 0x15fc37789111866 0x31bc07b854888d7 0x11640c48c85016e) (w 0x1bbc2b281f70ad6 0x21f423589350afe 0x26cc00f8dfc8a93 0x1d9e56f899c8aff))))) (q (q (q (q (w 0x1c470c49218a92 0x248423c8a090a92 0x39922a4c46b0dd6 0x13bc3b38c99003e) (w 0x327a375c6ef0a92 0x13bc3b38c990076 0x254a01dc6ef0a92 0x7c49c858b0b5e)) (q (w 0x162c375894c8b17 0x11ac2a484ef0076 0x35b22c5c54b126a 0x21f401d858b01ee) (w 0x13bc27b87671932 0xee377846b0a92 0x354235c0530225 0x162e31e85a28a93))) (q (q (w 0x3ecc375c63d0945 0x15223b3c64d0b0e 0x13dc6b680f501d6 0x8242e58f068a93) (w 0x138c279887d9f86 0x24e42e488c69243 0x148c6168cf6926b 0x26765c086ef0aca)) (q (w 0x11344904a098a92 0x15a4294887c95bf 0x138c27986ef1c66 0x38cc56f854890fb) (w 0x21f44ce84790dde 0x389c5044549933a 0x1bbc2778d650a52 0xdbc58f487d8a92)))) (q (q (q (w 0x37f4006801107da 0x1da422c499d88a6 0x7dc291899d126a 0x152443e856b0aca) (w 0x14a471345498dde 0x1c9c11f82631242 0xc3c68e831906ba 0x152413f86511942)) (q (w 0x1a211fc6ef1c66 0x32143548c9d08a6 0xd846688ae50626 0x20c130804b06c6) (w 0x138c70e40698dde 0x23b422c856b09de 0x8fc12b8ae500d2 0x189450040698dde))) (q (q (w 0x91431b859a8633 0x1bbc12b8361049a 0x1abc314859a8a93 0x11d418c8c350a92) (w 0x100406a80eb1b5e 0x1a4279856b0ed2 0x934572824511da 0x8fc377825706c2)) (q (w 0x2e43ab830880d3 0x99c157879f0ec2 0x4c3e782cb1c4a 0x3ac3e08a9506e6) (w 0x1a408687a501ae 0x8144768e330076 0xc841b182eb15ca 0x8fc377825706c2)))))) (q (q (q (q (q (w 0x22cc5708bce8027 0x321420083fd0326 0x38cc27981890ad6 0x171410440698dde) (w 0x38cc00980690fe6 0x4e11f86ef1a6e 0x24ba034c7671255 0x1a445941898c4a)) (q (w 0x3d407583e30326 0x15a41c58425094a 0xf6c0fb852909de 0x4e3778e330026) (w 0x3c1a034c25703d9 0x30cc71987f30b8e 0x1bbc69b80131bb2 0xfb41b78d090406))) (q (q (w 0x34dc619800d0022 0x4e37780131bb2 0x161211fc62f1951 0x177c39c4319870e) (w 0x3eac24b43ed8bc6 0x9dc52545499a82 0x12dc28345858586 0x141e32b848b091e)) (q (w 0x1aa640e804d11c1 0x13440a80e70fa1 0x21a4073879c8ecf 0x44c08687a50ece) (w 0x1a3c1818de68ecf 0x37fc27684888607 0x1e7632982090ed3 0x1f061b883730945)))) (q (q (q (w 0x1f4647f801f11f9 0x173240ac5bd12a1 0xd7243ec6830d02 0x22946de49219826) (w 0x1c44a7492f9c7e 0x2d347974935803e 0x267668082711ec6 0x280647280711a9d)) (q (w 0x28261ca844317a5 0x65e0c9819718d9 0x99c05980bb000d 0x10c421b8ea2800f) (w 0x1c8256fc17b0cc6 0x119c23e47218166 0x16c43cc4ae18166 0x2c7e0c28d5495cb))) (q (q (w 0x1e6a51ec5af1479 0x3c5724bcf8b7a 0x30c251eca3d0016 0x1ba46fd4ae589da) (w 0x30d62d787c89863 0x2a5264cca3d0f91 0x16ec3cd4c9d8b8a 0x28f462088a6993f)) (q (w 0x1542650c5c51166 0x328464f4ca99a56 0x326264fc00b001e 0x341264cc00b001e) (w 0xcac2e64ca1864a 0x277616589dc99a3 0x167c2cd89f50cf5 0x65451e88a70cb6))))) (q (q (q (q (w 0x1e620ccc2050332 0x28f445380630b8e 0x327c449820b03fe 0x7fe005800f152a) (w 0x1f9c51389c71735 0x6640ff42058cde 0x7fe278848a8333 0x1a82105c32d0bf9)) (q (w 0xee62ee83b91fa6 0x1f222fec0f11569 0x133435148938cce 0x1664124860a93eb) (w 0x219c2544ab58b3e 0x197424a837306e2 0x1aec2a3815f0332 0x6641f483e3185a))) (q (q (w 0x151e0cc865d0f82 0x1f061ae8a8706c5 0xdd42d68ab50f91 0x224c0cc83e306e2) (w 0x151c54a86bb0b5a 0x1e6410182088a8f 0xdc41b785c70b8a 0x6641f483dd07c6)) (q (w 0x224c57f87f29127 0x6641ee83e907c6 0xd722a3c5470f76 0x224e36d836116ea) (w 0x1fca5bac6471641 0xf8c1f485c7185a 0x2f3a5cdc19907ba 0xdbc1ba857f16ea)))) (q (q (q (w 0xfa41ee83e30a8e 0x1a642ed4bcf8332 0x358c5cd83dd07d2 0xdbc1b986490912) (w 0x1f222edcbcf0332 0x1ee45f5865b0b62 0x80a2edcc5f0bb6 0x1e64104837106de)) (q (w 0xfa41ee83e30bb6 0xd0c3ae42038332 0x227478e87988bb7 0x16bc2dd85c90f92) (w 0xf741f1836f07d2 0x308a5cdc2030332 0x16266868589044a 0x22725e7c5bb0405))) (q (q (w 0xdbc1ba8bcf16ea 0xf8c2a389b3003e 0xdd60cc83e907ba 0x1e7c10187ad1869) (w 0x3d740e1437586ea 0xd0c1ac41c38726 0x80c1ba8c9c87d3 0x2f3e2948e4486eb)) (q (w 0x126a611c5231c89 0x3afc5904c358c36 0x8a40d74c5f8796 0x30c3de4c9d8b02) (w 0x3a407987bc993f 0x34060688d1499ef 0x3722682c0450f79 0xe8c69840438086)))))))) (q (q (q (q (q (q (q (w 0x18743108b949a1b 0x3c4a3acc759051e 0x2b525cac757138e 0x118c4d18ad585ee) (w 0xc644514d15803e 0x66c544895d176e 0xbdc35385dd172a 0x136433787e7138e)) (q (w 0x261c3298da08633 0x66c2ee83190bbe 0xbdc4ae8b950d4e 0x1f9c4e384d91512) (w 0x13444d143198cde 0x19243f848a3803e 0x1eea149cdc30526 0x252a5cac4710f4a))) (q (q (w 0x26445ca8e1f0b6e 0xa4e46c82931882 0x31a471c8eb70719 0x6ac32486770c66) (w 0x23d44ae8a630526 0x1060208ac48527 0x222149c2931341 0x304a215c0910856)) (q (w 0x16c44c845b784b2 0x6cc46c8c41158b 0x4320d9c9a104fe 0x3ed442ec11110ba) (w 0x2ede28b8a08972b 0x7f4100822518e9 0x252c1f28d2c98d3 0x1eec5db8131006e)))) (q (q (q (w 0x44c6d78183019e 0xd5c1aa82e91066 0x25ec0f9874304c2 0x1eea098c0d710f6) (w 0x294409880351b5e 0x19ec57a862f0c6a 0x4443248bdb1322 0x4c64d081b3185a)) (q (w 0x60c22280df0955 0x252c4878a5111be 0x35fc57a8c831066 0x21ec098804b00a2) (w 0x25ec3248bdb1322 0x2e544d081b3185a 0x10ec5e941318366 0x89450141b38a26))) (q (q (w 0x10ee624826106c2 0x4c64ae81310525 0xa4e7638277041d 0x1dd2222c66f0261) (w 0x1f9c22244ab9ad6 0x243c1658a2d0eae 0x22a453187bb0956 0x66c4ae80af018a)) (q (w 0x22a408644458262 0x10cc2514445888a 0x34a2255c6670b32 0x19ac4ce44df89be) (w 0x1dd62b788068eaf 0x3c62096c6950259 0x1a560e6874304ee 0x29a209bc4bb026d))))) (q (q (q (q (w 0x2b8c42e48a985de 0x1e94065810490bb 0x298c75b81ab021a 0x217415382cb11ea) (w 0x1114098895d172a 0xbdc53c8b30933b 0x194c24684f110b2 0x29f447a8c69036a)) (q (w 0x1e940f5810508e2 0x268c0cd81131722 0xa9c5ca896d00e2 0x28ac7214a6390ba) (w 0x29e610e8c689457 0x6d2531ca630219 0x44401b80d11456 0x298c06287bb008a))) (q (q (w 0x2e5442e82a714f2 0x2674098844512ba 0x237c73c88328f77 0x44c7da804b10f6) (w 0x33c5c8894b10a6 0x28ae7dc82ae90bb 0x23d418c885d10b1 0x19bc3f68a33112a)) (q (w 0x25ec4b680711346 0x2574222899d0f76 0x1bcc1ae43198262 0x4c418c8776888b) (w 0xc6629188dc8263 0x7fa3ddc0cf0919 0x3c0415c41ff819e 0x1e94607848c90bb)))) (q (q (q (w 0xdca4cec4f103fe 0x3ac2544a638f4a 0x2b8e28a8d1694f3 0x28c43e78b3b1715) (w 0x15bc6cc86671ed2 0x247c25a8c4d0c9a 0xf6c2148d0c9677 0x2b5a5cac599156a)) (q (w 0x2ad430586791b72 0x2b5e219865b0d96 0x23aa1c4c3891c81 0x1c244d64c0f8b4a) (w 0x2ff436b47098cfe 0x3d407587ce97fb 0x303e3d68c0e9893 0x23ca634cb4b1fbd))) (q (q (w 0x1cdc2884c759aae 0x1cde2dd88e88a23 0x239432e86770c8e 0x23c461688e70a2a) (w 0x154426888e29a1b 0x1f0c4f58f669a2f 0x13442dd855111d2 0x34762218c750cfe)) (q (w 0x27ac58d8f6711d1 0x34ae3e287c3138e 0x23ac32d8d1d1745 0x30b44738d0d0b5e) (w 0x3eec39b48eb91e2 0x23ac47a86590dce 0x16f4474473791e2 0x286445e48eb9c0a)))))) (q (q (q (q (q (w 0x23ae4708c4911d6 0x20f42688463156d 0x80c06280c111c6 0x4343548047015e) (w 0x34aa55bc8e10222 0x21825d1cc750cfe 0x155c0c18c499972 0x6046244d0d8892)) (q (w 0x14546084c499492 0x22c1c18cc29a3b 0xdc01783cd011e 0x33c2ab82030872) (w 0x2bc68e88e31892 0x20743548daf0226 0x2adc06b8ba31a1a 0x238447588e50a2a))) (q (q (w 0x303c47448eb98ea 0x13644718a4905ce 0x238447584c509a2 0x118c69a48eb98ea) (w 0x23ac4734ab789a2 0x1cde4788737185a 0x23c439b8aff11e9 0x23ae59685508e6f)) (q (w 0x18a433b4b2d89a2 0x1b925d1c65b0cea 0x3d62080c33b0202 0xbac57146e583fa) (w 0x30bc2db8c96981f 0x2a605580a88b6f 0x3bf2624c27b0159 0xeda3b4c6530ed2)))) (q (q (q (w 0xe32558cd491562 0x12341fe83c90ca6 0x2cec500438d8916 0x32443338c8e8793) (w 0x109421483c9139e 0xf2422b49cf9402 0x273e4e78fa907fe 0x36f259dce6b0969)) (q (w 0x2cec1d584b51c7e 0xffc22b891f1106 0x8c05e4b3b989a 0x11ec24b89af002e) (w 0x1f0c51389c108fa 0x118c28a85510f8a 0x14041f28456817b 0x3132647c9cf07fe))) (q (q (w 0x21840788c8f146a 0x10e405e8b4311ca 0x4e447388f3098a 0xf9425b8b3b11b6) (w 0x273c28283ff0a02 0x304c63b44b791c6 0x72403183370406 0x9840fa81f30352)) (q (w 0x247c561804f077a 0x115c22d84b5189a 0x12e425d84b711ea 0x220c280850507ca) (w 0x2e42101c9cf07fe 0x1446d784b781aa 0x112c77e84b509ca 0x80e10183ff1d02))))) (q (q (q (q (w 0xe1c329856f1641 0xffc51ac91f0973 0x31341018e81139e 0x273e28d8a8a8407) (w 0x10a421289d3137d 0x197407888dc9517 0x31de32e888a9677 0x387c1c3863d16e9)) (q (w 0x109463b850096eb 0x1cda647c3ff07ca 0x112457742038406 0x31d41e488f095df) (w 0x5c1b343c98d32 0x31a63318c6886cf 0x3e52648c0f10221 0x31a264bc6e30cc6))) (q (q (w 0x9242cf4c698dc6 0x182c33383a70ade 0x11c1e642498c0e 0x330e06287ce8c0f) (w 0x2e42686ca9310c1 0x313439b4d2b9492 0x239422480bc9a5b 0x3664268881d11ea)) (q (w 0x23cc130856f1586 0x34b41e48c890b42 0x16862b78d98817b 0x2384561c5c50e6d) (w 0x11410980bd1913 0x236c65c8d0c817b 0x244450c8d2b11e6 0x168447088e51402)))) (q (q (q (w 0xc0447a891f0b8a 0x20f405e88e71106 0x2f639b8c4d0e6e 0x17144708bad096d) (w 0x2439b88c3189a 0x2f409c8c61008a 0x15a41018564817b 0x12de305845e8427)) (q (w 0xb0a2d0c3b31c1d 0x20f6335827901f6 0x314c01b858503e5 0x1616334856f1cd6) (w 0x14ac109c6e90425 0x12c404d83709a1b 0x3bf263bcc771c9a 0x1a4466f4d2b89da))) (q (q (w 0x337e32484888d23 0x1b6473a824d1631 0x31dc2434d318d16 0x34ae2708d2a890f) (w 0x1bca052c0a50d8d 0x27322edcf450bb6 0x3632363c67f09b2 0x93430549cd85c2)) (q (w 0x35562b78f689a9f 0x2112204c4090715 0x55a6b1c8e1019a 0x11440214d658146) (w 0x329419a8ec29adb 0x19a41d58ec49b1b 0x160c1168b849b43 0x9341634db9835a))))))) (q (q (q (q (q (q (w 0x36f633481d3000a 0x313a16dc2db151d 0x195405082db014e 0x2a3c04d8c4e8143) (w 0x28432182df05c6 0x1954138856f0cd2 0x74c6dc820e8143 0x28400786550ade)) (q (w 0x9c404d82c2814f 0xa8a16dc669014e 0x19540d68583045a 0xa8c5d8820e8547) (w 0x284053859b05b6 0x9c42b78669001e 0x2ad40eb83e28143 0x15bc3348c1d0b3e))) (q (q (w 0x664053c0a104e2 0x6540eb837085b7 0x15bc334859b0b32 0xc1c79e41958142) (w 0x1a2c30083450156 0x15bc74b82db1142 0x2ae0ca865504e2 0x160c6818da10715)) (q (w 0x11dc1ef85f11642 0x15bc3348b670c86 0x2ac050865504e2 0x3e5c6d0836e8157) (w 0x19542b781ad0b0e 0x2ac05342db8142 0xdc1b840a785b6 0x29c0e98dbd100e)))) (q (q (q (w 0x66405082710ade 0xa8c2428586814f 0x1b441a28643035a 0xdc6de82c71842) (w 0x15bc1ba81d7100e 0x664050865504e2 0x29e0ca8669014e 0x2ae33483b31d89)) (q (w 0x151a0cac7e916a1 0x15bc05380ab0142 0x29e06383748143 0x31e463801f1191) (w 0xa8e5d080b90ea5 0x2122163cdff0b01 0x2534472896b1742 0x25245d0884485b7))) (q (q (w 0xdc49242df9272 0x319446a42e383ae 0x2e8442a43079702 0xe2e4ac88f1133e) (w 0x11de0a081a91149 0x25a2163c653058d 0x1a5a2a3c959003e 0x1d32321cc21040e)) (q (w 0xf8a266c465099a 0x13b478343e3818a 0x9dc543469789c2 0x2a7415e81f30da3) (w 0x1d360e6892f00a2 0x1d061cf87411e69 0xd6a2f6c5ed1889 0xcda3a9c6370d26))))) (q (q (q (q (w 0x3cd415847e98332 0xedc2544807855e 0x22863c3866b153a 0x350254ec4750f9d) (w 0x1fca5d0c9ab0476 0x5e260ec4e109da 0x19146db4c458246 0x1d4637187508c8b)) (q (w 0x33da302c6e90c09 0x14945b14c4f81ee 0x2cee29b8b3a96c7 0x23da550c3391541) (w 0x19341c748f78332 0x2d361858b4c871f 0x308a181c3350605 0x11d453c433588e6))) (q (q (w 0x2a2e29d8a8a94f3 0x380238dc2c90e35 0x150456f4c2389ee 0x10ee0c9843a95bf) (w 0x34ba1d6c3ad0955 0x109c64744ab81e6 0xa8e17b82a2991f 0x2ce23a0c0250e81)) (q (w 0xe4c0d94b398caa 0x16e0bf805a8367 0x1a5cac65b1729 0xb240ce400786ca) (w 0x22c1208080833b 0x16cc4c742418122 0xe141ea4cf79292 0x263c2d389849a07)))) (q (q (q (w 0x3cbc5258ea09a5f 0x6640e686ad0666 0x1241b88d269b6f 0x664028821b1b5e) (w 0x24126dcc92b07ce 0x2d5a6dec8fb0b66 0xb2c5b581cd0b0a 0x66465e856f1d02)) (q (w 0x32f22c2cdb907ce 0x292c3da81ef0392 0x16140d58b230572 0x16166dc83e70332) (w 0x269c103844b096d 0xdc1658743150a 0xdd418080bd18c2 0x3d046d787f501aa))) (q (q (w 0x16140288b9117e2 0x12541f381991b72 0x3a9c1e8420788f2 0x2bc1038375006e) (w 0x1440888daf0226 0x19844118776896f 0x3b42cf8b7b0b0b 0xdd45d48c61006e)) (q (w 0x81c0888daf0fea 0x133c2b784b50332 0x34a23fac4b7098e 0x3a45bd8ba90b0a) (w 0x131c267856f01ce 0x2fc62e388d68b0b 0x43406082a30c21 0x3e743084db997e2)))))) (q (q (q (q (q (w 0x99c3bb8ad51372 0x2ea41d183c71086 0x39c074858516f6 0x1fd402383751b72) (w 0x12d4263820708c6 0xf1e00f84b717e2 0x43225bca9316f5 0xeac1ba80c3079e)) (q (w 0x161626382070722 0x198407384b70eed 0x240618d29021a 0x2ea42b7801f17e2) (w 0x12de26784c70142 0x12dc1ba82d10f49 0x19542c28c5f06ee 0x7c26784c70ade))) (q (q (w 0x1241ba42d1840e 0x1447a08daf0436 0x66423c83c705a2 0xf1e2d6898e85a3) (w 0xdea25bc5ad10e5 0xb740bc458587ee 0x11f4674836685bb 0x31446ce436788f6)) (q (w 0x16462c88d408eef 0x18dc5b3823d0b35 0x514516423d8cc2 0x39ac1718b56828b) (w 0x25223fac56f05c7 0x296456a8b7b8b8a 0x3c7474082670602 0x7c0cc820708c6)))) (q (q (q (w 0x24ac65e87f516d6 0xb4424a866d060e 0x2aae555847a9753 0x2ea420283fd1379) (w 0x289c5d98f1c937b 0x19bc15187e71d02 0x32f4495866d060e 0x17144344ba989ba)) (q (w 0x143429987771767 0x12543fa8b6b137a 0x24ac3368307040e 0x1dda4dec2d1197a) (w 0x12541714c51840e 0x18ac7cb42e38ade 0x82409284e51b56 0x17fc1ad81a90b8a))) (q (q (w 0xe4406b8e63068e 0x29644e08497135e 0x11e43378ba90fca 0x26f45bd856f0332) (w 0x2dac6288bb30a66 0xc1c4958cbd05c6 0x7c3368463040e 0xdc23b412585a2)) (q (w 0x8262b78e6b16ae 0xed40068033158d 0x11de090837485c7 0xb8c21883b102ea) (w 0x382c06b80df1766 0x29641048b6b0722 0x118c1038b7b1752 0x32f44de81250a1a))))) (q (q (q (q (w 0x7c0cc83071256 0xb8e168866d092a 0x1954053c0a71e9d 0x2cf41568e8104ca) (w 0x6a423b81770642 0xc1c0cc834706b6 0x32f4495856f0cda 0x19540d580a68763)) (q (w 0xc1c13282671d02 0xec2053c92b0cda 0xac406f8bb301ae 0x6dc0e781c9014e) (w 0x8245b582e30b3e 0x2ea43f78a59170e 0x2dec092850d0cde 0x24ac65e856f0cc2))) (q (q (w 0x7c24a8199060e 0xb4410384630cda 0x3b4c08e84b2824b 0x6440fc87250e92) (w 0x3b241568795064a 0x6dc0e4826f014e 0x16342b8819908c6 0x2aa43f287e70cfe)) (q (w 0x19bc3f78b8714b2 0x2d5c5b58a93025e 0x15bc3368307092a 0x7c5bd8cbd1256) (w 0x3b247678794823b 0x3c740d58f908323 0x29c74081fd0caa 0x152428e819104ce)))) (q (q (q (w 0x2d5c0978b6b023a 0x15c41838199092a 0x32f42c6892b0ade 0x22c43368ba914b2) (w 0x27ac75a867f0fce 0x2dec33787e51382 0x3a52053c463003e 0x15bc32a8f1d0356)) (q (w 0x2dac07e8348823b 0xd940c8826504ce 0x14745d9811d1d02 0x29c0e785490a42) (w 0x22c44e089eb1d6a 0x19fc33787e70fca 0x2dec72185710b1a 0x11e4183892b197a))) (q (q (w 0x29e231866d003e 0x3f610382d1024a 0xbd474d82171661 0x1f9c4e387ef0e1e) (w 0x64633f8ae6824b 0x7e628d832d142d 0x2584103c01f12a1 0x85e33f8b1a8413)) (q (w 0xaba168c37f0545 0x28c2169c2d505a6 0x35b216ac6670ade 0x3246a242e380be) (w 0x7c03889528693 0xec620d8e3086ff 0x105e20c84171a81 0x49616581250cdd))))))))) (q (q (q (q (q (q (q (q (w 0xd6220cc04d1081 0x178417d447784b2 0x1a8c34f82d30432 0x235c03888c685f7) (w 0x152629c8b168967 0x1c5a392cc41131d 0x7ba420c46f09c2 0x26f60d58b231496)) (q (w 0x28c62d289131309 0x2522554c62d14b5 0x26143a185bb00a2 0x351c78c8c930666) (w 0x28c44c781cd1552 0x267a15bc65f056e 0x1a52199cc2d01fa 0x2c244d74695986e))) (q (q (w 0x1c3c4e082eb0612 0x21e43f787e51e8a 0x243416588230cde 0x22dc7a088f30d2a) (w 0xccc4bc89a30a2a 0x2dec02883c7126e 0xccc379899f17e2 0x23cc4ca81f49047)) (q (w 0x2bc06080cd1f1a 0x268e704890c932b 0x7d40e781ab1a5d 0x23cc0618f8d0f72) (w 0x51447949a39346 0x7bc3dc819b0186 0x289c3f389a3162a 0x265442b84d31756)))) (q (q (q (w 0x267c199897908c6 0x9ba0a2c90d015e 0x7c45c38ed5036e 0x66c3f787e71de6) (w 0x171453d866f00a2 0x118c4988b7b0b72 0x9be133899f0596 0x23cc5258b23126d)) (q (w 0x22dc486814504de 0x5020a2c0af133e 0x3b8c4528c8b043a 0x50615388b70f72) (w 0x63a137c92f078d 0x265607488a584f2 0x51641181450282 0x34ba137c8b704dd))) (q (q (w 0x9bc0d481411c7e 0x50460683c68283 0x145c3bb4141916e 0x3ba447988790596) (w 0x22dc5bd80511e82 0x504486833312f2 0x267c49b899f1046 0x267c5f88145021a)) (q (w 0x191c50f8d1a8283 0x5160a086bb0cda 0x235c0a285bd1309 0x5142d8898e828b) (w 0x1c944c2414591ae 0x235c0a085bd0b62 0xed401b8b0e84df 0x30842178077049a))))) (q (q (q (q (w 0x1dde1c28d3a8e4b 0x11fa411c33b175d 0x252420f83bf1f9a 0x26bc06b80e11432) (w 0x1f0c51389c116c2 0x287c28a85590f8a 0x24c44cb82b7121a 0x19b4199897908c6)) (q (w 0x1ee21dfc26f0282 0xefc33d447f9b5e 0x36bc7d643bf8282 0x252402583d31432) (w 0x10e422484431062 0x9bc1998979077e 0x60c1308830877f 0x3ba401a887903e6))) (q (q (w 0x11fe50c805108fe 0x7d421d85d9143d 0x20c43e2804b04c2 0x6040c28a2710f2) (w 0x19b423184d316a6 0x9bc1df847f1292 0x10ee19989790282 0x1ee42d78041131d)) (q (w 0x10613782611b96 0x263c4c28dd50aa5 0xadc2d785bb121a 0xccc4bc8463143e) (w 0x154e13781410cda 0x21e42a982450ae5 0x22dc13081f30082 0x10dc0ba404184de)))) (q (q (q (w 0x1c9455a80a91dd2 0x36b42b7864715ae 0x16ec4c789850cb6 0x384c37382b70b5e) (w 0x25e423c8495116e 0x252413781410666 0x20c402580408153 0x252405488790306)) (q (w 0xccc4bc826f08fe 0x10ec42b83bf04fe 0x263c08e89848083 0x2a64a485af0b76) (w 0x263c15bc5a51309 0x22dc0288bdb1e82 0x31d452b84790152 0x10613780410282))) (q (q (w 0x29f4054cf8d0225 0x256c75b804112b6 0x1e943dc41418082 0x32c3dc426f8f26) (w 0x1e942d7898f1882 0x9bc4a48b7b133e 0x32e0a0804112b6 0xb2c59881711459)) (q (w 0x2c441c38c9c8283 0x1ee20b8c6530ade 0x281a137c0f501d6 0x25aa199c46f09c2) (w 0x344086826f0196 0xefe3138d1e8197 0x1044b588b50151 0xa02054c0cb12b6)))))) (q (q (q (q (q (w 0x442140c46508ce 0x2a4061826f1f1a 0x32c4ad804112d6 0x120c140847c8153) (w 0xa0607a8e5c84df 0x2752054c0a917e1 0x3a944cf443b865a 0x256c020896b0152)) (q (w 0xe941e940a98196 0x1b9c33286728197 0x11fe1898d92874b 0x44a1c0cb1b0701) (w 0x14545d04553819e 0x11240c1855a8ae7 0x1aa41408f9e8ce7 0x84c47346a991c2))) (q (q (w 0x1c9633687368427 0x1cda3dcc3ab1a49 0xdc1ba47378b8e 0xaba498c1111b5e) (w 0x268e4e189c11786 0x230a4eac6270da9 0x2caa461cd270cf2 0x314c5ab4a318c36)) (q (w 0x1a56334856f0d2a 0x23c22fcc5f90b99 0x3a0252bc725096a 0x1cdc45e87eb0e9a) (w 0x1cde39288f11106 0x1d3660681a9125d 0x1fae1078b67167d 0x13542a883f30d3d)))) (q (q (q (w 0x22f66618e1687e7 0x1c9447887371899 0x188423380e48e6f 0x1a7c30d8366925f) (w 0x2eb448f4aa99be6 0x295c39288f11a5a 0x2d4430a85d6958f 0x238c26887f70f86)) (q (w 0x239c1e488f3158e 0x1e5417c8a9e95af 0x38415587e7073e 0x126475a89ab0cde) (w 0x27ac1548bb90b22 0x118c28a8ad71382 0x23c41de873711b6 0x238c268867f0e4a))) (q (q (w 0xf2447988e7158e 0xc740c186a88553 0x3244430832d0a36 0x295c39b88db00a2) (w 0x238c268867f077a 0xf2447988e7158e 0xaa664482a911ca 0x247c21f8bad1a2d)) (q (w 0x1f0c52b8c4d1d02 0x23cc39288f111ce 0x1c9447884951402 0xdea155c8e70a26) (w 0x11f423d839b002e 0x2eb4471846316c2 0x23a462685c51d02 0x15443e285b9144e))))) (q (q (q (q (w 0x270410683d714ae 0x236c39288f10556 0x239c21f85130e6e 0x29245c88e808557) (w 0xaac26884d905f3 0x125450088f314ae 0xaae473872511e2 0x134426c82f914ad)) (q (w 0x125450088f311ce 0x278a17cc72511e2 0x22f408488e3015e 0x295c02880bd05f2) (w 0x274084439b9972 0x21841a18cb90f9e 0xaa447a850d0a2e 0x238402880bd11ce))) (q (q (w 0x176a154ca571586 0x185440e86a705d6 0x1f1440085510892 0x220c1cd8a27154a) (w 0x23c424a8a0111e6 0x295c17c88e70e4a 0x2aa21cdcac311c2 0x1f0c2a884410c2a)) (q (w 0x1ebc4e08a27138e 0x16e45d688e31b3a 0x295c39b88db123e 0x23c424a8a0111e6) (w 0xbe415588e70e4a 0xe6c4308ac311c2 0x36bc08242a98552 0x23c41548c4c8557)))) (q (q (q (w 0x62c3e742a98e4a 0x239452b80bd1a5a 0x2b7a05ecc890552 0x3d42154c0f10686) (w 0x2dba17cca65182a 0x2f43748a1b03ee 0x113c74042038406 0x1c9447880bd0406)) (q (w 0x84a101c0bd1372 0x152c1018d2b0a5e 0x2f447280fd11c6 0x343447a872511e2) (w 0x1a42101c0bd11ea 0x4c05e421387ca 0x1c9447888f31402 0x113c1c183ca8737))) (q (q (w 0xe6c34c8a35017a 0xe6e39288f11d02 0x366455a8a9d166d 0x238c07e88e50cce) (w 0x3a0448f856f0736 0x2f439288f1096a 0x23c462682030d76 0x11c43e742038e4a)) (q (w 0x3f447188410ed2 0xe9c1d183ab11ca 0x1c944788e81123e 0x23c46268203017a) (w 0x10c44cc40bd8e4a 0x219c64f810c8407 0x604414886d1b16 0x134c5198555030a))))))) (q (q (q (q (q (q (w 0x4b21cdc95f1092 0x36d2096cdb504e6 0x4d21cfc1550246 0x2242018457084e) (w 0xfe037803f011e 0x23e13a80c31c79 0x4d60c089cf11fd 0x26f21d1c5b112c5)) (q (w 0x23244b18961039e 0x226c2e385ad0b72 0x26ca1e4c0c30f7a 0x15fa1e5cc330a4e) (w 0x26ca1ebcb63163a 0x15ac0fb840116c6 0xf5e1eb84ef14be 0xf5c1ed84f31591))) (q (q (w 0x286a1ebc95f077a 0x1ed405e44038a4a 0x12d659180bc884f 0x13ce27184f31365) (w 0x32293c30f0179 0xb6219ac335179e 0x9b6343826d064a 0x81a16cc4d312b5)) (q (w 0x14dc44e420780e2 0x9ec62b45378a7a 0x26d454b8c148bb7 0x97c5018c448d0f) (w 0x14ec65d4691994a 0x1c962d083748d53 0x168239bc0c506e9 0x9c4636476981ea)))) (q (q (q (w 0x2d4c30d8b2e8f6b 0x156c3e28a2705ee 0x1eb446147cf89a2 0x21860738374903b) (w 0x1044ad48839c56 0x14d4109489d92d6 0x230e268847c917b 0x373a3b8c53f0ee1)) (q (w 0x145455b48db8c52 0x8ec0118cce91c3 0x2ec18e82f505de 0x2b8c73682830166) (w 0x14544708bb50cfe 0x2b9a11dc4d108c6 0x1592470c2ef0d06 0x741bd48e389e2))) (q (q (w 0x119c1fb80190af2 0x230c102848306ea 0x134405780c114f6 0xb2c33787e7144e) (w 0xe9c3038374840b 0x11c1ba43f78316 0x23722bcc10b08cf 0x286a303c6630a6a)) (q (w 0x13b452648e589c2 0x22d4140837491cf 0x23c63d2837491d3 0x23ce0868f4310c1) (w 0x288247ac8830219 0x385a48fc6571ba2 0x1f1a4ccc0c301d6 0x328c14d4a0189a6))))) (q (q (q (q (w 0x28861878cf11422 0x3d0251ac6071a0d 0x3bec4de4a4980a2 0x295e13c8374949b) (w 0x11b425787e11a16 0x11d43f04a5f81ee 0x28641ba82790316 0x86a3f0c0f70502)) (q (w 0x47a53dc4cf1b6e 0x1504379835f0442 0x6641ba807902f6 0x10d40b94a9787b6) (w 0x3ec1ba443582ee 0x3a41ba4a9d8206 0x25b407e895c953f 0x212407e88469553))) (q (q (w 0xac01482bc956f 0x258c07e89529587 0x29365268f1e958f 0x2b2626884d9108d) (w 0x2b5e6f0818116bd 0x258a56fcd090959 0x24d44af437f86fe 0x81e1038960926b)) (q (w 0x8ba305c6e70c15 0x8b64d88583045a 0x25e2117c70b0fd5 0x1b3433d470b985a) (w 0x20642cd842f1a9e 0x73432d86291b3e 0x2d9424e46cd94b6 0x16ec5b68ab49033)))) (q (q (q (w 0x27ac75588ff075a 0x13442f982170fee 0x243c480867511fa 0x1bc4314862b0c92) (w 0x19ec646890d0dce 0x240c32d858d1cbe 0x1b3636686759882 0x2f6a52dc34906e9)) (q (w 0x300405e48db91b6 0x3fe07f85a095c7 0x2c5e423801f1091 0xbac1878d190151) (w 0x1c9654e8724861f 0x1b2c58ec3a71729 0x2e8c31481890cf6 0x20f20c4cbdb074e))) (q (q (w 0x19e632d8a790cf2 0x1c941ba81d71571 0x11fa33cc6750cf2 0x3dc33c447f867a) (w 0x1eb40c446798cea 0x26bc0118aec8313 0x1c9628a8bb91d56 0x43453cc7a5153d)) (q (w 0x1b1a591c0cf15db 0x310470a46c7830a 0x2f6c3148b94967f 0x2bfc4c387110722) (w 0x25844a8801f130a 0x19e459f85bd0f5a 0xd243b546799882 0x30845ca4349819e)))))) (q (q (q (q (q (w 0x18a43168bb10dce 0x23145ed867b1746 0x19e446687ad0b76 0x19d43668c410cb6) (w 0x25bc2de88ca8ceb 0x19d46168c410d9a 0x4de09b81548ceb 0x3c8233ccb2b0f5d)) (q (w 0x31045c740238046 0x310440e46cd9296 0x30b44bd8b2b80a2 0x1b3632d8b9d0d9a) (w 0x10259fc64b17b5 0x261a5abc01f1d5a 0x23646208b5f8b7a 0x143c23446cd8d9a))) (q (q (w 0x2d8e430810c88d3 0x23aa05fc003017d 0x185a475c4c90d02 0x1c925b2c35904a6) (w 0x28e4106847b002e 0x1fdc3fe89c113d6 0x1ff629f89748e4b 0x16ec49c80511039)) (q (w 0x253c6208951103b 0x15c440e4a39985a 0x20764a88c2d129e 0x72412b8b150f3d) (w 0x334186830514de 0x2072182ca390c96 0x27ac75585f31b5a 0x2cfc05e8ae90fee)))) (q (q (q (w 0x211c4a68aff0d9a 0x253c72f895b060a 0x6245784305985a 0x253c1828c4112a2) (w 0x62632d8af5185a 0x183c23184d10e49 0x3aaa182c3510a2a 0x185430685d7142a)) (q (w 0x1b3433f83050d3e 0x624268867515fe 0x24ec59f8b2a8e4b 0x31042dd89608f3f) (w 0x397c44e87250f3e 0x257a392c18908f2 0x15d430c479f985a 0x1fdc38787dd051e))) (q (q (w 0x2e417b86a31006 0x24c45ca457589ba 0x24f45ed80510c52 0x62423c8fbd0b76) (w 0x1c9432d8c3f185a 0x1674682461995fe 0x8400347258f1a 0x1e13382af055a)) (q (w 0x308471785970dc9 0x196c5d186e7156a 0xeb4620867b1d4a 0x18645ed86290c56) (w 0x2c742dd893c855b 0xab461686e71f7a 0x2f6c33d8c410c52 0x6260c484790c32))))) (q (q (q (q (w 0x3ef446585c31279 0x19d415388db185a 0xdd2156cc410312 0x16ec4b7459781ea) (w 0x212c78488f48b87 0x2e7405e82670aea 0x21bc2e1893d1c56 0x118c33a865b1526)) (q (w 0x25bc2ef82ad12be 0x1b9c366867f1882 0x253a156cc2d0cf6 0x196c1568c2d15ea) (w 0xab45f5870a855b 0x165c69e42ad8cb6 0x170e48f80bc8aeb 0xa9c09782f51151))) (q (q (w 0x15d40758d3c8c33 0x110c2688b428aeb 0x33fa372c93f12a2 0xabc06b870f17c6) (w 0x1b945668267170e 0x1c2e4e2832d1022 0x5cc643814d0219 0x2bf40fe8e6101e2)) (q (w 0x353c717824f0e16 0x18a431583ad0c16 0x3a9433b8ba3017a 0xab432d8af50cf6) (w 0x19d415388db1c6a 0x1aec0cc8c410312 0xae015858a875b 0x1a1a2c5c0f119d5)))) (q (q (q (w 0x11942f187c313d6 0x28a44e5855107de 0x15d4057850d0a6e 0x1b9443880f1021a) (w 0xa9c097847909a2 0x110c4bf867f0332 0x1cdc0864537927e 0x1b963d689508c17)) (q (w 0xbf626282fd1591 0x1c2e06688b511e1 0xdd41d9802b0b41 0x125443388b50222) (w 0x15d2015cd410be6 0x27ac4e2802b0a1a 0xae0cc82170fee 0xc721d9c53712a1))) (q (q (w 0x14de28d832d0302 0x1eb417e802b0765 0x196c1d68d53017a 0x19d415388db055a) (w 0x1b32015cc410312 0xae01582fd95fe 0xac4a485c911ad 0x19d41538e3511b6)) (q (w 0x1eb444e402b8312 0xeb6015865b17d6 0xece5f98ef517b9 0x85e2688305042d) (w 0x23122d0cbf31049 0x310449f81890b7a 0x1eb640a88c68f1b 0x1c4446485bd12c1)))))))) (q (q (q (q (q (q (w 0x1b345ca83910f5a 0x2f6c33d86290dce 0x62432d878d15ea 0x196e620802b055a) (w 0xbf2366c5c91191 0x62433a86cd06a2 0xae32d802b055a 0x1b941d685bb0cb5)) (q (w 0xae1d6802b1882 0x62605980bb0c31 0x2f2156cc5318b1 0x362c5b142fd9c7a) (w 0x18667388372875b 0x196e1d58c5307a1 0x139433ac00d06e9 0x19d2272c4f51f3a))) (q (q (w 0x137c25246758022 0x1b962fb8a168d9b 0x15fa366c6eb0d99 0x14ec58c46eb8d1a) (w 0x3460145ff8bfe 0x1a7c66886c08f1b 0xa9c0978801101e 0x27ac5528ca10cfe)) (q (w 0x13fc33a46c18f42 0x13e433a47ad89d6 0x113c33a47dd89ce 0x1a962ef86a4902b) (w 0x19d240ec5f71829 0x27b467148a98a4a 0x163e2c782b491b7 0x1c5c1ea84710c31)))) (q (q (q (w 0x32a30cc3871082 0x2aca065c6751ce2 0x160c71b83850d56 0x19ec32381ab1f66) (w 0x183a48fcc3f0c62 0x163c3ca41e583ca 0x2c344088809170e 0x220c06b886f065a)) (q (w 0x24044b882671432 0x30b4015846303ca 0x79605e867f1226 0x98421c816d1051) (w 0x203c58a83d31466 0x237c4e28c61006e 0x36bc441886706ea 0x134402886bb1432))) (q (q (w 0x244c0f2879f11fe 0x1a740b641e59c0a 0x66c30b8827051e 0x2c540f8825304c2) (w 0x1ec1e98c610872 0x2b745c88931015e 0x28cc57488470222 0x203c38789c70fb2)) (q (w 0x14544088809101a 0x253c0288eab04ce 0x79463888fd129a 0x247c05e86ed113a) (w 0x30b4015867b1c0a 0x27ac2c841e59226 0x24c4693458f9382 0x16944b1459180a2))))) (q (q (q (q (w 0x7960f285908d3b 0x164623184d108f5 0x13142688e89118d 0x7c5f780408f2b) (w 0xac1de8df6901b 0x84e3318212923f 0x23224bfc30d0179 0x37fc24449cb94ce)) (q (w 0x22ee1ef88ba93db 0x139251cc5a51199 0x2d046d14ab59516 0x134c5ac86b4959b) (w 0xc2c14e4af1898a 0x3343b5429d835a 0x6046c5885e8ed7 0x20ec0c2881b1736))) (q (q (w 0x30b4465808f0ed6 0xc346c7883a811f 0x23e61688cb011e 0x206c37382591df1) (w 0x217c549818311b2 0x3ac07388bf1192 0x21fc60987990dfe 0x1e94151883b021a)) (q (w 0x2f417586fd015e 0x30b446584d1011e 0x1b9c6d942598036 0x183c51488d90a1a) (w 0x2bc268887f08c6 0xa8c41d8b27021a 0x30b4465808f017a 0x1184514476b8036)))) (q (q (q (w 0x197459284a90a1a 0x2bc268876b1192 0x4340608375005a 0xa8c41d8b270222) (w 0x30b4465808f017a 0x38ac46284430036 0x2c9c08680c106ea 0x23c05e82a31076)) (q (w 0x23e00d8c2d1196 0x2bc1408c111191 0x36bc08980d706ea 0x153c462804d15e6) (w 0x1dae61688cb0886 0x2b3257ec6e717e5 0x1dac57e88d90a36 0x23c42f81831036))) (q (q (w 0xac467887f04b2 0x23e61688cb09a2 0x233c2d28e051199 0x19fc69f8bd50056) (w 0xac46788d90bea 0x30b446584d1011e 0x1a440a8408f95fe 0x3aa4463415182f2)) (q (w 0x299c5ea4179811e 0xac4678449159a 0x231c3248c2d1196 0x9660bc88d9011e) (w 0x16bc6c5891b0ecd 0x231c01588cf02be 0x131412c881b011e 0x6c24989ca84b3)))))) (q (q (q (q (q (w 0x3c1a3b5ca6d117e 0x13ec2748bcb00ea 0x1dac12c885e9397 0x236404788c70c92) (w 0x370c05e425982f2 0x214a533cae90ed7 0x11245668bd501e2 0x30b4465802b119e)) (q (w 0x5e446c808f118e 0x323c2eb88c895fb 0x2bf440d89cb0872 0x20ec27d84e91e0e) (w 0x203c4e38a3314ce 0x280c1aa89d11012 0x233c43f832106a6 0x30b446586990056))) (q (q (w 0x5e446c808f118e 0x54a12cc259098a 0x2dd472980c91ace 0x10e44e38b1b119a) (w 0x3aac56688c51012 0x1a644648bd50b5e 0x19fc01588cf0bea 0x32627d84c511b2)) (q (w 0x324647853d02a1 0x2bf4783881b00ea 0x232c43f84fb09d2 0x23c4638699185a) (w 0x1d612c84c502f2 0x206c6c5891b1b09 0x1d441d81850193 0x23c4638c2d1196)))) (q (q (q (w 0x110c6a8811280eb 0x20ec40d8acd019e 0x217c0c081830a36 0xac46784c500ea) (w 0x23c4638c2d1196 0x28e203ac17911b2 0x16bc4628aeb16ea 0x54601588cf0d32)) (q (w 0x23c46386490691 0x32442f407580ea 0x1d441d8181030a 0x23c4638c2d1196) (w 0x12c4078885e80eb 0x34fc2868bd50a36 0x17d4465883b09b2 0x236433f802b119e))) (q (q (w 0x32406781508193 0x23c463817900ea 0x139c45d4075985a 0x3262fa81f8811f) (w 0x2c6203ac0751ab1 0x198c29d89bf085e 0x14d46ff8e4682a3 0x2784698888f0912)) (q (w 0x198c23681511996 0x1b8c038864f1192 0x54603a88d510fe 0x14fc42f81810f8d) (w 0x235c26c801b0a1a 0x15d4467415391b2 0x1d446a887f0b5a 0x54403a88d502a6))))) (q (q (q (q (w 0x17943cb415391b2 0x2d473f86fb0e72 0x1a9c30d86810162 0xbdc73d8ae70612) (w 0x271c3f7870f04ce 0x35f408940b18fce 0x2e0470f879302f3 0x235443f85b9119a)) (q (w 0x144c2a8425980ea 0xd260588309887e 0x23444608259017a 0x19bc3f68a3309b2) (w 0x235400d815111ae 0x1f1a1a9c0af00ea 0x10fe26c81810a2e 0x383405e8a5304b1))) (q (q (w 0x1fbc387847906a6 0x23540a888d70cde 0x2e4a0a8c01b00ea 0xbdc0588ae7082a) (w 0x2322058c7e51382 0x54646c815302a2 0x2fec05788f5060d 0x10fc3f3885f144e)) (q (w 0x7c23181450cde 0x51603a88d50036 0x156c22188e91189 0x15d41db41538302) (w 0x23a42528b250552 0x217c078853f1922 0x1fb4519887f02a6 0x6c168866f017a)))) (q (q (q (w 0x2324269807511aa 0x325c2674153828a 0x33d4508840b1f46 0x1d446a854b10fe) (w 0x277212cc68b0dc6 0x2d4c190846119aa 0x14345c38a2719b2 0x19bc50087ef0fce)) (q (w 0x96405e81810cc6 0x54c46b8cbf10be 0x54446381451192 0x1d446a88d90036) (w 0x6c33741458272 0x2f420c88c482a3 0x2bbc05884431036 0x234400d88c10aa2))) (q (q (w 0x1d446a87ed1466 0x97c5e540b189b2 0x19cc21b84291036 0x3f7c29d83371632) (w 0x131427f84eb1e0e 0x217c33186e310fe 0x1fb451980c7197e 0x2354560801b0cde)) (q (w 0x16e446a415380ea 0x193412cc8cd00ea 0x2baa0a9c1531fba 0x3e437b425f819e) (w 0x3ec207cc3430a7e 0x3c4331887f0ffa 0x236442f853f0686 0x553)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,231979223440663917566649083371293077455485437705601028),(1,767611684168205080676144578579),(2,1071983720276615343),(3,6287759928510736232138759754465301),(6,119860593524871),(8,119860593524883),(9,16980386007),(13,11274756136),(15,16979255381),(17,25692293347692855668432917),(21,2040039),(29,16980385975),(31,67707225388769673665978503),(32,138546787311701),(33,7674750845609181282439),(36,8523422699330576130183),(45,386578382959305066761281567924922548912145),(49,1040442027324833961),(52,788222854663798920),(54,389300641935232441916208542080267184160785),(56,139102516093015),(58,16711483432),(59,609136323133382041685091147919),(61,86321663098964),(62,927845989125062799),(63,8302021208908934307984),(70,7674683293264038183052),(71,9445872510600736366805),(73,14056855885013754445856),(74,3099179117818564100100),(75,314474552378751811843661570103),(76,1040457420286337199),(78,8191210140077483270291),(79,14429708436),(80,127008962437301),(82,636378258216773486448148144275),(83,9371846775896218968120),(84,16912916604),(85,1040455773166428295),(88,62644189870595374027234674505123430429),(91,140749770711199),(94,1474612),(95,3457015723696180486357195690514553264350076932),(99,1139528367697362984),(100,38387195238936808475852831),(101,8302016730051741024391),(113,6936816843473419022338787987595268),(114,6288235297788053273067978110517266),(124,1148536113151058067),(126,123703179010133),(127,1040449725516734599),(128,1108007568553730207),(139,124824616379946375282081811),(140,9372054001961546399910),(141,15099961385),(142,8523427202930136490153),(143,7527109348922511081613),(146,4686036011199792324653),(150,66195699233425203565682833),(151,1491011),(152,139649050722388),(154,35560540600268916693626272998060449821),(155,547226323740560419559297925260),(157,1040432130780577942),(159,2854839791713383417039490991176513571222003874),(160,51177732271744540592822693277680771078),(162,6198673515649463287837),(168,206719461302312),(169,9408978980667109679144),(173,1148557008704086178),(180,314474552489265612859512143894),(182,106389051217826614903824401),(184,8523427203479959404712),(188,950370033166614674),(190,11437661400033671921702),(195,136354877866057),(196,2535563669436711720926666868187157),(197,127008023060627),(198,8117526774614976856221),(199,140200014921878),(200,4686036011202275409976),(202,1697926886896533596),(203,14295670947),(204,163),(206,589386673542727774707744133008072867201028),(207,963883583378350223),(208,136354878521464),(209,136354743648329),(210,10773348923201055662084),(215,98967590600869),(216,125355869667493),(217,3579060206902842753046),(218,125356406571173),(223,1540298698834763798),(225,1182078345683406479799258878105598260983160838),(227,792729753027379335),(236,819750800968704134),(237,1035923583082487942),(238,1035927981732978822),(240,1008911332173152286),(242,1121512868938063999),(251,140752589652175),(252,38387453493353840409575455),(253,37480611401557445557133340),(255,123709353918621),(257,126457260597391),(258,3184707251688415711800535743389749),(259,1139536064412590180),(260,1139536064413335652),(261,38387195225412265564250143),(262,1540282755446136851),(263,102266259734690),(265,9445881510103007060183),(267,38388006913699798202359863),(269,15436906617),(273,9150625492690382504056),(277,999920074226901139),(278,73752924623186772710604948),(279,5172618633494262933140270453457058),(284,14093884496541143916583),(285,2576175536713696768907899732140064),(286,77078282337941328869294242),(287,138003139313814),(288,62871743390167550533894278),(290,17181302951),(292,9372022475663905243337),(300,15302197288),(303,117111747322013),(309,215420307399721715249061290004),(310,15385156547615750807578),(311,841831266642862133021270769670),(318,109960827248721),(320,14430052487),(321,29319919527919614859411478),(323,1076480171736342663),(328,9445746389467654250646),(329,9076622338665963864214),(330,1013430327111630998),(333,103366241058964),(334,1099004215307944109),(337,562996686424023069),(338,1153060604975792276),(340,9224340403142093242398),(341,7896026205551422668934),(342,9076838540037796208775),(347,138553766936679),(348,8449563658843757912233),(349,1148541612319850653),(350,104465886920854),(351,116011228913830),(354,999908531435200647),(355,8707894651365021622478),(361,11437256077716543168534),(362,1040457422434017446),(363,1117003218305491064),(364,9298113844446847803421),(365,623986465153411262163460751410),(366,8191210156572640796814),(367,623985860247671464507285610546),(369,7564070381167729320071),(370,1040442027995627655),(371,1031445275242733716),(376,1711436584052023325),(380,519972560624343499849060016147181626384428),(381,284378076547286408327107630449521250864544361700622358),(382,1121499673254854708),(384,1148541611380326557),(385,1139513522008613011),(386,115154870354291436691300407),(387,16644636840),(388,1585320401323089999),(391,57128423270156396526829599),(395,1711436584052219964),(396,1108009218089869462),(397,139102516584605),(398,38387896215219308503482400),(403,1720444882952609823),(409,123709756711093),(410,9076811512392852275335),(411,140200551743650),(418,1148522920622260386),(419,9408839379524156366998),(420,282137046474142773935540788467799565478623470627913757),(421,631407152995754114171500994708),(422,9408965503957450809503),(424,38388006895679902000422967),(429,77077544414110445611589794),(434,67),(435,517285692445196139661858342065528107532360),(436,262474119257666047147497807878),(438,224307217989731),(439,108312768168070),(440,109412279795846),(441,116009349562502),(442,1196166),(445,30225949719762040749342724),(447,1139537163924217958),(448,7708117872316524970402188953690116),(452,1031448024021835924),(453,623996741022877986513727455282),(454,8117526774615580508297),(455,1139536614974398665),(461,1062220261448776395945690185813),(463,470474040419427630577121108108),(465,126458199195689),(466,140204444647607),(470,10671521937),(471,122060220784775),(472,1720444885033148487),(473,1153061704487420049),(474,963883583378350214),(475,1035941177416278150),(476,940910600928272299739285790842),(477,109961096085576),(479,138000857333908),(481,12986944728738600394821),(482,65894131933376791251583111),(483,138553901154425),(484,963869836059811926),(485,633901772974204042796395126870),(487,5571461693649657053240),(491,77380661434342226011095126),(492,15053020595190753755202),(494,112710814679174),(496,10671521939),(497,959380530956247174),(499,15100870713),(500,140200350449823),(501,7748727289401961281181636551303190),(502,419248647444976399316562953021756207677446),(504,14021056788617746849869),(505,114860939934234693262360653),(506,77380661434359820144066734),(507,1040449725382860996),(508,284377893859581741964303672503540174671538277199265798),(509,1052281677784264068520481103889),(513,140202833838299),(516,116561655931021),(519,8412710707491904209032),(523,1720444885033164879),(524,117111478722705),(527,1860056470931497033),(528,968384434159239314),(529,1031445275377049801),(531,103915527094324),(533,932341889620869256),(538,932349587141902486),(541,945879886450947027661186392086),(542,126459139391609),(546,9372081032905025372348),(547,1040455223410442399),(558,123159329702032),(559,130857387475110),(563,13490077833),(564,1540284404982276118),(565,900812294384124038),(571,104466222538897),(575,9445881522748866879661),(579,9187478468785342161058),(581,120960574849172),(585,572004985190408223),(594,122060220711062),(597,14429905031),(599,1040449725718405270),(601,6198664521646495924264),(602,125906632122420),(603,126454441386014),(604,9298199470571913838793),(607,1071983720276877513),(608,139103322226908),(611,15436415097),(614,15385147559110341468186),(615,15302197369),(621,2535563671855448907461402672087084),(623,74357461319984127709347991),(626,123709890871453),(633,9335065932723589333078),(642,1135030266232471708),(643,623989487504961895271482228884),(645,6198817630840223883304),(648,88558502237201202464522306),(659,16980090932),(667,38387896215218206508572701),(673,1144024816807821366),(674,1008928926440464542),(675,1139547059529613432),(676,9408825870374541697174),(678,100616656552071),(681,14295474312),(686,17180385341),(687,140753528930479),(688,9445746397716005118153),(694,99515802632276),(697,14093884498192760496175),(698,127008492937378),(700,110510986133650),(701,120960709206197),(702,1148557008704381135),(703,9335034403677772824780),(706,32946918257610494450909188),(708,604183958513357732669514031252),(709,118211393142943),(711,124826276911211769093611602),(712,12544348973408069525572),(715,14429642898),(718,125906229469331),(720,77380661195637149491855376),(724,1117018059967357001),(730,1035951070872805472),(731,1153022120793710737),(737,7933059321779763331124),(742,37782953658532082238308398),(744,77077249176143169047486504),(746,4686036001307274756156),(747,12987079838376689066064),(748,12987079838376689066057),(749,75564874335441878003196051),(758,1153060607593390253),(759,130307430383788),(760,138554371571884),(764,314474553006017673192249245754),(765,1153060606586691772),(766,123709488152735),(767,77380661434359820211380431),(770,140202833731759),(771,140202431144086),(772,77380587633871626778149073),(773,14295416966),(775,4686035998007800537108),(776,92369446707228),(777,127007083389097),(780,69219305198679719050231944),(783,14429905044),(785,124825059254940277282226198),(801,9372081034555299676359),(802,139104664338552),(813,9076838540037326405767),(824,14429905032),(825,1585320401322631185),(826,14631420108),(828,1544803399852851260),(829,2097401),(834,14905446626656480772125),(835,63473212927221098099349964316182241324),(836,76473782489599975722557588),(840,67101913865684573723173006),(842,76775312972732982241976489),(843,8302030245798761267240),(846,126458199318614),(850,309521885785468454562148270109),(852,9408956492909435781240),(854,1040435979809628329),(856,77380587633871626778017980),(858,1153060608667254972),(860,134152566751389),(862,1153061709118423223),(864,844313494799583576927473614903),(865,1720444882952626235),(867,38388006895683748143276049),(868,9150233644883486449693),(870,74357461301979076122558632),(872,860288146155643045),(873,118211795779765),(877,1153061708313116862),(878,8486322015906839584791),(882,38386973864497126689980448),(885,9335183022465476051148),(890,1040449725517078711),(891,8191210140077953040531),(892,1769950938648330244),(893,1787965337157812228),(894,37782326446705681700921364),(895,100616589467688),(896,631424380963487400631592992888),(897,232759024547746369773009944598),(898,120958427046042),(899,1769972931565568044),(900,38388006913698149270216735),(901,14429888669),(902,3547423),(903,3547445),(904,4686035998007800537158),(905,12282282143),(906,3547409),(907,1031445275242807497),(908,14499618272979467206722),(909,11437553313092724973609),(910,3252501),(912,14647097636781151133702),(913,3350807),(914,9335083943271593222230),(915,9445872510600199241890),(916,3514653),(917,3547421),(918,4686036000207293366332),(919,6862963503626974257287),(921,131401304367238),(922,3219749),(923,14295408774),(926,3252519),(927,3285287),(928,30830486416546752706707495),(929,102265924141192),(932,14942340130748496445506),(933,1783483730447679532),(934,9408879935012157595810),(935,1022608294668062850242652594198),(936,140204712779959),(937,9408970008103478436002),(939,73752407920702323718111382),(940,37782326446705681499455508),(942,104466222489745),(943,122060220833975),(945,3137847),(947,81368692539408),(948,127008023134343),(949,14295728180),(950,136350716731432),(951,309514329740872988338164072470),(952,1148555360644817055),(953,9298276029015122174128),(954,1040457421293019302),(955,8449532134196792926344),(959,117111478624413),(960,9408852890874270728340),(961,37782916796576829731733536),(962,37782953658532082641051652),(963,968374537145360519),(965,17114800307),(966,981900731069595794),(968,1031448024156020871),(969,959377233696587923),(970,567037292713952943653721448488),(971,14610298737421724516418),(972,92368775725096),(973,125354124558436),(974,567044548113797287115417518152),(975,136903559741526),(977,15385147558010427047996),(978,1212551),(980,12282224788),(982,139103053660317),(984,9408979024645091754056),(985,614084757342319351332116553848),(986,117110270763172),(988,1040445876621942919),(989,1098999269653364893),(990,117657543163990),(991,9187514494832574906515),(992,140750106345637),(996,126453636186214),(998,123155101302880),(999,37782510914157413711216669),(1000,1139528367697477686),(1001,9408979013657022865618),(1002,1040435979809554582),(1004,3481969),(1005,633902378470284644474674446456),(1006,139103053717710),(1007,1004404982089474194),(1008,14430052535),(1009,131407076245671),(1012,17114325164),(1013,5172618633494152180603390147264674),(1016,9003038028203050729620),(1017,1117012568181407864),(1018,77077544427636639535653033),(1020,124807187701924),(1021,136351724003448),(1026,4686035992510107918365),(1027,6288274916704792318260057989103622),(1030,1531271707766267924),(1033,711654512695975969),(1034,1013429776953229513),(1035,77380661434351023514378446),(1036,29319919527919614054105110),(1038,2576140874392338474293129160089644),(1040,11342610567),(1041,136901480038559),(1051,140749233791140),(1052,14130485214428430483478),(1054,118209782268051),(1056,1031448024424554697),(1057,38388007003766291043885087),(1065,14295474326),(1069,1153061707843035311),(1070,77379702018995110469247138),(1072,10671546502),(1074,14295416979),(1075,10134143006),(1082,10671546422),(1086,4612240021110173220910),(1088,1108003719121903763),(1089,13490184343),(1090,8377130393102538913679981423288351),(1091,17614339905927684190041041413173665798),(1092,232759024547746369773009969159),(1093,1108007568553976006),(1094,125908377215123),(1095,9445881522747256512685),(1096,126457260343417),(1097,9445881521647878914210),(1098,123159597981865),(1100,139654017458353),(1102,138552828133500),(1104,532377693099202665149365559446),(1105,9371513496330056687701),(1106,140200014692499),(1108,1148541615004565708),(1109,3791296842547965798876687812898302277837701124),(1110,1148555360443572383),(1111,936859235224002702),(1112,15385147574503235821645),(1114,14429888659),(1116,108312768184466),(1118,9445881518899636953303),(1121,12544348973407935283220),(1129,846763051944411229),(1133,1724948484660699196),(1134,1108007568822427798),(1135,1144031963700273247),(1136,4612231004563794493493),(1137,1153045214564884637),(1138,1148541614937563349),(1139,1013427027905683604),(1140,14430052533),(1141,4612122919274396909628),(1142,139103321890985),(1143,125359358943328),(1144,1212562),(1145,11342700692),(1146,13490184340),(1147,1139537714687156393),(1148,8486403073003550941265),(1156,118211795378312),(1160,13490380935),(1161,16711983287),(1162,30830486416546749686530052),(1163,9408663734191759048854),(1165,959359089606967336),(1167,16711483465),(1168,1153025969889755293),(1169,139653278580857),(1170,140200014823574),(1171,125356540370998),(1172,1107986124788383891),(1173,15302459513),(1175,6288235297788901944896407382450206),(1176,1630344),(1177,1026937276695781460),(1178,1139533865389334624),(1179,138553766936697),(1186,113945944395045975534002214),(1195,38388006913699798672121888),(1203,38387896242240905932324934),(1210,1040453574143000735),(1215,12684861492),(1216,10067517575),(1221,14647106643980540108804),(1226,17114259603),(1228,968384432951337107),(1230,9003024534995280830612),(1233,124824800923965350285336598),(1234,12618036868861838114889),(1235,126456051998774),(1236,1116992766971650089),(1237,1720444885033271358),(1238,14093884498192558907423),(1239,1540282755446382614),(1240,779213455781740692),(1241,981902380337037398),(1242,1720444882952806462),(1243,140200014946463),(1244,140202833838288),(1245,108313439240333),(1246,1031423831812915362),(1248,3383639),(1249,3383607),(1250,14093884498192760234015),(1251,3416445),(1252,3121505),(1254,860284847150874779),(1255,314474552489432272435614580767),(1256,1720444885033345086),(1257,1153061708313116883),(1258,9445881518900643741918),(1259,1153051812037230782),(1260,1540282755446104086),(1261,14094852773211485429791),(1262,11437526295343385714710),(1263,93694961032856553415680031),(1265,1531274456680013844),(1266,1148539965200285846),(1267,140202162667679),(1268,9261364533069014925476),(1269,3383679),(1270,73752924596189917716562126),(1271,38388006882168002063015965),(1272,4686035998005518393373),(1273,5152346095370369300684856124219412),(1274,14020088513048997437500),(1275,12617964806318856790047),(1276,1585336894332592145),(1277,1013428127551529110),(1278,135802303979668),(1279,134702322122872),(1280,36573585135077930163240989),(1281,105014904504479),(1282,1148557009576755388),(1283,120960574963893),(1284,31133418946813199529541654),(1285,11342626951),(1286,141303955308668),(1287,1148505326489878670),(1288,140204712886453),(1289,38388006895683748747452445),(1290,3137889),(1291,38387453493361538668937248),(1292,13490266262),(1293,140202833854684),(1294,3121461),(1295,141295700902008),(1296,9408979022453316952212),(1297,118209782030471),(1298,12027736545556649533446),(1299,3416405),(1300,29319919527918515348176916),(1301,51510140682737276699028744038772883478),(1302,11363739315200122454036),(1303,29319919527919614859722784),(1304,1878069770264928316),(1305,3514721),(1306,42374254137046760619979012013244465300),(1307,11363757331797856657444),(1309,115465033918161135642271766),(1310,1335399),(1311,9003024534998502449353),(1312,77380661434362020106969276),(1313,9408965508356101619902),(1314,999917328266346631),(1315,1035953273654157408),(1316,1031434827734524066),(1317,102266461036706),(1318,1031424932129874082),(1319,9335043392732199624852),(1320,136905774579798),(1321,756686656652083240),(1322,900801844728102964),(1323,12282388614),(1324,109961632751644),(1325,1098999269652930694),(1326,1116974629257904180),(1327,968391031363395752),(1328,139104663568468),(1329,116009349578898),(1330,262470492037476332793191841836),(1332,2150098843603716459575852614696964),(1333,215421516141055859897210675204),(1334,140754200461495),(1335,1098981675319402643),(1336,1008893737839935584),(1337,1153060609606779061),(1338,140754602557599),(1339,123155973857376),(1340,12282159252),(1341,125356607971449),(1342,959376683940782227),(1343,1148522370866495638),(1344,9113547359708362563741),(1345,1148554259522117752),(1346,114362699792553),(1347,105015844151461),(1348,15385147554160190070813),(1349,1153061706769506511),(1350,139102516387987),(1351,1098981675453816980),(1352,112713432350856),(1353,4686035992510107934751),(1354,136349240836216),(1355,343045836467947619388293189931636096123021),(1356,9076870067985174896847),(1357,1153060607929000143),(1358,14429905047),(1359,12282159238),(1360,100617059377302),(1361,29319845709414273399390228),(1362,3514709),(1363,74960116142588407275249749),(1364,9371959417022582866041),(1365,4464526443738177241144),(1366,1130507972356915350),(1367,9150598493085333971064),(1368,631423777459952433327421112520),(1369,138554371571901),(1370,77380661308245285675868317),(1371,8301998720048258031644),(1372,116010759012502),(1373,7010478902823754031246),(1374,140198672515126),(1375,17114800372),(1376,140204712829085),(1377,104465886683271),(1378,139653412798505),(1379,8486515701484524347494),(1380,954848891298914397),(1381,99517413531784),(1382,38388006922706997926920272),(1383,126455112474664),(1384,15237582613719651172374),(1385,38386973832971928157290518),(1386,37782068178775651660480541),(1387,2535541389237231520466240014622742),(1388,118209647952019),(1389,703187724824897537175839735820),(1390,116558366670878),(1391,4990022473770143847950149580243094),(1392,1531274456545533971),(1393,136904298913844),(1394,1153045213960839369),(1395,4612235524108555092024),(1396,14020097521897922011165),(1397,959379434061930644),(1398,1499284),(1399,12986944728738600034321),(1400,633901773379825186904514142248),(1401,13490110609),(1402,16712122581),(1403,8449599694789079015572),(1404,7896021713497137275014),(1405,4686035996358868451388),(1407,2089209),(1408,6247586343998958740045289142763540),(1409,1711436586065240109),(1410,1157562007659987028),(1411,92919739515015),(1412,9126993941),(1413,31133418946815949248544841),(1414,14093884498192089202719),(1415,628941247698974383220349649038),(1416,1040457422299799716),(1417,3449175),(1418,96768366002311),(1419,1139528367697264668),(1421,1711436586065633372),(1423,12986944728737324965905),(1424,9298258017367942070468),(1425,14295687325),(1426,122060220211335),(1428,631423777459952417382086205590),(1430,37783433305411993446514748),(1431,37783433305410893599178784),(1432,11363464596172743024676),(1433,125355601207437),(1434,824248351939559476),(1435,9076811512392852299977),(1436,77078171616918101954822264),(1437,136903896260767),(1438,11437260579666835972134),(1441,38388006895682650443800607),(1442,6715317451105015078933),(1443,5152256973057601479186210794143804),(1444,8412417914134711410709),(1445,1148557008569884834),(1446,1098977826827509929),(1447,12986944727638283100177),(1448,1711437685778645084),(1449,12544222866021097578525),(1450,1585320401322614801),(1451,1531277205459083284),(1453,1040455223679312073),(1454,29319919496391666742583325),(1455,139653278580777),(1456,1540282755446382662),(1458,13577659425540906254416),(1459,1148555905367113890),(1460,1153018272503029917),(1461,109963377582134),(1464,17114800309),(1465,123156577591392),(1467,114860497212360430753120276),(1468,116561655308372),(1469,138551887888505),(1470,140750106255527),(1471,1076477972109123721),(1472,13423149177),(1473,125358553636948),(1474,1098981675453816996),(1475,3547447),(1476,14020088513048594579485),(1477,1040433780048076967),(1478,609136020496080754009288392838),(1480,13490266260),(1483,37783433354950489835978772),(1484,1711436585126035539),(1485,12147900550),(1486,16712122549),(1487,8523296573793340145704),(1490,933476609773169363827777011767),(1491,1139536614974136484),(1494,1040457422299799721),(1497,109961766969374),(1499,31133418915280302805082134),(1501,1098995421160833117),(1502,1098995421160382485),(1503,77380587498728999716487330),(1504,38388006873161902185701407),(1506,4612235505416387600413),(1507,113260906135695),(1508,8117526762517597233299),(1510,1711436584052031539),(1512,12544348966810663952413),(1513,29319919505397767626555414),(1514,9371909852130196578344),(1515,75566940623001156706558099),(1516,129359674799147903906914324),(1518,1153025970359517329),(1519,554663333667964613441755398280),(1520,1153060608063275196),(1522,1114135),(1523,9933226007),(1524,67707446857794294348103816),(1526,139102516822173),(1530,15385134050509878386741),(1531,9003038032051945513128),(1532,1720444884832018526),(1533,12544348966810663755796),(1534,77380661420849018577420432),(1535,136905574064343),(1538,38085074311364760144543774),(1539,118210789040275),(1540,125354795540508),(1541,114857435503222301995532348),(1543,57126431012789236640964640),(1544,3468402264857574031380),(1545,103915527094429),(1547,9003074083391569952837),(1548,38388006850642804537008148),(1549,5192923331761572835450359744471250),(1550,9150598491986426708088),(1551,614092010897345138692159750264),(1553,1139544861244145821),(1554,841874186793267153695102640210),(1555,113260906021007),(1556,31133234447846165530722324),(1557,14093884498192089145375),(1558,2040033),(1559,1153022121733275805),(1560,140202833797328),(1561,1153060607928934601),(1562,1540298698364862486),(1564,1711436586065633340),(1565,63477573991950504935607605853692813374),(1566,15348263095205010047063),(1567,16712122597),(1569,1040435979809603759),(1570,8191210155471250104462),(1571,1153021021282099345),(1572,7748474768760792842387),(1573,15089819494550180372486),(1575,12282159190),(1578,314466089897982970494527447060),(1581,140200014921894),(1582,136354743648297),(1584,1368199),(1585,136354877866025),(1586,136352864600105),(1587,1121500773102297238),(1588,9408979014206107541666),(1589,9408965512753543889007),(1591,140749770711190),(1593,1035945576267300947),(1595,9187478466036428456085),(1596,140200014946454),(1597,1116979029250982008),(1598,136904298651829),(1599,1153018273174143135),(1600,1121500773102297223),(1601,16711868629),(1602,139100905914530),(1603,1135011022027219100),(1608,14429708424),(1610,633902378396380561943999946914),(1611,77078356178959722744570018),(1612,1884323),(1613,1035920832222511120),(1615,963869836059918422),(1618,102266460979345),(1619,1720444882952609847),(1620,29319919527918515213860884),(1621,1116994974048518160),(1622,11437373172956122243091),(1623,1107986125593763990),(1624,16644866089),(1625,8191210140077483237511),(1626,9150693046685531422840),(1627,105011816611870),(1630,15436677241),(1631,140204712845471),(1632,125356205211813),(1634,15436677161),(1635,14093884489946423025695),(1636,1035953270835585078),(1638,1148536116574019785),(1641,9150589481488032718968),(1643,1144019320927789214),(1644,1148557009710989502),(1645,6494033123002691993736),(1646,7932996253789706584092),(1647,1121517267790217412),(1648,208924121587772),(1649,1711437685778587708),(1650,9408979022453518598306),(1651,12282224776),(1654,1711436584052031547),(1655,11363464596172743024660),(1656,1148557009576886460),(1657,139100503318676),(1659,1135033563357347961),(1660,210015244607582),(1661,76473708666588282231717918),(1662,122060220588179),(1664,117110606307506),(1665,1031438677636096136),(1666,963863238788849750),(1669,968389382095954055),(1671,122060220301447),(1672,1040449725382860936),(1673,9003038045797384519828),(1674,628911624330407346051429580829),(1678,38386973855493776128262164),(1680,9297978721614351212598),(1681,9445687828371732676624),(1683,1026937276763521160),(1684,74357461319984127709347974),(1687,1135033565236396153),(1689,1711471770639106140),(1690,29319919527918515347783700),(1691,139103322202327),(1692,7674750867053080666247),(1695,38387896273767753061204000),(1696,1720444885033402462),(1697,135252212474006),(1699,1107986125593895081),(1700,140202431144134),(1701,981886983952621719),(1702,1585320401457348681),(1703,139654017433791),(1705,92362802389045),(1706,1139537714687090857),(1707,2072825),(1709,1153045214564835529),(1710,8191286718314182787217),(1711,140204444647649),(1712,126455112081448),(1713,900801843922632732),(1714,8117274540596761092236),(1716,905315893877219368),(1717,13355892871),(1719,118211661512887),(1720,16980582625),(1721,74357424376962982666748038),(1722,62568921720526025079791752),(1723,15975623494759893843988),(1724,140753394712749),(1725,37782510954692559136620573),(1726,950370033166598281),(1727,16711852215),(1728,122060220317831),(1729,9335169515514951745656),(1731,1148557009711120574),(1732,11342700679),(1734,53500944979185885357678734),(1736,968366288995926056),(1738,14429520007),(1739,12618009843415648755743),(1741,119687567288493311217205314),(1743,134702926586022),(1744,1040455772226904199),(1745,1720444885033345118),(1746,1108003720128938134),(1747,139654687866976),(1748,12618036868861838041110),(1751,1204360),(1752,1108016365720846375),(1754,855787295776981137),(1757,127005875388591),(1758,1035937877672796214),(1759,846844682090599971607034609671),(1760,4612122917624860639254),(1762,1139490979067142231),(1763,1153024870847832212),(1766,117659019452502),(1768,9002898420463094104198),(1769,1099008066954502340),(1771,1585389670891126816),(1773,1585320401456848913),(1774,1031424932129874068),(1775,1108016365720846471),(1776,29319845718422569682706454),(1777,29319845718422571293335581),(1778,114362699776169),(1780,76775017757273259461165214),(1781,75564874335441879278264467),(1782,1148544913740783817),(1783,1031427680908943508),(1784,1013430876867518665),(1786,1022608294668062863439006777431),(1787,15436677288),(1788,846844682090599971607034511382),(1793,93090424327065744601137181),(1794,16711983319),(1795,1031423831812767891),(1796,206716306645045),(1797,4464503925739234983958),(1798,93091900341310668878880788),(1800,9445881521099197178046),(1805,93698798068213875686678559),(1807,1031441426750709908),(1809,14429618323),(1812,118210252169382),(1813,13490184327),(1814,1108003719927685270),(1815,139654017433777),(1818,16980582615),(1820,1098995421161300116),(1821,1099008066820259877),(1825,139651399532665),(1828,125356876300453),(1829,123158725075040),(1831,140750106206353),(1832,1153061706366836926),(1834,1108003719927357575),(1836,1139528917520589001),(1837,4538444011776080535574),(1840,846773498512949407),(1841,1148548762367180998),(1843,6936816843473492813817582807203844),(1844,110510986133639),(1847,15385147560759206117436),(1848,1013429776953188487),(1849,1035941177416278183),(1851,87421107634311),(1852,12986944728737324982289),(1853,126035128795205474451865645),(1854,16040902799),(1855,113944468601473584639393799),(1857,92919873806472),(1859,12987079838376688615455),(1862,1114133),(1863,12987070831177568526368),(1864,9076838540037326184583),(1865,140754200223925),(1868,1031442526463664276),(1869,1711437685778645052),(1870,14093884486098132328479),(1871,1585320401456832529),(1874,16711868597),(1877,14093884498193632993367),(1879,12987070831177568526409),(1880,262474118076930293647676858374),(1881,1144024817613398142),(1882,115465033918169381509677135),(1884,1108012517094375463),(1885,1711436585125773371),(1891,1107986125593870486),(1894,140750106321055),(1897,119688268305299409180672066),(1898,4649841500965114091481128195660325263075590150),(1900,631424986976067851716553597078),(1901,140204712902839),(1903,130304880115885),(1904,1139536614974324900),(1908,138549136646268),(1909,77077839557514224964223124),(1911,125906229543069),(1913,113945723002602888676941831),(1915,1153061704487477410),(1916,1153061704151875741),(1923,981897982156013608),(1924,1008892638194090080),(1925,140204712468642),(1930,32040297805993102333558828),(1933,1148541612185690274),(1936,25691666153878105062809606),(1939,10537320595),(1940,10625761480152992432156),(1941,819734303528853558),(1943,105015642783906),(1953,92919404068999),(1954,1153024870042583199),(1955,9445570729839324053663),(1957,1139534412125585567),(1967,9150693046685531471992),(1968,9150296695278269636637),(1969,9076649365212134449314),(1973,136350113390712),(1974,9150598490336890331256),(1976,5534446611061212356630),(1978,1116985626991722568),(1980,136350113366136),(1981,1116985626119446648),(1982,9408956492908697215096),(1984,74961075454353280875823120),(1996,1157562008867946598),(2000,9408956494009484279928),(2005,127004733988935),(2007,77077839584549018143350918),(2008,631424986976103888759909769366),(2009,135805055565988),(2011,8486322021958314688646),(2017,9335169517714511872120),(2030,1148557009576755357),(2031,9445881522749001294014),(2033,2576140874392338483305826174320684)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18e425682c50f31 0x14fc07880f90552 0x2364331885f0686 0x279207cc1451076) (w 0x11b40678d0f1b22 0x13410281128553 0x19cc40d8b81077a 0x6c33787ed1466)) (q (w 0x235415488c709a2 0xaa60a988d700ea 0xaa405e88e91701 0x15e2154c07511aa) (w 0x2f400480f5040a 0x17c474804d0482 0x10e4221881b118a 0x57c26885510ce6))) (q (q (w 0x6c33787ed1466 0x2e02162c07511aa 0xb1446380cf15d6 0x143429d85351e0e) (w 0x54c46b80f90552 0x235446c81451076 0x22140e140f980ea 0x234400d88c1118a)) (q (w 0xaa670f84ce8387 0xca41f981c3019e 0x37e4157861b08c2 0x36fc24c8469093a) (w 0x145c06f88c713b2 0x271c3f78b871b2e 0x28cc3f289c10fce 0x54c46b866f0fda)))) (q (q (q (w 0x70e03a88d50036 0x2f446680d315ed 0x2b9c26283ed1872 0x6c46082d31d76) (w 0x201a069c07511aa 0x1df438c873f0732 0xfcc06983310ef2 0x9411a861b08c2)) (q (w 0x37e44ec8499118e 0x23044d78469093a 0x1fbc3878b8711a2 0x1fb451987e7138e) (w 0x1f944e0820d0386 0x235c07c88c90cde 0x23640a2883b02a6 0x34e03a88d50036))) (q (q (w 0x3c1c3cc81210869 0x33c0858aeb008e 0x22ac2d389148217 0x154400b83f1082a) (w 0x13442c88b5716c2 0x3842a4810b118e 0x289c46888c101ae 0x1fb451987e7138e)) (q (w 0x1f944e0820d077a 0xaba106c01b0cde 0x2e1c10689d901a6 0x19bc3f289c10fde) (w 0x235400d815311ae 0x70c42f834300ea 0x20ec46c80f91192 0x340446340d3828a))))) (q (q (q (q (w 0x2f418682af04ca 0x19bc3f78b8713ba 0x20ec03a88d50036 0x22c42c98368841b) (w 0xacc4d18025041a 0x1f943f388d11cb6 0x235c33787ef170e 0x235400d883b02a6)) (q (w 0x96287851300ea 0x22c434f857706cd 0x83623189c7144e 0x30d415885930e81) (w 0x27043f78b870c3a 0x144c012866f0fca 0x1d446a83bd01a6 0x236407c88c90036))) (q (q (w 0x99c17d42b3828a 0x86460282350562 0x133a162cae70d3e 0x23540a988d70f2a) (w 0x9415982c500ea 0x1fbc5c388d11182 0x235c33787e7138e 0x1d446a801b02a6)) (q (w 0x51441d88d90386 0x34c2878513077a 0x572012c0f91192 0x14047838c13152e) (w 0x366c3a583ef0466 0x1874341898b1cf6 0x834057801714d6 0x231c268859116ae)))) (q (q (q (w 0x5dc1a381210216 0x143c01280d70a92 0xef4069850d0a26 0x152c43f88d11182) (w 0x235c33787e7144e 0x1d446a801b02a6 0x23240e1885f0686 0x51441d88d901f2)) (q (w 0x1d45c088d4804b 0x31a012c02501a7 0x32fc07cc8c900e2 0x133a0a2c07511aa) (w 0x39644638af10bce 0x1d446a85351e0e 0x1d4476d80f90dc6 0x22fa07cc07511aa))) (q (q (w 0x134446381539646 0x3e446b84d91076 0x35ba07cc8bf01a6 0xace68581c3867a) (w 0xace15988a50f31 0xacc08180fb0f31 0x3ee03a8307117e 0x60442f85410ba1)) (q (w 0x1e62081c50d0aaa 0x63c49281d704f2 0x60442f80ef1f62 0x2bca159c665067a) (w 0x217c40d88c501de 0x156c28b84490886 0x1fb451982b30aaa 0xace03a88d502a2)))))) (q (q (q (q (q (w 0xacc31d86ff031d 0x2d407184988567 0x994573828b0c36 0x235c05e818f05ee) (w 0x6040a289b701de 0x143408185550a8a 0x22fc2a5801b0566 0x27043f7870f01f2)) (q (w 0x5443f68a330fca 0x1d446a80fb1192 0x42413c8d6881c7 0x142c4d740f9831e) (w 0x2bc07c80d701de 0x289c45f8b57060e 0x5443f289c10fce 0x3ec03a88d51192))) (q (q (w 0x1bfc07c830681f7 0x20ec03a88bf019e 0x38e07d88c701c6 0x357207cc5411db1) (w 0x9407140fb8a82 0x1ba42b4402591b2 0x9446588d901c7 0x14bc27289b88207)) (q (w 0x9446588d90206 0x3f40ff88c68207 0x14ac78388c907fa 0x232c46c85250a5e) (w 0x51603a88d5004a 0x232c46c86e911c5 0x7fe0818145004a 0x3f44648ab50ac9)))) (q (q (q (w 0x40c0a281ff118e 0x2364374807511aa 0x232a081c0251196 0x51646c80251862) (w 0x15a42b5852f0d2d 0x51446480fd118e 0x232c374807511aa 0x2f20a2c8d9004a)) (q (w 0x116415181ff8766 0x138c45e88d716b6 0x6c1ff8a8b1e0e 0x40c41d86e910fe) (w 0x3f44648663028a 0x1d446a80251196 0x2324295856511b2 0x1ba403a88d501fa))) (q (q (w 0x40e46c80251196 0x113c22588411e0d 0x231c46a8307099e 0x232c03a81450206) (w 0x136441d4025804a 0x28cc0b1855510a6 0x1f944f589ab0fda 0x2f5403a88d502a2)) (q (w 0x40e06b80250d76 0x162a0a2c91b0219 0x133453241638742 0x8641978161082e) (w 0x2b9c2aa855107e6 0x134433f8b511356 0x1fb451987e7138e 0x19bc3f289eb064e))))) (q (q (q (q (w 0xa9405e41618a36 0xfcc3618a6484cb 0x23044648bd50ae6 0x1f944f586bb11a2) (w 0x2b9c10c87ed1466 0x19bc3f389c70d3e 0x19fc00d807511aa 0x18b40564219804a)) (q (w 0x3c1c23782a8854b 0x33c575807511aa 0x235417384ce8553 0x131a159c0cf00ea) (w 0x235438488cd0972 0x54c34c802500ea 0x9428d82b3098a 0xda20a9c0cf15d6))) (q (q (w 0x12744ec88bf1b7e 0x42c06b80ef08d2 0x368c4d583f30642 0x271c4e089eb1466) (w 0x1f9c3f287ed170e 0x23245ea81510fde 0x104c0a9885f02c6 0x234400d82a907ca)) (q (w 0x1d446a83bd0d76 0x542085c0250cfe 0x12bc56740b18162 0x54603a88d501e2) (w 0x5444648bd50161 0x1d446a80250d76 0x512058c10b1076 0x2c445f80ef1222)))) (q (q (q (w 0x34fc20e82188163 0x23240818dc11032 0x40e012851b0cfe 0x284c4668a531d31) (w 0x297c45f832d0e12 0x217c28d81810206 0x42c41d84d90162 0x133a058c479004a)) (q (w 0x23542d688cf02e2 0x1e4c3cc410380ea 0xf9406541038206 0x11c05888cb07b6) (w 0x186426740cb8206 0x40c02380cb0d2e 0x232c03a88d510fe 0x2a7426f40b18162))) (q (q (w 0x12bc1d386670ade 0x12cc46484cf098e 0x1d446a84790162 0x199c1d386cc8163) (w 0x131c25f82490866 0x1aec03a88d5099e 0x11d43cc40cb804a 0x2ac43f8a9d15be)) (q (w 0x10cc1ed83e50196 0x12fc2b780cb8492 0x1aec26784c70cce 0x40e03a88d5004a) (w 0x1d446a80b11701 0x42e03a88d48163 0x2f2066c0cd0179 0x14d4558414598ce))))))) (q (q (q (q (q (q (w 0x9d405e415187ca 0x1234319867682a7 0x189c4f441718c92 0x265c03889548433) (w 0x12cc5248b8284eb 0x1a6416582cd017a 0x254a154c01f112e 0x1d7c48042b38b5a)) (q (w 0xb4617b876a858b 0xb4e61886e91515 0x2dda173c0f5095d 0x2f217dc7ab1006) (w 0x1ae405e41a7834e 0xa8615080bc861b 0x2f214fc29f0179 0xc2c05e42ff85fe))) (q (q (w 0x34606880bc8617 0x35214dc29b0179 0x30c05e40d584fe 0xc9e32580bc8187) (w 0x2f21a9c6510179 0x195405e43678cae 0x9c613880bc86d3 0x2f218fc27f063d)) (q (w 0x6ac05e427384e6 0x6b60d680bc8357 0x6d20d7c27f035d 0xa5c05e41b584fe) (w 0xa6614c80bc852f 0x2f21ccc9ff0179 0x2e1405e43a19596 0xfb65ce80bc8767)))) (q (q (q (w 0x2f21f8cc790179 0x1b4c05e43f3936e 0x105e61280bc882b 0x2f220ecc1f0179) (w 0x1fe405e443f97ba 0x12b613f8c8688b3 0x2f2258cbf70179 0x381c05e44b395f2)) (q (w 0x131e3f880bc8973 0x2f2266ccf30179 0x1e4c05e44e3951e 0x13ae50880bc89cf) (w 0x2f227fcd230179 0x320405e4501988e 0x14f66f780bc8a17 0x2f22a4cdd10179))) (q (q (w 0x29cc05e45559b8e 0x15e650380bc8aef 0x2f22c5cad90179 0x15b405e45939d26) (w 0x174638280bc8adb 0x2f22f2cddd0179 0x167405e457b8af6 0x186644a80bc8b3b)) (q (w 0x2f230ec8b50179 0x2dc405e464b94fa 0x19563c080bc8ca3 0x2f232bceeb0179) (w 0x3bbc05e46779ec6 0x1ae678d80bc8d2f 0x2f2361cef70179 0x293c05e46cd91da))))) (q (q (q (q (w 0xd2e1a580bc8da7 0x2f237fc9fd0179 0xc6c05e470594de 0x1c6647b80bc8637) (w 0x2f215cc2b90179 0x340405e47399672 0x1d065df80bc8e7f 0x2f23afcb4d0179)) (q (w 0x1d5c05e46ad8d5a 0x65e0cb80bc8eaf 0x2f2283c5070179 0x2e6c05e47799d4a) (w 0x1e0642e80bc8efb 0x2f21c5c27f0715 0x9fc16d411d823a 0x28605080bc84ff))) (q (q (w 0x2f216dcc7d0179 0x106405e43338666 0x1e4e4de80bc8833 0x2f2054c0a90179) (w 0x1ed405e43bf877e 0x1ed647480bc8f2b 0x2f21e4c3c90179 0x293405e439b8736)) (q (w 0x1fc664f80bc8f8f 0x2f23fcca7b0179 0x266405e412d825a 0x206652480bc8ffb) (w 0x2f2187c30f0179 0x1c9405e481b9442 0x1c2e38580bc8e4b 0x254a05ec29d0179)))) (q (q (q (w 0x64214ec9590056 0x20ee55b8aa909ba 0x21764b48aa71341 0x1fc242fc2671c05) (w 0x21fe0868111008e 0x24446278f270f79 0x7dc37586b2910b 0x171c54288c88d67)) (q (w 0x2bc05c82648dd7 0x15a421686ea84cb 0x1bae37784f30896 0xc840dd817d0521) (w 0x57c7a5892f1192 0x5f631086ef1136 0x704554857d12c5 0x37415782b1065a))) (q (q (w 0xf64391817d10da 0x11f41bc862108ca 0x24ec48c826f0906 0x131427984130dd6) (w 0x1fbc5c389650fa2 0x253433787e7144e 0xb2c366417d8076 0x9940be81bb87ce)) (q (w 0x1f44377894d1136 0x5f627b8ab70076 0x2e43598315156d 0x16e44b08ed50c9a) (w 0xabc4da80d901ba 0xf2c286886d065a 0x1f9c48c84c11866 0x99c1de87e513d6)))))) (q (q (q (q (q (w 0x1fbc5c3817d03ee 0x1f444a681bb0cde 0x2aa206cc6ef0076 0x1bbc2a580d907ae) (w 0x16c42d1896281b3 0x2df42b3842d0866 0x17a42bf87410896 0x1b34464889b0bce)) (q (w 0x18bc2938be10d6a 0x37637785770d1a 0x149c35a8c330bdd 0x14c42b041c18dde) (w 0x17b46bc834f0afe 0x1a3c06e81c103fa 0x15dc27586b50d1a 0xec37780d90a4e))) (q (q (w 0x149c39340d982fa 0x81a06ec6ef06a6 0x36606c893b0b7e 0x226c06c864d0e4d) (w 0x2ada06cc17d0dde 0x364175831510be 0x1fbc387817d01ba 0x253444d81bb0cde)) (q (w 0x24ea01dc03b0fa2 0x16b42e289630c26 0x171449d40d987ce 0xb2c1e48b9101bb) (w 0x3661f380d911fe 0x14f4175897f1075 0x2e4449d85bb12c2 0x227444d86b90792)))) (q (q (q (w 0x5f606c894d0076 0x35c433832d13b9 0x1fbc5c380dd1432 0x9fc1808aa90cde) (w 0x36447f817d04ce 0x5f66e6889b0076 0x24820ddc7e906b9 0x221455b41c198de)) (q (w 0xec44e894d0546 0x171449d817d01b2 0x24ec627887e8077 0xee0be85c50076) (w 0x36627484fb0ce9 0x101c5598edf0be1 0x5f63188fb30b06 0x1ef2103c02b0d39))) (q (q (w 0x7c43542658f4a 0x28cc1a4429180e2 0x19bc57387ed0ba6 0xb2c153812f09b2) (w 0x7c4b1412f85ee 0x112c40a4301853a 0xd3e2d2898c8693 0xd2e0cc834b0d5a)) (q (w 0x9aa1e4c4bb0265 0x84a135c0b905ee 0x14ac2b4834916b6 0x11b432989ec8427) (w 0x10e42248f808797 0xf5c6c6882e87af 0x23521ebc8b30892 0x56c35a43d99962))))) (q (q (q (q (w 0x1aec459899f143e 0x128c31e8dec880f 0x2ba2209c3a70cce 0x137a049c4d90126) (w 0x10f225dc56f0cc2 0x108c10d44c19bca 0x148c4538487131a 0x108c260448796b6)) (q (w 0x19d2211c383089e 0x2632243cdf1090e 0x121c1c18cdf0846 0xa41ba442388da) (w 0x12bc1d3809b079a 0x113c1c188e70846 0x34e46d2409b890e 0x28f41ee44238752))) (q (q (w 0x28fc3128423018a 0x11b4227838311ce 0xa5400643838136 0xdd2006c3a913f6) (w 0x3141c1846d066a 0xdbc07a800c852b 0x28f414a86250912 0xe0c04d846d018a)) (q (w 0x26c51e836e801b 0x123431283350916 0x26e1c1846d001a 0x148c46e80a30985) (w 0x189c59b809b0022 0xe0c006848d0c4a 0x3ac4fd400d88da 0x3427684e10022)))) (q (q (q (w 0x19d42cb89fa8023 0x4400684ed09c2 0x188c1f5849c801b 0x352008c9eb1382) (w 0x1445c88c231b5e 0x171c32688c70e32 0x254c14e88971706 0x124a04dc29d16f2)) (q (w 0x15b408642958552 0x21ac154ce2b1106 0xe0e6ab8958866b 0xa561c182950669) (w 0xa5614a87b51299 0xcd613382cb0561 0xa82020c01f0081 0x2e22150c6250c6a))) (q (q (w 0x2adc42a43eb85ee 0x1f0c1e185908847 0x26943d789c1144e 0xf0e02084d108c6) (w 0x16ec4c1874d0d29 0x12541de83c3131a 0xef418343c39166 0x4321e1c5170786)) (q (w 0x60418744878ff6 0x1a5c27189a110aa 0xc3e13883690e72 0x16bc4c68695060d) (w 0x22cc24a83bd0576 0x27ca15dc3c312ee 0x10417b84630172 0x35c4ec8ad48917)))))))) (q (q (q (q (q (q (q (w 0x87c3fa829307ce 0xcf442d836106ba 0x26944c686690916 0x27044598495077a) (w 0x2a944008c0b0f42 0x25dc26e846317a2 0xaec42a82f70786 0x224c35e448b8082)) (q (w 0x143429089a1067a 0x2a944008c0b0916 0x215426e8bd105ee 0x22cc02084630576) (w 0x61a15dc3c312ee 0x242c0d182bb0142 0x10743ab42bb8b8a 0x22cc33b82710f0e))) (q (q (w 0x60474343c38cd6 0x114c030808c883b 0x20445087f300a6 0x22cc18c81111c5a) (w 0x3b1c10081fd08ea 0x3dc3358a9504f2 0x31ec62a885480a7 0xb04190810d015e)) (q (w 0x14c4bb851b0cd6 0x9e40c789a102be 0x422029c0f7152a 0xef4029406198f6) (w 0x20bc6558cda80a7 0x12ac02940818402 0xc4409b815c80a7 0x1b8c23f408d8402)))) (q (q (q (w 0x242c0298968826f 0x59459e40538576 0x7da0b2c2670562 0xaee1ed83e50a12) (w 0x14ac61883ff1435 0x122e06083dc88ff 0x11e4268803b12bd 0x16746828112895f)) (q (w 0x18144d944c181a2 0xcce06883330712 0x25fc29388b90a0d 0x34444d84270666) (w 0xccc5318e388667 0xcce068889b0ca6 0x232444685cb1275 0x194c55f89690982))) (q (q (w 0x25a2199c76b0666 0x171c06886ff15ea 0x15e2261c4c11192 0x172c46444df898a) (w 0x4d443344e99276 0x11aa09ac10d189e 0x110c09a446b8f4a 0x25a433d86f112be)) (q (w 0x130406884df09d2 0x25fc424833312da 0x4d649d852712d6 0x1ef4199c0d10f49) (w 0x4d6261813508e2 0x4d444681791c3d 0x1e7a09ac89b01a2 0x344a0bcc9690a96))))) (q (q (q (q (w 0x81c4b444c1819e 0x81e4b48c3f12c2 0x25a2261cd5712d1 0x6143e744df8cf6) (w 0x9f4424894d09d3 0x1fc406080c51052 0x28640228d050096 0x130c4b58111021a)) (q (w 0x57c433817912be 0x304509884889e7 0x4340228d050fe2 0x39e441444f78222) (w 0x28cc028804b1276 0x23fc43689c5101e 0x196427988df0cbe 0x81c52884c312d6))) (q (q (w 0x13ee0bc895f12d2 0x20a408a818302d1 0xd541ab826105d2 0x1ef463081f30e86) (w 0x13dc06b84fb1b5e 0x13cc43688df065a 0x257c261896b09be 0x294431a862f02f2)) (q (w 0x81c32f88ff0cb2 0xac1d1416992d2 0x5a64b481691192 0x19cc0db8e831051) (w 0x43406b8867066a 0x1fb41028b871466 0x19bc257895f0fde 0xb2c4a6803b04fe)))) (q (q (q (w 0x14440c8bad04ce 0x16e449d896312c2 0x3c2c4b585c50b5a 0x37344b681691136) (w 0xa845fe420582d2 0x54c14f4207877e 0x4344c087f08543 0xe6c28d88668747)) (q (w 0x5a401d895f129a 0x206437987808737 0x19bc16688c90e4a 0xec336889b077f) (w 0x81435d8169026a 0x12be1d18c4f11fe 0xb3421dc51b0875 0x25fc29e88c910ce))) (q (q (w 0x2e1c4f5839b019a 0x12bc3f787e50fda 0x35c62788ff040a 0x4d401d895f0746) (w 0x54c132439b82d2 0x9961b480cd061a 0x257c42484d316a9 0x253413287ed1466)) (q (w 0x20a40b481350076 0x81435d83bf0736 0x4d401d866d1136 0x16b44b1413582d2) (w 0xc360b480a104cb 0x4d6186813511fd 0xc3647f86bb0409 0x24321cdc4d915cd)))))) (q (q (q (q (q (w 0xf521d1c83f05ee 0x22340cc8d7d070e 0x1004212878c877f 0xe1c329858107a2) (w 0x6646be846f0c7a 0xf121dfc3bf111a 0xe1c42084ed1ce2 0x22341ba80470e2e)) (q (w 0x2bcc22d43c5877e 0xdd41e28425006e 0xefc38b83ff111a 0x22341ba804707a2) (w 0x1f145aa43bf870e 0x11c1df83d487a3 0xefe1c3888d06ea 0x1096238846f0f19))) (q (q (w 0x28ea0cac1950cdd 0x38a22dc9c113d6 0x145451d40e39f42 0x2242237c9eb1382) (w 0xb4221ec43d077e 0x16b446a42d185d6 0x32c25f407580ea 0x2c42b780c70cce)) (q (w 0x1afa063c0250d76 0x1f940ca89eb0c1a 0x3f4465866f09a2 0x235c33f81031192) (w 0x235400d8025018e 0x6e05888c70056 0x199c0048c071a51 0x196c14382ac8013)))) (q (q (q (w 0x199c2b780090f32 0x34a004c3a7097e 0x6e03a88cf0036 0x199c28684730945) (w 0x2600d8009074e 0x24462802b0ed9 0x40c46240099ac2 0x145401240098012)) (q (w 0x232400d80fd1196 0x42c05888c70012 0x2cf401089dc8013 0x86390826e8037) (w 0xea004c00904b1 0x19d2012c479003e 0x13bc1df81f7011e 0x256203ac6ef1866))) (q (q (w 0x1bbc04d85ad0cf6 0x7c0128178811f 0x1d603a808f004b 0x298404d85a70411) (w 0x9403a864f0c9a 0x36a44b440758026 0x1bbc54d408f928e 0x24e42d9809a8163)) (q (w 0x2c403a8013004a 0x4c6168546804b 0x24aa012c0b1004a 0x24ec2368d370f3a) (w 0x35c44a3409b80e2 0x4c49d409b8136 0x1d404d8939003e 0x2c62e2809b804a))))) (q (q (q (q (w 0x2c404d8c2d0345 0x26346aa813e818f 0x151c7e183070b5e 0x1bbc0cc80c7185a) (w 0x191404d802500ea 0x1fca012c0b10026 0xae449940758a46 0x26e49c85cb0012)) (q (w 0x3712058c4291531 0xd4c2b6829f02a6 0x2b7408640c7803e 0x3d452289468197) (w 0x27ac11c8b3c81a7 0x102081c32b1386 0x171c004410b86a2 0x5e634089f4827f))) (q (q (w 0xd6c3a9827b1bd5 0x9b400042098fd2 0x33bc59880b5027a 0x1f945c3870f0206) (w 0x19bc09287ef0fce 0xbdc133867f0322 0x12d45c587928003 0x4f669088fc816b)) (q (w 0x8e656482d910ad 0x9662cd8faf0b3d 0x240447e80fd11fd 0x10d4613817284db) (w 0x209c00f882884df 0xf6c1f28502850f 0x25842dc816885b3 0xf242c54135826a)))) (q (q (q (w 0x15241b7897f05fe 0x10542bd8367032e 0x4d419980d1013e 0xdbe373859286b7) (w 0x25da0fac1f50011 0x18741ba43c98b96 0x10564bf829a87b7 0x10d61a98527053d)) (q (w 0x33c21edc3db0269 0xd4c29384eb0816 0x2415c896e86a7 0xa7a15cc5cb0b7e) (w 0x24f2239c6290c7e 0x22251c0090792 0x24f408480450b96 0xae449e44af92ee))) (q (q (w 0xae63bc828112ee 0x754251804500d1 0x12bc15c8427052e 0x3d414087790016) (w 0x2c2d989708017 0x1de44bb8281127a 0x2e09a835b07b6 0x4440228ae3060d)) (q (w 0xf6c005828101ea 0x33420a400b826a 0xfc1aa817a80d3 0x1074422403f80de) (w 0x54c21a406f90d2 0xccc2e141d58186 0x3ac2cb42b981a2 0xd563da892a8667))))))) (q (q (q (q (q (q (w 0xd521adc33706b1 0x42402283750972 0x3d450543558666 0xd561aa80c306ea) (w 0x4d21edc7fd06e9 0x1b4a1aac13f06aa 0x134c4224415819a 0xe8473044a39272)) (q (w 0x12be29380450332 0x24fc01585a51281 0x1de40d144c3928e 0x4d41aa87b50986) (w 0x13ce022837489bf 0x21dc7a28245084d 0x19fc48581f10a6e 0x1bcc1e18f7b10aa))) (q (q (w 0x6ac0348e051342 0x1a6426f83690b3a 0x2c1aa81990a96 0x6040644245826a) (w 0xdd442a84af10ee 0x6ac4c68a4b00d2 0x7540cc8719096a 0x242c0d189470886)) (q (w 0x38d44d089470786 0x1ed412280a90732 0x32609a800b06aa 0x2564269841510a9) (w 0x13142a586191c6a 0x754385823883ab 0x18641aa81350192 0x1402064c00b0a96)))) (q (q (q (w 0x1ed4183403f807e 0x2a1a064c1350192 0x7561b1835d04e6 0x2a52122c0690d2e) (w 0xa821ccc2810c3a 0x108425442a18186 0x2a5407a88b3128e 0x3ac07a8a948787)) (q (w 0xe661cc8946882b 0x322174c27305d1 0xdc2064c1350ef2 0x279425284751b02) (w 0xdc61b788b3082a 0x444630802704a1 0x8fa013c3570d96 0x9c2af86d71ad6))) (q (q (w 0x109c331841507ba 0x1aa4459830b066e 0x14fc099858b06de 0xdc429a82ff12fe) (w 0x9e1aa81350192 0x61443b803f105d 0x2a8c01fc50d0302 0x2bc459854b1952)) (q (w 0x105a11fc0cd10aa 0x94651389c71732 0x152c757803f0ab5 0xfe42a84431166) (w 0x131426884eb0151 0x1aa42ba881686e3 0x287c275835305b2 0xdbc45986bb0152))))) (q (q (q (q (w 0x8fa16cc70b0572 0x17ac14d8459182e 0x110c2dd8983035a 0x105415c8959077a) (w 0xf621a9c2a1152a 0xf0c320875f017a 0x1fca05ec6a906a6 0x2a541d780d306a6)) (q (w 0x105430380bd0542 0xae44ac83710cc6 0x4d41aa80c906de 0x2f601382a10016) (w 0x3241b783550731 0x14f40044353826a 0x110c1de823f0b92 0x94429e8306847f))) (q (q (w 0x8fc1bb84110bba 0x1f144c0845d00ca 0xef42dd803f1306 0x1a6428280f506a6) (w 0x1aa405e854b05b2 0xae44ac83710e16 0x3241b7800b004e 0x1aa41ee8355026a)) (q (w 0xd54064836f1166 0x19601382a1026a 0x43c3e28a27082d 0x2c942308421007e) (w 0x2a544f284a501a6 0x1c2c45982a100ca 0xdc42a582d9082a 0x2c01382b912b2)))) (q (q (q (w 0x4d41aa80c906de 0xa6c72481328017 0xea41ed80c30b16 0x260c2dd89470786) (w 0x18ac1b489e70952 0x198c20a86070016 0x324013836f0e16 0x102005c13506aa)) (q (w 0x2bc39c40278b22 0x145c6f18d351216 0x1960c0800b08c6 0x16c42f98a431319) (w 0x10c54a40bd8c2e 0x110c0a3894700aa 0x4a405e84390a9e 0x1d741748009022a))) (q (q (w 0xbac1ac82531956 0x118c5cb86a70cfa 0x145c43b83430a1a 0x1e9c3ec87ab0e56) (w 0x2d544178aa51002 0x2c5ab8a270f8a 0x2a547b58cb28087 0x8cc1b484270542)) (q (w 0x10c2ef85cd1306 0x20041788b55105e 0x2d5c5138aa50f8a 0x143c286892d1166) (w 0x145c43b83430a26 0x1e9454a40438016 0x2f61b48705019a 0x240d58257038d)))))) (q (q (q (q (q (w 0xda41508a950b92 0x18c1a740c98346 0x3d64c18cb10012 0x289c07684170211) (w 0x2d5403287c510ee 0xdc4231804710aa 0xa844ac8a95017a 0x251c07a8369077e)) (q (w 0xcdc23b882f0192 0x326459820f0016 0x21546f18e7710ed 0x2c271890b017a) (w 0x2f61b482a1152a 0x183c42a80431341 0x134405780cd1452 0x1fca07ac00b08c6))) (q (q (w 0x4b407d83910eee 0x10c43b8b6101da 0x2704417833700ca 0x21543d084491342) (w 0x33420b80f50c1e 0x134445980bd015e 0x2c1df895908c6 0xda41508a95008e)) (q (w 0x32ac1f488768087 0x183c2248de31342 0x215405780f51216 0x6b4034829b0766) (w 0x134423180430402 0x2c1b483bf12b2 0x22cc379843e8087 0x136460740658a4e)))) (q (q (q (w 0x25fc0058855030a 0x1a64d08527133e 0x280c0348065105d 0x1962a588b30616) (w 0x23c2034c0ed1cd1 0x18ec14f40bd87c2 0x16e443840fb8c4e 0x302449382391bc6)) (q (w 0x2e0c23187f911de 0x824748879a821f 0x86c49584cf034e 0x11cc37f85b90326) (w 0x4a614f83690536 0x4a408788f3099d 0xa6c0c986550016 0xa7c1b484350e7e))) (q (q (w 0xfc406b8de08253 0x13442318de31216 0xd2c1ec412d8082 0x9841ad41339306) (w 0x60c1ec882f034e 0x4cc48580df0506 0x215428b84d108c6 0x10414f8369025a)) (q (w 0x19544bb80bd10ee 0xbf4005829b0326 0x12cc01788ae825b 0x154408689470872) (w 0x1f0c4178cab1d5e 0x145c14189c10306 0x134443b80df1b2e 0x1b9c4bb80bd1216))))) (q (q (q (q (w 0x64c32a84950f82 0x2c23180410536 0x4b6096827104e6 0x215443b84d11bc5) (w 0x118c02089771216 0x4d60ea829a8267 0x51e30c8cb10011 0x287c0a381ad0191)) (q (w 0x1e2c4bb8959026a 0x64c32a86bb04e6 0x2562064c12d0536 0x4b406482fd0e7e) (w 0x6b40d384ce8193 0x186429e810e825b 0x32400586550d32 0x32209ac29b0326))) (q (q (w 0x4d609a80090b8e 0xd640aa89b1023d 0x64c36785450fbe 0x89c046411f8f82) (w 0x125408f86df0fd2 0x195407d86ff0016 0x54c139829b0326 0x361a046c0c90252)) (q (w 0x1fa207dc81b1696 0x23409a411f825a 0x4a431680fb0152 0x1bfc14d81930192) (w 0x324479813e811b 0x145c435408d811a 0x90c1ac40fb929e 0x9cc14d8193041e)))) (q (q (q (w 0x23604680c90252 0xa6c046821d06b1 0x23614d80c9023e 0x60449c844315a5) (w 0x211c196829501be 0x24d4148807111fa 0xe0a064c00b092a 0x23409880c90ed6)) (q (w 0x2c02084cd0536 0x1bfc57a40c98152 0x21dc4d6890a823f 0x241461588728253) (w 0x2152094c1290056 0x176426c8ac9023e 0x16bc094880f1466 0xfb208fc00b0a2a))) (q (q (w 0xefc0a341298dfe 0x4a40998959128e 0x25ba08fc00b023e 0xac4b885a5187e) (w 0x47e37f811f12ee 0x216445184631bc5 0x243c098897b10f6 0x23414d800b023e)) (q (w 0x6044ab411f8192 0x26844ac89830a2a 0xda44bb887710aa 0x9c427182fd0e7e) (w 0x324046800b023e 0x186425887c0823f 0x1bcc14d810f06ce 0x32434c811f0cda))))))))) (q (q (q (q (q (q (q (q (w 0xa7a096c00b011a 0x1bcc096836903aa 0x32434c811f0cda 0x19a064c08d0536) (w 0x554599840d1c9e 0x1f042aa82010ba2 0x1bca033c29b048a 0x324033808d0252)) (q (w 0x151c3d280c6823f 0x19c08f86ed0636 0x19e00584950192 0x256204dc0fd0135) (w 0x125404d80c790ba 0x2a7c763409b8016 0xd62064c2710a9a 0xda466081b119ae))) (q (q (w 0x12cc1ba829f01d2 0x2c24a87a5021a 0x26a08fc08d0536 0x23604682fd0e7e) (w 0x2340a9882106e9 0x47c0d38b910192 0x2f414d86ff00ce 0x236034837480cf)) (q (w 0x25dc04dc2cd0925 0xc7205ec86f1202 0x32633f88df0472 0x2a4c0048619129d) (w 0x25ec4378901017a 0x26c47e40bd8016 0x263204dc95910d6 0x47e0f181bd1ba6)))) (q (q (q (w 0x26340de8bcd0561 0x270424f83910976 0x1d1c3a289c71386 0xe142b5840b023e) (w 0x33040cd82990692 0x81c28685251f42 0x1ba432b86db06c2 0x9545e089a10682)) (q (w 0x2564417846309ba 0x108c09f88771216 0x25fc175800b092a 0xf9c00485270152) (w 0x35c089804d007a 0x139c0cc84271106 0x1e94033810d06ea 0x217208fcc2d1722))) (q (q (w 0x30b4183412981fa 0x1254094412d823e 0x26e04d895c8253 0x4d649c85c512b1) (w 0x51e089864b09e5 0x26320a9c1290269 0x3dd40d185af016a 0x51c0a9813501fa)) (q (w 0x2c37486f10332 0x4b408f80670616 0x4a44598f46828f 0x2c07e82ff0616) (w 0x4143258134834f 0x12540c981eb18fe 0x20dc21341358616 0x44c08681350332))))) (q (q (q (q (w 0x30b40d3800b0f4a 0x19c08f812d028e 0x47c0cc86b8823f 0x3c1ba411f825a) (w 0x194418386c30f4a 0x29d410d8132801f 0x2c40c80631496 0x194417f830b12fe)) (q (w 0x8f470840638332 0x4cc4c68a750c02 0x25fc00585c70b62 0x241858337084e) (w 0x3c328819900c6 0x225a007c11f00ce 0x37c3b74063832e 0xc2c19b8360825b))) (q (q (w 0x4ce033800f00c6 0x21dc40984d90259 0xbac4bb890b10aa 0x2c29380a912fe) (w 0x2408f867b0b8e 0x143417f8a4b194a 0x109c09982430db6 0xc2c0078063066e)) (q (w 0xefc183412d80ce 0x271c35385df1306 0x20bc26c8aef0f8a 0x19ec2e3897710aa) (w 0x149c054897f05d6 0x292c6528009023e 0x90c36d850d05fe 0x18c19b84270266)))) (q (q (q (w 0x32c033830b001e 0x3e007812d02be 0x268403289cf10ed 0x11240c285c71216) (w 0x32e29380a909b2 0x20cc40f82cd0321 0xbac26c80cb105e 0x2152065c5270152)) (q (w 0x19ec00480cb0c22 0xbac0058b470c32 0x32e29380a912fe 0x24096c5c712ed) (w 0x253c30c81338cf6 0x292c09940cb8196 0x2f044378a0306c2 0x25ec480884b09ba))) (q (q (w 0xc2c4bf82eb0016 0x3c065819905fe 0x19c29380a9023e 0x2cb41828f2a8267) (w 0x134433f85150d46 0x144c4c58282826b 0x178c5ab80170e96 0x289c737868310fa)) (q (w 0x6143e28b2f0f06 0x21644198b550892 0x134409a899b121e 0xd9406584630266) (w 0x2a44bf82eb0016 0x8cc007811f0a4e 0x32e0338199084e 0x243c42c8de310f5)))))) (q (q (q (q (q (w 0x134446f8afb0267 0x2f0209ac463092a 0x2404425886f09ba 0x2f209ac13512f6) (w 0x106418341478cf6 0x1404004867b0136 0x32204dc00b0332 0x211c4ae84ff0302)) (q (w 0x4d40a3809b0c32 0x20c280843f0642 0x2c24a81990196 0x149c054897f05d6) (w 0x3e007811f00ce 0x260a032c06512ed 0x16bc49e4083877e 0x25bc4a783bf0137))) (q (q (w 0xac4b885d5026a 0x149c054897f05d6 0x21bc480832d0d76 0x2a435d80bd0016) (w 0x2f608f80670a4e 0x1b9c4bb861916e5 0x47c00780bd12f6 0x2dcc05a89708193)) (q (w 0x25dc064810f0b5a 0x227c05e897b0dce 0x149c185897f0016 0x2f6007811f00ce) (w 0x6ac25c81c70209 0x125430c810d021e 0x47c293897f0016 0x3c0cc842706ae)))) (q (q (q (w 0x2b5a064c13f00ce 0x215428b80df09b2 0x1b9c06488771216 0x2a44bf82eb0016) (w 0x2f4033800f0a4e 0x1df42738cc48193 0xac30c80090f4a 0x324007811f0de6)) (q (w 0x14da065c0670a4e 0x211c47e886b0cfe 0x2412087cac912ba 0x1fdc18289eb17f2) (w 0x118c099867f0d46 0xac0658ac9021e 0x2a44bf82eb0de6 0x19c007811f0a4e))) (q (q (w 0x125405e80c911be 0x5c456440bd8016 0xeb423540c9898a 0x32e05e84790552) (w 0x23413e8b2d168d 0xbac1d6810d01ce 0x2a400585150cfe 0x2f4065897f0a4e)) (q (w 0x2f2046c0670d76 0x23604680cb91e6 0x2405e85c71ef1 0x16bc4a540cb8196) (w 0x1b9c7cc88f5021f 0x3c04680cb0056 0x23d404d400f817a 0x3c05e802b12e2))))) (q (q (q (q (w 0x29c4086408d823e 0x2344bb8b731e86 0x3e08f80bd001e 0x227c2da87c7148d) (w 0x2f607487cc811b 0x2344bb81450a16 0x227c2138f2f1b76 0x3c13880670616)) (q (w 0x18941938f5e811b 0x9c4033830b098e 0x19443b40cb801e 0x2b240078739061e) (w 0x25fc29380a9011a 0x142c54f408d80ce 0x3cbc065808d028a 0x3c033830b166a))) (q (q (w 0x2a8432f87fa811b 0x2cd4213808d1a8e 0x236007827100ce 0x4fc00785e50ff1) (w 0x10f2046c08d0197 0x65c2138dbb0c32 0x3c1388067011a 0x21dc28b849c823f)) (q (w 0xe941f883f301ae 0x32442a41338016 0x1ce42d440c989b2 0x149c054867f1342) (w 0x21da09ac00f00ce 0x4cc0988065083a 0x1fdc40089c11466 0xbac42a81350d46)))) (q (q (q (w 0x3c3ca836708f2 0x2a4046811f0192 0xe54033897f0a4e 0x29e40a240658016) (w 0xc2c04681971e5e 0x131a064c00f00ce 0x18641b38947077e 0x47c0078271011a)) (q (w 0x1944c641338192 0x65c2138dbb0192 0x3c1388067011a 0x3244bb8133023e) (w 0xb6c2434065823e 0xdd2007c00f00ca 0x32c007406581e6 0x19e2d88008801f))) (q (q (w 0x2363748a3d0d86 0x16b40468c2d1341 0x23435d8128811b 0x16b40078a5d0016) (w 0x36246318008811b 0x30c1ba808d0b1a 0x251a046c00f0b5a 0x16b404689110b5e)) (q (w 0x30b400780c306ea 0x19440f28986811b 0x3442d685a51306 0x28f40338819001e) (w 0x3242d78a548193 0xf4441240cb801e 0x128c5fd81ff144e 0x16bc6b1894b127a))))))) (q (q (q (q (q (q (w 0x3c06880cd015e 0x32c2318041147a 0x47e046800b0192 0x47c099c60f0135) (w 0x32c020800f015e 0x47e046800b0192 0x1b9c08781330081 0x23400780af023e)) (q (w 0x47e00580cb0192 0x3242c68cbd128d 0xfc54a4133823e 0x47c06480c30b66) (w 0x35c5ab8a270f8a 0x34456481331852 0x2bc06680cb0082 0x25da01fc00b001e))) (q (q (w 0x47c099803f0b66 0xf44415403f811a 0x134c5fd8261144e 0x73c426896f162a) (w 0x3c06680af016a 0xe8402080fd08c6 0x2c2e38009008a 0x32f440c897c811b)) (q (w 0x171c2dc8009011a 0x3c061819906ea 0x114004408d807e 0x12640c8048816b) (w 0x30c54a88b301a2 0x32601f898d001e 0x32c430a8d330085 0x33442a84dd01ea)))) (q (q (q (w 0x23406480090082 0x2c5ab8aa51002 0xd62021c00f015e 0x353c717817d052e) (w 0x112c22f84bb0b3e 0x318408883690ade 0x25dc4888d2707a6 0x11c1d580c90086)) (q (w 0x2a54005801f01a2 0x2344c6800f0186 0x4741834043807e 0x263402189470346) (w 0xfc00780d1011a 0x14742fc86c08087 0xbc475a8b97012e 0x27ac4e084dd08c6))) (q (q (w 0x203455288010f42 0x15b2046c0410cfe 0x3444a980630092 0xa7409f803f001e) (w 0x3c021803f01a2 0x1242e28a548093 0x344021803f053a 0x30b44b84043801e)) (q (w 0x38ac36e8d1d0093 0x2bc32889111322 0x2a426e80c30f92 0x19b400584950602) (w 0xac4a980cd109e 0xfc00780d10086 0x2414046899080c7 0xc9c1b282db1abe))))) (q (q (q (q (w 0x254c05780631282 0x10c015884f01a2 0x2c01f800f019a 0x21cc1388822811b) (w 0x13741a8841d120a 0x25044068a270f8a 0x2a44a980af00c6 0x19b424a80d10602)) (q (w 0x2c00780cd109e 0xac01f808d12e2 0x2d3c41640978086 0x3e644c881ff11f2) (w 0x1f140468971012e 0x1374031880d144e 0xc044a9884f0152 0x10c015866d1932))) (q (q (w 0x2bc06680d1007e 0x2e0058495001e 0x2bb2007c5af1089 0x20fc42c860f015e) (w 0x2bfc33d86f11096 0x1e241c08590807f 0x11046258a27138e 0x2fe4566839d1012)) (q (w 0x134423185af12ce 0x183c05d85150cfe 0x10c57689048087 0xac1b2860f015e) (w 0x3e642a1810e80c7 0x2bfc33d800b00c6 0x25c201fc03f0056 0x1bc4031c02b0b5e)))) (q (q (q (w 0x25e2d58008811b 0x24f461f81e512de 0x24044bd865f011a 0x19ec378803f12e2) (w 0xfe57f84790056 0xfa046c2f71831 0x261a054c00b100a 0x29b432380c38b4a)) (q (w 0x25ec4c8890f0de2 0x2a657f802b0152 0x1a9c2ef8913130d 0x2a944008ae9121e) (w 0xbdc26e80a916a6 0x2bfc231800b007e 0x44c0268832807f 0x304414180af0306))) (q (q (w 0x125446f887b01be 0x3acc00440a988c6 0x16bc4a580a90b62 0x2bfc00583650086) (w 0x23d2021c4d1007e 0x183c4a08873015e 0x10c4c883511526 0xfe01f8aff0056)) (q (w 0x10e01f8aff1b4d 0x18e01f8c2d00c5 0x18c61681e51279 0x10e021803f08f2) (w 0xfc01585b112e1 0xfe61680430012 0x11e433681e50985 0x1b9c0618f988087)))))) (q (q (q (q (q (w 0x381401580638cf6 0x2a6336803f02d2 0x2a2061caff1295 0x2c6a98e050086) (w 0x326336803f02d2 0xa04065cdaf06e9 0x38140218062819b 0x19b401f81690056)) (q (w 0xdd42458e228087 0x18e0158c990502 0x1d8439481650291 0xbdc0c08a8917b2) (w 0x21c4268884d1692 0x3460de85bd12de 0x34606885bd12f9 0x1dc4666867500c6))) (q (q (w 0x2afc45e86270c56 0x2c7028b5f0dce 0xfc0b4865d0056 0x2406480c30cda) (w 0xac6fb40c38086 0x3374352897c81eb 0xdd403188810b62 0x2cec04f81630cea)) (q (w 0x99c32e802b1c56 0x381433f80090016 0x32402180c301ea 0x18e336803f02d2) (w 0xa041ba80eb1e4d 0x3d4702806301a2 0xac00580430012 0x324336803f02d2)))) (q (q (q (w 0x18e33f83ea8087 0x240a021cc2d0085 0x38143f089050b4a 0xfc0b480430056) (w 0x1efc1ba40c38cda 0x23ec064c0f70956 0xfc0b4802b0186 0x24a021c0430cda)) (q (w 0xac06440938a36 0x2bfc2d789908187 0x16ec02140c98056 0x32443df84f281a3) (w 0x3814438802b01e2 0xfc0b4891f01eb 0x10c06883bd0cda 0x2b340618904821f))) (q (q (w 0x110c087851b1686 0xfc0b4802b09a2 0x2a402183bd0cda 0x25f43238bfe8153) (w 0x2a42d7802b12e2 0xfc0b4804301a2 0x25c4c2403f8cda 0x11e44a48e0503ca)) (q (w 0x263c336804102d2 0x38d44c785af0056 0xac336804102d2 0x283433d4043807e) (w 0x256a01fc03f0086 0x10e01f8e351906 0x16bc4a483bf056d 0x10c44e802b131e))))) (q (q (q (q (w 0x25e60d86ae8087 0x24e2021cd570085 0x19ec58285af03ca 0x19c336803f053a) (w 0x2a601f866d053a 0x1a7c42684c50f75 0x3aac40489c715d2 0x192400585a512de)) (q (w 0xefc2fa80430cfe 0x5a457a8633185a 0x30e33680a91906 0x271c574877f1099) (w 0x177c4b78eab1012 0x30b464181690186 0x10c336800b077e 0x5b2061c5f50152))) (q (q (w 0x12c434882504fa 0x123408980e7098a 0x211442980cf0776 0x271c519863315d2) (w 0x24fc404880f187e 0x2c2d785151d56 0x30c2fa80a90c92 0x2132068c0430bbe)) (q (w 0x20244e38ae90982 0x3d4236851b1b46 0x2c06881691c0a 0x30c05486490cda) (w 0xa3a068c0430bbe 0x26a087c6a3177a 0x30c068867b0de2 0x3460b880a88137)))) (q (q (q (w 0x131406880cf001d 0x1fdc350869f05ee 0x3e054800b0086 0x3b4068cc2d10dd) (w 0x5a40228eab0222 0x19b40628c7706ea 0x2a4021802b1932 0xdd407380d0808b)) (q (w 0x3d2068c7a5021a 0x34428a81690b4a 0x368c286866d008a 0x30c04d800f13d6) (w 0x116021867f0bea 0xcb40b48bff0589 0x1434022851b0a42 0x3c4f589d11b46))) (q (q (w 0x192433680c30136 0x3e021867f0152 0x11648183bf11f5 0x2a2007c00f00cd) (w 0x220c57940679afe 0x26e0158873105a 0x26c02484d915dd 0x20044f58a33135a)) (q (w 0x2c17b8ce30fee 0x25f403389050086 0xac00780a9077e 0x296c26287088137) (w 0x33c44187a510e6 0x10c04d884f10a6 0x25f403389050c92 0xac00780a9077e)))))))) (q (q (q (q (q (q (w 0x30e64181688137 0x26c61689710a2a 0x3c054866d0056 0x28cc2ec80c28137) (w 0x2c57484d91002 0x250405480430cda 0x26e007802b0136 0x1e9442980e70f91)) (q (w 0x3c04d884f019e 0x326a061c0a90056 0x28cc1578d5313f2 0x2714408880f170e) (w 0x44c0618873065a 0x213c42980cf01ae 0x99c05480430136 0xac03389050016))) (q (q (w 0xac0078049001e 0x10e067899c801f 0x12617b84d90d4d 0x252c0288b071f6d) (w 0xac0078ac480cf 0x240548649157e 0x19c00780c88137 0x3c098802b054e)) (q (w 0xfc0548649157e 0x35fc487402b8136 0x2a43248abf001e 0x7c4004400f8056) (w 0x24246ca83748057 0x19e0c58374807f 0x25204dc0df0c45 0x17144c64095802a)))) (q (q (q (w 0x1a2c52040a98b5e 0x23fc03887d08187 0x34610c86b68193 0xc0a07ac04104e9) (w 0x198c45e411d84f6 0x4ce33085fe823f 0x104a09ac66302a1 0x2f14020413f8a76)) (q (w 0x51e3888040828b 0x325a0a4ce8f0081 0x350c14941518d16 0x59610b804082c7) (w 0x1020b4c1990ae9 0x198412c416d84d6 0x5f611d804082e3 0x25a0c9c1811401))) (q (q (w 0x1a641dc40978c9e 0x69e1b58686832f 0x6ae1538abd122d 0x220d6c25b0011) (w 0x95c00441b184ba 0x71e1308008837b 0x220eac1e90011 0x13c004404b8096)) (q (w 0x1460288008809f 0x220e2c1c50011 0x73c00441c98392 0x7360e68008839f) (w 0x220d4c1a90011 0x72c00441e383ce 0x7960f780088397 0x220f3c1ed0011))))) (q (q (q (q (w 0x77c0ec400983e6 0x76e0ef81da83b3 0x98a0d7c1df035d 0x83402041df83be) (w 0x160411481ae83d3 0x7342cf41eb8b0e 0x73415e41ed8cd2 0x26e0db809a83df)) (q (w 0x171c0e683ab0ee9 0x7c65bd83c7126e 0x190a0f9c83d06e9 0xf7c5eb8471045e) (w 0xe1c0d48b2106ea 0x166c44e86531622 0x19a43ba856f05aa 0x2dec45b83c70b8e))) (q (q (w 0x806028800883ff 0x7c60f881ff126d 0x316a03ac52900e9 0xdc3ea41ff839a) (w 0x7b60f68f2f076a 0x194c2b78e3b021d 0x338c35089830bba 0x13c40c6410f8cfe)) (q (w 0x43c17582d110aa 0x1ba44d086ef133e 0x167a0c6c00b0de2 0x118431e849f0722) (w 0xad40db818d0c66 0x2e1c38789c71626 0x2044404880b030e 0x37c196852104ce)))) (q (q (q (w 0x268400581531856 0x251c485899f10ee 0x1bc437486ef12d2 0x636165800a82a7) (w 0x37472184931765 0x2dac3748153031a 0x2b0c1ba415382a6 0x82605a8110840f)) (q (w 0x442106c37501e6 0x2192032cdaf00ca 0x81c032421781d2 0x145bf8008840f) (w 0x171c49587750132 0x18fc61d400583a6 0x35c15e82c30642 0x270433481cd0e9e))) (q (q (w 0x15bc08c409993d6 0x2e7c334892b000a 0x125435d85c511f6 0x832002c2cf0596) (w 0x171c04c41d3842e 0x23ec290866f0fca 0x142e288690926 0x540d24005997a)) (q (w 0xbbc1348a370516 0x38a2106c7350e0e 0x15bc08c859b049a 0x3041ba4219839a) (w 0x35ca10ec61f0956 0x19ac15e8d6f1caa 0x2d46ca422f81ee 0x10a415683748467)))))) (q (q (q (q (w 0x199c25f856f0492 0x8ee07688608473 0x312211ec0510225 0x70c37a4127824e) (w 0x3cc0e589248387 0x3c47789768397 0x2e346d2423f877e 0x91602881108487)) (q (w 0x6d2101c20302f5 0x926004802b035a 0x73455c424d839a 0x8e2128c0f70dea) (w 0x10b473942398316 0x90e236824284a7 0xaa12bc1cd03e5 0x220eec1f503ba))) (q (q (w 0x96615e82c30da2 0x9dc15e81c5041d 0xdd212dc917068a 0x5ec09081230e5e) (w 0x16b44bb425d82ee 0x3cc05e4261801e 0x4ec0d68008817b 0x25c40e6889f017a)) (q (w 0x3a449440bd84c2 0x73405e80b506ea 0x2f613089710cd2 0x1f944f58b0d03c1) (w 0xc8413882cf0cde 0x24d44bc82bd0586 0x3a64b88669092a 0x19bc4b782cf0141)))) (w 0xa18b82 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1416267481396878657998393881227029748407050258),(1,767611684168205080676144578579),(2,7379409268052054433845),(3,6287759928510736232138759754465301),(4,96768164429864),(5,52),(6,123709488275657),(7,249),(8,1022608292601703232821229182998),(9,16980386007),(13,93696215411453565665189895),(15,16979255381),(16,65969835572562788519445135619644628998),(17,25692293347692855668432917),(18,2072801),(19,1531277205459083332),(21,91270472073256),(29,1013427578130604118),(31,14430150792),(32,8322211925),(33,1099002018432041117),(34,959366782899519542),(36,14020088505352818434077),(37,9731907624),(39,110510650499112),(40,13490004008),(41,9150125539249365631007),(45,386578382959305066761281567924922548912145),(48,9150292208173934755960),(49,14020097521897116704797),(50,1499272),(51,127008023060614),(52,110511590113415),(54,389300641935232441916208542080267184160785),(55,871570239777762203647305547848),(56,139102516093015),(58,9150598493086072537208),(59,609136323133382041685091147919),(61,86321663098964),(62,927845989125062799),(63,8302021208908934307984),(64,74959784096699728287170576),(65,1117009819066105956),(70,38388006850642804067246100),(71,846825948168123464490605592598),(73,314474552489378214395135647773),(74,3099219652964123844614),(75,77380587633862830148198610),(76,124830114095201073207369768),(77,124827752511117278765834271),(78,8191210140077483270291),(79,14429708436),(80,113647550448444126201118761),(82,636378258216773486448148144275),(83,9371846775896218968120),(84,16644882505),(85,1040455773166428295),(88,1108012517094465743),(90,9195020328),(91,140749770711199),(94,123157584019496),(95,3457015723696180486357195690514553264350076932),(97,9445881522748867059900),(99,76775940094476393236381816),(100,1139528365683712054),(101,1114246),(102,14430052488),(104,626471413061293559543624073380),(105,9150584977883774517320),(106,954848892909928501),(108,121510330744989),(110,117661166936150),(113,9408956494008477646968),(114,6288235297788053273067978110517266),(116,37222095973976545143993966254069833769),(122,68177841971287),(124,77078245480468785201930390),(125,8265096195010676318292),(126,123703179010133),(127,1040449725516734599),(128,1108007568553730207),(129,124826276897675129070723119),(133,4685909891720541708343),(135,4237560856807618626455538972343271097381593138),(139,124824616379946375282081811),(140,9372054001961546399910),(141,15099961385),(142,139100771573907),(143,1153061707776221399),(146,4686036011199792324653),(147,7748474770410060284051),(148,76775940143999494851846229),(150,136354475016233),(151,309521583406448604964677025821),(152,139649050722388),(153,9445881522747994726607),(154,1148544363515273416),(155,1148557009576452269),(157,1040432130780577942),(158,9298113876332685008950),(159,1148544913002586313),(160,51177732271744540592822693277680771078),(162,549486988999696413),(163,572010484829167686),(164,12986944728738264948768),(168,9408979014206577369250),(169,9482639881464035328158),(173,1148557008704086178),(176,2576175541247500678892082182946847),(177,1107986125325435030),(178,4685927911616743645239),(180,15503966423),(182,215427258796971475661654056989),(184,77077544414125840653402246),(188,1711436583985127484),(190,314468810091766587698415312928),(195,136354877866057),(196,2535563669436711720926666868187157),(197,127008023060627),(198,8120639543),(199,140200014921878),(200,4686036011202275409976),(201,36573585135077930163232797),(202,4686036011203349413944),(203,114856697610958949541978234),(204,163),(206,589386673542727774707744133008072867201028),(207,963883583378350223),(208,136354878521464),(209,136354743648329),(210,10773348923201055662084),(211,7748194937404919201580806190850092),(212,125905692565544),(213,1148518522240204950),(214,11879686184),(215,94569073385513),(216,97318390079528),(217,3579060206902842753046),(218,125355869642805),(221,140754602655916),(222,11879702568),(223,1540298698834763798),(224,9445588750284677685398),(225,1148544913002537143),(226,100617059360808),(227,11879456808),(228,127005338427432),(229,140200014569512),(230,127005875298344),(231,127004801294376),(233,14295687208),(234,97317987360808),(236,819750800901324841),(237,1035923583015108649),(238,8486322019207656554536),(239,797232803100098601),(241,91820295004200),(242,96768164659240),(243,792724804889280552),(244,8458066889900946856502719970607173),(245,9003042556542896742441),(246,4685796232026425168577640965357608),(247,1040435979809374248),(248,1135007722552393849),(249,118209782268038),(250,96768030212136),(251,140752589652175),(252,38387453493353840409575455),(253,37480611401557445557133340),(255,1148544910854864936),(256,110512731111464),(257,69521425883039244219572374),(258,117656200593463),(259,12752183442),(260,10067435560),(261,38387195225412265564250143),(262,65304572584608967016055999448767365160),(263,102266259734690),(265,1153061707440644297),(267,14295687315),(268,76775866384070640127107112),(269,15436906617),(270,14429905053),(273,9150625492690382504056),(277,999920074226901139),(278,73752924623186772710604948),(279,1035946125218529463),(281,14429511720),(284,1144041314314805449),(285,1302679),(286,13490094120),(287,123159598145632),(288,62871743390167550533894278),(289,74357424376964631934189702),(290,13490110504),(292,1026911983632818216),(294,8523422683383294500904),(296,1040449724912951336),(297,1035950523265114279),(299,1040449723704590376),(300,74355690162318929860558888),(301,9408663730892552978472),(302,67102393526068135846977686),(303,117111747322013),(304,15033229408),(306,126458199482454),(310,7896161326732369723446),(311,7010514936568910889104),(319,623986465153303137287483596850),(321,29319919527919614859411478),(323,1139528367697166352),(337,562996686424023069),(338,9039850436711890976915),(341,7896026205551422668934),(342,9076838540037796208775),(345,126458065264724),(349,9445867996554674692252),(350,104465886920854),(351,116011228913830),(355,8707894651365021622478),(361,140202833797327),(362,1040457422434017446),(363,1117003218305491064),(366,8191210156572640796814),(367,623985860247671464507285610546),(369,7564070381167729320071),(370,1040442027995627655),(371,1040449725718405255),(380,519972560624343499849060016147181626384428),(381,15938549880221713530900),(388,1585320401323089999),(390,140202095329366),(395,1711436584052219964),(396,1108009218089869462),(399,9298010295745312423989),(409,1761431),(410,11437526291494960676886),(419,9408839379524156366998),(420,123709689569481),(422,9408965503957450809503),(434,67),(438,224307217989731),(441,116009349562502),(442,1196166),(445,30225949719762040749342724),(447,1139537163924217958),(452,1031448024021835924),(453,623996741022769880327166271538),(454,8117526774615580508297),(455,1139536614974398665),(461,37783433413500032092930077),(463,470474040419427630577121108108),(465,9297978754047796494389),(472,1720444885033148487),(475,1035941177416278150),(479,15369674953),(482,125909182619849),(484,1117015859333242921),(485,8449599697538193727694),(487,5571461693649657053240),(491,5030431294093980098748566144294993),(497,959380530956247174),(506,77380661434359820144066734),(507,1040449725382860996),(508,284377893859581741964303672503540174671538277199265798),(509,1052281677784264068520481103889),(513,140202833838299),(515,77078171648469690242531448),(516,116561655931021),(519,8412710707491904209032),(522,136353871487096),(527,1860056470931497033),(529,9150598488138068492316),(530,117112150016204),(533,932341889620869256),(541,945879886450960538460068503574),(546,9372081032905025372348),(547,1040455223410442399),(557,15237582622516214161430),(559,130857387475110),(563,13490077833),(564,1540284404982276118),(567,15237582622516415488022),(575,140202833797325),(579,136351723978872),(585,572004985190408223),(593,7822320292946741272648),(598,1135011021691519029),(603,126454441386014),(607,1071983720276877513),(621,2535563671855448907461402672087084),(626,123709890871453),(628,37782510914157413711192081),(648,88558502237201202464522306),(675,1139547059529613432),(681,14295474312),(686,17180385341),(697,14093884498192760496175),(706,32946918257610494450909188),(708,604183958513357732669514031252),(711,124826276911211769093611602),(720,77380661195637149491855376),(731,1153022120793710737),(742,37782953658532082238308398),(747,12987079838376689066064),(748,12987079838376689066057),(749,75564874335441878003196051),(765,1153060606586691772),(766,123709488152735),(772,77380587633871626778149073),(773,14295416966),(775,4686035998007800537108),(783,14429905044),(813,9076838540037326405767),(824,14429905032),(825,1585320401322631185),(826,14631420108),(828,1544803399852851260),(834,14905446626656480772125),(836,76473782489599975722557588),(840,67101913865684573723173006),(852,9408956492909435781240),(856,77380587633871626778017980),(867,38388006895683748143276049),(868,9150233644883486449693),(877,1153061708313116862),(882,38386973864497126689980448),(891,8191210140077953040531),(892,1769950938648330244),(893,1787965337157812228),(894,37782326446705681700921364),(896,631424380963487400631592992888),(897,232759024547746369773009944598),(902,3547423),(903,3547445),(905,12282282143),(906,3547409),(909,11437553313092724973609),(910,3252501),(912,14647097636781151133702),(915,9445872510600199241890),(916,3514653),(917,3547421),(918,4686036000207293366332),(921,131401304367238),(923,14295408774),(926,3252519),(932,14942340130748496445506),(933,1783483730447679532),(936,140204712779959),(940,37782326446705681499455508),(945,3137847),(947,81368692539408),(948,127008023134343),(951,309514329740872988338164072470),(953,9298276029015122174128),(954,1040457421293019302),(962,37782953658532082641051652),(968,1031448024156020871),(971,14610298737421724516418),(977,15385147558010427047996),(980,12282224788),(982,139103053660317),(984,9408979024645091754056),(985,614084757342319351332116553848),(988,1040445876621942919),(996,126453636186214),(998,123155101302880),(1000,1139528367697477686),(1001,9408979013657022865618),(1004,3481969),(1005,633902378470284644474674446456),(1006,139103053717710),(1008,14430052535),(1009,131407076245671),(1012,17114325164),(1013,5172618633494152180603390147264674),(1017,1117012568181407864),(1021,136351724003448),(1027,6288274916704792318260057989103622),(1033,711654512695975969),(1038,2576140874392338474293129160089644),(1052,14130485214428430483478),(1057,38388007003766291043885087),(1065,14295474326),(1069,1153061707843035311),(1071,93090424327065744735379485),(1072,10671546502),(1074,14295416979),(1075,10134143006),(1082,10671546422),(1089,13490184343),(1091,17614339905927684190041041413173665798),(1092,232759024547746369773009969159),(1093,1108007568553976006),(1095,9445881522747256512685),(1100,139654017458353),(1102,138552828133500),(1108,1148541615004565708),(1110,1148555360443572383),(1121,12544348973407935283220),(1129,846763051944411229),(1133,1724948484660699196),(1136,4612231004563794493493),(1138,1148541614937563349),(1141,4612122919274396909628),(1143,125359358943328),(1156,118211795378312),(1160,13490380935),(1162,30830486416546749686530052),(1168,1153025969889755293),(1169,139653278580857),(1170,140200014823574),(1171,125356540370998),(1173,15302459513),(1176,1630344),(1178,1139533865389334624),(1179,138553766936697),(1186,113945944395045975534002214),(1210,1040453574143000735),(1226,17114259603),(1235,126456051998774),(1236,1116992766971650089),(1237,1720444885033271358),(1238,14093884498192558907423),(1239,1540282755446382614),(1242,1720444882952806462),(1244,140202833838288),(1245,108313439240333),(1248,3383639),(1249,3383607),(1250,14093884498192760234015),(1251,3416445),(1252,3121505),(1254,860284847150874779),(1256,1720444885033345086),(1257,1153061708313116883),(1258,9445881518900643741918),(1259,1153051812037230782),(1260,1540282755446104086),(1261,14094852773211485429791),(1262,11437526295343385714710),(1263,93694961032856553415680031),(1265,1531274456680013844),(1266,1148539965200285846),(1269,3383679),(1271,38388006882168002063015965),(1272,4686035998005518393373),(1275,12617964806318856790047),(1276,1585336894332592145),(1277,1013428127551529110),(1281,105014904504479),(1282,1148557009576755388),(1284,31133418946813199529541654),(1287,1148505326489878670),(1290,3137889),(1291,38387453493361538668937248),(1293,140202833854684),(1294,3121461),(1295,141295700902008),(1297,118209782030471),(1298,12027736545556649533446),(1299,3416405),(1300,29319919527918515348176916),(1301,51510140682737276699028744038772883478),(1302,11363739315200122454036),(1303,29319919527919614859722784),(1304,1878069770264928316),(1305,3514721),(1306,42374254137046760619979012013244465300),(1323,12282388614),(1324,109961632751644),(1328,139104663568468),(1330,262470492037476332793191841836),(1332,2150098843603716459575852614696964),(1338,140754602557599),(1339,123155973857376),(1343,1148522370866495638),(1344,9113547359708362563741),(1345,1148554259522117752),(1348,15385147554160190070813),(1350,139102516387987),(1352,112713432350856),(1354,136349240836216),(1361,29319845709414273399390228),(1362,3514709),(1365,4464526443738177241144),(1366,1130507972356915350),(1367,9150598493085333971064),(1373,7010478902823754031246),(1376,140204712829085),(1379,8486515701484524347494),(1384,15237582613719651172374),(1389,703187724824897537175839735820),(1392,1531274456545533971),(1394,1153045213960839369),(1396,14020097521897922011165),(1399,12986944728738600034321),(1401,13490110609),(1408,6247586343998958740045289142763540),(1409,1711436586065240109),(1412,9126993941),(1413,31133418946815949248544841),(1414,14093884498192089202719),(1415,628941247698974383220349649038),(1417,3449175),(1419,1139528367697264668),(1421,1711436586065633372),(1423,12986944728737324965905),(1428,631423777459952417382086205590),(1430,37783433305411993446514748),(1431,37783433305410893599178784),(1438,11437260579666835972134),(1441,38388006895682650443800607),(1442,6715317451105015078933),(1445,1148557008569884834),(1450,1585320401322614801),(1451,1531277205459083284),(1453,1040455223679312073),(1454,29319919496391666742583325),(1456,1540282755446382662),(1458,13577659425540906254416),(1459,1148555905367113890),(1460,1153018272503029917),(1461,109963377582134),(1468,116561655308372),(1469,138551887888505),(1473,125358553636948),(1475,3547447),(1490,933476609773169363827777011767),(1491,1139536614974136484),(1497,109961766969374),(1499,31133418915280302805082134),(1501,1098995421160833117),(1504,38388006873161902185701407),(1507,113260906135695),(1508,8117526762517597233299),(1513,29319919505397767626555414),(1516,129359674799147903906914324),(1519,554663333667964613441755398280),(1522,1114135),(1523,9933226007),(1524,67707446857794294348103816),(1526,139102516822173),(1530,15385134050509878386741),(1532,1720444884832018526),(1539,118210789040275),(1544,3468402264857574031380),(1545,103915527094429),(1550,9150598491986426708088),(1555,113260906021007),(1556,31133234447846165530722324),(1557,14093884498192089145375),(1559,1153022121733275805),(1564,1711436586065633340),(1566,15348263095205010047063),(1569,1040435979809603759),(1570,8191210155471250104462),(1573,15089819494550180372486),(1582,136354743648297),(1584,1368199),(1585,136354877866025),(1586,136352864600105),(1588,9408979014206107541666),(1589,9408965512753543889007),(1593,1035945576267300947),(1597,1116979029250982008),(1602,139100905914530),(1608,14429708424),(1610,633902378396380561943999946914),(1619,1720444882952609847),(1622,11437373172956122243091),(1623,1107986125593763990),(1624,16644866089),(1626,9150693046685531422840),(1627,105011816611870),(1630,15436677241),(1635,14093884489946423025695),(1636,1035953270835585078),(1641,9150589481488032718968),(1643,1144019320927789214),(1644,1148557009710989502),(1648,208924121587772),(1650,9408979022453518598306),(1651,12282224776),(1654,1711436584052031547),(1655,11363464596172743024660),(1656,1148557009576886460),(1659,1135033563357347961),(1660,210015244607582),(1661,76473708666588282231717918),(1662,122060220588179),(1665,1031438677636096136),(1672,1040449725382860936),(1673,9003038045797384519828),(1674,628911624330407346051429580829),(1683,1026937276763521160),(1687,1135033565236396153),(1696,1720444885033402462),(1700,140202431144134),(1701,981886983952621719),(1702,1585320401457348681),(1709,1153045214564835529),(1714,8117274540596761092236),(1722,62568921720526025079791752),(1723,15975623494759893843988),(1725,37782510954692559136620573),(1729,9335169515514951745656),(1739,12618009843415648755743),(1741,119687567288493311217205314),(1743,134702926586022),(1744,1040455772226904199),(1745,1720444885033345118),(1751,1204360),(1752,1108016365720846375),(1754,855787295776981137),(1758,1035937877672796214),(1759,846844682090599971607034609671),(1771,1585389670891126816),(1773,1585320401456848913),(1775,1108016365720846471),(1780,76775017757273259461165214),(1782,1148544913740783817),(1786,1022608294668062863439006777431),(1796,206716306645045),(1797,4464503925739234983958),(1798,93091900341310668878880788),(1805,93698798068213875686678559),(1812,118210252169382),(1813,13490184327),(1814,1108003719927685270),(1815,139654017433777),(1820,1098995421161300116),(1825,139651399532665),(1829,123158725075040),(1832,1153061706366836926),(1840,846773498512949407),(1841,1148548762367180998),(1843,6936816843473492813817582807203844),(1847,15385147560759206117436),(1852,12986944728737324982289),(1854,16040902799),(1855,113944468601473584639393799),(1862,1114133),(1869,1711437685778645052),(1870,14093884486098132328479),(1871,1585320401456832529),(1877,14093884498193632993367),(1880,262474118076930293647676858374),(1882,115465033918169381509677135),(1884,1108012517094375463),(1894,140750106321055),(1897,119688268305299409180672066),(1904,1139536614974324900),(1908,138549136646268),(1913,113945723002602888676941831),(1916,1153061704151875741),(1924,1008892638194090080),(1930,32040297805993102333558828),(1936,25691666153878105062809606),(1940,10625761480152992432156),(1943,105015642783906),(1968,9150296695278269636637),(1973,136350113390712),(1974,9150598490336890331256),(1976,5534446611061212356630),(1980,136350113366136),(1982,9408956492908697215096),(2000,9408956494009484279928),(2005,127004733988935),(2030,1148557009576755357),(2031,9445881522749001294014),(2033,2576140874392338483305826174320684)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c4bb85c10179 0x1f946fa80e881e7 0x120f0c9710142 0x27044d7894f077e) (w 0x1f94290815f0016 0x9844b880bd0142 0x1f32131c00f12ee 0x35c160826984f2)) (q (w 0xc840f081d704c6 0x27ac3348521161a 0x25c405e80a10fca 0x125449a897904c2) (w 0x3cc4b7800f12ee 0x3a40eb82688143 0x2f4050886f01de 0x9844b8800f12ee))) (q (q (w 0x28443780ef195e 0x28613089710cd2 0xc941778cad07f1 0x2f6133867f194e) (w 0x5ca074c00f0791 0x18d4501820f00ee 0x48409380ad045a 0x42405a87cd08e2)) (q (w 0xc000884b019e 0x3a41068a770e76 0x227c48e81250206 0x21bc3f2867f12e6) (w 0x1fbc3878b870926 0x284480818d0cde 0x25dc24a893512f2 0x25c42b78571001e)))) (q (q (q (w 0xefc49e865304c2 0x3c52000c00b129e 0x40c7798bf5017a 0x118c75a800b024a) (w 0x25cc48e85710002 0x1c3c5c382610cfe 0x27043f389c70fde 0x63433787e513d6)) (q (w 0x24d44bc80a11202 0x60078977092a 0x24f4001c0d70489 0x6342e085bf100e) (w 0x40c3a5873d017b 0x4944b9867f0fca 0x2e1c000896f04ce 0x25e40c6866f0fde))) (q (q (w 0x2844808495126a 0x3a6007897704c2 0x212c00e8bc90f99 0xbac17b894f01d2) (w 0x1a7c74d84c509b6 0x271c43789730bbe 0x494000896f0fce 0x19bc33f87e50206)) (q (w 0x25e40c68493123a 0x12540078977126a 0x2f2074c0a11202 0x147c1d8849d01c2) (w 0x25cc3a5873d01d2 0x27ac4e087ef170e 0x99c092800112de 0x19bc33f87e50206))))) (q (q (q (q (w 0x25e40508901031a 0x12540078977126a 0x6c1fc400184c2 0xc94177851f195a) (w 0x24741338001194e 0x1c3c5c3867f12e6 0x27ac3f389c70fde 0x24040c6866f0fca)) (q (w 0x125449a89790142 0x6005800f12ee 0x3c4bb85ad12e1 0x2f60cd802a8143) (w 0x392a074c9310b3d 0x3c09640f3847e 0x7fc0e58a56824f 0x7860288e4a825b))) (q (q (w 0x5e00c80171459 0x6600781e112ed 0x382c4a741e197ca 0x15bc2cf839101e6) (w 0x25dc000897b0cc2 0x6340f088ef001e 0x212a079c00f12ee 0x4240578f091c1a)) (q (w 0x6dc0e7833501ae 0x1c3c5c3801901e6 0x24d44bc8e090fde 0x3c4bb800b092a) (w 0x6600789770b8e 0x3ce24d841b0931 0x6448081270259 0x6050800112f6)))) (q (q (q (w 0xaa00cc1cd0ee9 0x44af40a184b2 0x34bc1df8cf6824f 0x301c1298cfc831b) (w 0xfe028803e83c3 0x19d2106c62513a9 0x83a08fc11f08fe 0xd7c3498601035a)) (q (w 0x5a2116c6d90db6 0xb4c08f423f8a56 0xb4c09a8674823f 0xbdc42f413588fe) (w 0x1594270834884a7 0x14bc45442598ad2 0x160a12ccae504b2 0x98632685e90352))) (q (q (w 0x222131c0b506e9 0x24113842b178e 0x22602581b103ea 0x6ea076c0ed0e65) (w 0x1b8c77c8315035a 0x6ee0db81e48363 0x24820f2c1ad0fd1 0x3be40d681bd0fd2)) (q (w 0x14403242278dd2 0x9ae1428b5684d3 0x5e43cb85e10d4d 0xc5c46142719da6) (w 0x9ce2688a27138e 0xe6015803903b9 0x2182066c0510199 0x12dc057810900d2)))))) (q (q (q (q (q (w 0x3344b18d9716ae 0x1f9c3f28a271382 0x16b44b889051c12 0xea0eeccbd00a2) (w 0x77437480fd023e 0x7760e38358823f 0x16b44ca81cb0f91 0x3f401d411f823e)) (q (w 0x71c02781f484eb 0xacc08f800a809f 0x26540e58374823f 0xd840de892084ef) (w 0x21ac07d809a84f7 0x26e0288a750012 0x10ac118840108ad 0x95a048c05d0122))) (q (q (w 0x19a055c56f0156 0x19d207dc2d5039e 0x1446a4813f1522 0x2ec2c24231874e) (w 0x734714427d8166 0xa0608f8b6b067a 0x2d9c36f84a10221 0x304c1ac81ad03aa)) (q (w 0x19842cd85990392 0x128c5aa85a083ab 0x1b8c0d8815b108a 0x1eb428142919292) (w 0x54467280c30a6a 0x4cc0cc815b0c9a 0x171414841338dc6 0x1fb4519811f0332)))) (q (q (q (w 0xd1a0a8c2811c12 0x6a40dd429181e2 0xc843f48b3d035a 0x19cc14888688527) (w 0x6b441286cb041e 0x304c1ac81dd06ba 0xb2c14981d50c02 0x1fb451987ef170e)) (q (w 0xb7c495856f1c12 0x54434c84d10b8a 0x99c165811f0332 0x47c1188e4b0502) (w 0x18fc09b87ea82a3 0x7fc42d8d9f057e 0x756371833d039a 0x664020889d061a))) (q (q (w 0x28ba0ffc151023e 0x71c1c8881f0306 0xa0628b80090b3e 0x60c5148b090505) (w 0xa0e28b84630892 0x207c0ee80890fd1 0xa040e48c130506 0x226231866102be)) (q (w 0x304c140c5db06e9 0x6f41d58b67041e 0x1984004859f035a 0xa0410742918ade) (w 0x304c1ac81ad16ce 0x218c14881cf0392 0x14435d8089196e 0x13c40f40898ade))))) (q (q (q (q (w 0x1d643e2819b16aa 0x2d141d1883f04e6 0x2dac26889270112 0x664096812711fe) (w 0x7fc34c8151023e 0x44c07382628113 0x2ecc057810d0503 0x289c1028d9716ae)) (q (w 0x38243f289c10fce 0xf3c0844291824e 0x5c05780b3122a 0x39fc0138b570612) (w 0xef4028820508c6 0x99c09384d10522 0x289c3f7870f0596 0x38243f68a330fce))) (q (q (w 0x1aec0a881ff0112 0x9d2044c11f0b1a 0x2c08f8089047e 0x47c0998b828113) (w 0x375c66c41518112 0x209c3f48449030a 0x24e404d81c7035a 0x28cc0a8894d0b8a)) (q (w 0xb2c70487e50fda 0x7540d888fd108e 0x47c33081990dc6 0x2de204dc089129e) (w 0x546044811f0462 0x2f9a0d8c5171bb5 0x6dc0e7833500f6 0x1445c1856f01d2)))) (q (q (q (w 0x4bc42385c51272 0x1fbc5c38151129a 0x256c09688fd1c12 0x253c08f86610136) (w 0xdc050407b8112 0x15bc3ba8171005a 0x47a016c1cd0cc2 0x9403d409b825a)) (q (w 0x1ec11f811e8143 0x29d464a822c81d3 0x19842998343115a 0x8f449c41518dd2) (w 0x108c70680af0b8a 0x66433680e9044e 0x38243f7870f00f6 0x2844ad809b11fa))) (q (q (w 0x354089407b8112 0x1ec00540899b5e 0x91c0ed407b8b8e 0x1bec470874a8137) (w 0xe3a050c36515c2 0x18040ec40d58ade 0x12fc16a856f0cb6 0x256a074c663070a)) (q (w 0xc404d41d5804a 0x3bc0bd834d155a 0x7661778cec8137 0xeda0aac16f02a9) (w 0x198c03d888b0466 0x3ac131811282df 0x198c11984a707c6 0x1ec0b7819908da))))))) (q (q (q (q (q (q (w 0xbc0148be882df 0x6d60da81e68053 0x5bc03d83bf0435 0xbdc1cd416f82d2) (w 0x5be2e3816e83b7 0x12c0ffc90906e9 0x1cdc71c422d9026 0x19d4236892b0ca6)) (q (w 0x5bc29d85350466 0x1440ff416f80f6 0x171c03d823302de 0x120c00b86f882df) (w 0x6c07280070e3e 0x2b8413382cb06ca 0xd640e28c84800f 0x5e0cc833b1c52))) (q (q (w 0x2dac65e80ab1255 0x3960b78e428037 0xcb42f98db11289 0x1f944f5851b198e) (w 0x83c091826e838b 0x280c0e381bd0232 0x15bc18a82611cc2 0x157400341ff8332)) (q (w 0x2dec37984d10322 0x7145d980f103fe 0x32f449586670ade 0x152c0b784950cda) (w 0x1fbc3878b870596 0x39470487e7144e 0x66c77040078036 0x120c5168b7b06ee)))) (q (q (q (w 0x15bc26980b91512 0xb2c65e892b14b2 0x1f9c51387ef0e1e 0x2de400d80071c12) (w 0x16240d780d0800f 0x1adc0ae86370812 0x1c84398401b8c9a 0xa2c0fd828c81a3)) (q (w 0x3f8c28c86e481cb 0x20c4a34191942e 0x20e4c680a90b4a 0x11b4062876906e9) (w 0x11342298674835f 0x263c2688952838b 0x18ec3f186d683f7 0x3ac211eca7f057a))) (q (q (w 0x20744d54237846e 0x271c4f58b031a82 0x91e33f87c50f86 0x9be29185290795) (w 0x3cba10cc66b0431 0x9d60cc8c2f035a 0x1234148c2330e6d 0xa4e4ac8a6108da)) (q (w 0x7fe33380f103fd 0x2408481cf18f5 0xa5602581c7082a 0xad214bc0cd0341) (w 0x31ec0db810d01ae 0x2e1c2f98ddf0b36 0x27e40c187cb03f2 0xa5443b882f065a))))) (q (q (q (q (w 0xa5c333856f03fe 0x99c3268fdd1342 0x251c221821d1216 0xa4c2698855019a) (w 0x7e64bb84c5133e 0x7e40ffc1a3128d 0x146c10540cd819a 0x12340d7808283f3)) (q (w 0x13144ac8a6108da 0x16c4066420b933e 0x31ec31c80fe852b 0x3542f3801b0d6e) (w 0xa544c6897519a6 0x215418a8479098a 0x25dc066820b09a6 0x6e0cc899f0c9a))) (q (q (w 0x263406ac23918c9 0x21dc10e890b03f2 0x19347ee89a10036 0x134c42a899f098a) (w 0x32c44bb80cd0416 0x3ac131401b819a 0x32c2066c113021a 0x11b4262848d0ca6)) (q (w 0x13444ac80cf019a 0x25dc00d84d910aa 0x31ec20a82088037 0xa444ac84dd10aa) (w 0x6c009899f019a 0x111a075cc63019b 0x35406640ff8332 0x317400d80eb047e)))) (q (q (q (w 0x16a00dc00f019a 0x14b4080405b8bee 0xc6433a40cd8cd6 0x66410740d593f6) (w 0x4060cc8a0281d7 0x2d9a0fcc19916d1 0x664609420b8332 0x8760cc8c84841f)) (q (w 0x36d2148c19906e5 0x66473042958332 0xa660cc8f2e852f 0x2d2a0adc19902b5) (w 0x664672429b8332 0xa7e0cc8726853b 0x3be209dc1990275 0x6642db42a18332))) (q (q (w 0xabe0cc83e28553 0x31a2159c1991399 0x6641cf42b78332 0xafe0cc86908573) (w 0x702021c1990085 0x66412e41c18332 0x89e0cc822684bb 0x9ea0f6c19903d9)) (q (w 0x66412d427b8332 0x5460cc815084b7 0x263448589eb1d39 0x155c333866b0f86) (w 0x268420a851b1c5a 0x8b4689846d056e 0x1f74157809f10ee 0xa4c530846d0466)))))) (q (q (q (q (q (w 0x251c221801b12b2 0x69c28881a48333 0x99c147814b042a 0x69c28c82f8834b) (w 0x11940d282f305da 0x289c4f5847d0c36 0x1f143e1870f0e56 0x156c1be83790f96)) (q (w 0x69605c84431546 0x69e14b81a903e9 0xcfc0398d7517d1 0x71c07881a7043a) (w 0x60441788770096 0x6c48581a5030a 0x25dc42a892d1326 0x58a039c571128e))) (q (q (w 0x21dc00b81ad037a 0xa9c33580f700a6 0x6960de8360802f 0x198c14d813307ea) (w 0x1a6403989a1143e 0x25dc0cc801708f2 0x5e63281ff128e 0x44404f80c504c5)) (q (w 0x1054121407381e2 0x6bc51a409f8cc6 0x11b4329809f082a 0x143420a89e4813f) (w 0x1244008a330aae 0x268404f89830bbe 0x1cc43b822d0126 0x215400d846d0466)))) (q (q (q (w 0x25dc4cf89470886 0x12c0e381f4813f 0x1d64417819b0267 0x27c4ac80b909d2) (w 0xbdc4a384430036 0x25dc00b899f10aa 0x24e0c08092802f 0x2bca00bcc65002d)) (q (w 0x27e224882f082a 0x66600b84150489 0x25640d3c3bf1961 0x7d663181988353) (w 0x32c20ffce2b06e9 0x66435d82158472 0x101a0ccc01703ea 0x17ec1fb840107fe))) (q (q (w 0x4fc0ad8d490fe6 0xe9c0cc89a1143e 0x56e00b869903ea 0x10541ba847513c9) (w 0xe2069c3bd01a6 0x155c54887cb1aee 0x99c069850d0d52 0x14400d82771216)) (q (w 0xfc4ac80b9013e 0x21dc0c080931342 0xbdc028809f1922 0xe642a898d0b62) (w 0x7fc4d0809310ed 0xfe0c58231013e 0x3172049c23918b9 0x35243f981c301d2))))) (q (q (q (q (w 0xe9c01f8093027e 0x5c0ad899f0072 0x80a00bc97710aa 0xcb443b85fd01e2) (w 0xc84286822f1216 0x1fdc4f589d11b46 0x4d44d0867f0d46 0x4c4cf801b131a)) (q (w 0x26b428681688073 0x1fdc4f580ff10ee 0x8fc4d0867f0d46 0x4c4cf82f70036) (w 0x24e0e98958807f 0x21dc01f890b00a6 0xbdc4a3803901fe 0x5a204fc013133e))) (q (q (w 0x2564057838900ea 0x1d617b825319de 0x21dc0d7805312b1 0x1d448580cd0c3e) (w 0x1a8c4c188030e1e 0x8fc4d0867f0b7a 0xbdc04f811b0072 0x251c00d8013133e)) (q (w 0x21da00dc01710aa 0x27ac64889d1065a 0x18c2d887f700a2 0x1ba410940399216) (w 0xe401f898c80eb 0x1d44d087e11216 0x344ac8013133e 0x3642a80170036)))) (q (q (q (w 0x4e02c805714d1 0x6b4107810106b9 0x1bcc00bc1f9037a 0x43406082628037) (w 0x3420a80398222 0xfe4a385c9001b 0x15e4c685b10019 0x53412e81ad06b1)) (q (w 0x3410a805680b3 0x3a46584075807e 0x1d409f8d490fe6 0x15c01f83a70fc2) (w 0x4040d2400d801a 0xfe14f8313043a 0x14a413784ed0ce9 0x36007800c80af))) (q (q (w 0x18e0318a1d04a5 0x166c0fe860303d9 0x15bc33481cd0232 0xce452b8c4280eb) (w 0x7342b78da10232 0x71c004409f8cd2 0x15bc0e6859a819b 0x1de31f807681a7)) (q (w 0xd0c0de821d06b9 0xdd2074c6e314ea 0x7240e780eb023a 0x3c62b7845f174e) (w 0x42207fc19b0346 0x3c422f8f6b03c6 0xa3c05781a301e3 0x242c4ed887701fe)))))))) (q (q (q (q (q (q (q (w 0x116c04c89d90be6 0x1f0c38789c113d6 0x2f4c2ac83910f96 0x26842d78515131a) (w 0x251c00689690886 0x3f7c14d81a281ff 0x263414e86611b06 0x1b8c0748877176e)) (q (w 0x267c530854701fe 0x251c00689690082 0x3a443b40ff98ca 0x46628a85171342) (w 0x47648581cd0e25 0x2b040748f6110a9 0x3140e78374826b 0x2d92078c0f108be))) (q (q (w 0xfc58085dd0d56 0x1f0c3eb85d9098a 0x3c42f9846f0eaa 0x151c2b782610202) (w 0x267c221804114c2 0x344b485af131a 0x6140908854807f 0x12c399882f02e6)) (q (w 0x4240808263016a 0x15bc0788f6b04c2 0x67a09fc00d0a8e 0x4fa0a6cb0f0862) (w 0x4040a6803f015e 0x152c2b78f6b04c2 0x4d44d085af131a 0x251c006899f0a8e)))) (q (q (q (w 0x3fc4a382670346 0x251c2d7898d023a 0x2a541f28028807f 0x42417080a31a96) (w 0x56402581c703ba 0x20bc067831509fa 0x21dc0c0818310aa 0x267c2a3854b007e)) (q (w 0xa663280ff001a 0xaaa01fcf6b0221 0x20bc21c8af30f72 0x2b443e189f90ab2) (w 0xa9c4b481190106 0x14401f8877065a 0x127a051c99f0a8e 0x26d436281b71f56))) (q (q (w 0x270c4e089eb056a 0x73c05e828e81ff 0x36bc0898a95015e 0x25a408c80ff0eaa) (w 0xfc43b832d04ce 0x344cf802900a2 0x344cf85470106 0x182424283cc817b)) (q (w 0xd0410e4097812e 0x13e420786b11ca2 0x2a5401b80971b06 0x29840888daf0226) (w 0x151c1df89690082 0x287c04bc99f0d16 0xa402880bd1342 0x19448540bd801a))))) (q (q (q (q (w 0x3fa08ec05101ff 0x2f60148051017a 0x151c01483bf18b9 0xa605e800d133e) (w 0x136457489c91a99 0x20bc0db80cc817b 0x91c5c389f9056a 0x26b419684d51022)) (q (w 0x4247b588771686 0x33c4758993125a 0x2cb44ac80bd10aa 0x14544a384430cfe) (w 0x336006896904ce 0x20bc4d68a151cf1 0x14544a380cd0096 0x702066c00d12d2))) (q (q (w 0x33448587fb04ea 0x2f442a801710ee 0x1a6435d85150de6 0x251c2a5800d12d2) (w 0x6b416e831e819b 0x29d400b835d1cfa 0x2cba09fc3430db6 0x1b7c26c81850cfa)) (q (w 0x5ec090873310aa 0x12c073882f02ee 0xfc073c263016a 0x251c22181a10cc2) (w 0x145c43b83430a1a 0x3344d0800d12d2 0x6fc351415b8052 0x1f143e189c71382)))) (q (q (q (w 0x1dc05641859a9a 0x2f24090820f141e 0x3dac084826308e2 0x1de0678661001a) (w 0x398c0e780a506e9 0x260c329856f0b3e 0x126430d84611872 0x2f4c4e389c10722)) (q (w 0x39e40c187c50f86 0x22052c6610886 0x71c0ee820f0392 0x20bc052827a8317) (w 0x215406781090316 0x344b4818509b2 0x174052882e8317 0x83c0d6815d0542))) (q (q (w 0x4240c583410fd2 0x136442a80cf098a 0x21dc0068969030a 0x5c40f18582814b) (w 0x65c4c186530ade 0x270424c861b1872 0x39e43e287c3138e 0x29405a804b105e)) (q (w 0x2154067807710ee 0x20c0c284c509b2 0x26840068969128e 0x13440c24083819a) (w 0x251c0ad808312b2 0x20e00689690052 0x15421c808b105d 0x28cc56d855715de)))))) (q (q (q (q (q (w 0x12440188010e56 0x215401784d90302 0x36bc05780cf020a 0x145c08980650222) (w 0xfc4c188770bbe 0x1260068969077e 0x66c5aa804f105d 0x2e413987590f8a)) (q (w 0x144024895909a2 0x42402c8176814b 0xd0c2868f6b00a2 0x1a642a580170de6) (w 0xa404180a510aa 0x1a9c184878480b3 0x271c3d187c302f2 0x2d605d87af1382))) (q (q (w 0xef402c8c11135e 0x2564268800d12d2 0xa404180510092 0xa0c154882e80b3) (w 0x25642a586f3018e 0x3042066c87712d2 0x13444858d97016a 0x2d600689690a2e)) (q (w 0x16443b80cd04ee 0x256426880a510aa 0x20c1de80510092 0x1660148699001a) (w 0x12440ab83111375 0x20e09084711792 0x83a052c679135d 0x81a05bcecd016e)))) (q (q (q (w 0x162066c90b132a 0x19fc052415798ca 0x29626889a10a2a 0xdb40ce868317e9) (w 0x2cc05d87b70f5e 0x26bc2de8c4b0372 0x22243818c110b62 0x134423182670592)) (q (w 0x28a401883d682b7 0x5e628686f682e3 0x6164ac885310a9 0x268405285150d8e) (w 0x56a052c00d12d2 0xefc4ac838b02f2 0x26a413385bd1306 0x2941a189951216))) (q (q (w 0x25a434c8993125a 0x20bc7b58375001a 0x29601f804d008e 0x1fec4ac8f7112d1) (w 0x1244ac84d1016a 0x344b48517077a 0x1546b240b590ee 0x215404280cf10a6)) (q (w 0x134426c871512b2 0x376c3b787cb098a 0x9540c184490a2e 0x134023882f06ea) (w 0x29443b80b5007a 0xa4006896902ae 0x219454a402980b2 0x96a01ece2b1ed6))))) (q (q (q (q (w 0x21dc06f890b026e 0x267c53080d701d2 0x6f410e40558082 0xb1a02cc35d06c2) (w 0x180c0bd8173097a 0x15bc10e86ab049e 0x10dc219817a810b 0x16404283591c5e)) (q (w 0x984080814d01e2 0x1660d185470ade 0x16bc4c680df10ee 0x35c4cf896900aa) (w 0x2164a3800d0a96 0x242052c2630211 0x98c41788550452 0x13140c181810d6e))) (q (q (w 0x156443b863b04f2 0xb0c18981ad1a9a 0x19a409d87c30676 0x242c04c81cd03de) (w 0x110c2d7898d010a 0x29842a5894701ae 0x26844cf81190082 0xa4006896900aa)) (q (w 0x2f400b8854810b 0x152c4d086f30a2a 0x24600689690d32 0x15445858a310f89) (w 0x18b404140b58886 0x12c2388121015a 0x2154067810904c6 0x131426884d912b2)))) (q (q (q (w 0x143407381108107 0xd0c221802901ae 0x251c04280910cc2 0x14e40958176815b) (w 0x73c4ac82c706ea 0x15bc3cb859f0042 0x125c4c183910726 0x17742ef85e101f2)) (q (w 0x1a8c353867d0c36 0x1f0c51389c71382 0x2b447585510f8a 0x2441a181a10cc2) (w 0x251c4c9892d0886 0x38406b80850106 0x8600689690052 0x19940c7850d1651))) (q (q (w 0x344b48091016a 0xcec0f7898d0106 0xa406b80211216 0x260a010c085128e) (w 0x1d44d083210e5a 0x16bc4c6812d03de 0x37c485800d128e 0x21401088770a2e)) (q (w 0xa406b800d12d2 0x2cb2010c0290006 0x145433f817d1e52 0x20041848270810b) (w 0x9c7378aa50f8a 0x1724010402789a2 0x69c2a340ad928e 0x21205ac00d133e))))))) (q (q (q (q (q (q (w 0x134415186fd01a2 0x16f44c183bf12b2 0x24b406f82c901c2 0x2b401080291326) (w 0x612042c00d12d2 0xb0205ec4d109b2 0xaf433481d714ae 0x26ac5fc8321131a)) (q (w 0x2f435187f713d6 0x2d433f80851216 0x2b4010802901ae 0x344b489a10a2a) (w 0x1d4409d823c810b 0x242c332833d026e 0x298401e887701be 0x267c0208a1f0a8e))) (q (q (w 0x2d635d80d712d2 0xdec09083ef0e01 0x2ec0348027152a 0x1bf41c580af0e42) (w 0xd0c4c183bf12b2 0x36c07088770b7a 0x24b413380df0592 0x1a6400689691326)) (q (w 0x9e06b83bd017a 0xfa024c4670091 0x5ec07c807d009a 0x25a4286851710ee) (w 0x18ec19e8665001a 0x1343644069831e 0x34642a803f1af6 0x740238f2102e1)))) (q (q (q (w 0x2f443b80d106ea 0x35c024895908c6 0x20200ec00d12d2 0xc40e881630506) (w 0x2d7442a8375008e 0x25642318069003a 0x265449286650092 0x2d405e80271216)) (q (w 0xa406b800d12d2 0x7604280ad0042 0x15643a4841f0f85 0x50c34284d70996) (w 0x1c6a010c4430a2a 0x642013c5730ec6 0x50c26b84cb0656 0x145417682f30042))) (q (q (w 0x3dac05240218886 0x2f7a014c0cf1792 0xb840758d4b0496 0x71c0ee805d0212) (w 0x1f0c4fc40318096 0xc406f8ad1105e 0x5640148877065a 0x8442a80cf02ba)) (q (w 0xbac4c9892d098a 0x256428a854b003a 0x268400689690216 0x3c40d14021928e) (w 0x11bc24e85f30722 0x16bc4c6810b12b2 0x276c43b8515128e 0x2704006896913d6))))) (q (q (q (q (w 0xa406b80588053 0x27044f589db10ee 0x152c2d7898d0f86 0x26844a380210bb2) (w 0x2d0a010c00d12d2 0x335c15980cf11a6 0xd741b1885510ee 0x267c37982f70122)) (q (w 0x7417584430042 0x42c4ac82a70a96 0x26840068969128e 0x1a2431d8cb48043) (w 0x19a40e68547019e 0x1bcc13a835c8053 0x15640a188550052 0x1d404c87c30bb2))) (q (q (w 0xbac22185af131a 0x268428a854b128e 0x74010890b12d2 0x864a385c9001a) (w 0xc8415a823702d5 0x19845c3870d1fbe 0x155c1cb898d0f96 0x46443b8bd31412)) (q (w 0x264c0748055026a 0x110c4cf87511216 0x281426289470b92 0xbb44b4804114c2) (w 0x99c560885505e6 0x287c3ed87511216 0x151c00e82eb0d76 0xa6010899f001a)))) (q (q (q (w 0xbac26287b30105 0x12600e82f710aa 0xd1c36f80ed1889 0x263406c80768097) (w 0x25a44d7808f12b2 0x35c01c4055801a 0x35343e189c100aa 0x124025850d0a82)) (q (w 0x82c07581231502 0xd640ee81bd035a 0x844a382eb0686 0x7401482f710aa) (w 0x1c3403581668093 0x6c40d987cb14ca 0x454018882f0306 0x2564067815902ba))) (q (q (w 0x131426884c909aa 0x152c4a38993125a 0xad202ac8770a2e 0x166194856f1d72) (w 0x1a7c58d85cd1306 0x186c1c883930cc2 0x11a424c849d131a 0x2e1c4e389c1011e)) (q (w 0x35343e587c50f86 0x242c13380df00aa 0x844a382eb125a 0xbdc42a82f505de) (w 0x21dc28b801d0052 0x15600689690092 0x20bc06b81831411 0x98c0ee8061131a)))))) (q (q (q (q (q (w 0x265419e81cb025a 0x12443b851700aa 0x2154010894705d6 0x25a400e802905ee) (w 0xae2010cc65001a 0xd1c017808718f6 0xd0c1ac8295057e 0x2154540804a8053)) (q (w 0x6b417b820b01d6 0xd644cf81c7037a 0xbe1a182eb01d2 0x33c406183bf13ad) (w 0x10450f854714c2 0x1264d08969133e 0x145c43b85b1005d 0x344b485151342))) (q (q (w 0x185a025c01d0a1a 0x7a433e869b18d6 0x1d9451387d908f6 0x1cca02ac4630ec2) (w 0x309c2cd859f0756 0x176330856f1bda 0x1540bd80d71455 0x12c4c6866100ba)) (q (w 0x69c4ac8cb109a2 0x264c41782550892 0x144c2878021077a 0xb2413382f50686) (w 0x268428b8877005e 0x143400689690a2a 0x88c15e404b803a 0x242c4ca809b01de)))) (q (q (q (w 0xbdc42a80290096 0x21dc1a1802f0092 0x143428a85171342 0x74175800d12d2) (w 0xf4010402f8042 0xf6006899f0a8e 0x118c30788890e41 0x26a43a581a904ce)) (q (w 0x2dc4858017004e 0x264c49689a10de6 0x344b480210a96 0xbd41778699005e) (w 0x7401e82f710aa 0x84028803e804f 0x16c4512837a807f 0x289c4e0847b16c2))) (q (q (w 0x312c3e287c30f1e 0x15442b880b30176 0x13446588a291112 0xb240d3895908c6) (w 0x841de892d04ce 0xf4017800d12d2 0xd0c0668449007e 0x31ec0aa403f804e)) (q (w 0x17c22882e30116 0x20bc02680291efa 0xbdc42a8027007e 0x8400e82eb007a) (w 0xa608e8020804f 0x21dc41781830145 0x84001800d004e 0x6d2001c9a10052))))) (q (q (q (q (w 0xd640828cd7006a 0xc0e38af31b5e 0xbac0288029054e 0x151c1df8027003a) (w 0x32c4010800d133e 0x344cf8547077e 0x14404b40038042 0xc658899f0dc6)) (q (w 0x844cf8547077e 0x9d40634003801a 0xa6028835d0aa6 0x30ac19682c91071) (w 0x57201ac26701be 0x155c4ac84c5019e 0x8844078a330292 0xa6422481831356))) (q (q (w 0xaa41ae882f0642 0xa401a890b0ee6 0xbac2a589a10de6 0xbc00689690042) (w 0x215434c802710ee 0xa600e800305ee 0xa145c38e1b03b9 0xa0c60887b7105e)) (q (w 0xbc17580df1b2e 0x344b4802710ee 0x1442a9895909a2 0x7417b88550042) (w 0xa0c417403d8006 0xf4485833d03ba 0x1442a9895909a2 0x344b4802105d6)))) (q (q (q (w 0xbdc42a802710ee 0xf6014801d0006 0x8601e81a70041 0x134460881890e05) (w 0xb24010895908c6 0x25a44c9826701be 0x21dc017801d001a 0xe01e8003004e)) (q (w 0x242c4ca833d040d 0x192001c0290006 0x44a00ec21705ae 0x82430540218e6e) (w 0x43a014cf6b004f 0x271c2b281f71bd2 0x204440484c50e1e 0x26846158bc1030e))) (q (q (w 0x267c133800d12d2 0x21dc0018977004a 0x98c63081e6805f 0x2a201ec0c50e6e) (w 0x1a8c33e86d50cc2 0x2e1c0dd82b4807f 0xd8c112803f1006 0x394419087e9035a)) (q (w 0x15a42628c1d0852 0x37c133850d1436 0x54c017896910ee 0xbdc0148947001a) (w 0xc4bb8025133e 0x18f416340499216 0x1fa2025c6530912 0xd841b1803d044a))))))))) (q (q (q (q (q (q (q (w 0x100402581a2807b 0x100c0fb8fa107fa 0xc4bb856b0aca 0x1b42f083fa8097) (w 0xfc40187ff0e1a 0x6b401e848f06ee 0x20bc19087e90422 0x3db472889d3041a)) (q (w 0x14bc07184390852 0x13142708c1d09da 0x54c01780490096 0xbdc4c9892d128e) (w 0x37c4bb8025133e 0x242c001802910ee 0x30aa017c00d12d2 0x1ba412c403d91b6))) (q (q (w 0x260c01e89a1007f 0xa443b802f078a 0xbdc485800d12d2 0xc4bb8025133e) (w 0x340468968805f 0x25dc012899f0172 0x14cc09f403d8006 0x162024c6e902a2)) (q (w 0xe444c685cd0cc2 0x1a9c4fb8c2901e6 0x2a945c389c11002 0x260c34086830f42) (w 0x16ec0a289e305f6 0x118c17b8267125a 0x242c06f84dd0172 0x222025c00d12d2)))) (q (q (q (w 0x21dc025894700a2 0x256401e89a10092 0x944cf8855005e 0x15aa017c00312ee) (w 0x18ac028838d02a6 0xa406780430226 0xe2014c97709e2 0x9ea01ec02f1ed6)) (q (w 0x4a40a982a103ca 0xf4c44c80088087 0x127c2ca898d08be 0x2e1c5fa8b13056a) (w 0x148440888091016 0x268433f8c2b065a 0x118c012899f04ce 0x24c4485887701be))) (q (q (w 0x1440898c7b18c2 0xf44b489590086 0x25dc006802f0052 0x25dc01782270006) (w 0xbe04980298006 0x19fc0a2803910a9 0x21dc07780491342 0xa9c001897700a6)) (q (w 0x10400f89470052 0xbe0068969005e 0x190444787fb0355 0xf1427787d30dc2) (w 0xa4134802e807b 0x53c03c81748053 0x251c2e48028805f 0x13b422989b88087))))) (q (q (q (q (w 0x3e8447281c48093 0x31ea024c04901c6 0x304103402f805e 0x12e077810d0676) (w 0x2562029c4ef0a8d 0x16f40318983078a 0xc4bb80290236 0x33ec4cf40558086)) (q (w 0xc021815f00aa 0x267a02cc8551342 0x21dc01a805d804a 0xa4001897700b2) (w 0x16600689691342 0xd2403f82d719cd 0x25dc02180ef0ac6 0x16c6a0405f8006))) (q (q (w 0xcbc5ec88090e52 0x27bc05c84dd1512 0x744cf895905ee 0x46c4c9892d004a) (w 0xc4bb80430052 0x25a44d08521003b 0x17c43b805b801a 0x215441780591216)) (q (w 0x1f455d820680bf 0x186077833b021a 0x19600189770a62 0x19443b801d1341) (w 0x17c28680591216 0x81a00ec855105e 0x3bc19d87a9013a 0x16c43b80610a62)))) (q (q (q (w 0x14c4cf80551216 0x25dc0068855003a 0x7641789a10006 0xb5c0898e2b18f5) (w 0x3dac01740538456 0x10c02984e51ef2 0x25da017c00312ee 0x2632029c00300ba)) (q (w 0x260c1c285b105ca 0x10c02380290b7a 0x18ac152404798f6 0xb5c7b581eb0242) (w 0x10c014856f07aa 0x113c014838518c6 0x11c00189770086 0x21dc0178aaf18ba))) (q (q (w 0xa44858053006a 0x25dc00689691342 0x31ec243402f8006 0x10c00e802f1222) (w 0xc0128976803b 0x12041bb83d4808f 0x2e426e8bd9154a 0x260c1e2895908c6)) (q (w 0x11c4cf82f70b7a 0x25a4014811b10aa 0xc4bb8455001a 0x11e021801d009a) (w 0xbe023804b005d 0xbc43b803501fd 0x25a44d0802900a6 0x74021804d001a)))))) (q (q (q (q (q (w 0xc5418976803b 0x4c0a5402f803a 0x270c08b87290562 0x5b43aa875b0646) (w 0x118c05c84dd04a6 0x267c12c82f712b2 0x99c06f80250dd2 0x25a44c9892d1216)) (q (w 0x25dc014811b001a 0x5fc00e80430006 0x25dc01e85468027 0x12b410f81de806b) (w 0xcf4374836106ba 0xbc43b8013006a 0xc4bb800d105e 0x215400e80430052))) (q (q (w 0x22c01983cc801b 0xaec20684050482 0x12437489b901c6 0x1ec4017804d08aa) (w 0xef40018977001a 0x1392006c01d0086 0x4e3748a1b1ab6 0x3e8422784f51371)) (q (w 0x25dc021800d0026 0xe007801d0006 0x3605782810071 0x3e43c84931219) (w 0x1d2009c66901a5 0xdfc4c7401d8432 0x215c03888488053 0x173c7558972805f)))) (q (q (q (w 0xd6064890c8067 0x253a01ec5b30005 0xd24688404383aa 0x5bc4b0404796b6) (w 0x6447e4049930e 0x10449c404b92a2 0x3d44b240419276 0x96012893c809b)) (q (w 0x14e49d816f1295 0xa02ac07b12b9 0x9444b040598b72 0xc2dc892b0436) (w 0x1ec717800880b7 0x49c49d83c500a2 0x4c00c80ab085e 0x340a004c003039a))) (q (q (w 0x14418c80d50692 0x258c65e80f70cd6 0x171402d800912e2 0x148c02b40098006) (w 0x144023401982d2 0x16e449588ef12c2 0xefc01d40478006 0xc2e281271276)) (q (w 0xccc01c403b808e 0x2dec0318a5900af 0xb2c00c8939004a 0x3ec7218b6b127a) (w 0x24023803b02de 0x32a004c0030b8a 0x25f465e80510f22 0x16e4004897112c6))))) (q (q (q (q (w 0x21d401340098006 0x92200cc1d310c6 0x1440898737039e 0xc00c815f000a) (w 0x9644182448033 0x9a01dc92b0005 0x9401d40479dd2 0xec02c88708077)) (q (w 0xec42189368077 0xc00480710032 0x2400080fd1706 0xfc49540198006) (w 0xee02a80031246 0x156000800301fa 0x407e80190075 0x9a00cc0030012))) (q (q (w 0xefc00180050476 0x1d201dc0090032 0xdc2cf402d805a 0x19840984037839e) (w 0x41c0e780370056 0x2c42b440378e6e 0x19d472186610a5e 0x98c238848d09c2)) (q (w 0x54c01b83890226 0xec01680270476 0x3f424a83bf0ca6 0x15bc00180090002) (w 0x38bc10040378032 0x734009842f005a 0x1ec2b8826d0096 0x945bc40138006)))) (q (q (q (w 0x4c021884310d6 0x6401b807b12ba 0x2400080fd092a 0xfc65e40138006) (w 0x8ec43988431322 0xa40e98027120a 0x12540008013158e 0x19a000c0030012)) (q (w 0x254145401385ce 0x2c415640198512 0x18cc31e84250522 0xbc12f8bed151a) (w 0xa016c00312d6 0xc02980378b8a 0xefc2dc80488077 0x2dea01dc0030076))) (q (q (w 0xfe001803b00e2 0x10e38e873d017d 0xc16580e10031 0x36fc733401984ce) (w 0x543f289c1170e 0xb2c133828b0512 0xc70487ef0e1e 0xcc426a81d88093)) (q (w 0x8d402485171b36 0x1dec00c89dd066a 0xa2c67080150086 0x99c16583650512) (w 0x271c3f7870f170e 0xc0978e090fce 0x221c19a40158002 0x2e1c16580df13be))))))) (q (q (q (q (q (q (w 0x36fc0018e090fde 0x2e1c13382cb0a2e 0x38243f289c10fde 0x9a00cc0030002) (w 0xb2c00c8a2b01ae 0x38243f78b8704ce 0x1c400a82ef05ea 0x163423c803b0006)) (q (w 0x17144a1403f807e 0x28aa01fc003007e 0xb2c00cc01917ca 0x38243f78b8704ce) (w 0x154c42840438006 0x5417a82ef0086 0x1c423c8001025e 0x6200ac0510006))) (q (q (w 0x99c16582f305da 0x3d470487ef170e 0x3a3414540198006 0x542a988570032) (w 0x1fbc387803f00a2 0x99c01d80711c12 0x662c680030596 0x390a01dcb6b0005)) (q (w 0xc00c803b025a 0x9342dc80448077 0xec1de83bf00a2 0x111200cc0030032) (w 0x26ac024832105d6 0x1aec2a5866d025e 0x38243f289eb0a2a 0x6c017403b8006)))) (q (q (q (w 0x125435d854b0cda 0x423c803b001e 0xc1658071054e 0x50200dc58d0032) (w 0x4cc5d2819b0656 0x2e1c6df870f06ca 0xb2c4e082670fde 0x38243f289eb19f2)) (q (w 0xc2c680010a2a 0x28cc58f8831005f 0x428a8e090fda 0x8201fc0030b1a) (w 0xfc4a480511c56 0xb2c01d800f0036 0x400c8479054e 0x6e00180710b1a))) (q (q (w 0xc41f80170009 0x8400e892a8043 0x1aec2a5866d0de6 0x400c800300e2) (w 0x2daa00ec01b0b1a 0x7457487f70132 0x400c85150006 0x1d9a00ec01b0b1a)) (q (w 0x1b1c4318e2b0e6e 0x9342a9883f13e2 0x741de83bf00a2 0x163400080190a2a) (w 0x7340f8401d8036 0x1c400d801d121a 0x1cc41a401b8006 0x15c436401d9092))))) (q (q (q (q (w 0x1bcc4e2801d002e 0x19b470487e513d6 0x1634000854b0006 0x1a6400d80190d76) (w 0xb2c2c6800103b6 0x7600c867f0006 0x21b443381210149 0x39e401888288043)) (q (w 0x564010815f0a36 0x25ac27e831502ba 0x1634000854b1276 0x28cc00e801b0032) (w 0x33c0018e090fda 0x860018a5900ae 0x6c01080130059 0x6c06e4021803a))) (q (q (w 0x193c5dd402d8006 0x28cc01b894900de 0x4e40018e090fda 0x11b411980730e6e) (w 0x642c68001005a 0x258200cc021003a 0x641df80130b72 0x2daa00cc01b0006)) (q (w 0xc016823304ae 0x93447f401d8032 0x741df801300a2 0x21ea009c01b0032) (w 0x365c5ab8859001a 0x1ec4ae896d1a2a 0x1f9c51382670596 0xc70487e51382)))) (q (q (q (w 0x36009858d0002 0xea00cc8670071 0x1ec2c68001014e 0x1a6400182cb0026) (w 0x9fc00b886c8037 0x2714379801b002f 0xb2c03d866d0d32 0x38243f289eb04ce)) (q (w 0x4c2c680010a96 0x10200dc00d0006 0xc009801b0b8a 0x134405d80a08037) (w 0xec00880e116ae 0x1f9c51380330a2a 0x40c092869913d6 0x38243f282cb0cfe))) (q (q (w 0xc2c680010a96 0x27143798017001a 0xb2c03d866d0d32 0x38243f289eb04ce) (w 0xc009854b001a 0xa1a00bc58d0002 0x2bc072802f1d3e 0x4419580d70212)) (q (w 0x99c1658515174a 0x28cc3f7870f0fca 0x1440068e090fda 0x227400d858d0002) (w 0xc00b804d0026 0x66c0e7802a8023 0x2bc060828d06ea 0x1c3c13382cb0212)))))) (q (q (q (q (q (w 0xc0288e090fde 0x4400c401d8036 0x66c02782868033 0x2e4269828d16aa) (w 0x1fbc38782670596 0xc70487ed1466 0x227400d858d0002 0x4c008894d002e)) (q (w 0x6406b843a8023 0x22740088b17003a 0x2e1c4f5800d002e 0x470487ef0fca) (w 0xc16580130b1a 0x1441d38d26801b 0x34003c00701f6 0xc009858d0002))) (q (q (w 0x4613586a2801b 0x14400bc09f0499 0x4c03d890f1c86 0x176200cc00d0006) (w 0x26451988fb027a 0x3433787e50fda 0x400c85150006 0x1200dc0130b1a)) (q (w 0xc47e81cd0e26 0x1600c800d0026 0x134451389c70021 0xc840f788fa8023) (w 0x175c4d580d70782 0x1ebc3e28809135e 0x19fc00d84d10022 0x1454009800d113a)))) (q (q (q (w 0x16340008019028e 0x16002801f000a 0xc009807b002d 0x8c4d7401780a2) (w 0x1f9451389c116ae 0xc33781610fce 0x30f200dc51506ca 0x4f4008c01b0022)) (q (w 0x51c483889d0cfe 0x1400b87d111fa 0x34009858d0002 0x5c06e40058032) (w 0x34001800511fe 0x16340008013000e 0xc65e80058006 0x1400a898e800f))) (q (q (w 0x2132006c00300e2 0x4e001812f0b4e 0x5600383bf00a9 0x3400a80130319) (w 0xc00280710aa6 0x8140038051077e 0x340028dbc801b 0xa009c1d30006)) (q (w 0x4c0e983bf1992 0x36f2006c005001a 0x4e00280030076 0xc421803d10d1) (w 0x542d988fa802b 0x4c00080270476 0xc038800d08f2 0xb2c023800e8027))))) (q (q (q (q (w 0x1c40068013006a 0x1410d400d8006 0x34007c3bf0006 0x16cc49d400d83a6) (w 0xc006800512c6 0xefc2d389608027 0x144b180030026 0x163c3f2400d801a)) (q (w 0x562d689908027 0xc002800d023e 0x2aac13e8194802f 0x38240b2860f1de6) (w 0x254c63981fb0596 0xef40068005120a 0xc34c8017000e 0x382423180128033))) (q (q (w 0x145400186990076 0x2d5c142866e8027 0x1fdc3d087e50d46 0x23f409e84630b1e) (w 0xc28a80190026 0x5c33f8699001a 0x210c012886a8027 0x4c093826d01fa)) (q (w 0x5c003800d0006 0x4e2d68028800f 0x1e0028003000e 0x254c0fd8011028d) (w 0x3400289890002 0x19fc34c8007054e 0x16b40014001802e 0x140098001000f)))) (q (q (q (w 0x1400182650006 0x254a006c0570003 0x1c427800f0326 0xc16580050a36) (w 0x14464884b7001a 0x32f40018001000a 0x1400a80050006 0x36001800102de)) (q (w 0x424a80070011 0x269c0014007801a 0x19c2003c005000e 0x19c4000400980a2) (w 0x7840f9400d800e 0x240068a2304c6 0x60008007000a 0x2c00085c70005))) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h52 h56 h58 h59 h64 h66 h76 h80 h92 h96 h108 h120
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3878,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1062 85),(R u101 Z1934 101),Z2850⟩,⟨⟨(R Z352 u69 69),Z3983,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1294,(R Z2142 u58 58),(R u57 Z3111 57)⟩,⟨⟨Z557,Z4056,Z557,Z557⟩,(R u96 Z1529 96),Z2376,Z3325⟩,⟨⟨Z781,Z4143,Z781,Z781⟩,Z1735,(R Z2588 u116 116),Z3620⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3904,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1105 85),(R u37 Z1974 37),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z441 65),Z4001,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1338 u92 92),Z2214,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z645,Z4087,Z645,Z645⟩,Z1553,Z2401,Z3427⟩,⟨⟨Z898,Z4166,Z898,Z898⟩,Z1796,(R Z2645 u116 116),Z3707⟩⟩,⟨⟨⟨Z173,Z3947,Z173,Z173⟩,(R u85 Z1158 85),(R u56 Z2025 56),(R u121 Z2944 121)⟩,⟨⟨(R u76 Z486 76),Z4020,(R u76 Z486 76),(R u76 Z486 76)⟩,(R Z1390 u92 92),(R u101 Z2322 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z683,Z4107,Z683,Z683⟩,(R u96 Z1588 96),Z2428,Z3505⟩,⟨Z956,(R u52 Z1824 52),(R u52 Z2662 52),Z3756⟩⟩,⟨⟨⟨Z289,Z3964,Z289,Z289⟩,(R u96 Z1225 96),Z2064,(R u121 Z3036 121)⟩,⟨⟨Z532,Z4038,Z532,Z532⟩,(R u85 Z1487 85),Z2356,Z3293⟩,⟨⟨Z727,Z4125,Z727,Z727⟩,(R u96 (R (R Z1657 u80 80) u92 92) 96),(R Z2482 u108 108),Z3574⟩,⟨(R u52 Z993 52),(R u101 Z1892 101),(R u56 Z2767 56),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1068 85),(R u101 Z1938 101),(R Z2855 u120 120)⟩,⟨⟨(R Z400 u80 80),Z3989,(R Z400 u80 80),(R Z400 u80 80)⟩,(R Z1310 u58 58),(R Z2164 u108 108),Z3129⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z4060,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,Z1536,Z2380,Z3331⟩,⟨⟨Z830,Z4148,Z830,Z830⟩,Z1755,Z2592,Z3641⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3908,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1109 85),(R u101 Z1987 101),(R u121 Z2932 121)⟩,⟨⟨(R u65 Z449 65),Z4005,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1347,(R Z2220 u108 108),Z3198⟩,⟨⟨Z656,Z4092,Z656,Z656⟩,Z1570,Z2413,Z3456⟩,⟨Z922,Z1800,(R u52 Z2650 52),Z3713⟩⟩,⟨⟨⟨Z177,Z3951,Z177,Z177⟩,(R u85 Z1168 85),(R u56 Z2031 56),(R u121 Z2975 121)⟩,⟨⟨Z492,Z4024,Z492,Z492⟩,Z1396,Z2332,Z3242⟩,⟨⟨Z694,Z4112,Z694,Z694⟩,Z1596,Z2434,Z3519⟩,⟨Z969,Z1857,(R u56 (R u52 Z2666 52) 56),Z3763⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3969,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u57 Z1242 57),(R u57 Z2076 57),(R u121 Z3040 121)⟩,⟨⟨(R u76 Z541 76),Z4042,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1496,Z2362,(R u96 Z3300 96)⟩,⟨⟨Z747,Z4130,Z747,Z747⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2486 u80 80) u108 108),Z3579⟩,⟨Z1021,(R u101 Z1898 101),Z2797,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1076,Z1957,(R u56 (R u52 Z2865 52) 56)⟩,⟨⟨(R Z405 u80 80),Z3993,(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z1314 u58 58),Z2168,(R u121 Z3143 121)⟩,⟨⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),Z4079,(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108)⟩,(R u96 Z1540 96),Z2385,Z3341⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4153,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1765,(R u52 Z2600 52),Z3658⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3916,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1128,(R u101 Z1997 101),(R u121 Z2936 121)⟩,⟨⟨Z465,Z4011,Z465,Z465⟩,(R Z1365 u59 59),(R u37 Z2284 37),Z3206⟩,⟨⟨(R Z666 u69 69),Z4099,(R Z666 u69 69),(R Z666 u69 69)⟩,(R Z1577 u32 32),Z2417,Z3471⟩,⟨(R Z932 u66 66),Z1810,(R u56 (R u52 Z2654 52) 56),Z3719⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3955,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1180,Z2050,(R u121 Z2979 121)⟩,⟨⟨(R u76 Z501 76),Z4028,(R u76 Z501 76),(R u76 Z501 76)⟩,(R (R Z1420 u12 12) u32 32),Z2341,Z3252⟩,⟨⟨Z706,Z4116,Z706,Z706⟩,(R u96 Z1634 96),(R (R Z2456 u44 44) u64 64),Z3525⟩,⟨Z979,(R (R Z1868 u108 108) u116 116),(R u37 (R u21 Z2719 21) 37),Z3774⟩⟩,⟨⟨⟨Z332,Z3973,Z332,Z332⟩,(R u121 Z1265 121),(R u121 Z2100 121),(R (R Z3099 u108 108) u116 116)⟩,⟨⟨(R u76 Z545 76),Z4047,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1510,Z2368,(R u96 Z3309 96)⟩,⟨⟨Z769,Z4134,Z769,Z769⟩,(R u101 (R u65 Z1698 65) 101),Z2541,Z3591⟩,⟨(R (R Z1039 u92 92) u116 116),(R u37 Z1906 37),(R Z2803 u120 120),Z3865⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3899,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1085 21),(R u37 Z1961 37),(R u57 Z2923 57)⟩,⟨⟨Z429,Z3997,Z429,Z429⟩,Z1332,(R (R Z2193 u44 44) u59 59),Z3158⟩,⟨⟨Z621,Z4083,Z621,Z621⟩,Z1544,Z2390,Z3408⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4159,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1782,(R Z2641 u116 116),Z3668⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3942,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1142 21),Z2011,(R u121 Z2940 121)⟩,⟨⟨Z478,Z4015,Z478,Z478⟩,Z1385,(R u101 Z2310 101),Z3210⟩,⟨⟨Z671,Z4103,Z671,Z671⟩,(R u96 Z1584 96),Z2424,Z3495⟩,⟨Z941,Z1815,(R u56 (R u52 Z2658 52) 56),Z3735⟩⟩,⟨⟨⟨Z261,Z3960,Z261,Z261⟩,(R u96 Z1216 96),(R Z2060 u120 120),(R u121 Z3026 121)⟩,⟨⟨Z524,Z4033,Z524,Z524⟩,Z1470,Z2345,Z3260⟩,⟨⟨(R Z720 u80 80),Z4121,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u96 (R (R Z1653 u80 80) u92 92) 96),(R (R Z2460 u44 44) u64 64),Z3566⟩,⟨Z983,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2745 85) 101),Z3829⟩⟩,⟨⟨⟨Z344,Z3979,Z344,Z344⟩,(R u121 Z1277 121),Z2117,(R (R (R Z3103 u92 92) u108 108) u116 116)⟩,⟨⟨Z551,Z4052,Z551,Z551⟩,Z1520,Z2372,Z3319⟩,⟨⟨(R Z774 u80 80),Z4139,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1723,Z2560,Z3608⟩,⟨(R u21 Z1053 21),(R u37 Z1913 37),(R u56 Z2815 56),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3879,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1064 85),(R u101 Z1935 101),Z2851⟩,⟨⟨Z353,Z3984,Z353,Z353⟩,Z1299,(R (R Z2143 u44 44) u58 58),(R u57 Z3112 57)⟩,⟨⟨Z558,Z4057,Z558,Z558⟩,(R u96 Z1530 96),Z2377,Z3327⟩,⟨⟨Z786,Z4145,Z786,Z786⟩,Z1749,(R Z2589 u116 116),Z3632⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3905,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1106 85),Z1983,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z443 65),Z4002,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1339,(R Z2217 u108 108),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z647,Z4088,Z647,Z647⟩,Z1565,Z2409,Z3430⟩,⟨⟨Z903,Z4167,Z903,Z903⟩,Z1797,Z2646,Z3708⟩⟩,⟨⟨⟨Z174,Z3948,Z174,Z174⟩,(R u85 Z1159 85),(R u56 Z2028 56),(R u121 Z2945 121)⟩,⟨⟨(R u76 Z488 76),Z4021,(R u76 Z488 76),(R u76 Z488 76)⟩,(R Z1391 u92 92),Z2325,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z687,Z4108,Z687,Z687⟩,(R u96 Z1589 96),Z2429,Z3506⟩,⟨Z959,(R u52 Z1830 52),(R u52 Z2663 52),Z3758⟩⟩,⟨⟨⟨Z293,Z3965,Z293,Z293⟩,(R Z1231 u120 120),(R u57 Z2067 57),(R u121 Z3037 121)⟩,⟨⟨(R Z533 u12 12),Z4039,(R Z533 u12 12),(R Z533 u12 12)⟩,(R u85 Z1488 85),Z2358,(R u96 Z3294 96)⟩,⟨⟨Z730,Z4126,Z730,Z730⟩,(R u96 (R (R Z1658 u80 80) u92 92) 96),(R (R Z2483 u80 80) u108 108),Z3575⟩,⟨Z1010,(R u101 Z1894 101),(R u56 Z2768 56),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3883,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1069 85),(R u101 Z1939 101),(R Z2856 u120 120)⟩,⟨⟨(R Z401 u80 80),Z3990,(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1311 u58 58),(R Z2165 u108 108),(R u121 Z3132 121)⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z4062,(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,(R u96 Z1537 96),Z2381,Z3333⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4149,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R Z1760 u66 66),(R Z2593 u116 116),Z3645⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3910,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1110 85),(R u101 Z1988 101),(R u121 Z2933 121)⟩,⟨⟨(R u65 Z450 65),Z4006,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1353,(R Z2221 u108 108),Z3199⟩,⟨⟨Z657,Z4094,Z657,Z657⟩,Z1571,Z2414,Z3458⟩,⟨Z924,Z1801,(R u52 Z2651 52),Z3715⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3952,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1169 85),Z2042,(R u121 Z2976 121)⟩,⟨⟨Z495,Z4025,Z495,Z495⟩,Z1398,Z2333,Z3245⟩,⟨⟨Z697,Z4113,Z697,Z697⟩,Z1597,Z2435,Z3521⟩,⟨Z970,(R (R Z1865 u108 108) u116 116),(R u52 Z2667 52),Z3764⟩⟩,⟨⟨⟨Z308,Z3970,Z308,Z308⟩,(R u57 Z1245 57),(R u57 Z2080 57),(R u121 Z3041 121)⟩,⟨⟨(R u76 Z542 76),Z4043,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1500,Z2365,Z3302⟩,⟨⟨Z749,Z4131,Z749,Z749⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2487 u80 80) u108 108),Z3583⟩,⟨Z1027,(R u101 Z1901 101),Z2798,Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3896,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R u21 Z1081 21),Z1958,(R u56 (R u52 Z2866 52) 56)⟩,⟨⟨Z406,Z3994,Z406,Z406⟩,Z1319,(R Z2169 u108 108),(R u121 Z3144 121)⟩,⟨⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),Z4080,(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108)⟩,(R u96 Z1541 96),Z2387,Z3392⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4156,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1770,(R u52 Z2604 52),Z3661⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3917,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1129,(R u101 Z1998 101),(R u121 Z2937 121)⟩,⟨⟨Z469,Z4012,Z469,Z469⟩,(R Z1366 u59 59),Z2299,Z3207⟩,⟨⟨(R Z668 u69 69),Z4100,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u96 Z1580 96),Z2418,Z3488⟩,⟨(R Z933 u66 66),Z1811,(R u52 Z2655 52),Z3721⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3956,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1182,Z2052,(R u121 Z2980 121)⟩,⟨⟨Z504,Z4029,Z504,Z504⟩,(R u21 Z1449 21),Z2342,Z3257⟩,⟨⟨Z715,Z4117,Z715,Z715⟩,(R u96 Z1636 96),(R Z2457 u44 44),Z3533⟩,⟨Z980,(R (R Z1869 u108 108) u116 116),(R u37 (R u21 Z2720 21) 37),Z3778⟩⟩,⟨⟨⟨Z334,Z3974,Z334,Z334⟩,(R u121 Z1268 121),(R u121 Z2102 121),(R (R Z3100 u92 92) u116 116)⟩,⟨⟨(R u76 Z546 76),Z4048,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1517,Z2369,(R Z3311 u120 120)⟩,⟨⟨(R Z771 u80 80),Z4135,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u101 (R u65 Z1703 65) 101),Z2547,Z3598⟩,⟨(R (R Z1040 u92 92) u116 116),(R u37 Z1908 37),Z2806,Z3866⟩⟩⟩,⟨⟨⟨⟨Z61,Z3900,Z61,Z61⟩,Z1102,(R u37 Z1969 37),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z434 65),Z3998,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1335 u92 92),(R (R Z2194 u44 44) u59 59),Z3167⟩,⟨⟨Z622,Z4084,Z622,Z622⟩,Z1545,Z2392,Z3412⟩,⟨⟨Z883,Z4160,Z883,Z883⟩,Z1783,(R Z2642 u116 116),Z3670⟩⟩,⟨⟨⟨Z139,Z3943,Z139,Z139⟩,(R u21 Z1144 21),Z2016,(R u121 Z2941 121)⟩,⟨⟨Z479,Z4016,Z479,Z479⟩,Z1387,(R u101 Z2311 101),Z3211⟩,⟨⟨Z677,Z4104,Z677,Z677⟩,(R u96 Z1585 96),Z2425,Z3500⟩,⟨Z944,Z1817,(R u56 (R u52 Z2659 52) 56),Z3737⟩⟩,⟨⟨⟨Z262,Z3961,Z262,Z262⟩,(R u96 Z1219 96),(R Z2061 u120 120),(R u121 Z3027 121)⟩,⟨⟨Z528,Z4034,Z528,Z528⟩,(R u85 Z1475 85),Z2346,Z3261⟩,⟨⟨(R Z721 u80 80),Z4122,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u96 (R Z1654 u92 92) 96),(R (R Z2461 u44 44) u64 64),Z3569⟩,⟨Z985,(R u101 Z1889 101),(R u101 (R u85 Z2746 85) 101),Z3830⟩⟩,⟨⟨⟨Z346,Z3980,Z346,Z346⟩,(R u121 Z1280 121),(R (R Z2138 u44 44) u58 58),(R (R (R Z3104 u92 92) u108 108) u116 116)⟩,⟨⟨Z554,Z4053,Z554,Z554⟩,(R Z1521 u32 32),Z2373,Z3321⟩,⟨⟨(R Z775 u80 80),Z4140,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1726,(R Z2566 u58 58),Z3609⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1931,Z2823,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1065 85),(R u101 Z1936 101),Z2852⟩,⟨⟨Z379,Z3985,Z379,Z379⟩,Z1300,Z2152,(R u57 Z3117 57)⟩,⟨⟨Z564,Z4058,Z564,Z564⟩,Z1532,Z2378,Z3328⟩,⟨⟨Z792,Z4146,Z792,Z792⟩,Z1750,(R Z2590 u116 116),Z3635⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3906,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1107 85),(R u101 Z1985 101),(R u121 Z2930 121)⟩,⟨⟨(R u65 Z446 65),Z4003,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1340 u92 92),(R Z2218 u108 108),(R Z3183 u58 58)⟩,⟨⟨Z648,Z4089,Z648,Z648⟩,Z1566,Z2411,Z3447⟩,⟨Z906,Z1798,(R u56 (R u52 Z2648 52) 56),Z3710⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3949,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1166 85),Z2029,(R u121 Z2973 121)⟩,⟨⟨(R u76 Z489 76),Z4022,(R u76 Z489 76),(R u76 Z489 76)⟩,(R Z1392 u92 92),Z2329,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z690,Z4109,Z690,Z690⟩,Z1592,Z2430,Z3508⟩,⟨Z967,(R Z1840 u44 44),(R u56 (R u52 Z2664 52) 56),Z3759⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3967,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1235,(R u57 Z2070 57),(R u121 Z3038 121)⟩,⟨⟨(R Z534 u12 12),Z4040,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u85 Z1490 85),Z2359,Z3296⟩,⟨⟨Z736,Z4127,Z736,Z736⟩,Z1659,(R (R Z2484 u80 80) u108 108),Z3577⟩,⟨Z1016,(R u101 Z1895 101),Z2770,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3884,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1073 85),(R u101 Z1940 101),(R u56 (R u52 Z2860 52) 56)⟩,⟨⟨(R Z403 u80 80),Z3991,(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1312 u58 58),(R Z2166 u108 108),(R u121 Z3137 121)⟩,⟨⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),Z4063,(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108)⟩,(R u96 Z1538 96),Z2382,Z3337⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4151,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R Z1761 u66 66),Z2594,Z3649⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3911,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1111 85),(R u101 Z1995 101),(R u121 Z2934 121)⟩,⟨⟨Z455,Z4007,Z455,Z455⟩,(R Z1363 u59 59),Z2222,Z3200⟩,⟨⟨Z660,Z4097,Z660,Z660⟩,Z1572,Z2415,Z3467⟩,⟨Z927,Z1808,(R u56 (R u52 Z2652 52) 56),Z3716⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3953,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u85 Z1170 85),Z2046,(R u121 Z2977 121)⟩,⟨⟨(R u76 Z497 76),Z4026,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1403,Z2335,Z3246⟩,⟨⟨Z703,Z4114,Z703,Z703⟩,Z1598,Z2437,Z3522⟩,⟨Z971,(R Z1866 u108 108),(R u37 (R u21 Z2710 21) 37),Z3769⟩⟩,⟨⟨⟨Z309,Z3971,Z309,Z309⟩,(R u57 Z1248 57),(R u121 Z2093 121),Z3052⟩,⟨⟨(R u76 Z543 76),Z4044,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1506,Z2366,(R u96 Z3303 96)⟩,⟨⟨Z750,Z4132,Z750,Z750⟩,(R u37 (R u1 Z1678 1) 37),Z2511,Z3586⟩,⟨(R Z1036 u92 92),(R u101 (R Z1904 u69 69) 101),Z2799,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3897,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1082 21),(R u37 Z1959 37),(R u56 (R u52 Z2871 52) 56)⟩,⟨⟨(R u1 Z408 1),Z3995,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1320,Z2170,(R u121 Z3150 121)⟩,⟨⟨Z618,Z4081,Z618,Z618⟩,(R u96 Z1542 96),Z2388,Z3399⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4157,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1773,Z2610,Z3663⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3940,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1140 21),(R u101 Z1999 101),(R u121 Z2938 121)⟩,⟨⟨Z476,Z4013,Z476,Z476⟩,(R Z1367 u59 59),(R u101 Z2304 101),Z3208⟩,⟨⟨(R Z669 u69 69),Z4101,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u96 Z1582 96),Z2420,Z3489⟩,⟨(R Z934 u66 66),Z1813,(R u52 Z2656 52),Z3722⟩⟩,⟨⟨⟨Z247,Z3958,Z247,Z247⟩,(R u56 Z1201 56),Z2055,(R u121 Z2981 121)⟩,⟨⟨(R Z510 u66 66),Z4031,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u21 Z1452 21),Z2343,Z3258⟩,⟨⟨(R Z718 u80 80),Z4118,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u96 Z1641 96),(R (R Z2458 u44 44) u64 64),Z3563⟩,⟨Z981,(R (R Z1870 u108 108) u116 116),(R u101 (R u85 Z2736 85) 101),Z3823⟩⟩,⟨⟨⟨Z335,Z3975,Z335,Z335⟩,(R u121 Z1271 121),(R u121 Z2106 121),(R (R Z3101 u92 92) u108 108)⟩,⟨⟨(R u76 Z547 76),Z4049,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1518,Z2370,Z3317⟩,⟨⟨(R Z772 u80 80),Z4136,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u101 (R u65 Z1704 65) 101),Z2551,Z3601⟩,⟨(R (R Z1041 u92 92) u116 116),(R u37 Z1910 37),(R u56 Z2811 56),Z3868⟩⟩⟩,⟨⟨⟨⟨Z88,Z3901,Z88,Z88⟩,(R u85 Z1103 85),(R u37 Z1970 37),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z437 65),Z3999,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1336 u92 92),(R (R Z2195 u44 44) u59 59),Z3178⟩,⟨⟨(R Z639 u5 5),Z4085,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1546,Z2394,Z3415⟩,⟨⟨Z894,Z4161,Z894,Z894⟩,Z1785,(R Z2643 u116 116),Z3675⟩⟩,⟨⟨⟨Z141,Z3944,Z141,Z141⟩,(R u85 Z1156 85),(R u56 Z2017 56),(R u121 Z2942 121)⟩,⟨⟨(R Z480 u12 12),Z4017,(R Z480 u12 12),(R Z480 u12 12)⟩,(R Z1388 u92 92),(R u101 Z2317 101),Z3227⟩,⟨⟨Z678,Z4105,Z678,Z678⟩,(R u96 Z1586 96),Z2426,Z3501⟩,⟨Z945,Z1818,(R u56 (R u52 Z2660 52) 56),Z3739⟩⟩,⟨⟨⟨Z287,Z3962,Z287,Z287⟩,Z1220,(R Z2062 u120 120),(R u121 Z3028 121)⟩,⟨⟨Z529,Z4036,Z529,Z529⟩,(R u85 Z1481 85),Z2348,Z3262⟩,⟨⟨(R Z723 u80 80),Z4123,(R Z723 u80 80),(R Z723 u80 80)⟩,(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2469,Z3570⟩,⟨Z988,(R u101 Z1890 101),Z2753,Z3833⟩⟩,⟨⟨⟨(R Z348 u69 69),Z3981,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1282,(R (R Z2140 u44 44) u58 58),Z3105⟩,⟨⟨Z555,Z4054,Z555,Z555⟩,(R Z1524 u32 32),Z2374,Z3322⟩,⟨⟨Z776,Z4141,Z776,Z776⟩,Z1727,Z2577,Z3610⟩,⟨(R u85 Z1060 85),(R u101 Z1932 101),Z2824,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3881,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1066 85),(R u101 Z1937 101),(R Z2853 u120 120)⟩,⟨⟨Z382,Z3986,Z382,Z382⟩,Z1302,Z2161,(R u57 Z3118 57)⟩,⟨⟨(R u76 Z593 76),Z4059,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1533,Z2379,Z3330⟩,⟨⟨(R (R Z798 u12 12) u32 32),Z4147,(R (R Z798 u12 12) u32 32),(R (R Z798 u12 12) u32 32)⟩,Z1752,(R Z2591 u116 116),Z3637⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3907,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1108 85),(R u101 Z1986 101),(R u121 Z2931 121)⟩,⟨⟨(R u65 Z447 65),Z4004,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1341,(R Z2219 u108 108),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z650,Z4090,Z650,Z650⟩,Z1569,Z2412,Z3449⟩,⟨Z920,Z1799,(R u52 Z2649 52),Z3712⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3950,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1167 85),(R u56 Z2030 56),(R u121 Z2974 121)⟩,⟨⟨Z491,Z4023,Z491,Z491⟩,Z1393,Z2330,Z3239⟩,⟨⟨Z693,Z4111,Z693,Z693⟩,Z1595,Z2432,Z3509⟩,⟨Z968,Z1851,(R u56 (R u52 Z2665 52) 56),Z3762⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3968,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u57 Z1239 57),(R u57 Z2074 57),(R u121 Z3039 121)⟩,⟨⟨(R u76 Z539 76),Z4041,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u85 Z1493 85),Z2361,(R u96 Z3297 96)⟩,⟨⟨Z746,Z4128,Z746,Z746⟩,(R u37 (R u1 Z1666 1) 37),(R Z2485 u80 80),Z3578⟩,⟨Z1018,(R u101 Z1896 101),Z2796,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1941 101),(R u56 Z2862 56)⟩,⟨⟨(R Z404 u80 80),Z3992,(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1313 u58 58),(R Z2167 u108 108),(R u121 Z3138 121)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4064,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,(R u96 Z1539 96),Z2383,Z3339⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4152,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R Z1763 u66 66),(R u52 Z2598 52),Z3651⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3915,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1112 85),(R u101 Z1996 101),(R u121 Z2935 121)⟩,⟨⟨Z459,Z4008,Z459,Z459⟩,(R Z1364 u59 59),(R u37 Z2278 37),Z3205⟩,⟨⟨(R Z665 u69 69),Z4098,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1573,Z2416,Z3470⟩,⟨(R Z930 u66 66),Z1809,(R u56 (R u52 Z2653 52) 56),Z3718⟩⟩,⟨⟨⟨Z186,Z3954,Z186,Z186⟩,(R u85 Z1171 85),Z2048,(R u121 Z2978 121)⟩,⟨⟨(R u76 Z498 76),Z4027,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1409,Z2340,Z3247⟩,⟨⟨Z704,Z4115,Z704,Z704⟩,Z1605,Z2444,Z3524⟩,⟨Z972,(R Z1867 u116 116),(R u37 (R u21 Z2716 21) 37),Z3773⟩⟩,⟨⟨⟨Z331,Z3972,Z331,Z331⟩,(R u57 Z1251 57),(R u121 Z2096 121),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u76 Z544 76),Z4045,(R u76 Z544 76),(R u76 Z544 76)⟩,Z1507,Z2367,(R u96 Z3306 96)⟩,⟨⟨Z765,Z4133,Z765,Z765⟩,(R u101 (R u65 Z1692 65) 101),(R u121 Z2516 121),Z3587⟩,⟨(R (R Z1037 u92 92) u116 116),Z1905,(R Z2802 u120 120),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3898,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1083 21),(R u37 Z1960 37),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u1 Z411 1),Z3996,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1331,(R (R Z2191 u44 44) u59 59),Z3155⟩,⟨⟨Z619,Z4082,Z619,Z619⟩,Z1543,Z2389,Z3401⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4158,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1774,Z2639,Z3665⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3941,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1141 21),(R u101 Z2000 101),(R u121 Z2939 121)⟩,⟨⟨Z477,Z4014,Z477,Z477⟩,Z1384,(R u101 Z2307 101),Z3209⟩,⟨⟨(R Z670 u69 69),Z4102,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u96 Z1583 96),Z2421,Z3491⟩,⟨Z936,Z1814,(R u52 Z2657 52),Z3724⟩⟩,⟨⟨⟨Z258,Z3959,Z258,Z258⟩,(R u96 Z1213 96),(R Z2058 u120 120),(R u121 Z2982 121)⟩,⟨⟨Z512,Z4032,Z512,Z512⟩,(R u21 Z1456 21),Z2344,Z3259⟩,⟨⟨(R Z719 u80 80),Z4119,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u96 Z1647 96),(R Z2459 u64 64),Z3564⟩,⟨Z982,(R u37 Z1873 37),(R u101 (R u85 Z2742 85) 101),Z3826⟩⟩,⟨⟨⟨Z343,Z3978,Z343,Z343⟩,(R u121 Z1274 121),Z2112,(R (R (R Z3102 u92 92) u108 108) u116 116)⟩,⟨⟨(R u76 Z548 76),Z4051,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1519,Z2371,Z3318⟩,⟨⟨(R Z773 u80 80),Z4138,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1712,(R u52 Z2553 52),Z3602⟩,⟨(R u21 Z1045 21),(R u37 Z1911 37),(R u56 Z2814 56),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3902,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1104 85),(R u37 Z1971 37),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z440 65),Z4000,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1337 u92 92),(R Z2196 u59 59),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z643 u5 5),Z4086,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1551,Z2399,Z3424⟩,⟨⟨Z897,Z4165,Z897,Z897⟩,Z1788,(R Z2644 u116 116),Z3680⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3945,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1157 85),(R u56 Z2019 56),(R u121 Z2943 121)⟩,⟨⟨(R Z481 u12 12),Z4018,(R Z481 u12 12),(R Z481 u12 12)⟩,(R Z1389 u92 92),(R u101 Z2320 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z681,Z4106,Z681,Z681⟩,(R u96 Z1587 96),Z2427,Z3503⟩,⟨Z954,(R u52 Z1821 52),(R u52 Z2661 52),Z3742⟩⟩,⟨⟨⟨Z288,Z3963,Z288,Z288⟩,(R u96 Z1222 96),(R Z2063 u120 120),(R u121 Z3029 121)⟩,⟨⟨Z531,Z4037,Z531,Z531⟩,(R u85 Z1482 85),Z2353,Z3263⟩,⟨⟨Z724,Z4124,Z724,Z724⟩,(R u96 (R Z1656 u80 80) 96),Z2475,Z3572⟩,⟨Z989,(R u101 Z1891 101),(R u56 Z2764 56),Z3835⟩⟩,⟨⟨⟨(R Z349 u69 69),Z3982,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1288,(R (R Z2141 u44 44) u58 58),(R u57 Z3106 57)⟩,⟨⟨Z556,Z4055,Z556,Z556⟩,(R u96 Z1527 96),Z2375,Z3323⟩,⟨⟨Z779,Z4142,Z779,Z779⟩,Z1729,Z2586,Z3613⟩,⟨(R u85 Z1061 85),(R u101 Z1933 101),Z2849,Z3877⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
