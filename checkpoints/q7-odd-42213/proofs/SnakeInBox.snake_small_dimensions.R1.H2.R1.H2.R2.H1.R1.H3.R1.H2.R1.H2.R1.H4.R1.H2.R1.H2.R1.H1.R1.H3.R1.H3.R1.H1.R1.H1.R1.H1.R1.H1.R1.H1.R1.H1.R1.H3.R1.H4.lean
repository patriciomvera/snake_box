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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16644923512) (lf 286739) (lf 286739)) (lf 1107986125593821334) (lf 9298167940976811344076) (lf 3326241)) (node (lf 14295670933) (lf 140200551866527) (lf 7449927751) (lf 3318163)) (node (lf 53328528793617) (lf 1925339) (lf 1007715) (lf 125354795368476)) (node (lf 12684992653) (lf 1744981) (lf 1711436586065690716) (lf 123157516910646))) (node (node (lf 1187977) (lf 16845856923) (lf 69825364418591) (lf 3506485)) (node (lf 10067542152) (lf 565315) (lf 8121016393) (lf 3391859)) (node (lf 15369314469) (lf 1695823) (lf 2056403) (lf 136350046027806)) (node (lf 16040452239) (lf 1540278906820018198) (lf 69826438225983) (lf 16912449603))) (node (node (lf 11611119757) (lf 139100906021045) (lf 140202699579551) (lf 3350935)) (node (lf 119859250970779) (lf 15369674949) (lf 1007723) (lf 3506557)) (node (lf 126456052383911) (lf 16040845519) (lf 17114800375) (lf 16912449571)) (node (lf 12282405043) (lf 14967070875) (lf 17249067233) (lf 14227955796))) (node (node (lf 82814444134824463330082835) (lf 34638307647519) (lf 140752589668560) (lf 3375445)) (node (lf 34636831121435) (lf 4899528773) (lf 8523735143) (lf 116557896908816)) (node (lf 1532077) (lf 123709085524113) (lf 17181909238) (lf 100067638165556)) (node (lf 1098977826827436180) (lf 123709890978005) (lf 3449251) (lf 15772418144)))) (node (node (node (node (lf 1351817) (lf 139654620758136) (lf 1351817) (lf 1351817)) (lf 66524279136297) (lf 9298154428528259072156) (lf 3227943)) (node (lf 47832446984211) (lf 140200551768223) (lf 1108016365720846534) (lf 3490145)) (node (lf 319523) (lf 7315497029) (lf 679987) (lf 139648446742556)) (node (lf 4228243495) (lf 12544200348022960848916) (lf 1711436585126035516) (lf 15772074038))) (node (node (lf 1646729) (lf 68723570860085) (lf 123710025195679) (lf 3424567)) (node (lf 1228936) (lf 1613893) (lf 827465) (lf 3408249)) (node (lf 1368103) (lf 6375989319) (lf 1728691) (lf 12080021539)) (node (lf 11879702697) (lf 122609976533143) (lf 1720444884026638398) (lf 123158724870216))) (node (node (lf 113810124972175) (lf 16980091061) (lf 9371954918371161129118) (lf 3260741)) (node (lf 33537319477269) (lf 47833655336967) (lf 2056427) (lf 3408255)) (node (lf 97318121824421) (lf 5436465225) (lf 17114783975) (lf 11274838056)) (node (lf 33538661834773) (lf 1810525) (lf 17249018081) (lf 139652204838996))) (node (node (lf 46732801187861) (lf 11732696719070832476190) (lf 1876069) (lf 3490133)) (node (lf 86441664369572614550765582) (lf 936859236700815496) (lf 69826438291503) (lf 138548129792016)) (node (lf 128655344124076) (lf 1008921229322158224) (lf 8389615707) (lf 117659824472116)) (node (lf 34638441930803) (lf 121510733455517) (lf 3358995) (lf 126459138850916)))) (node (node (node (lf 1351829) (lf 4094124083) (lf 69825498701915) (lf 3457321)) (node (lf 47832446984199) (lf 17248542897) (lf 1108016365720617126) (lf 3309923)) (node (lf 29140078370853) (lf 15906513101) (lf 2007267) (lf 100066161770526)) (node (lf 12819243183) (lf 990909030104334484) (lf 9445872513900345131228) (lf 13422362691))) (node (node (lf 110512261177481) (lf 68723570810909) (lf 140202833862863) (lf 3227961)) (node (lf 32437673631771) (lf 11953940561512800755778) (lf 6778593321) (lf 3539321)) (node (lf 56628540137479) (lf 100949364644900102929432590) (lf 16712114389) (lf 14227767331)) (node (lf 11879686289) (lf 1108003719927611542) (lf 9445881521099734106302) (lf 15772221512))) (node (node (lf 1187857) (lf 103915996946589) (lf 12986944728738600452128) (lf 3342663)) (node (lf 85837127663781805736230924) (lf 118211393167559) (lf 8389500973) (lf 85771570872336)) (node (lf 96768366002340) (lf 53331750363153) (lf 16577781943) (lf 123156577386536)) (node (lf 11363446580124630417428) (lf 53332555767885) (lf 3195139) (lf 14362173526))) (node (node (lf 12147990677) (lf 12819292335) (lf 130307497435301) (lf 3424599)) (node (lf 855771350710796430) (lf 114362699776136) (lf 1144045712696983758) (lf 92369446043676)) (node (lf 7315234853) (lf 6107603027) (lf 114248139091603012690067514) (lf 15772057652)) (node (lf 11437260579666835947542) (lf 123709890928797) (lf 3277079) (lf 138553766936676)))) (node (node (node (lf 2617434119) (lf 12685107355) (lf 69825498701903) (lf 3326251)) (node (lf 14429708439) (lf 17181425852) (lf 6913040425) (lf 3408241)) (node (lf 11611218085) (lf 15906611405) (lf 2023651) (lf 117658348077086)) (node (lf 11745419407) (lf 1098999269653250196) (lf 9335178535360133824700) (lf 15301640259))) (node (node (lf 10537279629) (lf 12685107381) (lf 122610245099679) (lf 3244349)) (node (lf 120407194837147) (lf 125908377215173) (lf 8120770601) (lf 3375485)) (node (lf 127005875314855) (lf 14027448463) (lf 16980549813) (lf 15435874339)) (node (lf 3691421747) (lf 8255152219) (lf 9408965512754617893054) (lf 117661971955796))) (node (node (lf 936845489248256136) (lf 1564735) (lf 1585320401323032608) (lf 3244363)) (node (lf 990878240020267148) (lf 117661570236615) (lf 139104127393965) (lf 98965710602256)) (node (lf 368675) (lf 123709085573265) (lf 140754200477940) (lf 15771959336)) (node (lf 134702859460773) (lf 68725987057693) (lf 3293443) (lf 139652339056726))) (node (node (lf 14295670933) (lf 17114325167) (lf 1099004218327990436) (lf 3391835)) (node (lf 999903581552427150) (lf 1794253) (lf 7449976913) (lf 109961632350236)) (node (lf 15906250925) (lf 14430150867) (lf 17114816731) (lf 12214362166)) (node (lf 100617327796375) (lf 139103053717709) (lf 3522845) (lf 136354877866086))))) (node (node (node (node (node (lf 1161964990027153414) (lf 16912449643) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 1107989974220062870) (lf 8265136760400524181660) (lf 3178789)) (node (lf 1237015) (lf 105015642808479) (lf 7449927719) (lf 3375457)) (node (lf 53328528777233) (lf 128657491869900) (lf 1007699) (lf 126454307012636)) (node (lf 15906349229) (lf 1531274456545771588) (lf 1711436586065690684) (lf 125356540198966))) (node (node (lf 11342585993) (lf 9224227824150620029082) (lf 69825364353055) (lf 3522869)) (node (lf 10067542152) (lf 581699) (lf 8121016361) (lf 3506547)) (node (lf 125906229502117) (lf 5436465223) (lf 2056371) (lf 138549069316126)) (node (lf 8781505959783715618958) (lf 1540282755446259734) (lf 1720444884832075870) (lf 17046683715))) (node (node (lf 17043571204103) (lf 139100906021021) (lf 140202699514015) (lf 3547567)) (node (lf 1286173) (lf 1630279) (lf 1941739) (lf 3539325)) (node (lf 126456052433063) (lf 14966972559) (lf 16712130791) (lf 17046683683)) (node (lf 12550840499) (lf 14698569883) (lf 141304224751841) (lf 15772319828))) (node (node (lf 1220629) (lf 69823216672815) (lf 140752589652176) (lf 3391829)) (node (lf 34636831121431) (lf 5436416071) (lf 8523735119) (lf 117657408552976)) (node (lf 1532079) (lf 1008921229322191048) (lf 17181909236) (lf 12080144436)) (node (lf 9002857884217955877012) (lf 139103322218715) (lf 3514795) (lf 136354475212896)))) (node (node (node (node (lf 1613961) (lf 139654889193596) (lf 1613961) (lf 1613961)) (lf 66524279119913) (lf 9298167940976408625308) (lf 3260711)) (node (lf 30238650327047) (lf 9371806279240076607646) (lf 1108016365720846502) (lf 3514795)) (node (lf 417827) (lf 7315628109) (lf 1666398938913718322) (lf 10603487262)) (node (lf 7449468967) (lf 1531274456545656852) (lf 141304224653533) (lf 136351656640566))) (node (node (lf 13490266249) (lf 68723570860061) (lf 123710025162959) (lf 3473719)) (node (lf 1212552) (lf 46734412161093) (lf 827433) (lf 3424633)) (node (lf 30239724216359) (lf 7449731143) (lf 9224480056518695862450) (lf 12214255651)) (node (lf 11879702673) (lf 1108007568553951430) (lf 141304358887647) (lf 125357748158536))) (node (node (lf 113260302041231) (lf 12684992669) (lf 9371950412022486253726) (lf 3342661)) (node (lf 51131384602653) (lf 56630687948871) (lf 1941613) (lf 3441023)) (node (lf 97318121824393) (lf 6510223439) (lf 17114783959) (lf 109962437656616)) (node (lf 33538930286613) (lf 53332555817045) (lf 1157564759124410592) (lf 123159664394326))) (node (node (lf 1243022086335799314) (lf 12819325111) (lf 55531981545509) (lf 3539285)) (node (lf 87421577519247) (lf 936859236700815496) (lf 140203773452495) (lf 139647641436176)) (node (lf 1417261) (lf 1008921229187940496) (lf 8389615675) (lf 123157382692916)) (node (lf 34638441930775) (lf 139103053766813) (lf 3178773) (lf 15301697636)))) (node (node (node (lf 1613973) (lf 8254890043) (lf 53332690001999) (lf 3244331)) (node (lf 10256632915856606773254) (lf 17248526513) (lf 9076870067985174806694) (lf 3342691)) (node (lf 55528894308389) (lf 14027432077) (lf 2007251) (lf 10603749406)) (node (lf 11879702671) (lf 1098999269653364884) (lf 9445872513900345131196) (lf 14227767363))) (node (node (lf 13490266249) (lf 68723570745373) (lf 123710025097375) (lf 3309881)) (node (lf 50029859676187) (lf 117111747322053) (lf 991305) (lf 3162491)) (node (lf 88859811084653856798556166) (lf 14027448519) (lf 16712114357) (lf 14362001443)) (node (lf 11879653521) (lf 1108007568553853078) (lf 9445881521099733975230) (lf 136352864600136))) (node (node (lf 792713258540826760) (lf 139100905971885) (lf 1585320401457348640) (lf 3457353)) (node (lf 103914386186389) (lf 127007486189767) (lf 68726792429645) (lf 86871082516496)) (node (lf 92919873962120) (lf 6510223377) (lf 16577650871) (lf 125355600674856)) (node (lf 11363464594523139899412) (lf 68725987057749) (lf 3227907) (lf 15772336214))) (node (node (lf 14295474325) (lf 12819292319) (lf 1099008066820260036) (lf 3473751)) (node (lf 999886538786652302) (lf 647245) (lf 1076488969238724782) (lf 98966515908636)) (node (lf 7315365933) (lf 5704933395) (lf 17114833147) (lf 136351522422836)) (node (lf 11437233557518980268054) (lf 139103322218701) (lf 3326231) (lf 139653278580836)))) (node (node (node (lf 4764917767) (lf 16845873339) (lf 69825498701855) (lf 3375413)) (node (lf 14429905047) (lf 140750240579760) (lf 991335) (lf 3457393)) (node (lf 125905692598437) (lf 14832738445) (lf 2023635) (lf 123155906297886)) (node (lf 16040452263) (lf 1761367) (lf 9445872510601273245884) (lf 15435874371))) (node (node (lf 11611021453) (lf 12685107357) (lf 140202699612319) (lf 3277117)) (node (lf 120409073885339) (lf 14295834821) (lf 893035) (lf 3391869)) (node (lf 127005875364007) (lf 14966972615) (lf 16443547861) (lf 876579)) (node (lf 3557187603) (lf 104576584825608357357961242) (lf 141304359002337) (lf 123159530176596))) (node (node (lf 936845489248239752) (lf 34638576148511) (lf 1153045214564942032) (lf 3293515)) (node (lf 990895282651873428) (lf 126457663258823) (lf 1067481769849749676) (lf 100065222246416)) (node (lf 483363) (lf 123709085556937) (lf 140754200477940) (lf 136350717116456)) (node (lf 846776247694688404) (lf 68725718556749) (lf 3326211) (lf 125359358771296))) (node (node (lf 12147990677) (lf 17114325151) (lf 9003074083391570215076) (lf 3440987)) (node (lf 8191210140077751713934) (lf 1925325) (lf 909393) (lf 116558702215196)) (node (lf 12684992677) (lf 14698586323) (lf 17114816699) (lf 109963377180726)) (node (lf 855784546461073558) (lf 121510330736797) (lf 3359007) (lf 138553901154406))))) (node (node (node (node (node (lf 1155209) (lf 17046683755) (lf 1155209) (lf 1155209)) (lf 31339772813353) (lf 9298167940976811344028) (lf 3227941)) (node (lf 30238650327059) (lf 140200551833775) (lf 6912794663) (lf 3408225)) (node (lf 1297054836638056464) (lf 7315529805) (lf 1007667) (lf 136349911810076)) (node (lf 15906218125) (lf 1531274456545771540) (lf 1711436586065559612) (lf 126456051843126))) (node (node (lf 13490069641) (lf 1548349) (lf 123710025195735) (lf 3359031)) (node (lf 1228948) (lf 680003) (lf 6912811049) (lf 3252619)) (node (lf 15369347237) (lf 6376005711) (lf 1859795) (lf 139648580960286)) (node (lf 1450033) (lf 12617996332616565440534) (lf 1720444884832075838) (lf 116561655005256))) (node (node (lf 25840603766799) (lf 12685058221) (lf 9371954918371161194702) (lf 3178821)) (node (lf 33537051025429) (lf 47834058006599) (lf 1958123) (lf 3359103)) (node (lf 1384489) (lf 16040714383) (lf 16712130775) (lf 98967321215016)) (node (lf 12550856883) (lf 16846119067) (lf 17249050873) (lf 136353669906516))) (node (node (lf 29139004465171) (lf 69823216672799) (lf 106993846205060452603936802) (lf 3424597)) (node (lf 34636696870935) (lf 12101424440460528091144) (lf 8523735087) (lf 126453501706256)) (node (lf 1925295) (lf 941365585509941392) (lf 2056315) (lf 109963242962996)) (node (lf 1098981675319459988) (lf 123709890977949) (lf 3547567) (lf 138553498501216)))) (node (node (node (lf 1220749) (lf 1405189058262892584) (lf 1826911) (lf 3309863)) (node (lf 47830836371463) (lf 12819341489) (lf 1071983720075411622) (lf 3539297)) (node (lf 811043) (lf 14027432133) (lf 2023669) (lf 92369580261406)) (node (lf 7449600047) (lf 121510330671253) (lf 141304224653501) (lf 138550679928886))) (node (node (lf 11342585993) (lf 33538661785629) (lf 140202833862871) (lf 3506487)) (node (lf 1269787) (lf 55531042054213) (lf 8121000009) (lf 3449251)) (node (lf 30239321546759) (lf 5302181903) (lf 16980582645) (lf 548899)) (node (lf 11879686313) (lf 999917328870719638) (lf 141304358887615) (lf 126457259802696))) (node (node (lf 113261375783055) (lf 16980091053) (lf 1843297) (lf 3227975)) (node (lf 51131384569877) (lf 56630687883271) (lf 8389501029) (lf 3506559)) (node (lf 97318121808009) (lf 6510223437) (lf 17114783927) (lf 116559507521576)) (node (lf 11363464596172608782372) (lf 68725987057755) (lf 3162371) (lf 125358687682646))) (node (node (lf 1243039678521843730) (lf 12819325087) (lf 7315693637) (lf 3359063)) (node (lf 105014032031895) (lf 110514207752328) (lf 140203773452463) (lf 86871887822876)) (node (lf 4094009381) (lf 1728595) (lf 8523833435) (lf 125356405981236)) (node (lf 34638307680279) (lf 123709890928845) (lf 3227925) (lf 15772450916)))) (node (node (node (lf 1613989) (lf 12819341499) (lf 69825498701911) (lf 3260715)) (node (lf 10256777031044682629126) (lf 12752224432) (lf 843877) (lf 3424613)) (node (lf 10773348923201055662114) (lf 14832738501) (lf 2007219) (lf 109961766567966)) (node (lf 16040468655) (lf 1098995421161226388) (lf 9445872513900345000124) (lf 14362001475))) (node (node (lf 24740957921293) (lf 11658617006051033448476) (lf 140202833862815) (lf 3326265)) (node (lf 10404224882845128286226) (lf 125907840344261) (lf 991273) (lf 3187075)) (node (lf 100617059377319) (lf 14966989007) (lf 16980549861) (lf 15033172003)) (node (lf 797232803100295312) (lf 9076798001593970114710) (lf 9445881521099197104318) (lf 138551887888456))) (node (node (lf 936828446616682632) (lf 139100905906333) (lf 12986944728738600452128) (lf 3162443)) (node (lf 121506572230797) (lf 127008023060679) (lf 139104127590605) (lf 9663963152)) (node (lf 96768366002312) (lf 123709085573321) (lf 2039929) (lf 126455112319016)) (node (lf 11363464596172608667668) (lf 53332555767837) (lf 3252619) (lf 136353804124246))) (node (node (lf 1482901) (lf 17114325175) (lf 1099008066820260004) (lf 3490135)) (node (lf 999903581552459926) (lf 12175328519692063703106) (lf 1144045712696787118) (lf 100066027552796)) (node (lf 11879686309) (lf 6107619411) (lf 16980599003) (lf 138550545711156)) (node (lf 11437260579666835849238) (lf 123709890863261) (lf 3293467) (lf 15435915366)))) (node (node (node (lf 4765048839) (lf 12819325083) (lf 69825364451415) (lf 3391797)) (node (lf 117659959279767) (lf 17181425840) (lf 843849) (lf 3482023)) (node (lf 12148088997) (lf 15906480269) (lf 2023603) (lf 125354929586206)) (node (lf 12819226767) (lf 1540282755446358086) (lf 2089087) (lf 1925187))) (node (node (lf 13758505101) (lf 16980091067) (lf 140202699579599) (lf 3211583)) (node (lf 119857371906203) (lf 15369576645) (lf 909419) (lf 3416479)) (node (lf 100067236446375) (lf 16040714439) (lf 16443547829) (lf 1925155)) (node (lf 3959873587) (lf 14967087323) (lf 17249067261) (lf 125358553464916))) (node (node (lf 1543675923) (lf 69823216705591) (lf 140752589668572) (lf 3342667)) (node (lf 990895282651824268) (lf 126458200178887) (lf 1135037413930401964) (lf 9664225296)) (node (lf 10994736881380318609442) (lf 114912724066449) (lf 140754200477940) (lf 138549740404776)) (node (lf 1098981675319574692) (lf 68725718556701) (lf 3350935) (lf 126458870415456))) (node (node (lf 14295474325) (lf 105015911309471) (lf 1099008066820014244) (lf 3490139)) (node (lf 18144022470673) (lf 1794255) (lf 893009) (lf 117658213859356)) (node (lf 11611185293) (lf 14698602707) (lf 16846119099) (lf 116560447045686)) (node (lf 1107989974220161190) (lf 139103053717661) (lf 3522847) (lf 139653412798566))))) (node (node (node (node (node (lf 1220745) (lf 138555109113976) (lf 1220745) (lf 1220745)) (lf 66524279136309) (lf 9298167940976811278492) (lf 3309861)) (node (lf 47830836371475) (lf 140200551833759) (lf 131407143297191) (lf 3440993)) (node (lf 303139) (lf 6241755205) (lf 811091) (lf 138548935098396)) (node (lf 1433647) (lf 1531270608053633044) (lf 14020088513050138345532) (lf 12214689846))) (node (node (lf 1384585) (lf 33539064504349) (lf 140202833862875) (lf 3408183)) (node (lf 10067542152) (lf 811075) (lf 991333) (lf 3375481)) (node (lf 15369412773) (lf 7449747535) (lf 1859763) (lf 11274616867)) (node (lf 3288670225) (lf 122609976631447) (lf 1720444884831944766) (lf 117661166649416))) (node (node (lf 96217938927759) (lf 12685058205) (lf 8265145767599913156766) (lf 3227973)) (node (lf 51131384569883) (lf 56630687899719) (lf 1925347) (lf 3383707)) (node (lf 89462576903014139050622984) (lf 1712209) (lf 16712130743) (lf 100066832859176)) (node (lf 1482805) (lf 9224371956933029675162) (lf 17249050849) (lf 138552693194836))) (node (node (lf 46732801122323) (lf 69823216607263) (lf 15504023779) (lf 3473749)) (node (lf 86441664369572614550798358) (lf 114362699792580) (lf 69826438291535) (lf 136349106503696)) (node (lf 1925307) (lf 1008921229322190992) (lf 8523849851) (lf 116560312827956)) (node (lf 1499191) (lf 139103053766869) (lf 3383707) (lf 139653010145376)))) (node (node (node (lf 1351821) (lf 4228358203) (lf 53332690034775) (lf 3424553)) (node (lf 47832447049751) (lf 17248542909) (lf 1108012517094375590) (lf 3228003)) (node (lf 1351717) (lf 14832771277) (lf 2056437) (lf 98966650126366)) (node (lf 11879702695) (lf 1098999269653364932) (lf 141304224522429) (lf 139650191573046))) (node (node (lf 13490069641) (lf 68723570810925) (lf 123710025162911) (lf 3522871)) (node (lf 17044376608787) (lf 55531042086981) (lf 8120999977) (lf 3506553)) (node (lf 56628540153895) (lf 7449731087) (lf 16712114405) (lf 13422362659)) (node (lf 97318390276241) (lf 1108007568553951382) (lf 9445881521099734106334) (lf 13422649416))) (node (node (lf 113261375897743) (lf 16980091037) (lf 1585320401457348688) (lf 3293511)) (node (lf 85837127663781805736280084) (lf 98531217785703672605851654) (lf 8389501005) (lf 3539327)) (node (lf 792726454291169416) (lf 6510223433) (lf 16577781975) (lf 117659019165736)) (node (lf 11363464596172608782356) (lf 68725718605909) (lf 3187075) (lf 126458199326806))) (node (node (lf 1286293) (lf 17114325179) (lf 13134568224772871192612) (lf 3408215)) (node (lf 122606218076311) (lf 114362699792520) (lf 131407143362735) (lf 10469269532)) (node (lf 3020201997) (lf 5839167571) (lf 8523833403) (lf 126455917625396)) (node (lf 11437260579666835947558) (lf 139103322218709) (lf 3211543) (lf 136354743648356)))) (node (node (node (lf 882795696851353736) (lf 12685107379) (lf 53332690001951) (lf 3309867)) (node (lf 12282224791) (lf 140750240579760) (lf 8121016421) (lf 3285391)) (node (lf 99517413531813) (lf 15906480325) (lf 2056439) (lf 116558836432926)) (node (lf 12819226791) (lf 9003002017000365523092) (lf 9445872513899808129212) (lf 15033172035))) (node (node (lf 42333143965709) (lf 11658900734477227884572) (lf 140202699612375) (lf 3178813)) (node (lf 102815008792731) (lf 13758963909) (lf 598057) (lf 3219847)) (node (lf 127005338443943) (lf 16040730831) (lf 16980549845) (lf 15301640227)) (node (lf 1466419) (lf 6376104027) (lf 9445881518900173848766) (lf 139651399532616))) (node (node (lf 936845489248256140) (lf 9298010295745849426076) (lf 1585320401457250336) (lf 3195211)) (node (lf 846763051944411276) (lf 127008023109831) (lf 139104127590573) (lf 92368640737296)) (node (lf 96768365985928) (lf 114912858284177) (lf 25233924152) (lf 11275165736)) (node (lf 103915996995749) (lf 68725987057741) (lf 3260675) (lf 138552827412566))) (node (node (lf 1745045) (lf 12819226783) (lf 1062975421309026468) (lf 3539287)) (node (lf 999903581552459918) (lf 1695949) (lf 909421) (lf 10469531676)) (node (lf 12685025453) (lf 5839151123) (lf 16980598971) (lf 139650057355316)) (node (lf 11437260579116744491030) (lf 139103322218653) (lf 3490077) (lf 15772467302)))) (node (node (node (lf 1122313) (lf 16845889723) (lf 69825364418639) (lf 3424565)) (node (lf 10134659209) (lf 17181409456) (lf 843817) (lf 3359091)) (node (lf 125906229469349) (lf 8707854109071898083468) (lf 2056419) (lf 126454441230366)) (node (lf 16040583343) (lf 1540282755446358038) (lf 69827243532351) (lf 16643981379))) (node (node (lf 95118293082253) (lf 103916399665309) (lf 122609976598687) (lf 3277119)) (node (lf 119859250954395) (lf 15369609413) (lf 876643) (lf 3441021)) (node (lf 126455515512999) (lf 13893165199) (lf 16443416757) (lf 16643981347)) (node (lf 3691405331) (lf 14832853147) (lf 17249067257) (lf 126458065109076))) (node (node (lf 1812111379) (lf 69823216705567) (lf 1153045214564942032) (lf 3359055)) (node (lf 1302559) (lf 1646665) (lf 1957999) (lf 109960827043856)) (node (lf 1433773) (lf 123709085556881) (lf 16712122612) (lf 139649252048936)) (node (lf 1098981675319574676) (lf 105181121531399715726917660) (lf 3416479) (lf 15033262176))) (node (node (lf 117110136348821) (lf 140200551866551) (lf 1892455) (lf 3178845)) (node (lf 53328528793629) (lf 1925327) (lf 1657385143260282928) (lf 123155772080156)) (node (lf 15906218149) (lf 119861130461395) (lf 2072701) (lf 117659958689846)) (node (lf 1107989974220161174) (lf 139103053652125) (lf 3211553) (lf 16643981419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e122b8c4c10ae1 0x1474101480d8936 0x1ab434341fb83f6 0x76c28a81e48407) (w 0x1a1e0e081fe83b7 0x1ec407c11d03b5 0x204e2b385a69023 0xdbc1cf481584ca)) (q (w 0x9bc13c8168902f 0x206628185a684df 0x165a40dc5c108c5 0x77a2cbc59b0a1e) (w 0x10f41d5459b848e 0x1b1c336481d8a96 0x20863638624903f 0x1aea411c41b1029))) (q (q (w 0x209e34288258d7a 0x134c1eb84530b02 0x11dc288847c9053 0x98c09581ee88ef) (w 0x180c309811502ba 0x17342e985cf0baa 0x684026447d8006 0x20ae293848a8c07)) (q (w 0x13842d2482d8a3a 0x146c29085ae905f 0x169c28281f09063 0x17842f186cb0c5a) (w 0xc0a419c6710cea 0xe7a41ac4330852 0x109c18148378a12 0x144c1c848398862)))) (q (q (q (w 0x14841c943918732 0x7c21ccc5370b22 0x20f6047883b8372 0x20fe29b85730b21) (w 0xeba420c36f0709 0x211604c88438a96 0x1ae4423c6c70d89 0x212e2c285a71093)) (q (w 0xe82426c5670842 0x20cc1cf484f811e 0x21461b7808f0842 0xeb61d6851b0765) (w 0xe521d9c42b05a2 0x1a5c30548538576 0x9b413b81688c17 0x15cc2de859490ab))) (q (q (w 0x216603c839290af 0x216e33686c70cc1 0x202e2df85c51015 0x158e2b1850d0ac1) (w 0x2176124853910ad 0x1b1442fc6c70d05 0xe1a431c45710c3 0x21961b7839d10b6)) (q (w 0x1a7e2f3869f0a15 0x187a433c5c108b9 0x9ec2d948698d5a 0x201c2de880890d7) (w 0x208430d486d9016 0x153414381fe90df 0x21c635e8662850f 0x217c33648738d0a))))) (q (q (q (q (w 0x21d610381d090bf 0x123a43bc85f0739 0x1a2c344487985aa 0x21f616a83b090f7) (w 0x199243fc52d0ab9 0x140c2d148818d5a 0x1142442c39d1107 0xe3a443c38b10e6)) (q (w 0x15cc2c948898566 0x216629f88589117 0x45c08f87ed02d1 0x223e24b87da911b) (w 0x1bea049c5ef0125 0x5a22f7c6f300f2 0xacc1c84891835a 0x21d60dc88748567))) (q (q (w 0x224e3a680790e89 0x2256299852d0ee9 0x225e3b080790ef9 0x17da44cc5470abd) (w 0x14dc3e245f78bc6 0x178c357489b8a5a 0x115a344c6890aae 0x1a0432d489d8d06)) (q (w 0x57417a889f8c2e 0x228e2a2855c9143 0x229629c852d0ee5 0x2212453c5470ab9) (w 0x1652196c32d065e 0x221629c832f8492 0x1862454c27b0539 0xe2230cc15d0bba)))) (q (q (q (w 0x1af435448ab9032 0x22be2ab88ad8c3a 0x15340ff48b190ea 0x22c610388b09167) (w 0x211245ac57702d1 0x218440a48458882 0x1cc3b348b788aa 0x77a2f7c5ef00e2)) (q (w 0xc3417748b98382 0x17742f948bb85da 0x22f60ba81688be7 0x165245fc6bd0c39) (w 0x1a2c31048c18a26 0x23160e888c38cd2 0x5a2463c87308b1 0x231c1c5427f84fe))) (q (q (w 0x232e34586689193 0x1aa2466c6ad0d55 0x155c1c388cf90e2 0x5a2469c36f11a3) (w 0x9b613b826d02f2 0x802217c42f0759 0x57246ac51b0a52 0x15042ae46178c2e)) (q (w 0x6b408b815691af 0x236e28785b291b3 0x2aa46ec819073d 0x93c14f48df80e2) (w 0x21a643486be91c3 0x1612471c6ad0d7d 0xf642c248e590d2 0xace1fd82b291cf)))))) (q (q (q (q (q (w 0x1684474c10308a9 0x6940d984ff0dc6 0xbc40ab86fd068e 0x7dc009801100de) (w 0x6e405480830156 0x4a401981390efe 0x23ae01780a88b43 0xe52476c5310abd)) (q (w 0x159c42548ef8582 0xf4c26687bc91e3 0xa52479c5850b06 0x29247ac197031e) (w 0x16fc3e448f780de 0x20c03180a691f3 0x23d611288f491f7 0xa447ec06f0155))) (q (q (w 0x240601480a891ff 0x3c419d83c10889 0xae423c444581f2 0xf6447281cc9207) (w 0x1ab433848e58462 0xe74483c6cb120b 0x242e2b985ae9213 0x18a636586ad0c51)) (q (w 0x572486c5a703de 0x174a487c25f04ce 0x244600186130d4a 0x11cc23c817f09b9) (w 0x5e40bf81569227 0x94c0b4491589ba 0x1ae42c042418482 0x21ec22b49178bce)))) (q (q (q (w 0x177c35d85849233 0x247641385849237 0x6e40e6491f88b2 0x248e35286589243) (w 0xe72492c1c103c1 0x8c0ab4927882a 0x24a60dc81ee8047 0x90e121825502d1)) (q (w 0x176a12ac8610b4d 0x71429545db8bba 0x1b3443d844e8bbb 0x24b6411841b1257) (w 0x113c2c084f90b45 0x178434186b90d96 0x179e33686710bce 0x1a2c33a492f873a))) (q (q (w 0x5a2316c62d0ceb 0x159c2c04931838a 0xf5403483849267 0x24de2b38584926b) (w 0x159c20d82651219 0x24ee41384589273 0x114a49ec26b0531 0x21cc229487790ee)) (q (w 0x25062668782927f 0x114a4a1c36f0739 0x217c2294945923a 0x25262bd8168928f) (w 0x2152316c62d03e5 0x252e14f829d0496 0x1dea4a6c35308ad 0xab43bf894f85aa))))) (q (q (q (q (w 0x25461c2838b06de 0x1afa4a9c5330ab5 0x140c1c249559102 0x178c35f86690b0a) (w 0x187e30f86210bc2 0xa4a8c9510f05 0xe122e9c5d50ba6 0x1afc28485e10cca)) (q (w 0x175630f8585039e 0x249a4abc52f08e5 0x25661b7838510b6 0x256e0cb818f052d) (w 0x16024aec0b701e9 0x24c40ff495f8612 0x7040ee49318276 0x80e101860e92c3))) (q (q (w 0x5a2307c5e50c5d 0x13343a94963826e 0x17962f2862292cb 0x25042f086bf0b01) (w 0x5722f0c9510cca 0x12a43b246239222 0x244630f81ce8ccb 0x1edc4a8c4a90fe5)) (q (w 0x5724b4c5bf12cf 0x25541c246138c26 0x14244b6c58112d7 0x4e43bd496f8a0a) (w 0x196417a49718e96 0x25ce11c81688cb3 0x25d638084a90df1 0x8fe128823f02d1)))) (q (q (q (w 0xe0c128c5030b09 0x198e2ef86630d76 0x194a34dc69d0d35 0xd4c36f46538d3a) (w 0xe406e4977869e 0x25ee26b847492f3 0xa4bec5050b4d 0xe122e6c5cf0b9a)) (q (w 0x1a7430845cf87aa 0x1a761ea84528c23 0x16c24bfc62d0741 0x16fc3af498184ea) (w 0x252626489489307 0xc0a4c2c2a90705 0x71411149878172 0x10544a389269313))) (q (q (w 0x26362b985b09317 0x1bd24c7c36f124d 0xf241c9499187aa 0xe8428481f29327) (w 0x265e1608478932b 0xe824ccc2651099 0x19b44ca499b8a12 0x178c36046258c4a)) (q (w 0x177c35d85808bc7 0x14540ff4995899a 0x20c20683ae933b 0x9640418444933f) (w 0x15a222c1ef03e6 0x14142c2403f807e 0x187435d89a1839e 0x217c22b45df8bbe))))))) (q (q (q (q (q (q (w 0x10543af461d8746 0x18844d049a38e9e 0x150c2af49a58d82 0x25624d4c895134f) (w 0x12a43f849ab87aa 0x157c296852f0f6a 0x26be0108054935b 0x26aa4d6c5431359)) (q (w 0x23fc38349ab80d2 0x19b43638661126a 0xdbc161880b131e 0x158c29687c70fae) (w 0x23b44d482d50abe 0x14b42af49a98a86 0x26a64d489ac9363 0x164029831306c5))) (q (q (w 0x2146132885086c7 0xdbc1ea88c71269 0x15862a18560918f 0x159c4b280330f6d) (w 0x72c15685850b12 0x1ae433083850706 0x26ce03180a4935b 0x263c3af803312cd)) (q (w 0x14bc4d686c70cda 0x26b6102836f07a6 0xe844dac0830151 0x13342c449b786de) (w 0x19841c281cb1373 0x26dc33686c70d72 0x26b61b783d3135a 0x26de11880691221)))) (q (q (q (w 0x25624ddc8f70e11 0x20c4db89bb1366 0x6e4161812912fe 0x23ca4bfc36f07a6) (w 0x19b40e586c70d72 0x1fcc2b3898f12b2 0x14bc161897f135a 0x1e9a4bfc3d30a62)) (q (w 0x1a1434c85a10952 0x160435d86bd0c4e 0xf4c102874f099a 0x26a42b3852f0f9a) (w 0x1d3c25887a68b43 0x1bc05580270052 0x1f342d089b70dfa 0x26a41e9897f0fb2))) (q (q (w 0xb622d0c1b90a5e 0xcfc054813d0066 0x189422280830332 0x1ae435e86c70c4e) (w 0x111616181290d76 0x4f4037814b0155 0x8c447a82950df6 0x96422288f3044a)) (q (w 0x4a449c890d0e2e 0x159c0dc852f089a 0x14c43dc87c9082a 0x19b41ec8916888b) (w 0x20c03783a30df6 0xb0c01380a90156 0x8143a684cd0f72 0x1ef42b38415088a))))) (q (q (q (q (w 0x26a42d087b90f92 0x1e92222c5310a5e 0x14c429787bd0952 0x2a400380a48b43) (w 0x259a34cc0990c4b 0x14bc4b448f58ace 0xb403786d0921b 0x40404180a9014a)) (q (w 0x114c0fb823112ca 0x1a0c31788f30b02 0x81436386430d72 0x99449c86c50d9e) (w 0x14bc094841b1046 0x1c52317c1b90a62 0x245e38e86c58952 0x23d41e9890d0c5e))) (q (q (w 0xb542d086990a5e 0x253a222c9a9088a 0x263c227877f069e 0x1aec35e866f0d0a) (w 0xb0c20d89410b02 0x263a2d0c56707a6 0x1aec3bf86bd0cde 0x250405285810132)) (q (w 0x14bc16185e100c6 0x159c298877d07a6 0x1df43c785a10e22 0x14c429789a9088a) (w 0x25c139899c888b 0x187c0e945a18a86 0x1c244b782310bc3 0x29447f84cd00c6)))) (q (q (q (w 0xf4c29787f3121a 0x1fcc08985310f92 0x23fc3db462f8a5e 0x24d41c18709055a) (w 0xe8c33686c70cc2 0x26c3ec836f082e 0x1d7c1e9862f0106 0xb0c3f987c90e4a)) (q (w 0xe8a317c5310a5e 0x23d620d85670bce 0x114c07f88ff0df9 0x1e9c35d86bd0d0a) (w 0x1f3426684a90b02 0x106c2b382c311ea 0x37235dc09b0106 0x89405588f5800a))) (q (q (w 0x19b436386b911e6 0x1bec3dc806f0746 0x1aec1e483d307b2 0x159c16180830136) (w 0x23dc37d46bb8836 0x24361e983d911e7 0x250611880ff1289 0xb5403189590df9)) (q (w 0x23cc47b8975014a 0x14bc161890d1282 0x1aec20d85670a62 0x1aee31785310a5e) (w 0x1ae4479c4cd0b01 0x10541d1866d0d8e 0x159c041809b0e32 0x25bc0e9490d87a6)))))) (q (q (q (q (q (w 0x8c403484cd0c3e 0xf4c38e88f70dda 0x1c34486871d0226 0x18bc35d87170e3a) (w 0x14c422281390b42 0x269c4d482c30a5e 0x159c2f3898e888b 0x150c47645a187a6)) (q (w 0x168620a85a08bcf 0x132317c039135d 0xcc055404d8332 0x2436281839c8d77) (w 0x157a222c5bf0889 0x19943b649418a66 0x19964a0855f0a5e 0x19924acc8ed0ecd))) (q (q (w 0x1996222854305aa 0x1ddc2b38415125d 0x1d9c1e9836f0b7e 0x11144d482c30ed2) (w 0x11162a188ed0cca 0x1112332c24512e5 0x2512222c5431282 0x10542b383d90206)) (q (w 0x24be3e486fb0dc2 0x73a222c4450ac1 0xcfc4c3456190de 0x20d641a80f901ea) (w 0x1612437c3dd136d 0x1a41ee884112aa 0x66402749678462 0x131c1bf852a92d3)))) (q (q (q (w 0x19921bfc4c90602 0x132614e82990356 0xa6414f81b104dd 0x148c0ba81dc8a57) (w 0x168a4b7c1790b26 0xf741c2497389c2 0x2c405988a092eb 0xbd444f890e8167)) (q (w 0x243e0bb81b4913f 0x25fe14e8299032a 0x14cc4c3c5c91145 0xdf421283aa933b) (w 0xa7c0ba81da9353 0x16142b38808935b 0x108440449b78b82 0x205c42d83849377))) (q (q (w 0x8ec1258168937b 0x270621a85b2937f 0xf744b5c96b0b09 0x444b049c38ace) (w 0x13d24e2c1c103be 0x13a445049c7867a 0x119c24544e789ce 0x272600481e089d3)) (q (w 0x20524e5c0750156 0x17242b149cd8842 0xa7c13889be939f 0xd6c23149d1853a) (w 0x161a4eac3f313a7 0x1a522c3c38912aa 0x63c09f46958d5a 0x19c41cf49d783fa))))) (q (q (q (q (w 0xf7442649d98d5a 0x11431149db8462 0x3a405880af0086 0x160a021c0fd01ce) (w 0x27643654045899a 0x137c16184928163 0x188e297855e81d3 0x63c14e49d98a86)) (q (w 0x914332885513bb 0xa7c0d8885493bf 0x11c0d149e18532 0x19944ef88550356) (w 0xa7a4efc9e1048a 0x238c35549e382f2 0x1a9a471c5850d57 0x9ac0b449e5903e))) (q (q (w 0x88e05b822293cf 0x7f2483c907102d 0x76a4f4c54d04ea 0x77a4f5c0070012) (w 0x2c1ca49ed80ea 0x27c625b87b293df 0x27d605589f38052 0x1fba4fbc49f0ff1)) (q (w 0xdbc3e749f98956 0x8243c449fb8f7e 0x64445e49fd9002 0x108448389cc917b) (w 0x70c45e4907811e 0x79614f81df03ca 0x237a4ffc0790729 0x280e1238a0193d6)))) (q (q (q (w 0x281601480750155 0x273c25b8a078f66 0x149c0ee4a09896a 0x283623a8a0b8a22) (w 0x283e288852703c1 0x27fa508c1950539 0x16c2509c53f06f2 0x2856137829d032a)) (q (w 0xa50bc31108c5 0xd405945db8bb6 0x2ce07e80cf01a2 0xa6250cc4b10fdd) (w 0x7f250dc22504b2 0x260250ec27113ba 0x1c824c0c50f0a1a 0xa1413f4a1f920e))) (q (q (w 0x28861ee858484ff 0x288e29e812703c1 0x3e2512c19b03f9 0x289e14181fb0332) (w 0x26ba514c18f03f5 0x20e4218803d12d2 0xf62a681fd0b66 0x26be29985c9114d)) (q (w 0x270a515c8550539 0xfbc1c949c386de 0x28be0ca8948945b 0x28c6126823d02d1) (w 0x25d2519c09b0c49 0x58c12b4a3580d2 0x216c51a416382be 0x27da51bc36f102e)))))))) (q (q (q (q (q (q (q (w 0x149c0fc81950916 0x7e61388a1d053a 0x28c43828a37100d 0x1dcc40081f9137e) (w 0x1c8421080831412 0xe120fcc4b5012e 0x10c2fd86c70cc2 0xf241fb870500d2)) (q (w 0x1cfc3cf87ff0b2e 0x2c4409404386de 0x5e43738043100e 0x9c40b4816b0362) (w 0xa7c14c825904d6 0x1dcc400842103f2 0x25c39080831412 0x2632021c36f096a))) (q (q (w 0x16c20fcca31032a 0x28740ca85fb8a46 0x20e251bc275053a 0x71401e85b306be) (w 0x28dc0b48949036a 0x9d414c829d02ee 0x20040a280431012 0x227a01ec4b5012e)) (q (w 0xf6c1e784d109c6 0x26dc2c188130b46 0x1b1c35686b90d96 0x1e7c3ff866d0ce2) (w 0x171c40385670e7e 0x20c1cf85c11012 0x1704404842106de 0x2102021c0970e42)))) (q (q (q (w 0x19b41e486c70cc2 0x2ac002881701ba 0x72c382806f0106 0x108402182250462) (w 0x171c2e088071012 0x1c845048773007a 0xa7201ec4b5012e 0x9d451b8299121e)) (q (w 0x1f1403b89f48087 0xa7201ec4b5007a 0x2a2336c2711452 0xf625a803d13e6) (w 0x27da338c36f1379 0xf625a803d0aa2 0x1dc356c9ef0155 0x7ea41cc51b0a1a))) (q (q (w 0x159c4b3489f84e6 0x259e51987d4921f 0x162201ec4b5007a 0xf22f1c6690bc6) (w 0x190c2fe403d939e 0x1dcc10487608bfb 0x82c102878a8cd3 0x273c334c669136f)) (q (w 0x191a01eca09007a 0x191e15882f51246 0xa1a491c4cd099e 0x164a143c1c1012e) (w 0x77c0f285230986 0x16da0f2c2490532 0x204a2dac5b50a2e 0xd1430145b78842))))) (q (q (q (q (w 0x13c626284f08c07 0x13d2279c4c509e5 0x130c26d44f5898a 0x137626184dc89b7) (w 0x23b2492c5331249 0x13144e349bd8a8a 0x166e038859a938f 0xac2099c1090265)) (q (w 0xa8c16742b18542 0x119625f8464859f 0x240a08ac1070229 0x14d44bd49038a76) (w 0x265e29d899692f7 0x25ba4f9c53f13fd 0x1544498425384a6 0x245626189149263))) (q (q (w 0x7e2196c41f0659 0x12ec49141f98526 0x139e25e84e69247 0xa23ec10708f9) (w 0x174400145d98bb2 0xe2eb80028ba3 0x572030c5e900c1 0x195417a415d8c2a)) (q (w 0x17a632b82f48baf 0xbd230ac65b05e9 0x197c19842f58cba 0x195633c83ba8663) (w 0xeea32bc67d0775 0x1a3c23243bb8cf6 0x197634984648cb7 0x142a232c69108c9)))) (q (q (q (w 0x1a8c285465f8d42 0x15c635985708a17 0xcc2030c6c700c1 0x1af432a43318d8e) (w 0x197e35e865e8cab 0x17e232bc68b0cad 0x1ad42eb45f98c86 0x15c635a85708baf)) (q (w 0x17a22e8c6b70ba1 0x1a942f645e98d6e 0x181635286048bdb 0x18c2304c6a50c11) (w 0x1a9432646318d4a 0x1936352865a8c87 0xa324c6970c91 0x1a5c0ae40038d2e))) (q (q (w 0x17d634085f482bb 0x1762327c6810c9d 0x1a0430a45d98d02 0x180632086008c2b) (w 0x197231ac6410c69 0x4342324641821a 0x1936086864c88cb 0x7ea129c53904a5)) (q (w 0xa340fc465b9262 0xa36150892283f3 0x197625c84af0f55 0x123a33cc8010605) (w 0x19f609c867b8aa2 0x1b3c340c60f03e1 0x1a3e0c185948d17 0xc5c290869189b6)))))) (q (q (q (q (q (w 0xe6429b83930722 0x81c41e439987de 0x9fc459469384ca 0xddc16485d28d2f) (w 0x782350c39f0746 0x1db2351c1c1023a 0x129c3f946a5894e 0x1ad625387828d67)) (q (w 0x1ade25384b30f55 0x1ef235ec4a70fe1 0x1a442c846c7894e 0x6ec05780608d23) (w 0x6e42b0883c80c3 0x6ee09c848a815f 0x15862da8177145d 0x28c40fc82790539))) (q (q (w 0x6ac0d889e683f3 0xa7213cc29f0532 0x28c40d5883d84e2 0x7e414c492384f2) (w 0x70c00881dc83f3 0xa64129819102d2 0x372498c1e5053e 0x22d24b7c1db001e)) (q (w 0x22d62cb859502f2 0x17562ea85051221 0x24c2488c5730b65 0x5a2498c2490a72) (w 0xbd24f3c1b10356 0xbd24fac34b069a 0x116422b83d10832 0x6fc0f849f593ea)))) (q (q (q (w 0x282613981fe93ff 0x27e2514c063070d 0x10442294a2f896a 0x152c4884a378796) (w 0x1e3c13d87109473 0x9cc13a87249477 0x10dc33c4a3b9476 0x28fe2bb8594947b)) (q (w 0x28e24faca3713e9 0x28de2de844104f6 0x28e6132841b0b51 0x2072520c3190b29) (w 0xfe44444a4385a2 0x291604183ae9113 0x16a523c12d03e5 0x2442012c039004a))) (q (q (w 0x97c2d34a498b7a 0x292e2b3804484bf 0x8d62eb86370469 0x83c134815d0c7d) (w 0x293626085808c6f 0x1612527c43f0759 0xe0a115c22b0ad6 0x2932528c2a50542)) (q (w 0x92445c4a4d8976 0x92444548b98a72 0x12f42d14a538a72 0xb542444a558982) (w 0x29661bc887c94af 0x101a343c5530d0d 0x15a52dc395062a 0x1f4c181405781aa))))) (q (q (q (q (w 0x297628f85b881ab 0x185a52fc5770b31 0xb541774a6184c6 0x29962b3894494c7) (w 0x299e20c84110c29 0x104620c84110cb1 0x29a63d184410e25 0x277c264819f0cc9)) (q (w 0x148c0f049df93c2 0x29ae1e9878c93c3 0x1f0c38b89df0dc1 0x29be16a83ac94db) (w 0x29c6168843f0755 0x123c244819b0279 0xbbc00582e694e7 0x114c439838485cf))) (q (q (w 0x29de0cf84f294eb 0x29e622988610b45 0x1e4a53dc5670b45 0x4d40fe4a7d94a2) (w 0x2a06265858894ff 0xb6a541c4370755 0xea416c4a85867a 0xbe42024a878676)) (q (w 0x105c38644058816 0x2a2603c81de8817 0x115a545c02f0e95 0x17142b14a8d86a2) (w 0x1182548c75d151f 0x2a562198a9386aa 0x13a2e1c5c310fd 0x15254bc343033a)))) (q (q (q (w 0x2ac54b8a99801a 0x2a5e1b0802f08c2 0x1d4a54dc5310729 0x273c3ad8a9d894e) (w 0x64412981b4953f 0x11d2550c249053e 0x135c0ba85930a3e 0x9ac5188169053e)) (q (w 0x1d14103874704e2 0x2a7c54b85351542 0x273c3ad87590b8e 0x276c03b874c952f) (w 0x26c014874f0156 0x1d7c47f86f10c4a 0x964103874704ea 0x9bc12289ac93b7))) (q (q (w 0x28143a249ad8b82 0x2a5c3ae89db153f 0x276e38689cf0eb6 0x171c0f2c53903c9) (w 0x2a8601480aa952f 0x275c009848705d9 0x15344f4809f0b62 0x19c234bc7590d2e)) (q (w 0x1d3c3a6842107ba 0x18c041809b00ee 0x7ec32d813e93af 0x85c34b875f13ae) (w 0x58c0bb81690436 0x15fc3ac8299053a 0x189210bc8ff0de2 0x85c2e0875f13ae))))))) (q (q (q (q (q (q (w 0x81c3a388ff0de2 0x273c3ad8a9f038e 0x85e55089db0e1a 0x1d543a9855109d1) (w 0x81c3a3849b094e 0x9240c781950e8a 0x171c14c829d1462 0x1d644ed82170eba)) (q (w 0x189210bc9cf0eb6 0x81c54f421b812e 0x1d6c10b821b0e8e 0x10341ce4217939e) (w 0x170e2a385c28d2f 0xa624ebc3ef0721 0x25c139866d1462 0x9d42a681f893b7))) (q (q (w 0x2a7e03b80a483f3 0x171c2b14aa38136 0x14042838586954b 0x141e04d80a48a03) (w 0x1d2c25989cf0eb5 0x12cc3a54217842e 0x2a9e00489968b0f 0x23b246bc5bf11ad)) (q (w 0x20a43a948399072 0x196429b853b0eba 0x140c1b68375072a 0xe8c350839f058a) (w 0xf242288683103e 0xe4420b83510202 0x2c386874b0dae 0x25c3a780290042)))) (q (q (q (w 0x1c9c10387471546 0x85c3a887570e92 0x1dc05280830156 0x114441c875a88a3) (w 0x1a86413845488a3 0x209e229885f073d 0xeba30ec3510c39 0xd443a548298136)) (q (w 0xf6411888f09547 0x8c428189449553 0x114c3428871146a 0xb841c14aab87a6) (w 0x28cc3a7836f073a 0x2aac37888ff0e96 0x1a143418871103e 0x7e2556c3d308a6))) (q (q (w 0x28cc4d18aaf8b7a 0x16f44c64ab18eb2 0x1bc447f85869567 0x28cc3a78353118e) (w 0x11443a682170ea2 0x20c1ea8670956b 0x2ac05486f100c6 0x12cc3a5802f11fe)) (q (w 0x2ac6519874f1562 0x2ab420b821b0e19 0x28cc3a78ab10eba 0x85c3a88ab50dae) (w 0x2aa10dc4510e9a 0x2ac60378aad8042 0x3fc08086f10dae 0x189455ac0970e1a))))) (q (q (q (q (w 0x85c3a8821b156f 0x2ae62df85628437 0x1d3c4d1836f104d 0x1894041809b1577) (w 0x2ade55b8ab907a6 0x151c55b89b10eb9 0x85c3a8821b0eb6 0x26e210dc4510e9a)) (q (w 0x9ec46d49b9904a 0x268c2a088d70b7e 0x178c49a48db881a 0x26fc1e986f1099a) (w 0x1d743a98195044a 0x14bc14e85b10532 0x16fc13d89b10a1e 0xdbc3ac854111ae))) (q (q (w 0xe7c0f585a68bc7 0xe120f5c81f108e 0x1ae433085850396 0xdbc1e9856703d6) (w 0xa64136859283d7 0x2a42136c94b049e 0x236c2f1875f03d6 0x85c3a882070eb6)) (q (w 0x1d1c3a784510e9a 0x2ae43af41eb8436 0x1b34547875d1046 0x23c20b839f0cea) (w 0x1d3c1b781eb0e1a 0x11443a682170ea2 0x86c3a382070eb6 0x92c50a89be83d7)))) (q (q (q (w 0x236e4ca86c88bc7 0x1c324cac4a90e95 0x211c4118a158d32 0xf4c11885850d72) (w 0x16fc3af85670e9a 0x15144d8875d0ac6 0xd3c4968a14956f 0x23fc3a683d30e96)) (q (w 0x16fc3af8ab70de2 0x15144d8875d0ac6 0x1d1c103875b03d6 0x85c3a884510436) (w 0xdbc20b882683d7 0x25c55a874f0e1a 0x1d1210dc0830136 0xb6a228c1eb1406))) (q (q (w 0xec61d883af0676 0x2ab255ac4e10b51 0x16f44984ab780ea 0x2adc36b49318eb2) (w 0x105c40b4abd8206 0x2b060478816957f 0x76c23a82251501 0x14f451181270a4e)) (q (w 0x1bc41ea8a9d1503 0x1d44498875d0e9a 0x85c22881eb0e8a 0x1d1403a8685104a) (w 0x2a8c36b493183d6 0x1d40558a050042 0xf544988aa388b2 0x1d3422886f1157a)))))) (q (q (q (q (q (w 0x85c3a881eb0e8a 0x2a0603a8a809263 0x89412489370eb9 0x120c4168754926f) (w 0x14e40fb89ed0252 0x169c3ae84df0a0a 0x211c49b88231472 0x1a14341860f104a)) (q (w 0x106c132869d0d1a 0x1d1c55d80990e1a 0x1d7c31280830436 0x2af43a683d51262) (w 0x7ac3a284510de2 0x29e210dc2170ea2 0x133c3098a6709ca 0x8ac2c285810466))) (q (q (w 0xf544fa8685104a 0x1d5c3a487270ace 0x14cc46b875f157a 0x18d43188a910e9a) (w 0x86c3ad820d0c66 0x85c3a884510de2 0x1d6a106c1eb0e8a 0x544f9421b8966)) (q (w 0x1e40ef81db0a52 0x14a44e542338a7e 0x2aa241c53f08a3 0x120c4f986318016) (w 0x1d14106848380f2 0x140c41341eb83d6 0x2640524633928a 0x173432282b08c6b)))) (q (q (q (w 0x1a7649d85888c8b 0x20b6081835308b1 0x6660cc8551027d 0x169a498c24f0de1) (w 0x14fc0ef49378ade 0x24ee2a1855a83bf 0x27d6023834700b1 0x299e24484450915)) (q (w 0xe7a55dc46708e9 0x840504ac3903e 0x67c5124ac580de 0x2b1e1a084f2944b) (w 0x4ec27685fb13d1 0x93c1fe88568bf7 0x95612a84529593 0x2b2e2a1846714cd))) (q (q (w 0xa5a566c4e30b45 0xcb4198429782f2 0x211c40f84e3058a 0xcc61bc838e865b) (w 0x16ca567c9e70529 0xae41c74ad18b7e 0x31e06380e695a7 0x159c1ee82311095)) (q (w 0x103c1ba88269097 0x27942ab43cd879a 0x2b56253879893cb 0x1e8256bc8cf0aad) (w 0x17042e387a30ace 0x1a9a56dc45d15b3 0x172422e4add9042 0xe3c009839295bf))))) (q (q (q (q (w 0x2b7a571c53115c3 0x39a572c3bf0782 0x106c36785fd04ca 0x237c3b140e79046) (w 0x1b7437b81b90042 0x1b2408080ff0cbe 0x1e8c411856701ce 0x1e5c4d887a11572)) (q (w 0x20c04c871315ca 0x1de415382a5075e 0x15141e083c3015a 0x2b9601388fc91bf) (w 0x1e5a573c0990e25 0xf4c5284ae995be 0x2bb600a81da95d7 0x23c3d1886b0e25))) (q (q (w 0x198440f83a1124e 0x1574298879315d6 0xa94151887f0f42 0x237c3ca83c1078a) (w 0x16fc3d1455d8ef2 0x198440f892710d7 0x21fe15282a315d6 0x2b8e1df83c315c5)) (q (w 0x1e82565c4df1595 0x157443f8aef8b8a 0x237c57187930f2a 0x15761df83c115d2) (w 0xcba43fc3dd14a1 0x26ac37b432f8b8a 0x1654197824f0ec6 0x21c457587a10b8a)))) (q (q (q (w 0x2b7c3cb89270cde 0x15043d18ae30f26 0x237c3ca855d0a1a 0xf041e282a50546) (w 0x230c0e7432f877e 0x230e03489350abb 0x230c46fcae10f25 0xa94112824f0dee)) (q (w 0x2532461c2070372 0x106c36e8adf8202 0x2e406e87130072 0x24d41c386f700c6) (w 0x1aa4357887110f6 0x1e8c57087930aae 0xa9410388c310ae 0x1e841df83c30542))) (q (q (w 0x5fc09384da9187 0x9242cc807503b6 0xf1417c88c30ec6 0x23420bfc7a1077e) (w 0x165a1e2c2a1054a 0x106c48c48c389b6 0x155c1a987a30d5e 0x1b7408088c30b7a)) (q (w 0x37438980390082 0x1a437b80b9049e 0x1d8c10383c500c6 0x14dc29a85390f26) (w 0xefc17c87a102fe 0xf1656b8aea82ff 0xf143c9853b15a9 0x14f456a48c3840e))))))))) (q (q (q (q (q (q (q (q (w 0x237a461c8c30ec6 0x5fc4618207078a 0x2a02461c3c3077e 0x2bac1e988cb0d82) (w 0x105c07f882691bf 0x1e4a540c08f1233 0x5fc56a88df10b2 0x230c3b183c3077e)) (q (w 0x1a7c353855682ff 0xa9c1528adb1187 0x5fc3cb81b9040e 0xf041df832f0f3e) (w 0xf0422e48df8ef2 0x13dc2d243c1877e 0x1b042ab858103d2 0xf7443888cb0d52))) (q (q (w 0x6dc2cd86f710fe 0xa9c15288470d3e 0x91c40841e98ace 0x155c37b820903d6) (w 0x7a433086a710fe 0x2b5429e88590f26 0x17042e387a30f42 0x1e5c46f87630782)) (q (w 0x1e7c1df83c302fe 0xe420bfc779065e 0xcbe03e81e98576 0xefe15282a3109d) (w 0x12221e1c02f0db9 0x213e2a484eb05a6 0x211243fc11f03b5 0x153c52b48df86f2)))) (q (q (q (w 0x9c25c874895c7 0x2bc60a4848a95d3 0x3e2579c42d08c1 0x2aa57ac4610672) (w 0x1a40e74af793d6 0x2bee354855695f3 0x2bf62598a050f21 0x1d8c57fc2070aad)) (q (w 0x294443886a915fa 0x2fa528c7930792 0xe8257ec219048e 0x2ba43c84b0193ca) (w 0x2c0e0558ae98052 0x29463bc8a5100ee 0x292582c4b30f21 0xa8c1d08b078106))) (q (q (w 0x1dc353881f054a 0x14ec25687989613 0x2c243ca83790726 0xcc0534b0980ee) (w 0x2c2415d87909617 0x29f2584c0770722 0x153c43e4b0d87aa 0x2b6e2168ada90fb)) (q (w 0x2c243c98a291605 0xa8415286a910e2 0xc0a514c55714a2 0x11741c8830d066a) (w 0x203a528c79d08c6 0x81c3b1807515fa 0x1de4514820903d6 0x11c41cb4a2982fe))))) (q (q (q (q (w 0x2c0e15c839495fb 0x14d42b9824d0b25 0x1a0433b4b0989ae 0x37400280a28d03) (w 0x145c2ad40a380de 0xa6410e80c104da 0x93c2e2852d0f3a 0x9b6514879f02fe)) (q (w 0x2fc10c821d0531 0x1e7c0bf85c504da 0xa8c1d040bf9452 0x15141d7426d854a) (w 0x171429688a2961f 0xe4c18a83949623 0x296e52d83929627 0x23b258ac0270155))) (q (q (w 0x1dc52d8b178a36 0x2c5c3cf4a5b8a62 0x1e7c29886ad1452 0x2fc52d807d1452) (w 0x296e0bf8a290f3e 0x27b2421c43d1085 0x16143b182250a66 0x1b0458bc1b70372)) (q (w 0x2bac33088cb0d3e 0x159c1e982a7054a 0x1b72421c8430f46 0xcd4073862f0202) (w 0x1c4c05e87a30686 0xb445388a430756 0x1e840bf80ad0ef2 0x28a43cf8545017e)))) (q (q (q (w 0x208c38940ad8106 0x20741d587a301de 0x88410e85b881cf 0x15140bf88450182) (w 0x2b9a077ca290f3e 0xcf407787a31046 0x198442380e7150e 0x1de442180ad15d6)) (q (w 0x1e8452d87930f2e 0x28a43cf8545017e 0x197c0dc8762815b 0x1bc10c86c915ee) (w 0x1c4c05e80c11046 0x159c15382a50132 0x39e10e8ad0817b 0x2f43d180990182))) (q (q (w 0x1e840bf8779074e 0x1e7c2a28797017e 0x2f605685211452 0xb443cd849d0f21) (w 0x3be21e83ad05ae 0x16143b1822513d9 0x232c34f86c10372 0x1e8c2b38aeb0cc2)) (q (w 0x144c29480bd01de 0x1de415382a5015a 0x296c3c9879707a6 0x2b63ca80bf0f42) (w 0xa942b38b170d3d 0x1b0433087a1054e 0x88407340bd9196 0x1e44537879a81cf)))))) (q (q (q (q (q (w 0x3be3cc84a9092a 0x14bc2a285bf0ab1 0x2f43d1809901de 0x1e5c575879507a6) (w 0x39a077c7930f42 0x208c3d180c10a8a 0x211c3ca80ef0e26 0x1e843cb8aeb0cc2)) (q (w 0x2ae422440c18f26 0x37c05e8a6881cf 0xf4c57580c101ce 0x1e543d087930f2e) (w 0x1e7c0bf8779015a 0x2b605f8a5b1452 0xa43c8834f05c9 0x199c32982a1003e))) (q (q (w 0x20c05482a315d6 0x2bac330881f04da 0x296c3c980ad0f42 0x1e7a056c0bf0f2e) (w 0x2b60568a29139e 0xa9c15281b90a15 0xc5c26d40bd8ace 0x250c42d8aea817f)) (q (w 0x14c429687930f42 0x273c3cb40c18546 0x16bc53b85b281cf 0x5fe15c847281df) (w 0x10544b9856715dd 0x24144da83a4843b 0xa94151821d0d96 0x21943c9421d882a)))) (q (q (q (w 0xb9629d8b028443 0xe9e1bc85371111 0x7c41d6cadd0aad 0x81c46144498a0a) (w 0x156615382a50372 0x73a2d7c8550529 0x148446046538462 0x1b2e2e3845c8ccf)) (q (w 0x1a9c40f869708b9 0x165a34bc2a50546 0x6e432f46dd942e 0x18c03c82209087) (w 0x21160dc81ce8443 0x194e0dc82070ca5 0x216e1e483f114f9 0x1e4444c2b90721))) (q (q (w 0x230e0cb829c9183 0x1e741814a2982a2 0x29a60c284dc94b7 0x14f45348a0f08f5) (w 0x29c61aa82f094df 0x29bc28f83e3078d 0x1d4093801708f2 0x14f4056837d084a)) (q (w 0x1d22537ca7114b6 0x11e408f8a77896a 0xbb453782dd08ce 0xbc2537ca710a7a) (w 0xaf45378a7186b6 0x29bc0198a7694df 0x29de233847894df 0x29be5828a6f15a9))))) (q (q (q (q (w 0xa84152806311a1 0x2a1e3c98763040e 0xe7452d84250f29 0x118c2068313066a) (w 0x170415282a308ba 0x159c35387a3103e 0x93c3d085590aae 0x81c05680db01b2)) (q (w 0x1de45378a870ec6 0xc4c56b885a8627 0x29bc3b18779040e 0xa9403488d08627) (w 0x1bda42dc2070542 0x1de43c9885b0626 0x2b22189ca6f0ec6 0x15e41e348d18a6e))) (q (q (w 0xcdc2da43c7884e 0x2b6c3ca4a87866a 0xdec52846978d2e 0x8940e78063145a) (w 0x159c3d085370b2a 0x81c0dc86970f46 0x156435885e50aca 0xc4c56c82070aae)) (q (w 0x1de453787630ab2 0x28b61aa8b048d2f 0x10c45168ad908c1 0x1e8452d85670f46) (w 0x1a5c1f783e107da 0x1d8c3bc83130ab2 0xcc177431394de 0xe3c29085908d2f)))) (q (q (q (w 0x28b629b830d0622 0x1e7a528c02905d1 0x1e7c2e483130ac6 0x5d44bd43138626) (w 0x1d24019821c82eb 0x1e6c24e849f0f22 0x1054060855f0a86 0xc4c3cb85bf0f46)) (q (w 0x2f443540c18ac6 0x14cc57587631196 0x1de44de855f0f26 0x15142b183130f2e) (w 0x29ca05ec0c10f2a 0x16a2060c2d50a8a 0x2f4577421d90c6 0x17b431c40bd8ac6))) (q (q (w 0x218e20684568c73 0x2f4435c4a70f3d 0x1e6403b82e494df 0x1e7c259879114de) (w 0x16d2539c379017a 0x2b413d80fb068a 0x1e8c20680830b7a 0x249c1ce826d0e26)) (q (w 0x155c353881f077e 0x1e5c3bc82a50546 0x1e5405e879f0626 0xfe41f38a5b14e6) (w 0x1e4124880e81f7 0x82410387490ec6 0x1de405e879f01f6 0xde403b88ee81f7))))))) (q (q (q (q (q (q (w 0x9ec07a48ef8a76 0x1c4c539c08314b7 0x23bc3ca83bf04da 0x1a9c40f80ad081a) (w 0x15642b387a30aae 0x15663bc80bd0f3e 0xd1c1a983c305e1 0x1e4415c8559089e)) (q (w 0x1e5c53787990966 0x1abc43d83c90626 0x1e7c07d87a10aae 0x18c450940fb817a) (w 0xa8c1ce87950787 0xf0a2acc079054a 0x29cc3d143c380f2 0xefc493826d0e26))) (q (q (w 0xa9415183c30f2a 0x10341898797015a 0x155c353881f0ab2 0x1d8c3bc80bd0f3e) (w 0x1e405540fb81f6 0x1d8c2acc0270787 0x3ec1048749040e 0x3ee3bc80bd0f3e)) (q (w 0x1d8c509c07503c9 0x21c43548557040e 0xa8415283c90706 0x2f43cf80fb0f26) (w 0x47c55d4a738ef2 0x129c24d87990f36 0x1d2453985390b16 0x155c10387630412)))) (q (q (q (w 0xf241c188710d52 0x3ec3c982a1054a 0x29ce05e879f0ef2 0x1c455dc87f15a9) (w 0x1d8c5398405048e 0x155c10482070e92 0x1e4c1c188710d52 0xa8415283c901f6)) (q (w 0x1de405e879f0626 0x29ce03880da81f7 0x1d405e8abb0f3d 0x47c01381569593) (w 0x2b2433281a915aa 0x1e7605e879f0f3a 0x1e443cc88c10f25 0x82425c84af078a))) (q (q (w 0xc4c3cb879d0e92 0x3ec3bc80bd0f3e 0x14a442c479d8f42 0x7a607d81e890b3) (w 0x1c4c041840d14b5 0x2f4259879e9183 0x1e4403b81e894b7 0x81c1e2879314b6)) (q (w 0x1e843bc879d0ec6 0x2f43cf83130f2e 0xf16537879883d3 0x9b41ce88c10f45) (w 0x1a9c40f8927077e 0x2b415282a30aae 0x1e7c18987970ef2 0x2c343c9426d817a))))) (q (q (q (q (w 0xa841518220877f 0x7a442e87a3082a 0x1e7c3bc82070ec6 0xc4c3cb80fb017a) (w 0x1d243b182491576 0x1de41368209040e 0x88605e879f03d2 0x29f2136c08303e5)) (q (w 0xe041ea8557119e 0x2f43cf83130f2e 0xcc615c83308627 0xe1c031824f01b5) (w 0x155c37b86a910e2 0xa84152820710b6 0x1e441988793015a 0x2f43cf87790966))) (q (q (w 0x1e541e281e90a6a 0x11e23cec0fb0442 0x824106811f1416 0x92453986f70626) (w 0x1e441988793015a 0x2f43cf87790966 0x1e541e281e90a6a 0x1e743b180fb0442)) (q (w 0x3ee24d879a815b 0x12cc3c882bd0159 0x2b61e280bd0f3e 0x2a205ec02905d9) (w 0xdf41d741e98136 0x2b404d8900841b 0x149c00484788443 0xc4e05681ff0a2a)))) (q (q (q (w 0x188c3cf82211609 0x1c4a110c0ad0aa6 0x105420b87a3050e 0xc642034331815a) (w 0xdec45c839108e6 0x166c4f980790a4a 0x21c41df853d0382 0xcc437b839d0cde)) (q (w 0xa8c0e0853d0b36 0x8843ca80ad054a 0xc4c05443318f2e 0x207c1d080830627) (w 0x1e8c330854d04ea 0xa9415189ab126a 0xebe1108795015a 0x28ec2a680970625))) (q (q (w 0x105420b87a30e26 0x8843ca80ad03ce 0x1e8412788f48627 0x2ac1c18aeb0792) (w 0xebc37b886500c6 0x21c419887630542 0xa8c189839d0cde 0xa9411087950f2e)) (q (w 0xe542928aa68627 0x1e4c54f853b013e 0x1dc055409f8626 0xc4c3c9809f0663) (w 0x54c09c80fa813f 0x155c01e82170242 0x20c1d0881f0d4e 0x2a405682a50546)))))) (q (q (q (q (q (w 0x2ba404f82210f2a 0x3ee09c8152813f 0x1e7c10bc5470c45 0x117a04fc0ad013e) (w 0x16fc4e342218b82 0x1454533867d144a 0x158c3cd87490a22 0x1e6424a84ab0abe)) (q (w 0x21ac04f80ad0a8e 0x2a2189c09f0f32 0xc4c07343af8066 0x1e7c04f8ad481cf) (w 0x14dc1c7409f81ce 0x16ec41f40e787de 0x14fc0f0431387de 0x4c05543bf80f2))) (q (q (w 0xa5c44543c58016 0x27e1e2809e880f 0x47c0e0853d03c1 0x1c4e41b81f28def) (w 0x13d23b1c7c30605 0x70c0ee4195832a 0x6a444841dd823e 0x1e462a881fc8ef3)) (q (w 0x2c023c9c5431361 0x3fc49f479986de 0x12223cdc3d5126a 0xedc17a479d8a92) (w 0x153c52c430b8616 0x17762a885dc876f 0x1e8e12e82631141 0x29e242dc4670cf9)))) (q (q (q (w 0x297a432c3d30ace 0x176a121c1690486 0xf4c331486b80ce 0x85610a81689123) (w 0x16142c185db0615 0x7ec04b804a8617 0xdf454148c1809a 0x8c447348cf8a96)) (q (w 0x291c08a48e78ace 0x184c2ec86050122 0x5c42c448f58c2e 0x6841a284f29203) (w 0x8bc48081cc927f 0x2872480c825117e 0xa644df85e30a46 0x29662a682750b82))) (q (q (w 0x207c0f9801d0741 0x24435886a70c1e 0x297e19182ce94b7 0x26c38589390e55) (w 0x29be08581090132 0x69c4a68203028d 0x9c36a87270202 0x7c08381090042)) (q (w 0x80e5378733082a 0x1c9c30881a7028d 0x7cc013862b028f 0x2ac404b86d50e56) (w 0x20c00f82030e16 0x42c08480a50156 0x51c36a41a7820e 0x7cc01080270c56))))) (q (q (q (q (w 0x25c055872b003e 0x20c083810b0212 0x1cac0e089ca803f 0x42400f870b1272) (w 0x69c37788e50e52 0x294083810b0ace 0x1bbc47287290a66 0x1cd43a08567034e)) (q (w 0x16fc2e485c50e86 0x288a00fc1070216 0x29fa0a3c1c100ea 0x106c22941a784e2) (w 0x13a609d84e88407 0x154409d827103f9 0x18ae20b870a8c23 0x782441c883073d))) (q (q (w 0x136c2c948e58a52 0x1d4576493987e6 0x54c23c81370482 0x47c4814a6f88ce) (w 0x1de409b815094e7 0x1ce408f81dd02d2 0x135c25a849b0e4e 0x29f612485390e7a)) (q (w 0xb92091c12312f5 0x155c39f4a7f86f2 0xcc08f8a6e9507 0x1cbc39387390e6e) (w 0x12cc25a849b094e 0x158c39f85390e7a 0x283608f8a0c94df 0x253252bc46714ad)))) (q (q (q (w 0x45c0a84aa78206 0x1cdc53e8a0c822f 0x1cfc25a84a70e4e 0x29bc29c82490b8a) (w 0x1cbc5398736941b 0x14cc4514a6f8e62 0x16e429083b494e7 0x29f62a28940876b)) (q (w 0x434085836f0cbd 0x159c20a89729563 0x15042a187430e72 0x159c20a85a29577) (w 0x254e2df89529593 0x12545588a6f0e4d 0x1ce4364849f093a 0x250428c85431576))) (q (q (w 0x1ccc50687410ace 0x28364e7873514fa 0x28343a1854112a5 0x21061e9884092a7) (w 0x254e4a984b30e7d 0x254e4a98a050e5d 0x1cda506c4b30e5d 0x8e40ee4a6f894e)) (q (w 0x8c43774ad18a7a 0x42c031807303a6 0x2b564a98729020e 0x12bc39c85e70e7d) (w 0x1aec3934ad98932 0x1cc445f8ad515b2 0x1cbc17287370e5e 0x2b6639888bf15aa)))))))) (q (q (q (q (q (q (q (w 0x122c56dc33d05b1 0x2b9e01380a095bb 0x1b5408084170c39 0x20c04b862f0e16) (w 0xb6419f833315ce 0x187616f839b0586 0x82c317cb150e4d 0x22fc56a89530e52)) (q (w 0x1cfc3188a9a8dab 0x1cc445f8ad50daa 0x42c086865f06da 0x2a6e00f85628dab) (w 0x42c08483ad03e5 0x2a6e54d873f160e 0x229a317c4b90c5d 0x18bc39f8531003e))) (q (q (w 0x2b6436a8a9b0e56 0xdb445f873115aa 0x7e085810d0cbe 0xe5e29d82b9072d) (w 0x1cd2317cadd0cf9 0x2b5435d46d59576 0x235e29888d69537 0x1c9c46b84b50e7d)) (q (w 0x2a6e2b387431536 0x1cbc25988d70e7d 0x2a6e2b387431536 0x5a4013811902ad) (w 0x7ec0e281350ef2 0x2aee13a873d1166 0x22fc3988a9b003d 0x1c2a54dcafb003f)))) (q (q (q (w 0x9d413987430b6e 0xc4417845b784b2 0xcc489847315ab 0x1ce429d82b908ce) (w 0x129c24d872f0e6e 0x82c393873d0966 0x254c394857f1536 0x273c36a4a9b8e62)) (q (w 0x1b2454d873f11da 0x113a00fc731003e 0x1b5620a8ac909f6 0xf4c54dc6c90d0a) (w 0x2ae43a14ad9803e 0x273c39a8ad915bb 0x2ac42b38adc95b3 0x2c2a56ec01f15b2))) (q (q (w 0x12d4458872700c6 0x81c0f98083020e 0x254c3948add0e7e 0x1cfc506810b0212) (w 0x2bfc39f4ae995ba 0x2ba441086a715ba 0x7f256ec9530e52 0x1de409c8ae9838a)) (q (w 0x12d424d87270e72 0x1d0c14a854d0e7a 0x2ac442385670b6e 0x8942ab86a90d4e) (w 0x1ca4083810b039a 0x7c56e872b12a6 0x15ec3bc48af915e 0x1cd42e0829d0b66))))) (q (q (q (q (w 0x205c385840d082e 0x19bc55d8083012e 0x82c393801f0e7a 0x1ca445782750a9a) (w 0x2aee56e872b12a6 0x11b439b812108ed 0x72c2c484cb0552 0x1cd41e983850706)) (q (w 0x209451a86ef14b2 0xdbc39e8abb10e2 0x1ca41058727003e 0x22bc56e872b12a6) (w 0x296624d873888db 0x10843854abb8272 0x7ec0418097102e 0x19bc36485b71576))) (q (q (w 0x11b43a185670cbe 0x7c1b7810d0216 0x254c394820b0e4e 0x11b64578add0e56) (w 0x8c403483dd0bc1 0x254c39481070216 0x16fc2f182988b6f 0x15942b3874304ea)) (q (w 0x2b642db8ab10dde 0x1cfc2a3801f0e7a 0x7e56e872b08da 0x2384236c93d0ef1) (w 0x11b414f45b78e7a 0x178639e822508db 0xfdc1c280690ddd 0x178e4a987290792)))) (q (q (q (w 0x14d42ca866d1461 0x15943a0873d0e6e 0x205c25380830e56 0x22c400f845d081a) (w 0x254c394810700d2 0x22b645681d08e17 0x1a7c40f85c70e15 0xdbc2f1810d0216)) (q (w 0xa62385c01f0e82 0x16a412c85c7049e 0x15c42eb84e3083e 0xee418383df0cfe) (w 0x1cb40ad8385070e 0x1a7c22688470e76 0x1d041b7810d0216 0xee638586ef003e))) (q (q (w 0x1c9c395824f0b6d 0x254c394820b040e 0xc740c284da87bf 0x16542cb80dd0a6a) (w 0x1ac42f281cd044a 0x41c08583df0aae 0x18c2e389530e52 0x178c38586ef0772)) (q (w 0x1a7c2b2801f0e82 0x6161b7810d0216 0xee639c885b0e6d 0x15c625084ad0c3a) (w 0x20c04b862b102d 0x15c439780330142 0x81c58381f28b6f 0x42c08485b70e56)))))) (q (q (q (q (q (w 0x1cd439f89530e52 0x175e25a87268b6f 0x207c410873f0b6e 0x61439a89350dde) (w 0xdbc4a987290e7e 0x42c45685568b6f 0x178e4a98729020e 0x24d4377806f0b6d)) (q (w 0x1ca41b781850e6a 0x18ea0c2c73f12a6 0x129c11b82b10c92 0x171c39a89350966) (w 0xe1c0e983070bc2 0x564083810b070a 0x82c393874102b6 0x254c39482070e56))) (q (q (w 0xcc09080fa8b6f 0x129c39787390e6e 0x171c39a85710936 0x18c03486ef07be) (w 0x81c393872b0b6e 0x7c3a085570416 0x1a9c4a9872906de 0x61639f81850c36)) (q (w 0x82c393873d08d9 0x254c39482070e56 0x129c16183b888db 0x1cd43a1898f0936) (w 0x74a1dcc5c70b7a 0x11b4377822500d2 0x1c9c39583b907be 0x1aa42ab820b040e)))) (q (q (q (w 0x198443885e5103e 0x42c39f81850cd6 0x1ca400f8741020e 0x17142b1818592a6) (w 0x61600f8741030a 0xee600f8a8f0e81 0x178c0318ae70bad 0x7cc04183b90e7e)) (q (w 0x2a0a084c10b0212 0xeb408443df8772 0x1b2084c3b90e7e 0x56400082370c72) (w 0x7e43a1400182b6 0x3340648453082a 0x1d040c2873d0002 0x21ec0e681d1003e))) (q (q (w 0xf7c35886af0bca 0x254c39481070216 0x118a0acc1090e56 0x2b4c348415b866a) (w 0xd94225837b0aea 0x118c0fc8a2d066a 0x1cf449186cb13b6 0x56439a83ef0a6e)) (q (w 0x1cc400f87410736 0x426084872b030a 0x42400f85c70e81 0x1d0c20a845282b3) (w 0x42de80cd0192 0x7340c2801f0e82 0x1ac435785e510f6 0x56439a85e30aae))))) (q (q (q (q (w 0x1cfc083810b0212 0x64a987290772 0xb7200fc55109d1 0x32617682f10666) (w 0x1cbc066c0330572 0x1cc41cd847f0942 0x41058727030a 0x254c39483b90e7e)) (q (w 0x119c09089028213 0x4e4245833d05b2 0x42e2a8885b08ce 0xe6c08581090e71) (w 0x82c39381850e62 0x1cfc00082070e56 0x29bc4a987290772 0x1cca000c3b90e7e))) (q (q (w 0xbb2084c001137a 0x11bc01982d50552 0x1a54393872f0e72 0x1afc25584a9092a) (w 0x1d0c26685670b02 0x14bc2df83d30e6e 0x157c2b187410e6a 0x43408389b1139e)) (q (w 0x1cc400087330a8a 0x26c1d741078212 0xb5415e80bc8213 0x1cfc52c80010e66) (w 0x41c39f8a6f020e 0x6083873f141a 0x22ca05ec3f30db9 0xa9c232410784ea)))) (q (q (q (w 0x436153864c8217 0x29a20acc2a70c81 0xde45874185863a 0xa9e2de8b0883f3) (w 0x2b4a18ec54314cd 0xc3c51643b98a76 0x77629e81dc87bf 0x28a2030c06500c1)) (q (w 0x15442fd44658352 0x11be2e3892288db 0xda2196c41f0659 0x12421b4c36b05ee) (w 0x11b21b5c48d0a32 0xd24196446d850a 0xd2600982ec865b 0x12363ad80310dcd))) (q (q (w 0x12461e583d105e9 0x83c30984e70219 0x204c2d18173031a 0x19543668a4d0b02) (w 0x19bc33a88250cbe 0x6fc044805f102e 0x41b781e7015a 0x634107861280bf)) (q (w 0x160440985a302e6 0x19d441286cd149a 0xb2404883a10cde 0x2b42f585ed0b9a) (w 0x2982273c00103ce 0x16044098173041e 0x19d441286cd149a 0x184a274c0010cde))))))) (q (q (q (q (q (q (w 0x1ae452a858102e6 0x98c32f869f0d92 0x15c600081ed041e 0xbd403580c50cad) (w 0x209432f8a4d0392 0x15c42d386c90d9a 0xe7416282c702b2 0x174c2ec85db09d2)) (q (w 0x139c0f380ad0122 0x31405a406b8002 0x83c27186150776 0x17d452688130b46) (w 0x241427488250d9a 0x1ac40b866f0cea 0xdbc0f380ad00be 0x17e15582ad120e))) (q (q (w 0x176c035c1590d3d 0xb24163808903da 0x211c1ce839f1026 0x40f380ad103e) (w 0x161402f8384818b 0xab406286b90cc2 0x13340ac405f86de 0x98c0b9850b0c32)) (q (w 0x161416381ed041e 0xe7c4098a550b02 0x207c42386c1073a 0x17c1c186611196) (w 0x191202fc00106de 0x16ec48540c58002 0x7b618b85968393 0xab6410881f0e25)))) (q (q (q (w 0x14242c2895512e9 0x6fc0f942c98a0a 0x257c1c141bf8112 0x139e412887107b6) (w 0x1f6200bc185002d 0x1c920c2c41b082e 0x6160c28719082a 0x1bb2274c1030dcd)) (q (w 0x1b42285c6d30206 0x142e28580ff0202 0x205a0adc15b08b9 0x140c566457190be) (w 0x175e13d89c08b6f 0x11744ea842701a9 0x17863d387cb0b7a 0x155a2f1c13913d1))) (q (q (w 0x60410a45ed91c6 0x3cc06c80db033a 0x6404a40d981ea 0x26a204ac1f103de) (w 0x168a079c54f05aa 0xb3a0c0c56d083a 0xebc0f5419d8ca2 0xd641814215807a)) (q (w 0x4059435986be 0x173600085cc8167 0x1742001c0010005 0x42ed45d18002) (w 0x174e00085d28bb7 0x185a2ecc0010bb1 0x430c45fb8002 0x184e00086128c2f))))) (q (q (q (q (w 0x22820aec00102b9 0x431b46198002 0x18ae00087a28c3b 0x21aa185c0010615) (w 0x447a46378002 0x157c2a187848003 0x17642fd46399132 0x6ee23381ba8c83)) (q (w 0x181e08a85d90c0d 0xc0a322c41f0b51 0x176c17a46498fc2 0x7b618a81ec8c9b) (w 0x54232bc11303a1 0x7fa33fc1550012 0x1a56294851b0136 0x14a303c6070399))) (q (q (w 0x1b4e01089e70076 0x11da0c1c183052d 0x17440494297824a 0x104c20786588127) (w 0xf7403489a08dbb 0x16e2377c825117e 0xaac326427f84fe 0xaec03b83908c9b)) (q (w 0x1e00382e88e17 0x122a393c4b30f61 0x14ec0bf47298252 0x1c9c0bfc4c70986) (w 0x2bc2395c4a70fda 0xb3a396c4c7098a 0x17a321c6590c86 0x24a202fc567082a)))) (q (q (q (w 0x159c417472f825e 0x1cce2a286228e63 0x186239ac49f0eb1 0x4fc0fe473789a2) (w 0x1cee04d81fa8e73 0x255c39ec0130d75 0x12743f688010f62 0x131c26184950936)) (q (w 0x176c0ce47358e6a 0x273c18e8648833b 0x11cc286872c8e7f 0x1d0626384c308ee) (w 0xaa41c380630155 0x5fc3e180330e82 0x1e223a0c7350fee 0x22342a88771040e))) (q (q (w 0x5960b381650e5a 0x1e2429e82070ee1 0xcc0b280fb08ea 0x3ee3f684c70986) (w 0x1dc429e81c106fd 0x1d644fe820b0aa2 0x1ec40bf855701f6 0x1fdc25387ed0966)) (q (w 0x3ee1cd85550e6a 0x131407d873f1001 0x131c18082ff05f6 0x1cfa07dc7350fee) (w 0xbfc18084c7098a 0x59639a87f705f6 0x1fb42598a570f61 0x3542a784c5094e)))))) (q (q (w 0x1fdc17d82ff0602 0x3ec0b288010e6a 0x11d400a847281f7 0x1d041b787d282cf) (w 0x1fb43ac87c315c6 0x129c25a872b0f62 0x3ec35488710966 0x1cd43fb873f1002)) (q (w 0xbec17f8301098e 0x1bc05040fb898a 0xbee044839e82ff 0x7aa17fc5491565) (w 0x25f40f74301807a 0x1ac4353860f108e 0x6ff 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,28317776298909169624835093184972299494077812219922),(1,220456510701574),(3,936859236700815509),(11,9298226474024447410312),(15,1071983720276615343),(17,96768365985937),(18,936859235224101009),(30,15099961385),(31,7674638263315883761806),(33,9445881518896482418832),(34,1711436586065633340),(38,113260906021007),(43,66800826171962781559038094),(47,314474552489432276285918879799),(48,124824616379946375282081811),(53,124836643967869845626306610),(73,2435213428603756888070),(74,6288235297788053273067978110517266),(79,67),(81,120958896808086),(86,1491011),(87,215420307399721715249061290004),(88,1724930340168548374),(89,3166850113202627131669033295454382120826470417),(94,1153060607928934588),(95,130307430326444),(96,75264155684704446714396840),(98,30225949719762043970666502),(99,5801001907481576369783034735730710),(100,1035945575529873544),(102,8486533715883101593769),(106,981902380337037398),(108,579423041885830131666939723924),(115,1139534415078768836),(116,9076838540034976899143),(119,77380661420849021262217422),(121,1040455223679312073),(125,1925297),(131,140200014921878),(132,118210990366889),(133,222108194734179),(134,218259904036963),(138,1315106069726691365),(139,815248301188522150),(145,1139536614974202029),(153,10847144907794660253702),(163,15369429173),(172,224307217989731),(173,140752589652175),(174,1806001728584532012),(177,1135011022027219100),(178,2040043),(179,134156258156770),(186,1139536614974169261),(191,10537320584),(192,1720444884026613847),(193,140753394712749),(194,1144031963700273247),(202,139654017433777),(204,1112489724550111375),(206,30830486416546752907853830),(211,1107986125593895081),(221,9076870067985376010409),(223,11437373169657520111635),(228,9408979023553500029150),(237,103366241058964),(238,1031427681311695017),(239,959370086871089300),(242,140754468380820),(244,14429905032),(245,11274756136),(246,1153060606586691772),(252,1121518367436087446),(253,104465886920854),(257,12987079838376688615455),(262,1108007568822427798),(266,123708548235321),(267,16711983287),(269,136350716731432),(270,38387453493361538668937248),(272,1148541614937571536),(273,75564874335441879278280861),(277,1711436584052023325),(281,14295728309),(282,17614096554156082120650568836170743836),(287,1053946228801650845),(288,1139539361270243502),(289,626471413061316077540284399773),(296,1711436584052219964),(297,1153060604975915181),(298,38387896215219308503482400),(303,14093884496543291498527),(310,11437661400033671921702),(311,140203437580460),(316,1153050160085262481),(319,631424986976139924156146180268),(323,140200014946463),(326,4612176960270029619269),(331,129757741613229),(339,140204712960173),(342,124825059254940277282226198),(344,1459221259950293061),(345,959379434061930644),(356,37782326446705681365180436),(359,12027736546106405347334),(370,1031441426750709908),(371,13960290502),(378,15053020595190753755202),(381,12617996332616565317651),(383,1148557009174192318),(384,15100870713),(389,63140865403073370046819094581903245318),(393,1148557009039925461),(398,1121527164602957921),(406,1860056470931497033),(407,120960574890141),(408,1745032),(420,110514207367304),(428,1053966022494265489),(433,67707446857794294348103816),(436,123159329702032),(437,130857387475110),(447,113945944395045975534002214),(456,120960574849172),(459,8449599694789079015572),(460,9445872501804441968788),(467,1139528917520589001),(470,20871847992),(471,13490266262),(472,9076834030390989095062),(473,1013428127551529110),(474,631423777755100336306609701014),(475,1040449725718405270),(476,1031445275242807497),(477,126941712488478997090025498),(479,117110136520868),(480,140752589643931),(481,14295670920),(482,197),(483,9408852908469007302810),(486,4612122917624860639254),(495,1153060607123661005),(514,1135030266232471708),(515,77380661434358717948068013),(517,6198817630840223883304),(520,119688342092277903713206338),(535,1013428126947205270),(546,1121523314164293729),(548,4538444011776080535574),(552,16376291509),(562,140749233791140),(566,1153061707843035311),(567,1139539363686178961),(571,129757741613220),(574,28318010464902690997973752921428621565609036103686),(577,1745077),(582,9150490359409638965264),(584,123314344747336099095494722),(612,1153050160219463825),(621,130307430383788),(622,138554371571884),(627,15385147574503101579341),(628,9150233644883486449693),(632,139654017630414),(633,131407076245678),(634,139654017433774),(640,309517654471344368206515503124),(643,14429905044),(645,711654512695975969),(661,1153061708044402833),(684,14295670953),(686,12580949705037439189012),(688,77380661425339424065429681),(689,2097401),(696,1589822351347458070),(707,109962438058024),(715,1153060608667254972),(717,134152566751389),(720,4686035998007800537158),(727,1053945678710276255),(730,1153061708313116862),(731,1720444882952806479),(737,139104932864183),(742,213859440934918),(743,12544222866021097381908),(744,216058464190470),(745,218257487446022),(746,37782326446705681700921364),(747,9445881521099733999775),(748,222655533957126),(749,224854557212678),(750,75566866777478066511241399),(751,126035128795207673676472340),(752,631425892711165841502454333512),(753,1148544910854865065),(754,3547445),(755,16711999701),(756,14499618272979467206722),(758,4612235524108555092024),(759,81919253839900),(761,3350807),(762,3318043),(763,3514653),(764,3547421),(765,1819512527466643500),(766,3547423),(768,3350817),(769,16040198287),(770,3252517),(771,419244492735331102007930362238493387800582),(772,3252519),(773,3285287),(775,3547447),(776,127005875388591),(777,1783483730447679532),(778,14942340130748496445506),(779,1842030525603495980),(780,262470492037476332793191841836),(782,38085074311364760144543774),(783,11400650838089163833364),(785,16712122597),(786,150),(788,3137847),(789,2576128490155799620174094440783916),(790,12654718666383810674710),(791,609136323133382041685628100774),(792,1613972),(793,309514329740872988338164072470),(794,14429708436),(795,15089819494550180372486),(796,136905573056566),(800,32038969451239472898392070),(801,2150187984958800258232302042628102),(802,14093884489945752133694),(803,262473514794756239832910438466),(804,1008926177124515936),(806,2150158272886700121074969509773318),(807,3318087),(809,93091900341310668878880788),(810,126035018123768025208995866),(811,93091014604860055328464916),(812,14610298737421724516418),(813,8634116662475879710870),(814,125357748330537),(815,1878068121400131634),(817,15385147558010427047996),(818,128655545508014),(819,1153060607593439420),(820,1116992775226073129),(822,140749770711190),(824,3468402264857574031380),(826,3514711),(828,1117012568181407864),(829,1040455772025577638),(830,1040455772025577641),(831,11812544678),(832,12654745688531666354198),(835,968378385771700374),(836,23690420280),(837,14130485214428430483478),(839,77380587633871627382128813),(840,77380587633871626778149068),(841,93696437038111870624899103),(842,118211661512887),(843,114362699792553),(844,1761439),(845,3481969),(846,37782916796576829731733536),(847,1860053722890649650),(848,14056855885013754445856),(849,1098978926540431508),(850,125356406153268),(853,3121529),(854,134154714497172),(857,139653278580857),(858,125356540370998),(859,15302459513),(861,13490266260),(862,138553766936697),(866,109961766805534),(867,125358553636948),(869,139103322226908),(873,1053944578997100686),(874,115465402853050856371880023),(878,119687567288493311217205314),(887,126035128763682476284878877),(891,1031424932129874068),(901,14765695177),(905,846844682090599971607034511382),(915,15772221561),(916,1108016365720846375),(919,93695551328666912121331753),(920,1720444885033345086),(921,16711983319),(923,2535571103424878000936832075251758),(924,74357424264358147099312296),(925,118210252169382),(926,13490495657),(945,981901280825409620),(956,128655344148649),(968,1040435979809603750),(969,16980582631),(972,4464503925739234983958),(973,29319919496391666742583325),(974,1148548762367180998),(1029,141303955308668),(1030,126456051998774),(1031,103366241099924),(1032,103366241099933),(1033,1720444885033271358),(1034,14093884498192558907423),(1035,1540282755446382614),(1036,1720444882952806462),(1037,140202833838288),(1038,1148536116574019782),(1039,3383639),(1040,3383607),(1041,14093884498192760234015),(1042,3416445),(1043,29319919527919614859411478),(1044,1108007568553951415),(1045,1108016365720461478),(1046,1585320401322614801),(1048,1153061708313116883),(1049,103670074928321627548999702),(1050,579423947990079194407487381654),(1051,1540282755446104086),(1052,2040021),(1053,11437260579666835972118),(1054,140749770719407),(1055,9445881522748330311893),(1056,12544348973408069525524),(1057,15385134050509878386741),(1058,11363464596172743024660),(1059,3383679),(1060,3137917),(1061,38388006882168002063015965),(1062,38388006873161902319960095),(1063,1148544913740783817),(1064,4685864854622810071071),(1065,1098995421161267348),(1066,128655679651999),(1067,1148557009576755388),(1068,120960574726323),(1069,1040457421293019305),(1070,140204712886453),(1072,3137889),(1073,1585389670891126816),(1074,38388006954232195318456352),(1075,140202833854684),(1076,3121461),(1078,141295700902008),(1079,4612068855185597153309),(1080,3416405),(1081,2892117),(1082,11363739315200122454036),(1083,29319919527919614859722784),(1084,9076838540038265970854),(1085,3514721),(1086,1040449725517078678),(1087,1031427680908943508),(1088,3449173),(1089,115465033918161135642271766),(1090,1153060609606779061),(1091,240188780772708476631948460052),(1092,1031445275242733716),(1093,9445881522748867313852),(1095,1026943868463800416),(1096,15385147560759206117436),(1097,756686656652083240),(1098,136905640345652),(1099,819737051435286580),(1100,16712106167),(1101,139104663568468),(1102,1855536379099480096),(1103,100616455315606),(1105,140754200461527),(1106,139104663568436),(1107,140754200461495),(1108,140754602557599),(1109,7748722306208515335563014614532116),(1112,544965795038658580),(1113,1148522370866495638),(1114,633901773675270397285614624942),(1115,2576175533993503016825790451154975),(1116,139100503318676),(1117,112713432350856),(1118,1053947328648847525),(1120,927845989125062799),(1121,140749300949159),(1122,12580931688989460824084),(1123,29319661241973535297241117),(1124,29319845709414273399390228),(1125,3514709),(1126,3449209),(1127,140202431144134),(1128,140204712829085),(1129,4464503925739100766228),(1130,116010759012502),(1131,17114800341),(1132,99517413531784),(1133,1724947384947744860),(1134,115465033918152339079282710),(1135,140202162692255),(1136,140754468339869),(1138,1098994319703179412),(1139,14020097521897922011165),(1140,106389051217826614903808017),(1141,13490110609),(1142,16712122581),(1143,15369691349),(1144,4686035996358868451388),(1145,1711436586065633372),(1147,1286294),(1148,1157562007659987028),(1149,9126993941),(1150,1286280),(1151,1646749),(1152,126035128795205474451865645),(1153,1031448573777617060),(1155,4686035992510107934751),(1156,1724930340168548422),(1157,9445881522749001547998),(1158,1540298698834763846),(1159,4686035992510107918365),(1160,9445881522749001416894),(1161,76171329700797830322028740),(1162,1135037411916849288),(1163,125357748633630),(1164,29319845718422569682706454),(1165,1878069772278267964),(1166,1589839396126556220),(1167,37783433305410893599178784),(1168,11363464596172743024676),(1170,1121496924677243028),(1171,12618144956902162448454),(1172,11437260579666835972134),(1173,1724931989905834064),(1174,38388006895682650443800607),(1175,5152256973057601479186210794143804),(1176,1139514620848177180),(1177,1711437685778645084),(1178,12544222866021097578525),(1179,1720444882952634427),(1180,5192923331761572794916313897599148),(1181,140754200461543),(1183,16040902799),(1184,16712122549),(1185,1540282755446382662),(1186,37783433305411993916112928),(1187,1544788004811014176),(1188,140204578291884),(1189,1153050159279759517),(1190,1585320401456857105),(1191,8523364145387318870070),(1192,139653278580809),(1196,1121531559225753652),(1197,140750106255527),(1198,8191210155471250104470),(1200,1098981675453816996),(1201,8634116660276118233255),(1202,1026913082406707240),(1203,136351723749462),(1204,113260906135695),(1205,37783433282889047305846804),(1206,37783433354950489835978772),(1207,990895284262510740),(1208,8523296573793340145704),(1209,1720444884832018526),(1211,109960827248721),(1212,990895282651824273),(1213,1139536614974136484),(1215,1153052908998426768),(1216,1153061708783009975),(1217,1157562004707196968),(1218,1531332181376016466),(1219,136905574064343),(1220,9224227824150620070042),(1221,38386973855493775927328800),(1222,9445881522749001547966),(1223,12618144956902162473030),(1224,6715317457704702353462),(1225,1098995421160833117),(1226,109962437894184),(1227,125909249728676),(1228,38388006873161902185701407),(1229,1540278906014556182),(1230,136904298913973),(1231,1108003719926767639),(1233,9371909852130196578344),(1234,129359674799147903906914324),(1235,16712106215),(1237,38386973832974677473402909),(1238,9408893443612553420948),(1239,136904298651829),(1240,16980582646),(1241,1228821),(1242,1114135),(1243,1116992766971650089),(1244,1878069770868981820),(1245,9372062948129113825311),(1247,128655545450653),(1249,38388006850642804537008148),(1250,134153036554421),(1251,139654017376430),(1252,1098977826827305097),(1253,16376045746),(1254,14093884498192089145375),(1255,2040033),(1256,1153050159749660829),(1257,1153045214430601417),(1258,1153060607928934601),(1259,1139534415078654100),(1260,16711999717),(1262,140750240473255),(1263,1153050159615303825),(1264,1130537659036631188),(1265,140753394696365),(1266,23019331640),(1267,128655344148625),(1268,140200014921894),(1269,12617949321),(1270,134153036538034),(1271,1098995421160833161),(1272,136352864600105),(1273,117112082825397),(1274,6494042131301458313297),(1275,136354877866025),(1276,136354743648297),(1277,1035945576267300947),(1279,11437260579666835718163),(1280,12617949341),(1281,1482909),(1282,1646773),(1283,136351589531720),(1284,1107986125593763990),(1285,124807187701924),(1287,124806717800596),(1288,140753528930479),(1289,17181941941),(1290,118208774602782),(1291,1153051811836035277),(1292,1117018059967111209),(1293,17180385341),(1294,1153056756819443887),(1295,614066016741459404854550765623),(1296,14020088513048594579485),(1297,125906229543060),(1298,1108016912255041711),(1299,999899734335545494),(1301,1153050159279866015),(1303,16644866089),(1304,139103925936302),(1305,1761463),(1306,12544348966810663952413),(1307,140204712845471),(1308,14093884489946423025695),(1309,105011816611870),(1310,77078171589914098054824056),(1311,9445872510600199241915),(1312,77380587633871627382005948),(1313,1148536116574019785),(1314,1108007568553951255),(1315,93693817303195486557224967),(1316,1148557009710989502),(1317,1711437685778587708),(1319,968387732626989206),(1320,114362699792580),(1321,1153061709319864501),(1322,210015244607582),(1323,9076870067985376272585),(1325,113944468601473584639393799),(1326,9408947493957323702462),(1327,12027736547755672788998),(1329,1040449725382860936),(1330,38388006895683750760775712),(1333,9297978721614351212598),(1334,9445687828371732676624),(1336,1013422629590696072),(1337,140754200223925),(1338,29319919527918515347783700),(1339,1099005318040944804),(1340,38387896273767753061204000),(1341,1720444885033402462),(1342,16711868597),(1343,1031442526463664276),(1344,29319845718422571293335581),(1346,131407076196551),(1347,1153061706366836926),(1348,1098995419684708530),(1349,756684461185761320),(1350,12986944728737324990481),(1351,2072825),(1352,136900472963112),(1353,1153045214564835529),(1354,1153045213558153375),(1355,139103321890964),(1356,936830645841281160),(1357,15348263095205010047063),(1358,125355600846888),(1359,1745046),(1360,1646740),(1361,106392150604100120118362144),(1362,16980582625),(1363,1585320401456832529),(1364,38388006895683748747452445),(1365,37782510954692559136620573),(1366,1212561),(1367,140204713001143),(1370,1720444883556876350),(1371,1482897),(1372,2089209),(1374,6678478012749254500381),(1375,12618009843415648559126),(1376,12617996332616766644255),(1377,1860038328989663254),(1378,10537320593),(1379,131407076384942),(1380,14093884498193632993367),(1381,1121523316177100897),(1383,1053946779027325073),(1384,125906632220841),(1386,1067465825119142024),(1387,22885113912),(1389,131406002454727),(1391,1585320401456848913),(1392,134155184283858),(1394,1384605),(1396,1107989974488637606),(1401,1153061707440644304),(1402,77379554490082365961134230),(1404,93090424327065744601137181),(1406,604186376475677435718452682900),(1407,206716306645045),(1416,16980582615),(1417,1098995421161300116),(1418,1384596)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7f2261c0970151 0x14540fe44c58382 0x1cae2b38582898f 0x113a0eac10f03a9) (w 0x1cd61a7872d882a 0x2b0a39fc0730149 0x20dc34547418106 0x1dc648489728e87)) (q (w 0xe723c4c1130399 0x174a3d1c3230b6e 0x25ca3d8c613025a 0xdbc27347c38ace) (w 0x59425a880089cf 0x1aec00881568fa7 0x1f4c3ac80fb0066 0x3ee0b288010e4e))) (q (q (w 0x5fa0b2c0630d75 0x2442e94727804e 0x1f4e03b80a68eb3 0xe04a80030be1) (w 0x29ea2f8c10f1161 0x107c1ce87e18656 0x1fde52f839c8fdb 0x1fc22c1c56b0b05)) (q (w 0x18ea400c7831172 0x25ba0aec23702ba 0xa7a11bc071048e 0x1a7a31dc2490b8e) (w 0x9c40b442138426 0x20be07d81ff04d6 0x12fe26084bf0d3d 0xbd212fc56f04bd)))) (q (q (q (w 0x16a42d3832b0ada 0x21ae139829890bf 0x11f2446c25d126d 0x11f608981b90222) (w 0x15be2b7820f0b4d 0x1962450c6150215 0x312456c3db079e 0x22be1c28387060e)) (q (w 0x16e2179c2f30189 0x292245cc0f9068a 0x11e245fc54d04ea 0x167c03548e38a6a) (w 0x1ae0f981f1025e 0x167e2a682750b65 0x27fa47ac51f08e5 0x3ec13749058112))) (q (q (w 0x5a607d816884df 0x196a42ac0fb10a9 0x3ec4a5465b81f6 0x8fe07d823e9213) (w 0x1992489c0fb1225 0x3ec4df466581f6 0x20d607d88349247 0x22f249bc0fb13a1)) (q (w 0x3ec51548bd81f6 0x252e07d8a30927b 0x1322120c0fb0481 0x3ec18144c981f6) (w 0x9e607d82788607 0x22d2295c0fb0a55 0x3ec4f348b581f6 0x255607d89ac92a7))))) (q (q (q (q (w 0x2aba4abc0fb13bd 0x3ec567495f81f6 0x11be07d846e92df 0x90a3bcc0fb0ef1) (w 0x3ec1ac424381f6 0x36607d80d886b3 0x9fa2d7c0fb0b5d 0x3ec369427f81f6)) (q (w 0x3ee07d89628da7 0x24a0dec1bd0425 0x1ce202ec09f00ba 0x7042a68275143a) (w 0x7fc0cc80f88427 0x70404b827303f6 0x6e41038a5a8333 0x258e122826e8e73))) (q (q (w 0xa624bac29d053e 0x6b4332897d84de 0x9ba4bac9750352 0x268614e829f0496) (w 0x9ba4d4c1350cc9 0x26b614c829f035a 0x26f608f84650cc9 0xa524dfc2770539)) (q (w 0xa724e0c8550ef2 0x8f44e8c26f0ef2 0x276e2de89ad049a 0x277e2de82491359) (w 0x279e2d7811b02ad 0x22d456885771271 0x18ec0d482530ef2 0x1de2129c5390492)))) (q (q (q (w 0x24e614f829904d6 0x8f44a587791079 0xa240b4483d9272 0x27fe30b815893fb) (w 0x283629e811f14ed 0x26b411d824b13a1 0x47c4b0423b8b82 0x9f40b4424b8a7a)) (q (w 0xd4c227427d8506 0x88e28a82228507 0x19524b0c3530db5 0x9ac0b446558ad2) (w 0x28760c4813293a3 0x2702514c1390f21 0xa540d680db016e 0x94e2e382529383))) (q (q (w 0x47c568877902ad 0xa7c0d688549457 0x1de449e4a2d8532 0x28c6516824d047a) (w 0x9c44e84a4d8b8e 0x78e11f81e284e3 0x6ea11fc4e50b49 0x6ee2a8885b138e)) (q (w 0x217a272c6090cb1 0x176c2e9861304c6 0x73c183856f02da 0x2b40dc838703a2) (w 0x20c04489b303ce 0x93c1fb80a2860f 0x217e4e3848a90b7 0x19924e8c01708ed)))))) (q (q (q (q (q (w 0x3da52cc1c1034e 0x2b2c3b74a5f927e 0x25ea530c9730b46 0x6cc3734a678236) (w 0x29be0478abe94d3 0x1f8a541c4330cf1 0x9244084aaf84a6 0x2ac61ea87051023)) (q (w 0x203e3388063101d 0x203c20a89df1011 0x201c5578ab10492 0x282c4bd8168901f) (w 0x55c0c7824103ba 0x47c01981dd82a6 0x2abe42a829892f7 0x137202fc3d300bd))) (q (q (w 0x1642558c475062e 0x122250bc691142e 0x21cc39a4ab3832a 0x77608f81dc9577) (w 0x1ff255fc01308f1 0x133c39b4ac38b7e 0x62e0c585a48e6f 0x72627585490391)) (q (w 0x169621384310cf1 0x2afa565c3bd0805 0xdaa505c87f1416 0x24fc2dc436b89be) (w 0xaf423b4acd81f2 0xaf400b8acf8242 0x146423c40178242 0x48415e8ad38a1a)))) (q (q (q (w 0xc5c013891495b3 0x50e0c7814295bb 0x36a0c7c15702a6 0x18624e0c9c101da) (w 0x24521edc3db079e 0x2b5656782bd15aa 0x159c56484f912d9 0x1a1422783d306de)) (q (w 0xe143308871108e 0x13e620a83d306de 0x25b63bc829115d1 0x113a4aec28112b9) (w 0x287c3c547f78fee 0x297e2a48a5e943f 0x21ce1c28873089d 0x175a463c103118d))) (q (q (w 0x19e42bc83c114be 0x1174230830f150e 0xf0613d84350b6a 0x156a52fc4270cf1) (w 0x4d4563455b8a5e 0x143c4f4859f1302 0x229c28a85e30a2a 0x178e4e787e6826b)) (q (w 0xdaa4c0c9cf0fb5 0x25c393436b8586 0x1b9c0d98024950f 0xf24227834706a6) (w 0x22ba012c06f1382 0x1a0440b48af90e2 0x171c20a87e28d03 0x5524e0c57f10da))))) (q (q (q (q (w 0xfcc33c496d92da 0x26ec3904ac787c6 0x19e24ddca4d13b6 0x275422e8a9507c6) (w 0x27543d94ae38f66 0x10a433c4ae78fc6 0x23c3c54a95952a 0x18dc2484ae98e42)) (q (w 0x1b9c56f872095d7 0x238412781b3145a 0x21c434189350e0a 0xdbc40b866f103e) (w 0x2b8e57187e295db 0x1ecc5718ae71529 0x6a445a4a958fc6 0x31a571c8e1049e))) (q (q (w 0x23c57640c78196 0x23d42c840cb8e42 0x23d629a84d5056a 0x576107816d02b9) (w 0x5620b6caeb0705 0x2c451c45db8bb6 0xe7a058c415011e 0x64445a462d8c5a)) (q (w 0x11f2577c29915d7 0x19ac330860f037a 0x232c49a41bd840a 0x7442ed81bc88fb) (w 0x6e433585e5039e 0x2aec1c241bd840a 0x19ae1ea85db86de 0x16cc55dc2a704dd)))) (q (q (q (w 0x2bde127885695e3 0x15cc2d883411221 0x278e4f184da95f7 0x24d2580c3c91169) (w 0x19aa462c069118a 0xa84326466b80d2 0x108413286808c9b 0x2c0e0cd81fa8d03)) (q (w 0xa0a582c19b09e5 0x17fc40f81050d06 0x6742e8894310ee 0xa0e20a809f06de) (w 0x18b43388067025a 0xa0a2e8c1b906de 0xa0e2e880910112 0xfac1ff86790642))) (q (q (w 0x6e446287050792 0x1746547836f0226 0x18dc04f84910505 0x2240de4283813e) (w 0xf544d586710036 0x19e20dec069126a 0x222c42b8319077a 0xbfc57d84ed1296)) (q (w 0x14d4153826f1222 0x3c2c580dc854f 0x6f2007c47908e6 0x23c34041bd86de) (w 0x244096862c8923 0x5e42e885968bff 0x124420a872110aa 0x1c14127829911c2))))))) (q (q (q (q (q (q (w 0x81408981b9118a 0xa9a2e8ca8f06de 0x2bbc47042a78a92 0x5d41384681849e) (w 0x231603881e482eb 0x18c34187410149 0x22d41e485db089e 0x93c47082990322)) (q (w 0xdbc335834f0e0a 0xa9c40484150a6a 0x12460dc84908bb7 0x5d614c8175053d) (w 0x252c1388a11003d 0x5d62338175049a 0x18c0c88b010ce1 0x92431d8a970532))) (q (q (w 0x1e2c04784910ee6 0x2a54390842102ea 0x1f8c15388090a6a 0x18ee014817e8323) (w 0x3a3a0cadf0dcd 0x3e29a82bd00de 0xa0c341834b089d 0x124440b8671103e)) (q (w 0xdbc20a81b90bfe 0xe0c1798282916b 0x17fc2488871115e 0x22d4044836f0372) (w 0xa0e04f8415037a 0x1e8c27d81810c85 0x249c0c0c44f069a 0xa0c33786850d92)))) (q (q (q (w 0x10540dc85ff013e 0x32a141c4ab06de 0x1744065c75b1462 0x2ba2179c415151e) (w 0x13ee5188aed107a 0x1d6c2e8c83d0f15 0xbce54784ab05e6 0xa0c38283c90d01)) (q (w 0x71c04f8669037a 0x1fbc0ba878b0a6a 0x2a3c3fc841505e6 0x1fbc0ba878b0196) (w 0x105454787f905e6 0x20c2b880248197 0x1a140c040258e4e 0x21c400d881f108e))) (q (q (w 0x24d44d586710cc2 0x60620a836f00d2 0x9639380250139 0x10541cd84ab0eb6) (w 0x1ecc0c08705049e 0x1c141278024837b 0x10541cd81bd07aa 0x963d984ab0eb6)) (q (w 0x6f62a8813912d9 0x12ac3ad8033004a 0x602012c7b30ff2 0x93c007418187aa) (w 0x1fbc23381810e0a 0x1fe404f80cb004a 0x28ba012ca8f0f66 0x171c3ad83010322))))) (q (q (q (q (w 0x20f404e40cb8fc6 0x171c54a80cb075e 0x1fe41cd80250fc6 0x1d6a012ca8f0f66) (w 0x20241538a2f13b6 0x1fe42bf802510da 0x176c50c4025951e 0x32e20a84fb0eb6)) (q (w 0x29da0c8c3f715c5 0x31c15481d3021e 0x1c140348671070e 0x17f42f288710322) (w 0x6e440b86770cde 0x1c843c5808f04ca 0x28c441e89bb0a6a 0x12dc254875b0fde))) (q (q (w 0x2a3c1b780cb0fc6 0x1d6c5728704818f 0x171c3f184b70cd6 0x1fba063ca8f018e) (w 0x202415380cb8952 0x15fc01280c710da 0x11e2012ca8f0ff2 0x119c063c2bd024e)) (q (w 0x6463d98a2f0ff2 0x1d40528083101d 0x22942bf81910eb6 0x64654780250ee6) (w 0x119c43f811f157d 0x12dc254875b0fde 0x22943b982490322 0x9654787f9004a)))) (q (q (q (w 0x19420c8c2070921 0xdbc1c287f70c6e 0xa9e56b89348507 0x2aca179c20b03d5) (w 0x165414d850d0a22 0x19142d182590aca 0xf2c32183210656 0x6c14183c907a2)) (q (w 0x21ec49388170586 0x1abc438881f108e 0x10542ab86a90d4e 0x2a721e5c59d06de) (w 0x12d43a543d1896a 0x1bc4041885a89f7 0x1ce445781f100d2 0x9643a389050372))) (q (q (w 0x1aa4307829902ea 0x12d42ab87510d62 0xbcc04f836f0796 0xf2e01283d108d2) (w 0x11e22b8c4b50de1 0x1ac415485e503aa 0x15c4034855711a6 0x119c1e58225049e)) (q (w 0x9417983d10a6a 0xf2e0e2879083ab 0xcc518809d0151 0x17f61cd85db9272) (w 0x1c5449c81910ef5 0x940ea85fd1462 0x19163bc81548bfb 0x1c540c881750ef5)))))) (q (q (q (q (q (w 0x191401986b71462 0x17f4126823d01f6 0x1d520eac02503aa 0x20f43c245fd896a) (w 0x17f4518871f0322 0x1d7a0c8c02503aa 0xef418141d5896a 0xc6455d891115f6)) (q (w 0x7542a488571116 0xbfa1dec3d10a6a 0x2aec4a582ff89da 0x7561de83d103aa) (w 0x1eda1dec4a70fb5 0x19461cd89db0bb6 0x19fa335c4ed0915 0x93411e877901f6))) (q (q (w 0x1d52328c1d50ca2 0x19443fe84b513b6 0x1d120c8c0250322 0x21443a34651896a) (w 0x7ac55781750e1a 0xf442338123096a 0x48e0c880250ca2 0x9409182490ca1)) (q (w 0x176c3b241238322 0x3ec0a841758736 0x2b4408f8a670ef2 0x18c40045db88ce) (w 0xf5407f8a8114ea 0x1054253871d0e02 0xef4340c57f06de 0x176c1298a31118a)))) (q (q (q (w 0x48c0c8802502ea 0x1d94019864482eb 0x93411e824901f6 0x48e0c8812302ea) (w 0x28c44bd86810fb9 0x231425a875504a6 0x9409187ad0ede 0x7542fe41238322)) (q (w 0x7564ed877682eb 0x7542ed89df0d65 0x25ec25387e883ab 0x5d40ea87ad0ede) (w 0x12cc01281910246 0x3c3784123804a 0xbcc25a8751054e 0xf4427d85c706de))) (q (q (w 0x3c0638650801f 0xf4429a84fb08ce 0x3c2c68166801f 0xf4429a85fd08ce) (w 0x29da007c123004a 0xa0a063c2bd0242 0x21ec4938817060e 0x1794438881f108e)) (q (w 0x1ac435486a70d5e 0x81c0dc855714b6 0x1ad20b3c41506de 0x129c3ed8167037a) (w 0x31a0bac6b70066 0x2b9437c41918a6a 0x5d40c887a90302 0x64435241758b8e))))) (q (q (q (q (w 0x1aca0bac1750eca 0x16f40ba87b70322 0x6f607d864482eb 0xcc46c89ed0386) (w 0x5d429c85db0d6e 0x3c0918025013e 0xd4c080889c82eb 0x205c38f86e5103e)) (q (w 0x55c04180970366 0x59c3c281210e4e 0x28ac3b781810e06 0x1ff401987e9082a) (w 0x27c3d684a70fba 0x1d940c086f882cf 0x55401987a90f6e 0x8f4127824901f6))) (q (q (w 0x59c0ba824d0526 0x171c012809f001e 0x9425981230b7a 0x1d5c0c887ea801f) (w 0x1ffc3fa84b5094e 0x12cc00787af151e 0x3e547800f0ffe 0x2bb43f1809d0429)) (q (w 0x1ecc1cd84210922 0x1c8404781e70ee6 0x26b440440259462 0x1fbc4bd85d1004a) (w 0x3c24f875b092a 0x90a012ca8f0f66 0x113c38284cb0792 0x1a6c341893509fe)))) (q (q (q (w 0x19bc339881f10e2 0x1c9c46387048247 0xd4c091839f0106 0x6cc0d481ad0dce) (w 0x2c439089e7034a 0x14d42e387e306de 0x1c840d987408163 0x1c1412c8a87052a)) (q (w 0x1a0c3668935156a 0x19bc40f867510e2 0x279a091c36f0fc6 0x29d4390810314d2) (w 0x1c9c38283d50f36 0x48c1cf80831366 0x25ec3b980b10f16 0x12543ad87ef0066))) (q (q (w 0x27043f184e1093e 0x1ecc01285c710da 0x3c547857f06de 0x19b2012c00f0936) (w 0x230c32240b1812e 0x127c3ad87790066 0x252c11e800f0f66 0x27d2091ca8f004a)) (q (w 0x1a14373844f005e 0x1c8453a88710206 0x1f8c3cd83d5126a 0x48c2e389c10526) (w 0x1c143b9894b00d2 0x93c547836f0f66 0x2ca012c0250492 0x9201bc0d1006e)))))))) (q (q (q (q (q (q (q (w 0x3a012c00f0936 0x123a007c025093a 0x9bc17f402590be 0x1fa2059c94b049a) (w 0x10cc57a41238936 0x5d608f8a0a82cf 0x19aa0c0c2071089 0x6462a4816901f6)) (q (w 0x27f20d2c12906d5 0x13cc4c641c38502 0x85613e865a83ab 0x2ad2121c43b0605) (w 0x17213ec72f0c52 0xc44348405d8036 0x75657d81d48503 0x7a140c2810b21))) (q (q (w 0x297c22e428389da 0xbfe0378978854f 0x175a183c54f14ad 0xa84062443b8b82) (w 0x9fe2a6827e818b 0x672049c09f0125 0xac00b419d8546 0xae2df8134802f)) (q (w 0xb2209ac41b15bd 0xa8432342c987ba 0xa8e15186428543 0x1cda248ca4d0e8d) (w 0x17041e044bb8976 0x5d629e81748783 0x9f2279c2310ddd 0xf8c50b427d840a)))) (q (q (q (w 0x278c2c944fb8aea 0x16362148a8289ff 0x67627184e10339 0x164e1ad83550605) (w 0x3d22e8ca411115 0x4c17445d78172 0x56c15345db8156 0x18a62188a92854f)) (q (w 0x1ecc57382a7158e 0x1bd2153c7e30b76 0x1a438145bb80d2 0x191e03487008c87) (w 0x1d2a335c4270605 0x128c3ee46738cba 0x12d43a844a38ea2 0x19cc25687528ceb))) (q (q (w 0x12d42c3465d8cba 0xdfc0d285a88b0f 0x211c40f8415124e 0x10a422e46738d4e) (w 0x149c0ff442987c6 0x223c3ee46818a32 0x1206240839c8d37 0x14e41208a3f02d1)) (q (w 0x48e25381228483 0x1ace28f85110b29 0xb3a377c49b0edd 0x126c3d647278c9e) (w 0x1a462ba86908e5f 0x1cde1f383f90605 0x215a3a0c27515f5 0x163422e47a38166))))) (q (q (q (q (w 0x1f8c2e3872113aa 0x15cc347883e8b1b 0x119c481468f8a6e 0x3e419a80588f5f) (w 0x2bac14f40598092 0x154431747eb8532 0x4844cb462f8272 0x15b41dd47f788ce)) (q (w 0x17ea1ddc41d06ea 0x1e422b6c227045a 0x137c12c84930a4e 0xe8c44188190586) (w 0x154440f8847073e 0x6960d288828bf7 0x1a9c42388190ce5 0x741d14673882a))) (q (q (w 0x2400c09103e6 0x1faa000c1130222 0x12ac3d5480f8b8e 0x6e40004845896e) (w 0x111a000c1e7015a 0xe7a223c2f705f2 0x1741ce437586ea 0x17342f5806c90a3)) (q (w 0xddc17d406d813e 0x3a6074839c85f7 0x173603b863113ad 0x3a640c80e90b51) (w 0x10842fd81390ce9 0x2a7c04180970e36 0x1f8c3f385570d4e 0x171c41e45a98b9a)))) (q (q (q (w 0x1ea22f5c5a90602 0x1fdc1de485b8966 0x16a42f587e305e6 0x17ae25987648b53) (w 0x1dac3b983ef0e16 0x6ac14e45a98b52 0x21fe0488a4690bf 0xc8439c87270741)) (q (w 0x1bfc324836d0ada 0xff41f383f9072a 0x12cc3d4870b0576 0x1a9c40f87df0a6e) (w 0x1ac430781f104c6 0xbea1fcc1b90aae 0x430b837700d6 0x2c543a887890222))) (q (q (w 0x98c12e83f9039a 0x11fc54f808303e2 0x207c2f281b90fbe 0x155c358860f0d4e) (w 0x1f8c3f3878100ee 0x1ae2d485cd0ed6 0x1644073847108c9 0x39e2ba837b09f6)) (q (w 0x203c0ad894b0896 0x12442e381118d96 0xfbc0f58537040e 0x252c073867886ef) (w 0x118c407815b07be 0x14dc1f783770b8e 0x1e02073c66903d6 0x39e07387e3040e)))))) (q (q (q (q (q (w 0xfbc2e38a4d0221 0x19a40f580e70ed6 0x14dc1cd85a900d6 0x39e138865a80d7) (w 0x1aa088c0650bb1 0x12d43a643778f26 0x15b2238c83d07f3 0x81c1d641118222)) (q (w 0x20f438b877d0d26 0xfe42e3800f149a 0x1f2400787670f76 0x1e4c00783770f8a) (w 0x12462a68740875b 0x7f227dc12f0559 0x13ea0fec51b0a52 0xb1c3a544fb811e))) (q (q (w 0x207c04783a309f6 0x13ee10281ea858f 0x1f9a28dc521071d 0x19ac365452193b6) (w 0x15b618984d507de 0x56a1ccc0770731 0x12cc397459187de 0x116e1aa845a8b53)) (q (w 0x173625b849f0f59 0x1d2c2ecc49d0ea9 0x10c40e445cd8b9a 0x20cc3a188dc8393) (w 0x114a30bc265011e 0x38c04946498d12 0x1a2624d87548127 0x1a4e25a875f0166)))) (q (q (q (w 0x1a22036c2fb00d9 0x215c39b8afb0a92 0x12d429b875f1576 0x1652349c3d10d26) (w 0xbc178451b8a36 0x1d2c1a386d70572 0x10542598457129a 0x7ac2ab86af10f6)) (q (w 0x1c340d589be8e4f 0x1c9c08180ff0dae 0x12d44a5824f0de2 0x1cbe138885e8e4f) (w 0x1a4a3a0c097113d 0x146a393c3d10e4e 0x1abc43d84530792 0x1d2c15c85370aae))) (q (q (w 0xf4425a84150966 0x7aa3a1c7270d26 0x142a3a1c743096a 0x1fac13c886b07fa) (w 0x14dc28d47898a6e 0xb941b689268a37 0x1241748a990586 0xd1c1a986d7005e)) (q (w 0x146c1e48737089e 0x1c34259874b0572 0x10543c487470c2e 0x1abc43d86a7103e) (w 0x1a4c1e88557096a 0x79228dc7430e4e 0x8243c48669112e 0x1d0c28d82f303d6))))) (q (q (q (q (w 0x19d43938555001e 0x19a60b0896e8a37 0x119c239858b0e15 0x14dc2c385fd0572) (w 0x9cc334865a8b17 0xd741ab830284e7 0x146c24d858a86af 0x1d622c5c3d1089a)) (q (w 0x1cc44440898112 0x19a603b86ba8cb7 0x16a2306c64f0c19 0xe6c066c123019a) (w 0x1fdc33486b68c9f 0x162e2c5864f0b16 0x1dea327c4b30f6d 0x12cc37c46698966))) (q (q (w 0x191413583ca8d27 0x15b21e5c1390066 0x171c1cc456d8b22 0x17f624d85fc8733) (w 0x1aa066c39b019a 0x162c0668555038e 0x92442c8a888e4f 0x162c29b87270ed6)) (q (w 0x1c9c119876a8e87 0x146c2c587430b1e 0x148428dc51b0b7a 0x9ac4c445218b16) (w 0x14842ce806a8b1f 0x162c06685550ab2 0xe661cc806b8a36 0x131609c85510989)))) (q (q (q (w 0x148c2948afd0b31 0x92429b8a8903b6 0xddc2de856c8a37 0x3361cc80cd0b16) (w 0x3341f780790a35 0x6f2035c39900d6 0xf7c1b2823d005a 0x1fe2066c463101e)) (q (w 0x185a0dec7b3093a 0x26c43e423d8842 0xe6601487d286ef 0xeaa040c0811445) (w 0x144c1d543df86f2 0x148611889448a37 0x7322b6c12b0f61 0x6e430785e50002))) (q (q (w 0x88e28782228003 0x162e0078a1f100d 0x1576034855d1469 0xd920cbc19713b9) (w 0xa022ccc2f905fa 0xf8c2ba85990772 0xa063e2889b06f6 0x1e922ccc3e30d95)) (q (w 0x9342cb46178966 0x1d0e21285988e4f 0x1d663b3800f0ed1 0x226a263c50d098d) (w 0x167a3c4c7d5001e 0x12d43a7459f884e 0x1d0c2e3883d0f63 0x1f4c2e187d48fa7))))))) (q (q (q (q (q (q (w 0x1cbc4a547d38e86 0x93445384630502 0x1f4c007889b0b2a 0xa062ba83e30b8e) (w 0x3c140806b08e1 0x116a140c5c70fa6 0x1ecc47a86790856 0x1d6c2e38a2f096e)) (q (w 0x1cbe2158a9288e3 0xfe62e183f90f89 0x170c3a784b50fa9 0xfe40078a330b87) (w 0xfe62e3883d07de 0x27541fc815b0605 0x112a1fcc2810b8e 0x252c058866d0136))) (q (q (w 0x56c2318365017a 0x257c14085c708ba 0x1d8a058c46f07f2 0x170a140c0d5001e) (w 0x112e2e3883d001e 0x1efa237c5c71425 0x3c3d283ad093a 0xeb422587b8875b)) (q (w 0xfe405883ef08de 0x2c6519844d12be 0x124a1d6c1970279 0xfe62a783ab0a4a) (w 0x11e456985250755 0xfe42e6444b8a6a 0x11841998337075a 0x2c42e383030856)))) (q (q (q (w 0x11c21d6c3e307e6 0x171c22e8425139e 0x19fa1d6c3ad0b0e 0x171c1fcc1a9032e) (w 0x252c05e446f875a 0x1d0c23783030b8e 0x11be286851a817b 0xbdc27f83c50895)) (q (w 0x10ac230833308de 0x1de410f85c7017a 0xa7c14c8b150022 0xfe42e383ad1296) (w 0xc0a05ec5c7075a 0x2f4397874313aa 0x133430340bd8b8e 0xdac1ce421f89a2))) (q (q (w 0xbc3b2429f94f6 0x8436f436b8db2 0xe3a1d6c0ab0052 0x14ec18182c107da) (w 0x14542948b12878b 0x147429483aa87f3 0x1dfc007877c8897 0x13fe47c856288e3)) (q (w 0x271c33e84ab0e99 0x14bc18e87bd144a 0x151c44c85110a2a 0x1ef227fc4ff0b3a) (w 0x273c3dd451b8956 0x15a425d44ff89fe 0xf6411585850977 0x12ee2b584ba8457))))) (q (q (q (q (w 0x85c2e1c4950f79 0xa6227fc4ff0f7e 0x9c0a9466d9246 0x1ac3dd46d98272) (w 0x1ac3ac472f801e 0x19c00147598ed2 0xd141da47638372 0xed607c854b067e)) (q (w 0xe123e9c0670ba5 0x2a32407c06706e6 0xfb44e948338206 0x215e2e08af2907b) (w 0xe4241dc2071075 0x99413e485987e2 0x10be04c842e84fb 0x13d242fc3cf0b09))) (q (q (w 0x21ae24784890336 0x4ca43ec52f1225 0xe82099c2c509ca 0x2417542c58a06) (w 0x139648984730622 0x77a1cac0770729 0xb4c17341df80f2 0x1414284896a9107)) (q (w 0x157230fc61f03a6 0xce4029455d8462 0x6ac491488b80b6 0x223e00480aa8357) (w 0x5a221cc4390419 0xeaa44bc82f038a 0x22762a784890682 0x227e1fd83e90605)))) (q (q (q (w 0x15b233dc4670cf5 0x4458a48a58452 0x230e2e58298916b 0xe52106c4250419) (w 0x1cc42c43958576 0xbc41ad8914884b 0x5d242cc2bd159e 0x105453248c5937a)) (q (w 0x234e1688302918f 0x122443583371105 0x236624a876e9107 0x236e2b388db1029) (w 0x236a46ec97f0b61 0x179c46c48e18836 0x23d6547877491b3 0x1db2208c6050821))) (q (q (w 0x240e29786058952 0x11e2011c1b30045 0x2446090847515ba 0x1da42a289030abd) (w 0x1dcc4e7876b082a 0x1a0c4238a609207 0xf4c254844f0eda 0x244e1a788f50ace)) (q (w 0x211c4798a610ed9 0x24563428683104a 0x1dbc2a1891312b1 0x273c3b58903093a) (w 0x156c302476f8ee6 0x1dbc3bb85410b7e 0x12ac3b645418ee6 0x1c2c3b3455b8e66)))))) (q (q (q (q (q (w 0x106c46d83c907a6 0x26404d870f0ec2 0x156c1d787448c0b 0x23d4399876d0c0a) (w 0x159c48a455b8eca 0x23fc379460591ea 0x1bce1a984550206 0x19c2387c0770ecd)) (q (w 0x2ac031870f082a 0x20c30286f306d6 0x156c3b484150c4a 0x23643b6436b8eca) (w 0xf643b385ef1112 0x1d941b583c907a6 0xdbc53a436b91ea 0xdac3b5455b87a6))) (q (q (w 0xdae3b98541139e 0x1dcc1b58ab90eed 0xf4c48e844e86d7 0xc74288855e8a83) (w 0x89446345ef8a86 0x24dc0d582788c0b 0x9e616d88ce8357 0x2162379c5531051)) (q (w 0x106c45b470f8066 0xccc418881c8e8b 0x15141ef4761866e 0xae4292887c87bf) (w 0xf7c200454585ca 0xf7e18782fd0666 0x2a2200c35311d1 0x152c57847678132)))) (q (q (q (w 0x66c247476b8b7a 0x13d42a782d508ce 0x1bbc1b544f189e2 0x1db6259836a8ddf) (w 0x1dc4f7476f8eca 0x20a61f683028eef 0x20a2418c57901dd 0xf64290482987c2)) (q (w 0x67c27a45218ace 0x21f62338a6690b3 0x1d3a355c6ab1265 0xa5245bc74d001e) (w 0x1a416448d984ea 0x21bc37e42c990de 0x23a63dc87690fae 0x1e943da886f0df1))) (q (q (w 0x161c4f8875a9207 0x201c43787049227 0x1f52437c7c50ee6 0x195248ac7c5001e) (w 0x22f21e7c371079e 0x183450e4655838a 0x136439342cf859e 0x7c450e81f289b3)) (q (w 0x204c0c68a7a8c1b 0x22f605b80f68e4f 0x1242296c52d0f11 0x109c2cc44918b7a) (w 0x5860b086d28b33 0x1d822cfc5790b3d 0x110c1da46d3887a 0xb5e16b889c876b))))) (q (q (q (q (w 0xb2219ac33507bd 0x7416742c98462 0x9ce04b8272859f 0x220a01bc0fd006d) (w 0x27c3b143df8a86 0x610280008ec3 0x16c02a8193009d 0x64e15a82f080ab)) (q (w 0x9ac1388779022d 0x1ad208bc139098a 0x22d435286d9040e 0x1adc1808123140a) (w 0x81c3178668856b 0xc042d484670bd6 0x4dc2d444c5856a 0x5d43bc866502a2))) (q (q (w 0xc04262811f15a2 0xc0415a870f056a 0x1e620bac00f0736 0x5d400982ed0586) (w 0x4e05480830156 0x4a15ac4b50eb9 0x126c3fd40138052 0x1c3e24d871e898b)) (q (w 0x3da062c3090189 0x2ec2c742198432 0x2b0205dc57d1246 0x120453d430993ca) (w 0x15f6233862e8903 0x15742c7c4b30f69 0x17ac0dc823b0d26 0x3c0ba836f141a)))) (q (q (q (w 0x1adc2d4857d0cd2 0x4c1cd85551226 0x1d8e56b83828abb 0x157418a830d0441) (w 0x21c44c28a0c8443 0x155c16486a90bd6 0x16a435b85551226 0x12cc38a431587ba)) (q (w 0x103421a83090abb 0xe6c2be86690442 0x1adc2aa891302ea 0xc22110c0130b52) (w 0xe6c317430982ea 0x144c55f478988ce 0x2e41f283c701b2 0x13ac0c8811b0606))) (q (q (w 0xb0c041879d12ba 0x1a4c40f839d102e 0x119c2ab83150d4e 0x157421a82210b1e) (w 0x16a43c486690612 0xdbc0ba89130d6e 0x366009800f0aaa 0x6dc03d853d03c5)) (q (w 0xc2649481ef0bd6 0xb64275848b0252 0x9640e182890236 0x20c047855d106a) (w 0x152423382c30f32 0x19a42ab86b10c1e 0x163c18a86930afa 0x16a4110836f02ea))))))))) (q (q (q (q (q (q (q (q (w 0xe6c00789130d6e 0xc0a0e1c0130aaa 0x1ec0f140b98172 0x3d412c830880f7) (w 0x25740c8811b0172 0x1adc23385551226 0x47c03d40b98b52 0x6dc0dc85eb0a7a)) (q (w 0x1ee35b85551226 0x23c2ae80830171 0x4dc275807b03e6 0x70c247879d0252) (w 0x1a4c307857d0cd2 0x10342ab83150d62 0x15242c7822101b2 0x244c35b85a908ce))) (q (q (w 0xdbc2aa800f0736 0xeea05cc01302ea 0x17d430a88ad016a 0x197c12e810b021a) (w 0x6fc03d84bf03de 0x11a41b78129026e 0x1a9c354856708fe 0x1ac43078693119a)) (q (w 0x19a448380ad0aae 0x1554489839b0c5e 0x163c2d486b708ce 0x228432f40b5801e) (w 0x47c55840d9897e 0x17ac0af853d141a 0x107406c81b900f6 0x2b433480b5053e)))) (q (q (q (w 0x11a4489839b0c5e 0x16a423f86b708ce 0x139c2aa83150d26 0x211c3f685670d52) (w 0x163c2ab86a7103e 0x1ee327836f001e 0x4e0ba80130172 0x8bc39581711241)) (q (w 0x1aa441286b10bca 0x2e61e985ec816b 0x87206cc5670bd9 0x1ef2085c41b04ca) (w 0x5c63e6810d801e 0x2c520bac56711e5 0xaf423c419180ea 0x78e17982c88387))) (q (q (w 0x83e108820f03e1 0x8462a7846710f1 0x1efa10ec07503b5 0x1e12110c00f00d6) (w 0xca43f042898aa6 0xc9c1928a7a853f 0x81c05a855685e7 0xc2601783c2816b)) (q (w 0x83c0b984cf0469 0x1d3211ac5850b02 0x1fea18ac75d00d6 0xf841dc432593b2) (w 0x1de40a8432786f6 0x1fc2194c11f15a2 0x22621cec495042e 0xcc3da43b98a2a))))) (q (q (q (q (w 0x9ac3f886450952 0xee40d38a290376 0xac1ce87fb0272 0x4c403402b8a8e) (w 0x17c40ab41bb939e 0x18c03880270eea 0xe7657f878c84d7 0x1aa41ce80750ee9)) (q (w 0x9ac38385cf10e2 0x201c0dd87e506de 0x6fa135c78d00c6 0x54c30788af0252) (w 0x43c35886a90e72 0x12cc45885570066 0xdbc3d0858f094e 0x1af20dfc807040e))) (q (q (w 0x6fc3ba877915a2 0x18c403878d04d6 0x4436c84c4837f 0x163a0dfc807037e) (w 0x1af440381bf002e 0x6fe40382b5100e 0x1554297886d1275 0x1fc2135c1bf0b3a)) (q (w 0x9ae3ae826b0956 0x1d74135849f0ff5 0x127c19287f084d7 0xc963ae81bf0956) (w 0xcb4170816d070d 0x20c04883af0f6a 0x21c440f8943102e 0x105422b86850d06)))) (q (q (q (w 0x200c015878d10da 0x6ec3f2836f0f42 0x158c19281bf0aaa 0x1cf4178402b837e) (w 0xd3c37487b5005a 0x1f94015834706a6 0x1ba2015c3250376 0x1c1c08180110046)) (q (w 0x2442011c6bb11fe 0x1fec3f884670a5e 0xc940df849d0952 0x1f9419280230f6a) (w 0x2442011c02b0376 0x12a43fd87f108ce 0x1fc2015c7b5093a 0x269c51587fb092a))) (q (q (w 0x23d444a802b0066 0x8e1928023037e 0x21d2015c4510eed 0x44610389210222) (w 0x119c3d782b909c9 0x14fc015416d8a76 0x6ee28789e08057 0x19320dfc51311c9)) (q (w 0xe2c1c2837106e6 0xad60c882b485c3 0x1f5c15a8a7d100d 0xad624187c70046) (w 0xac2192c24d080d 0x1cc05542b191e6 0xe1e20a8726865b 0xe761a9810108b1)))))) (q (q (q (q (q (w 0x7c21b5c55506d5 0xebe410881f1336 0x54a1dcc31108ed 0xeee1a484450022) (w 0xf0e1b586510ee5 0x167a1e3c4ed0345 0x25242ee44078b82 0xc142c0441d82d2)) (q (w 0x1bca182c3d7089e 0x10a1ebc2750d2a 0x10e2e0823b0356 0x25628483730129) (w 0xe6c3ac8ad50d49 0x1d94019836b0ee6 0x1a9211dc3c30eda 0x1bbc16a82ed057a))) (q (q (w 0x8ec3b483c30066 0x8ee3b7836b0ee6 0xdae04c827b0769 0xdce30c862b047d) (w 0xb6a1dac2fd1061 0x127c3e742db867e 0x275421480d4867f 0x166431482808787)) (q (w 0xc442cc80d48853 0xfbc189846302b6 0xfcc2f043138852 0x1f2c16f831305ee) (w 0x10a6332823a8627 0x352222cad10475 0x8ea06ac3e307e6 0x15e42d942498492)))) (q (q (q (w 0x1f1a228c54907e7 0x1ac086445787aa 0x20642db862a821b 0x6c442a88bc8907) (w 0x10f451e44bf92a6 0xefe0e083be89cb 0x8c449a8503123d 0xf4c22c868510e2)) (q (w 0xeee1dd80aa8af3 0x16663eb80230f8d 0xe122cfc4370769 0x144406045b787a6) (w 0x156e20a855a8183 0x8a40c6801b0c81 0x209c0338255045e 0x262c2b388c710ca))) (q (q (w 0xf4c1b784150ab6 0x8a42b585ec831b 0xfc61f8845c8ab7 0x19222e7c3e110cd) (w 0xcc51545dd87aa 0x17ae4d483288bc3 0x48a2f8c09b0731 0x3c208bc3d1022e)) (q (w 0x1f2207ac0f50686 0x1bea1a1c7d90026 0x1efa2fac6fd0026 0x92a30ac7cf0026) (w 0xf6437d424b8bd6 0x8843e745eb87a6 0x18a639787ca8443 0x13d2086c10d0f99))))) (q (q (q (q (w 0xafc18144f58b7e 0x18ae4e787e4857f 0x158a228c42708a1 0x122c19e88590b5a) (w 0x150c28884c70cfa 0xe8a2d6c8990272 0x253c435462f928e 0x2b243bf82d70952)) (q (w 0x137c0ba86b9108e 0x1e0418e877d07a6 0x144428985310f1e 0x18e43c685bf0b92) (w 0x150c23f87930ac6 0x16b418ec9d90f06 0x30606089a68b5b 0x1bf231cc99d0475))) (q (q (w 0xf7a322c6fb001e 0x9d4192464985aa 0x1936519831c864b 0x2b2440b801b0339) (w 0x2ab20cec415131e 0x40c290465180e6 0x197e4ec88448a43 0xb0c4d3851107bd)) (q (w 0x1fc455c87f30b42 0x179c3e687bd001e 0x2764326865f0956 0xe4631883908c9b) (w 0x28942df89c707bd 0x158c2f785110a2a 0x1d4c254874b134e 0x16b44ec85430c9a)))) (q (q (q (w 0x12ac3a8431d863a 0x273c4ec85ad0fb6 0x246c337431d863a 0x1edc4ec89508b5b) (w 0xeee01983ba8c63 0x18c631889cf0fce 0x8a326c533134d 0x1fca32fc00f1082)) (q (w 0x18c43af89d90956 0xdd620783748c63 0x207c42382fb0339 0xeec3d2419d8d72) (w 0x1eec4ec87bd0952 0x19962a188ed139e 0x67602f84150339 0x13dc39688611591))) (q (q (w 0x159c0ce858109fa 0xf4c18e8ab90c62 0xeec3d344fd8cca 0x276425487cc8777) (w 0x1e4c2cc84fd0776 0x1f2a1ddc6650702 0x11ac28044fd939e 0x1ae42f2869f03a6)) (q (w 0x1a411885850d86 0x23fc37f446b87ba 0x11ae11d81b908d6 0x133425487a90c9a) (w 0xc74332836f1302 0x188c31889cf0ace 0xe043c985990a86 0x2ae41dd84fd0cca))))))) (q (q (q (q (q (q (w 0x77601381dc8777 0x7c40f780190ec1 0x121c33f41ef8372 0x17bc2df886b032a) (w 0x144c16b85630a86 0x121e1dd89a70a22 0x1b240fb899f1029 0x1ea2280c2650c4e)) (q (w 0x16fc4c086490952 0x27642888487139e 0xeee1dd89a70ac6 0x26043a884b10f51) (w 0xc740f380c1139e 0x1f6a243c9d90776 0x250423546498952 0xc742a186490f52))) (q (q (w 0x133424387cb06de 0x18c42b389d90fb6 0x11ae4e785630b7e 0x11ac4e788ed0f75) (w 0x26c4315446b8a86 0x180a235c54308d6 0x121e04c80f9158a 0x79c056822f1149)) (q (w 0xf4c49641cd839a 0x8be3d587bd069e 0x20c2f289b30cad 0x26540dc860f03e2) (w 0x208c13286cf045e 0x58c06980a48c57 0x57c2d7809901e2 0x6540d0862b122e)))) (q (q (q (w 0x144c16b84f510b2 0x157c2f7823b0a22 0x150c476856314fa 0x79c0608b1108d6) (w 0x16744ec83bb063a 0x68604c8a4e81a7 0x8bc16bc6990e39 0x13d62f387bc845f)) (q (w 0x8de1e482370bd5 0x211c41186990d89 0x952289c1750d72 0x157e20d826501fe) (w 0x179c11b8513045d 0x11ac06984fb0476 0xeec18e81e70182 0x2ae431840d393b2))) (q (q (w 0x1d72069c0d3045f 0x30406987b5096e 0xeec18e81e71622 0x26c42f385988183) (w 0x1322069c0c10a86 0x5d211bc52b12c6 0x1b7a0bac3d3033a 0x12ac3a545138a56)) (q (w 0x14ae4ec87ab0776 0x1f3228dc51b0e99 0x146c2d0874f0956 0x16fc31883df0586) (w 0x23b44d385630a22 0x11ac1dd85430a56 0x1d3a1efc9d90182 0x17c1174511896e))))) (q (q (q (q (w 0x11ac1dd831d0a22 0xf7a060c3df0182 0x276427a80d30952 0xb9a060c0d30182) (w 0xf9418140d38b26 0x15d4140422f87ea 0x13ac21e890a863b 0xfac1ff83028777)) (q (w 0x17940e681f287bf 0x292a0e6c1b90c1e 0x13e21f2c7c31092 0x2b64311416582ca) (w 0x207c423848088d7 0x30424a87be8903 0x63e45a818e89d7 0x42606080330212))) (q (q (w 0x1fc408481650f99 0x1e12084c5630b8a 0x28cc24a871f11c2 0x59606080330ece) (w 0x59427ac4950f9d 0x211c43d86d50182 0xf4c2c086b90d82 0x1fea0b2c567099a)) (q (w 0x3040848165092a 0x4262b185c508d6 0x3043ee84950fb5 0x42427587bc82cb) (w 0x4264e7846b02ca 0x5961b783d30705 0xf241e9865b0e99 0xcbe1fe832e89d7)))) (q (q (q (w 0xed20bcc179052d 0x91c11d42978a96 0xbe617c8690876b 0x8ba1fec4950ea5) (w 0x24ac3e145118da6 0xf5449885968a37 0x2af4378452b8792 0x273c3a88a010a87)) (q (w 0x171412385428b8b 0x17322a1c9cf0ea2 0x175403180ab0052 0x8ec1e980c1044a) (w 0x7ac4e787510a86 0xa6402f89828b8b 0x25c076874f0e8e 0x35c080870d0132))) (q (q (w 0x2ac01080050dae 0x23fc03786250e96 0x1bc42e289cf0ea2 0x7ac2a1823b0592) (w 0x1254399875281af 0x29e44d180c10eaa 0x1d543af84e10ace 0x1d441e980d70182)) (q (w 0x15a06bcab9139e 0x1d3202bc0f7097e 0x268a076c0d711ae 0x1d541a9851b1146) (w 0x14c44e787510182 0x3b43af80d70e9a 0xeb603b83ac897f 0x1d340608755093a)))))) (q (q (q (q (q (w 0x12fe1e484bf01ae 0xfa401f80490605 0x8cc11d453187f6 0x26439f423391ce) (w 0x1d541a9851b1346 0x1d344e787510182 0x150e076875f01ae 0xd1c19a872d0e9d)) (q (w 0xc0c2a186d70a62 0x8cc37883fb07d2 0x1b24366882510f6 0xa3c42a82910e62) (w 0x15fc060875504b2 0x35c3a689cf0ea2 0x12fc1e480ed0ebe 0x1d4c03e85448467))) (q (q (w 0x1d2c364882511e6 0x15fc3a7849d1592 0x159c060875509c2 0x1f61fd83c90ebe) (w 0x1f419a843f00ad 0x150c18186d70092 0x273c3a883fb07d2 0x3b406b874d0afe)) (q (w 0x2ab2024c2330792 0x1bc408186d700ee 0x1d344e787510092 0x2a2c055404981ae) (w 0x1b5c28d8073069e 0x3fc080841b0de2 0x1d541e480490e1a 0x1d344e787510182)))) (q (q (q (w 0x126076875f01ae 0x1d2c159854507f9 0x3043aa857f093a 0x12403b839080af) (w 0x1c32024c0d70e9a 0x268c20d81f90132 0x1bc41ec8a79081a 0x3043aa84e10ea2)) (q (w 0x15a03ec75f0ace 0x3b4024807d00e6 0x1264e780d70e9a 0x2a4202bc3e705f1) (w 0xcf448540498092 0x1f62a5843d103a 0x1a3c1c782c1017d 0xde403e8737107e))) (q (q (w 0x16f403585370e9e 0x196203ec0490eb6 0x296c2e9860709a6 0x1624281856900ca) (w 0x8c448085ed0302 0x209435885e50372 0x2a842c340658d52 0x113a05fc0490eb6)) (q (w 0x19406bc34b0826 0x60603180be81db 0x6043298893017d 0x155c35885e50702) (w 0x1243ad807d0eba 0xc8c486407d83d6 0x207c11880650bda 0x1f43af40658d4e))))) (q (q (q (q (w 0x8ec502891280fb 0x3c13581e3017f 0x2a8a0c0c0490eb6 0x1abc43d8a1501fe) (w 0x7ac0f185570476 0x1d3c1ea80490eb6 0x1dac1e841e38302 0x294c42e83191596)) (q (w 0x16f4024875b089a 0x291441d41f98ae6 0x292449a825906da 0x1aa4206860f10e2) (w 0x152c2ab85dd0d62 0x1c340fc823b01fe 0x1d3c0f1875d146e 0x7ac03e874d0302))) (q (q (w 0x30c024875b0ebe 0x6060f5855680fb 0x1b5c11d83090e95 0x113c2008065069e) (w 0x21ec3ab81eb0e92 0xf64024875b0d5e 0x1b5c0d8803e80cb 0x242c1ce8345066e)) (q (w 0xc0c57d843d04de 0x16f41e483ff07d6 0x22dc51b870d0a96 0x7ac2ab86af10f6) (w 0xfe024875b11a2 0x1d4c02484a70eb5 0xfc57b853503c7 0x152c24385b8807f)))) (q (q (q (w 0x1bc4386844104f6 0x18720fcc75f00fa 0x21d40b481ef030e 0xafc23d810f024a) (w 0x8ec0b987530996 0x166c05c88f30b02 0x143c28f85230aca 0x183c2f2882503f2)) (q (w 0xf4c2ab86b10d52 0x2643a685d712ba 0x9ec46f844106d6 0x1d743ab81eb0e1a) (w 0xe6c024875b007e 0x2e603e86f10ebe 0xde4521889f0e15 0xbc47e41ef8b0e))) (q (q (w 0x21ec1ce86d70b0e 0xf4c0f585570d5e 0x1243ad81ef0e9a 0x1bc405c803f0eba) (w 0x4ca05cc75f00fa 0x7ac3a4874b058e 0xb941e841338eae 0xc14099807303df)) (q (w 0x7c4281836d04c2 0xe7c1ba83a30e26 0x23c3a688371002 0x1ac43078a6f082e) (w 0x1a9c40f86a9104a 0x1d742ab86af10f6 0x1243ad81eb007e 0x1d4c03f83968267)))))))) (q (q (q (q (q (q (q (w 0xf2410f80450476 0x1d2410785830bda 0x116024875b03d6 0x17a430582cb0c19) (w 0x114134863d0c7e 0x624281836d060a 0x20dc1cf874d003a 0x205c1ba83a30e26)) (q (w 0x179430787570e92 0x21ec35488250d62 0x207c17d81330d5e 0x2e43a785570d4e) (w 0x1f4378803f0eba 0x1243ad81eb0ebe 0x1fe041863a808b 0x1fc41b804503e1))) (q (q (w 0x1a9c40f86b10c1e 0x1243ad81eb0aae 0x1f437880b90e9e 0x6dc0ef874c808b) (w 0x20ec11d824703e2 0x7ac2ab86b10c1e 0x77e37880490eb6 0x77c27384850545)) (q (w 0x11240fa83af003a 0x183c35386a90eae 0xfc3ae85570d62 0x1243ad81eb0de2) (w 0xb3a00ec40f0826 0x141416281f3090a 0x1a9c40f86b10c1e 0x114209801d0aae)))) (q (q (q (w 0x7ac024875b05be 0x1f43af80b90e9e 0x7cc0dc823483bf 0x16040b9861d0312) (w 0x13ac1e841898bda 0x1243ad803f0eba 0x1d2400e81df0312 0x2094358860f0eae)) (q (w 0xfc3ae85570d52 0x4cc024875b03d6 0xb7c03e86f10ebe 0x1d3c022840f0826) (w 0x1f4378807f0172 0x1242c3875a803b 0x22da00ec01d007f 0x28dc022c74f00d6))) (q (q (w 0xf4203ec0490eb6 0xe9c3a6852b09aa 0x1243ad84370606 0x124445f80450b7a) (w 0x1b5a022c0490eb6 0x1abc43d8adf0ca2 0x1243ad81eb0aae 0xf4c385874c80ff)) (q (w 0x1d1c01f80450eba 0x9d434a40458792 0x1d1c04d88f68173 0x1c3422083d68267) (w 0x77e2ee874c8313 0x26c083807707f1 0x1d6c0f5840d03be 0x77e37883d70092))))) (q (q (q (q (w 0x1bc40ef80ff0311 0x10dc21e83028313 0x1d1c099818907ae 0x1c3422182428267) (w 0x626206845301fe 0x1d342c4899712c9 0x9cc164823102f6 0x2b3411d8681112e)) (q (w 0x1b5c0cc8097144e 0x7ac07f81030e1a 0x153413a88bf0eba 0x1d2c04b88ea82f7) (w 0xd4c1a7870d0dae 0x5ec2298459082e 0x1abc43d86a9104a 0x5ee024875b0302))) (q (q (w 0x89411889ed0475 0x143c29185650bda 0x7ac45f875d02f6 0xe7a0bdc0490eb6) (w 0x17b40e7850310a2 0x8ec0838231036e 0x1f414380970eba 0x624229844701fe)) (q (w 0x11340f5817b081a 0x1ac42f280450e8e 0x1abc43d86a7103e 0x1d6c099874f0302) (w 0x102c40b407d8092 0x244c31d8083012e 0x604353881f0e8e 0x1bc4024875b0e9e)))) (q (q (q (w 0x1b5a0bdc13300fa 0x105c2298101155a 0x1abc43d80970e1a 0x18ec48941898302) (w 0x1143a380730312 0x1bc4024875b0e9e 0x5ec3a6813300fa 0x1f622188b8808b)) (q (w 0x763af801d0089 0x1d7c022c5c108c1 0x206a099c01d0ea2 0x1d7c0998431045e) (w 0x1d32099c01d0ea2 0x1d3c1868013084a 0x109c218842d0606 0x1d6c00e87510ebe))) (q (q (w 0x17041f8417b8092 0x5ec00e87510ebe 0x144422e41898266 0x6243a680130e9e) (w 0x1243ad813302f6 0x743a8875f0b82 0x7442b87508267 0x10c4414417b8ebe)) (q (w 0x4c3a6846108c6 0x1243ad817b0e9e 0x1d7c00e87510b82 0xb2411b823a82f7) (w 0x167c3ae80f306ca 0xc3c369830307c6 0x4cc37885c103d6 0x4c3a7854b02f6)))))) (q (q (q (q (q (w 0x1243ad801d0ea2 0x1d3c216845d0ebe 0x1704024875b0026 0x4ce3af801d0ea2) (w 0xd6c1aa83270605 0x1d343ad891307a2 0x1d44024817b0266 0xf64378401d803a)) (q (w 0x21ec07184530e7e 0x1a9c42388130d5e 0x268c024875b0302 0x38e041801d0b3a) (w 0x1862099c2d10341 0x99c07082f3079e 0x114c227830502e6 0x159c49988130bda))) (q (q (w 0x21ec354882507a6 0x1a9c423825f0d5e 0x8ea070c41b0aae 0x15bc30c417b83ca) (w 0x1d3c4d18387060a 0x211c2ce87570e92 0x5cc357887b0d4e 0x1aa441285810bda)) (q (w 0x7ac024875b0aae 0x7ba0b9c01d0ace 0x1243ad830306f6 0xf420c4c0730566) (w 0x106c03f41999112 0x2004151407f803a 0xdd41d188370e8e 0xc1431d8083012e)))) (q (q (q (w 0x207c423887b0f86 0x1a9c357860f104a 0x268c0c086b10d52 0x1fc38681330e9e) (w 0x1d5c0f581890642 0x1243ad82df0b3a 0x60203fc01d0ace 0xedc344406580ca)) (q (w 0x606024875b0132 0x6043a789a300c9 0x1243ad801d0b3a 0x2a7a032c07f0de2) (w 0x1960328747012e 0x18bc53c832b02e5 0x159c3a780e3079a 0x29fa071c01d0836))) (q (q (w 0x236c55487531126 0x38c2f8874704ca 0x194386841b01fe 0x7403f86f107b2) (w 0x20a40cc40658702 0x1d4403b80490eb6 0x5b41e8406580ca 0x15fc24d875505a6)) (q (w 0x19603280490eb6 0x17f453f80110f5d 0x19418a874f07a2 0x196024875b0702) (w 0xc1c278833705cd 0xf442fe807f85aa 0x1243ad801d0b3a 0x1d6c032858681c7))))) (q (q (q (q (w 0x1243ad40658092 0x1c6038823a82db 0x1f020b9c2fd04f1 0x1efa0c0c80300d6) (w 0x170436941898936 0x78411d419990ae 0x77e11c823a8343 0x8ea0f0c2450475)) (q (w 0x76c11d407980f2 0x1d603a823a83b7 0x8ea0f2c5330475 0x14fc11d41ef8a72) (w 0x7e629e823a83eb 0x8ea08ec11d0475 0x71c12b41c18382 0x75e0eb823a841f))) (q (q (w 0x8ea08fc11f0475 0x76411d4127824e 0x87e492823a83b3 0x8ea119c9eb0475) (w 0x271411d423593e6 0x8e64e5823a846f 0x8ea121ca230475 0x283c11d42458992)) (q (w 0x58e0e38162848f 0x8ea12bc9c90475 0x217411d42618d0e 0x9ae536823a84d3) (w 0x8ea139c9550475 0x281411d427992ae 0xa3e442823a850f 0x8ea148ca730475)))) (q (q (q (w 0x156411d42a38dee 0xafe55b823a8567 0x8ea0a3c1470475 0x296411d42138426) (w 0xb1e503823a858b 0x8ea165c9750475 0x2a5c11d425384a6 0xb46408823a859f)) (q (w 0x8ea120c2410475 0x231411d42d394fa 0xbce0e3886e85cb 0x8ea0e3c1c711d1) (w 0x26bc11d40818102 0xbee184823a85f3 0x8ea0c8c1910475 0xad411d43058652))) (q (q (w 0x6ee0dd823a856b 0x8ea0dfc1bf0475 0x1a8c11d421d843a 0xae015823a8613) (w 0x8ea186c3bf0475 0x45c11d424b8496 0xc562f0823a822f 0x8ea0eec1dd0475)) (q (w 0x3043df423b9406 0x162c40443198f8a 0x6e457c43238faa 0x56c18e8594864f) (w 0x12d434b874e863b 0x18c034817a8653 0x118419d832882f7 0xca62e380d506aa))))))) (q (q (q (q (q (w 0x964096826d02cd 0x37c52680950e9e 0x1f3a04ac5090b8e 0x99409883430392) (w 0x1c6404581f103e6 0xdc417a85f3012a 0xe2c1c282ab0a12 0xca43d3879505c2)) (q (w 0x11c41e480d50642 0x21c4358860f0fa2 0x2c43dc85570d52 0xc041038252812b) (w 0x1ee40bd809501ab 0x17d405884710b8e 0x119c0e1409587ee 0xc7412785f4825b))) (q (q (w 0x1f34457853500d2 0x2064042808b094e 0x103438c826503e2 0x1e5436589d50786) (w 0xb7c35388470d52 0x183c04a815b0372 0x1ee406a85570d62 0x2162e380b108e2)) (q (w 0x113404283130685 0x124c3e740858b8e 0x117c19d8341093e 0xa04120835512b6) (w 0x94c3a784d509ae 0x145c12486b30b2e 0x22e2e3828f0aea 0x9242cb89d509b5)))) (q (q (q (w 0x10cc22d41318b8e 0x13640c1828b0502 0x15dc045813102be 0xa3c13485970aea) (w 0x2c42e380850492 0x9243f54085812a 0x432045c5c703de 0x21604287a7095a)) (q (w 0x171c04285350fd5 0xc9c2fa4085812a 0x22c0428225049e 0x155c35885e5012a) (w 0x2c423887b901aa 0x1f3c1e587a6810b 0x22e180849b0966 0x1aec04ac4b30f4d))) (q (q (w 0x22c3bf820700ea 0x23fc2fa408b8602 0x2142cc87b90592 0x21625987a70116) (w 0x12cc04282870f4d 0x22e06084f4810b 0x1abc260887b01d9 0x2b41ec85570bda)) (q (w 0x2b6118820703ce 0x2c618c800f0f9d 0x2be0348231015d 0x11842c980f3052d) (w 0xb5452840d5885a 0x21b4059859681db 0x213a086c59d100e 0xb542a783ab0a4a))))) (q (q (q (w 0xf6435088e68263 0x214c1c6800682cf 0x164c469842b08de 0xfb41f083790606) (w 0x6941d140078e16 0x5ee423881f055a 0x12d429a80c70e99 0x185c3df83190d8e)) (q (w 0x81c0f940c78632 0x3c01141838372 0x143428e81a08047 0x70e1188a20834b) (w 0x244a0e4c5f50e09 0xb7c24e87f90afa 0x12cc3c580cb0736 0x154c162823683df))) (q (q (w 0x80e07f8202846f 0x1e2a120c5bd0649 0x24a20f7c1ef12ce 0x3960dc81f301ca) (w 0xbdc17e840902b5 0x215c187886684a7 0xb0411a4269885a 0x8d42948080846b)) (q (w 0x1f5422684fc8103 0x1f3404587d4846b 0x15e2045c7d50c46 0x9c0c7426d8206) (w 0x22c3ea85470182 0x63e04e86248117 0x22c3a780c1067d 0x8b8faa))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,71946615422696261561003922486337019922),(1,51509329287318229720836267813145559046),(3,123709488275657),(7,16979255381),(9,123703179010133),(11,1135033013669011604),(14,11275321384),(15,1071983720276615343),(17,8322211925),(18,9372054001961546399910),(21,14295310388),(27,386578382959305066761281567924922548912145),(30,15099961385),(31,13423149096),(33,1148553160010686621),(34,140202833854672),(36,16711483432),(38,113260906021007),(42,7674773363057562321032),(43,9445872510600736366805),(44,62568921720526025079791752),(46,319785262370709525),(47,38388006895679902000422967),(48,124824616379946375282081811),(50,14295564328),(53,139102516093015),(54,846779399838072853249216651270),(56,10537312308),(58,1220660),(60,14295408692),(61,9371846775896218968120),(62,77078245480468785201930390),(63,1144041314314805449),(64,15369674804),(66,1013427578130604118),(68,1787976885251530775),(69,14362280022),(73,2324532965810767020038),(74,117661166936150),(79,67),(81,120958896808086),(86,309521583406448604964677025821),(87,2535516627715255774469068064808989),(88,9335088446873300566118),(89,140204712976573),(90,4686036011199792324653),(92,140202162675895),(93,986391135013683357),(94,16980386007),(95,16644374580),(96,2040039),(98,4021840607618468560902),(99,139102448828500),(100,1035945575529873544),(101,136354743648329),(102,348491185511887624150328490133851754299561),(105,123709689503942),(106,1153061707440644297),(107,1585320401323089999),(108,4686036011202275409976),(112,2576175541247500678892082182946847),(113,118210990243880),(114,93693817303197135623413787),(115,127005875339414),(116,63477573991950504935607605853692813374),(118,1040449725382860996),(119,77380661420849021262217422),(121,1040455223679312073),(122,932349587141902486),(125,1040433780048076967),(131,140200014921878),(132,1121512868938063999),(133,38387453493353840409575455),(134,77078171648469690242531448),(136,51177732271744540592822693277680771078),(138,1315106069726691365),(139,125356607479860),(142,11342749748),(143,125905424130100),(145,15436906617),(147,15369281588),(150,1099005318040985764),(152,9408879931166014693577),(153,118211393167519),(154,1585336894332592145),(161,126456052457639),(163,15369429044),(172,224307217989731),(173,140752589652175),(174,37480611401557445557133340),(176,11611021454),(177,1135011021691519029),(178,12544348973408069525572),(179,314474552489441279634735104029),(180,12483674284),(182,11275272232),(184,1139536064413335652),(185,1148544363515273416),(186,38388006913699798202359863),(188,125907236167853),(189,1022608292601703232821229182998),(191,10537320584),(192,558512881428783188),(193,11437526291494960676886),(194,1144031963700273247),(196,126458065264724),(197,14093884496541143916583),(198,2576175536713696768907899732140064),(199,14362787998),(200,1384500),(201,1031438677636096136),(202,139654017433777),(203,17181302951),(204,140202833797327),(206,115154870354291436691300407),(208,1098976176620339252),(210,135800693096500),(211,1107986125593895081),(213,140749770563729),(221,137999716352052),(222,136354878521464),(223,116009483796532),(224,12282388532),(225,14020088513048594522141),(227,623986465153303137287483596850),(228,9150598488138068492316),(230,71947000835519243399077335061850406930),(234,77380661434359820144066734),(235,103915862663220),(236,134702859329588),(237,103365100077108),(238,139103590228020),(239,12685107252),(240,12684992564),(241,15302197288),(242,16712114228),(244,14429905032),(245,11274756136),(246,1153060606586691772),(247,136347495505974),(250,16443416628),(252,16443547700),(253,104465886920854),(254,116011228913830),(257,12987079838376688607261),(262,1108009218089869462),(263,9298010295745312423989),(264,1040457422434017446),(265,9445881510100389396532),(266,1040432130780553366),(267,16711983287),(268,8191210156572640796814),(269,136350716731432),(270,12617809972),(271,1121496923536261172),(272,1139537163924217958),(273,9039760383413524357277),(277,7707625167344263710334683779022877),(279,123709890871453),(281,12617588788),(282,123709420404822),(283,1098996518860693556),(284,16376021044),(285,1286196),(286,572004985190408223),(287,1720444884831682607),(288,1148557009576452269),(289,125906027970612),(290,140750240227380),(291,124805576818740),(292,16980090932),(293,125906363686964),(296,1711436584052219964),(297,9445867996554674692252),(298,38387896215219308503482400),(299,1098976175546507316),(303,1720444882952609823),(304,968378385771446324),(308,140202833797325),(309,9445687775043271245840),(310,37782510914157413711192081),(311,17114325164),(312,12819292332),(313,1148541612856606772),(316,140748159852596),(318,38387195225412265564250143),(319,9408965508355497320620),(321,1148544913941913775),(323,1646644),(324,1112515566226948150),(326,4612176960270029619269),(328,140754200223796),(335,1720444885033148487),(336,32040223973969267557728325),(337,1031424931324395572),(339,9408979024645091754056),(342,124825059254940277282226198),(344,940932357460513302051048456261),(345,14295572532),(346,16912449588),(351,1187892),(354,1107989424464273460),(355,136347495497780),(356,562996686424023069),(357,140754602500148),(359,139103321620532),(360,139099563597876),(361,16711868468),(363,125358754791454),(365,126457260597391),(370,140752857669684),(371,13960290502),(377,623996741022769880327166271538),(378,15053020595190753755202),(380,136904298651700),(381,117111478427700),(383,120958896808081),(384,15100870713),(385,14631420108),(386,125905424138292),(387,1071983720276877513),(388,1098978925734953012),(389,63140865403073370046819094581903245318),(390,117110270623796),(394,125907571646516),(396,116556286443604),(401,76775940094459898951041109),(403,93090424327065744735379485),(406,14295474312),(407,139102516748445),(408,1745032),(420,110514207367304),(427,119860794826897),(428,123709689569425),(433,67707446857794294348103816),(436,123159329702032),(441,519972560624343499849060016147181626384428),(443,1040449725517078711),(447,113945944395045975534002214),(458,134154714497225),(460,14295834774),(462,1585320401322631185),(470,14294777872),(472,9076834030390989095062),(473,1013428127551529110),(474,12684861492),(476,1031439227391869092),(477,77380661434359820211380431),(478,125359358943328),(480,1148554259522117752),(482,8449622215536196337870),(483,77077544251975361669415054),(493,2535563671855448907461402672087084),(495,139103053660317),(498,4686036001307275018300),(505,9445881518899100082366),(514,1135030266232471708),(515,140202833830071),(520,88558502237201202464522306),(526,631423173033954123608812273836),(532,12685000756),(535,123709488152735),(540,1108005919286091926),(541,1148555360443572383),(546,125906632122420),(549,122060220711091),(552,9445881510652964200638),(555,9298113844446847803421),(562,140749233791140),(565,136904567234729),(566,1153061707843035311),(568,1139528367697477686),(571,129757741613220),(574,15827743311141397766173),(576,124826276911211769093611602),(577,63473212927221098099349964316182241324),(582,9150490359409638965264),(593,1035951070872805472),(605,4612240021110173220910),(609,12282224776),(610,138553901154425),(611,134702926586022),(620,1153060607593390253),(622,138554371571884),(626,9408956492909435781240),(628,9150233644883486449693),(633,15385147554160190070813),(636,4686035998007800537108),(637,92362802389045),(639,136903426236500),(640,69124845785955813886201519312262709279),(643,14429905044),(645,711654512695975969),(649,9445881493608049737744),(653,38388006922706997926920272),(656,38388006895683748143276049),(662,139104664338552),(672,37783433305411993446514748),(685,4612231004563794493493),(686,109961766969374),(687,38387896215218206508572701),(688,77380661425339424065429681),(689,2097401),(694,262463237744594294381817946130),(696,92369446707228),(710,76473708666588282231717918),(711,138551887888505),(712,1153060607929000143),(713,123709689569481),(715,1153060608667254972),(716,138552828133500),(719,9445881518899636953303),(720,4686035998007800537158),(722,9408956494009484279928),(724,15436677241),(726,1544803399852851260),(727,103365905580191),(730,1153061708313116862),(731,12544348973407935283220),(733,6715317451105015078933),(737,125358553489492),(742,15436677288),(743,1148541614937563349),(744,77380661434362020106969276),(745,218257487446022),(746,37782326446705681700921364),(748,126455112081448),(749,114362699792520),(750,36573585135077930163240989),(751,126035128795207673676472340),(753,139654687866976),(754,3547445),(757,954848891298914397),(758,4612235524108555092024),(763,3514653),(764,3547421),(765,1022608294668062850242652594198),(767,232759024547746369773009969159),(768,3350817),(769,16040198287),(770,57126431012789236640964640),(772,3252519),(774,6288274916704792318260057989103622),(775,3547447),(776,127005875388591),(777,1783483730447679532),(778,8486515701484524347494),(779,116561655308372),(783,37782326446705681499455508),(785,16712122597),(786,150),(788,1139533865389334624),(790,232759024547746369773009944598),(793,309514329740872988338164072470),(794,14429708436),(795,15089819494550180372486),(796,136904298913844),(797,13490167958),(800,32038969451239472898392070),(801,8486204891529061244949),(802,1139528367697264668),(803,8412417914134711410709),(807,139651399532665),(809,93091900341310668878880788),(810,860288146155643045),(814,125357748715641),(815,1531277205459083284),(817,15385147558010427047996),(819,1153060607593439420),(820,109963377582134),(821,1148541615004565708),(822,140750240465053),(824,3468402264857574031380),(825,933476609773169363827777011767),(826,123156577591392),(828,1117012568181407864),(829,1040457421293019302),(832,124807321936022),(837,14130485214428430483478),(841,109961632751644),(842,118211661512887),(844,1761439),(845,1035953273654157408),(846,37782916796576829731733536),(853,1697926886896533596),(854,134154714497172),(858,125356540370998),(859,15302459513),(862,138553766936697),(867,125358553636948),(878,119687567288493311217205314),(901,14765695177),(903,126454441386014),(915,1720444885033271343),(916,1108016365720846375),(917,1711437685778645052),(918,12987079838376689066064),(920,1720444885033345086),(921,16711983319),(922,12987079838376689066057),(924,113945723002602888676941831),(925,118210252169382),(927,14295474326),(928,12282282143),(929,139103322202327),(930,314474552489432272435614580767),(945,4464526443738177241144),(947,14429708424),(949,9408979025751919280343),(952,38387896242240905932324934),(956,12483698857),(968,1040435979809603750),(972,4464503925739234983958),(973,29319919496391666742583325),(977,1148557009576845532),(983,1040457422299799716),(984,117659019452502),(993,1720444885033345118),(1001,14647097636781151133702),(1014,115465033918169381509677135),(1019,127008962683049),(1024,846844682090599971607034609671),(1029,141303955308668),(1030,126456051998774),(1031,1531274456545533971),(1033,1720444885033271358),(1034,14093884498192558907423),(1035,1540282755446382614),(1037,140202833838288),(1039,3383639),(1040,3383607),(1041,14093884498192760234015),(1042,3416445),(1043,29319919527919614859411478),(1045,1108016365720461478),(1046,1585320401322614801),(1047,1107986125593870486),(1049,12986944728737324965905),(1052,2040021),(1053,11437526295343385714710),(1054,1153045213960839369),(1057,15385134050509878386741),(1059,3383679),(1061,38388006882168002063015965),(1062,38388006873161902319960095),(1063,1148544913740783817),(1066,12819202207),(1067,140202833797328),(1069,123158725075040),(1071,14020088513048997437500),(1073,1585389670891126816),(1075,140202833854684),(1076,3121461),(1078,141295700902008),(1080,3416405),(1081,29319919527918515348176916),(1082,11363739315200122454036),(1083,29319919527919614859722784),(1085,3514721),(1086,1139537714687090857),(1087,93694961005834405560000519),(1088,3449173),(1091,240188780772708476631948460052),(1093,932341889620869256),(1094,1720444882952609847),(1095,1351828),(1096,15385147560759206117436),(1101,139104663568468),(1107,140754200461495),(1108,140754602557599),(1109,7748722306208515335563014614532116),(1113,1148522370866495638),(1115,1139528367697362984),(1117,112713432350856),(1120,927845989125062799),(1121,9372081032905025372348),(1124,29319845709414273399390228),(1125,3514709),(1127,140202431144134),(1130,116010759012502),(1132,140200350507184),(1134,77380661420849018577420432),(1137,1139536614974324900),(1139,14020097521897922011165),(1143,15369691349),(1144,4686035996358868451388),(1148,1157562007659987028),(1149,9126993941),(1150,1286280),(1151,1646749),(1153,623985860247671464507285610546),(1154,11437373172956122243091),(1155,4686035992510107934751),(1156,140749300818077),(1159,4686035992510107918365),(1161,16644636840),(1162,1139547059529613432),(1164,29319845718422569682706454),(1167,37783433305410893599178784),(1169,12685000861),(1172,11437260579666835972134),(1174,38388006895682650443800607),(1175,5152256973057601479186210794143804),(1178,12544222866021097578525),(1182,140749300924575),(1183,16040902799),(1188,140204578291884),(1189,16980091054),(1193,12483698833),(1198,9408839379524156366998),(1200,819734303528853558),(1204,113260906135695),(1208,8523296573793340145704),(1209,1720444884832018526),(1211,109960827248721),(1214,140754602655916),(1219,136905574064343),(1222,9445881522749001547966),(1224,6715317457704702353462),(1225,1098995421160833117),(1227,125909249728676),(1228,38388006873161902185701407),(1232,140754602557597),(1234,129359674799147903906914324),(1242,1114135),(1243,1116992766971650089),(1244,1878069770868981820),(1249,38388006850642804537008148),(1254,14093884498192089145375),(1255,2040033),(1256,9298190445227428446344),(1258,1153060607928934601),(1261,17114833065),(1268,140200014921894),(1272,136352864600105),(1275,136354877866025),(1276,136354743648297),(1277,1035945576267300947),(1279,32040297805993102333558828),(1284,1107986125593763990),(1293,17180385341),(1302,140750106206367),(1303,16644866089),(1305,1761463),(1308,14093884489946423025695),(1309,105011816611870),(1313,1148536116574019785),(1316,1148557009710989502),(1322,210015244607582),(1326,9408947493957323702462),(1329,1040449725382860936),(1333,9297978721614351212598),(1335,12618009843415648755743),(1336,1013422629590696072),(1341,1720444885033402462),(1344,29319845718422571293335581),(1346,131407076196551),(1353,1153045214564835529),(1357,15348263095205010047063),(1362,16980582625),(1363,1585320401456832529),(1365,37782510954692559136620573),(1366,1212561),(1367,140750106230943),(1370,1720444883556876350),(1372,2089209),(1373,140204712960191),(1377,1157562008867946598),(1379,9335169517714511872120),(1380,14093884498193632993367),(1389,131406002454727),(1392,134155184283858),(1403,1148557009576755357),(1407,206716306645045),(1409,1076464776828543126),(1410,131407076245671),(1416,16980582615),(1418,1384596)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x81c0e3806f002d 0x1f3418a87f70372 0x126c25387a70f9e 0x1f6404589db0966) (w 0x237200bc08b0f62 0xb92140c1bb034a 0x8243a781dd0b96 0x49c0ed41dd8aae)) (q (w 0x20b2145c071076a 0x21ec3e586fd07aa 0x2143dc828b0d5e 0xafc371808b0102) (w 0x155400b859d03ba 0x2060458081010a 0x1dfa0eec49b0f9d 0x5a040c1470102))) (q (q (w 0x17b2145c77f0b3a 0x8c43c6428f87b2 0xae417842978dea 0xf642ef42c18052) (w 0xccc18142e18462 0x14ec23982ed0622 0xa41bd85250572 0xae629d83950582)) (q (w 0x2972160c6ab0aad 0x169402242e58a32 0x12424d875a808b 0x19403f88b68093) (w 0x168a189c01d0b3a 0x1a9c160884709ee 0x4c3a8855707a6 0x1d742b380e30e9e)))) (q (q (q (w 0x1d6c0f5801d0626 0x7ae032874d0182 0x34e16a80f301a5 0xcdc00483b906cd) (w 0xaf417382ed06ae 0x34e06982d5060e 0x1243aa81eb007d 0x10341be83aa807f)) (q (w 0xfc06982d50a9e 0x1d2c060821a8093 0x49c10e40498092 0x12602485d881a7) (w 0x12602480e30e95 0x4c3a884150039 0x1d34024874f007e 0x20ea00ec16d00ca))) (q (q (w 0x78a00cc9290032 0x3c042401d803a 0x15c181403f8702 0x27541f782b902b6) (w 0x158c3e240498b8e 0x15e2e380c70936 0xfe007803f0469 0x5c2024c04900ae)) (q (w 0x14d444d80c7092e 0x2f401f80490a6e 0x15e2e385908093 0xfc3d284a1018d) (w 0xfe02b8049017a 0xfc05e89cf1229 0xf1435b403f80ae 0x1ac3d383790e86))))) (q (q (q (q (w 0x15c55287b280af 0x3c05e87a680af 0xfc02480570f4a 0x32a032c4b300af) (w 0x31e0328057139e 0x12743fc887d0199 0x273c48a8ac71226 0xfc02485c7018e)) (q (w 0x19405e852d00ae 0x211c0c58928807f 0x72024c2631042 0x15a442f4057896a) (w 0x111407d830480cb 0x336535877c818f 0x38e2f584570e0d 0x3c207dc9910ef9))) (q (q (w 0x1b8a026c0f5009a 0x100a078c6e1001e 0x22a07ac2f705fa 0x20604087cd094e) (w 0xde403c81f50d59 0x16fc14840798102 0x56e0ab801c824f 0x14020b6c0750155)) (q (w 0x4bc2c281b7104a 0x87c3ee81a10f02 0x12e43f180c103ca 0x5c60d281bf0ace) (w 0x49c0c5c4b90fc5 0x1bfc1ee81710fce 0x9241da87a9056a 0x8cc014801d044a)))) (q (q (q (w 0x1c6c0b680270012 0x2043dd80750c6a 0x9cc2d9417180f2 0x11e20d0c42d0b82) (w 0x12e425887ef03f2 0x91c005801d0c72 0x90c32e41bf8012 0x1b0c30781f1036e)) (q (w 0x9941ee85670b0a 0x1ecc38a86f90f6e 0xc0431c81bf0ef6 0x68411983b5044a) (w 0x68600481bb034a 0x6843e284b90f49 0x2ac15a86350106 0xa1c00e8507014a))) (q (q (w 0x5c431c8b15059e 0x1e603c808100ea 0xfca0b8c3b503b5 0xc4417441a18a96) (w 0x1c40b841a5862e 0x26c13a826080e3 0x1c5410186f882e3 0x6fe0c88056836f)) (q (w 0x76e3d283d50df1 0x1eac06084950f59 0xb4c06541e38f66 0x2040df828703c6) (w 0x28b40cb842883cb 0x1e2c0a9855f0e42 0x8dc01387050ace 0x1c439988090b96)))))) (q (q (q (q (q (w 0x15fc0f281f9023e 0x20403c81bf089a 0x32c12480d280e3 0x1c415a8b110f66) (w 0x1c604081bf050e 0x1f141ea82d10e09 0x38a069c2b31622 0x20403880d30476)) (q (w 0x2fc03c82b3037e 0x16e2038c08105a6 0x90c291844b150a 0x34e03a854b050e) (w 0x34c08fc4950fdd 0x49c0f087f904de 0xa4c2d581a281a7 0x5040dd804b11ba))) (q (q (w 0x10a401380090042 0x2ac03a81e104de 0x34c220843d00ea 0xc7a004c1710a96) (w 0xd441b4869d0996 0x1437384050f66 0x8401580290016 0xf64112844d02da)) (q (w 0x3fc2728249056a 0xed438284410e42 0x148c11c4005824e 0x13b400285b90a1e) (w 0x9bc214854b0012 0x204038807903c2 0x8cc0554005837e 0x1600280750013)))) (q (q (q (w 0x2e12485cb0489 0x1c1408183d90c09 0x92440383b5000a 0x2c373404b9012) (w 0x11340f088550096 0x1eec20b87168017 0x1c619187c48097 0x1f8c03cc2090479)) (q (w 0x952040c71b0f02 0x34e2b3818501c6 0x241c00e82b30f75 0x1f9c38d87810102) (w 0x1e43be4081800a 0x2aa03cc7c50e2e 0x273c489402b8056 0x1e43e440e3850e))) (q (q (w 0x1e9425987c480f3 0x127406387f8824f 0x49c00982c70196 0x78400285c90056) (w 0x31e07182870012 0xe6c0a6893d0139 0x1194214409d83c2 0x1405580a5013a)) (q (w 0x27600480e3018e 0x240f0826f0539 0x162406b822a818f 0x76411c40e387b2) (w 0x1de44a9828103ae 0x77c0f0826f018e 0x1d1439040c78012 0x12d43c588090016))))) (q (q (q (q (w 0xad41ec83530206 0x82406c400b8492 0x2c37386eb0db6 0x92415a822507b2) (w 0x2c2b887048017 0x24bc1598563003a 0xad41da8225000a 0x12d43f1400b8492)) (q (w 0x5062b1801d024f 0x2e00587bb0566 0x215414e87790281 0x1bfc1ee89990e36) (w 0x89400287e70f02 0x2c0ef81e1076a 0x92415a809d018e 0x6744b041418012))) (q (q (w 0x159c20a85850a82 0x224413414d87a6 0x12ec26886130826 0x40c48f869d0ad6) (w 0x1e3c38486eb06a6 0x5041e9814d100a 0x1404f800b06de 0x92415a83b5044a)) (q (w 0x10a40c380c7013a 0x2a04392400b8012 0x614478878f0e12 0x2261b7839b07a6) (w 0x1bfc38d83dd1331 0x22604487e70f02 0x244a040c5630101 0x742b1807905f6)))) (q (q (q (w 0x34a03cc00504f2 0x1bec3e4826b01fe 0x22404080790566 0x14413c824504b2) (w 0x894002839b0016 0x2412482b5076a 0x1ea2005c0c7013a 0x15044974079893a)) (q (w 0x89415f828712ee 0xad400284150ace 0x167401583b50492 0x4740ab40818012) (w 0x2fe0c880be8113 0xa1c063c49d0f6d 0x2fc06085bf1586 0x1e2040c00b0102))) (q (q (w 0x20406087dd050e 0x9c0444079813a 0x1e43f182930cea 0x2404e800b0102) (w 0x128c125869a8017 0x51c24c87da80f3 0x1f8c2a382c5003a 0x10a430887dd00f2)) (q (w 0x1e600581c10012 0x206005888f043d 0x20c04b89190e41 0x14005836f0142) (w 0xa400483b50e0a 0x2043fc84a50f66 0x92415a80790bd6 0x242148611076a))))))) (q (q (q (q (q (q (w 0x1e600e800b0382 0xc22040c4ff0f89 0x20403c81a70a1a 0x2c0e080090852) (w 0x2c151811680f3 0xc3203cc07900ae 0x1e60058079111e 0x2062e082cb0425)) (q (w 0x1fe408f81470015 0x70400484290c22 0x226005807905f2 0x1ef438b842107c9) (w 0xad411280970056 0x4c00580090492 0x27600280790112 0x20bc050850d04ad))) (q (q (w 0x240f081c1013a 0xa8c02b409d8016 0x1f24044800b013a 0x1844040802b0f7e) (w 0x1e404480130852 0x14004800b0382 0x2624f801c800b 0x1b42002c0750009)) (q (w 0x146c0318353155a 0x1c241e9841509f2 0x158c2e487030dfe 0x592005c0c11572) (w 0x21c4412864b0562 0xb34364834d0c6e 0x12743b889730a36 0x10542b383d306de)))) (q (q (q (w 0x2ab4372402b89f2 0x24a02bc0c106a6 0x211c1cf85a70036 0x15c3968683103e) (w 0xac3fa85a1031a 0x105427c806300ce 0xdbc060809f0ace 0x23fc063401b87a6)) (q (w 0x158c002801b1586 0x2e00580c11572 0x6e060849d0fb9 0x126400e40578b92) (w 0x188c08487db00eb 0x1f9c2a380570f52 0x172400587dd0f02 0x2ae41c080c10ac6))) (q (q (w 0x15e11889c28017 0x1e6002890f0015 0x14bc040c4950fe5 0x1ff43c785c9114e) (w 0x2ae406080790fce 0x133410b87f280f3 0x1b04473878f0b12 0xf7403c89351196)) (q (w 0xdbc002800b0462 0x11ac3f9400b9572 0x1edc24f8495003a 0x1404f802b093a) (w 0x23fc321402b9572 0x1ff402f84f90f5a 0x2ae406080050056 0x2ae42f1400b8016))))) (q (q (q (q (w 0x273c00d402b8016 0x4243d4401b8016 0x2c1c0801b139e 0x127c3ee401b8056) (w 0x6c00e800b0182 0x4240f1400b939e 0x2b0a00dc3810aaa 0xae2b185bf0102)) (q (w 0x2c04587330182 0x1ccc00d805f8aaa 0x2c045800509f6 0x6c01540798aaa) (w 0x2c04580c10e66 0x394067401b8aaa 0x13cc4d286270bee 0x1c04323823101fe))) (q (q (w 0x12ac3ed871d07a6 0x12ac3f4402b825e 0x1732015c8ff0056 0x1a6404540818182) (w 0x1ccc01585550016 0x1400d801d0102 0x1554005808b0182 0x159c0e1401b80f2)) (q (w 0x6e4e7801a8057 0x28cc3c284950f05 0x22c00d80c10e66 0x59a00dc5550016) (w 0xce402740798836 0x57c0d8816100b6 0x12a400d40218042 0x22c39982d6809f)))) (q (q (q (w 0x20602785550016 0x24b428d8a330f09 0xf4c1a780810836 0x1554005808b0182) (w 0x261a02fc05f0036 0x3043ee87e90a5e 0x6c027805f093a 0x2e2aa800b0116)) (q (w 0x1ccc08480750fe1 0x8c04583810f6a 0x127406087fb0aaa 0x8c0458b110ff6) (w 0x6e00580c10aaa 0x2c00d880b0ac5 0x127408487a48017 0x2c18c856311f2))) (q (q (w 0x155418c80090aaa 0x72004c8390016 0x23c156400b82a6 0x13e2b985d08037) (w 0x2c202fc0230301 0x152c2cf40758442 0x2262a483ba8103 0x8a045c43d0261)) (q (w 0x15cc3b540938b42 0x2c60ba8022813b 0x682057c0af0045 0x3fc2ee40bf84de) (w 0x31e15284828183 0x11f2067c2050399 0x159c0e186c106de 0x6b400e40d38046)))))) (q (q (q (q (q (w 0x4260d7801c81cb 0x7208bc1190039 0x6cc00e41198352 0x4be0a4801c823b) (w 0x72098c14b0039 0xc400e402d805a 0xce019801c8063 0x72013c0270039)) (q (w 0x4e400e4137826e 0x46e08d801c8273 0x72090c1210039 0x53c00e414182a2) (w 0x760aa801c8293 0x4fa09ec1450279 0x5140da413f828a 0x52e09c848e828b))) (q (q (w 0x52a0a6c03305d9 0x4e40fd414b8aa2 0x6e094801a829f 0x8442cc81210f5d) (w 0x1af42c784c5096a 0x1e4408b827082a3 0xaf44e841538016 0x4e44f441558242)) (q (w 0x52e16c814a82af 0xcc20b0c2070009 0x2b6c00f4165804e 0x7e09d86b70cf6) (w 0x80412c852701d1 0x4e42fd808303f6 0x3a6423881f0aa2 0x1adc00f84670049)))) (q (q (q (w 0x12cc3bd89710aa2 0x82c103839b0b3a 0x1a9c25a80e8803f 0x8f43bd84210aae) (w 0x16a400f84b30e2a 0x122c0cf873a803f 0x4ee09c8467004a 0x26c2a986950761)) (q (w 0x45e08b814882cf 0x2aa06dc22501b5 0x9c055416d8066 0x2e605c837682e3) (w 0xae400483bd0fc5 0x119c090899682eb 0x61601980a88303 0x54a0c6c2db01f1))) (q (q (w 0x39408c8169038a 0x23520a9c139003a 0x64604d83770272 0x50e0ad81430015) (w 0x7ec10086550039 0x2424d87e2832f 0x67e090800a833b 0x4e400487e3077a)) (q (w 0x686013819d0fba 0x155c3ed820b028d 0x12bc0d04147895e 0x7a0d1c0090fc6) (w 0x207c40b87bb0572 0x1a9c21080df000a 0x243f181a1028e 0x39c0b58640834f))))) (q (q (q (q (w 0x69c041808d010e 0x1e5c210872704be 0x51c35388470fbe 0x1f940ce87dd0342) (w 0x243f1839b0c52 0x1ea2043c1a30fb6 0x1454092812d0972 0x25c10a81a30fb6)) (q (w 0x1f8c0d080870e36 0x28240ce87dd0012 0x1544043871b012e 0xc2a043c19d0fba) (w 0x223412e8229120a 0x240c5408d8ace 0x1ea40ce87dd0302 0x27fa073c7bb0572))) (q (q (w 0x12439c8843011a 0xdbc3f68005016a 0x1f7c3cb846901ce 0x1ac4307819d0ace) (w 0x211c40f86a9104a 0x1e040b085570d4e 0xe6c31487e5010e 0x612046c0090fc6)) (q (w 0x12b430687a90106 0x1824073c161095e 0x159c35380490c26 0x1f6c0dc80b50fbe) (w 0x155c358860f011a 0xe6c31487e502c2 0x1f8c0ce80870f02 0x4640b441258012)))) (q (q (q (w 0x96405b8041052a 0x21fc03980db01ba 0x1eec09286ff0032 0xf241ed82250462) (w 0x1f7c26685810e56 0x2094358860f0e36 0x2d404687db0d52 0x159c35380490372)) (q (w 0x58411e87970aae 0x243f186290fca 0x10604387810736 0xa7c1d1809101cd) (w 0x184c3048041083e 0x207c358860f0fbe 0x2d404687db108e 0x159c35380490372))) (q (q (w 0x21c3c081610aae 0x243f186290fca 0xc2a020c19d0736 0x8a420f89050032) (w 0x1e5c020888d04ba 0x1ac430785670fbe 0x1a9c42386a9104a 0x21c3c081610aae)) (q (w 0x1f8c1cd86290fca 0x1f72020c0050012 0x21e00487e30936 0x82046c17510b5) (w 0x2409340218076 0x39401381168077 0x14542938529083a 0x216a06dc1570272)))))))) (q (q (q (q (q (q (q (w 0x37600487e30066 0x1e643dd40e7936a 0x119c24782c3011a 0x1f8c02087e70a92) (w 0x58407383bd0012 0x1bfa046c0090fc6 0x284031806f0ca6 0x23409481830106)) (q (w 0x1ac42f2860f01ba 0xe6c31487e515fe 0x12d400487e3000a 0x20aa046c0090fc6) (w 0x36c0ab813909da 0x1e0401d80db8a92 0x21c02087e7011a 0x10609c867a8077))) (q (q (w 0x1f2a005c1970015 0x43c0a440878076 0x3761bc8394811b 0x20604082690605) (w 0x13b4073c0e502d1 0x16cc2da829b0af6 0x2fc13d8020822f 0x9a4181836508a2)) (q (w 0x2fe216819910ae 0xc0a040c1990101 0x496134819902e6 0x164a093c231064d) (w 0x51e230845d07c2 0x20f40a384310cd5 0x135c08d8474828f 0x25a402941618a6a)))) (q (q (q (w 0x56c00e817d1116 0x25f2029c02d0212 0x16f44d0824f01ca 0x50609481408213) (w 0x39408c826f0cd9 0x197a0b5c5c11342 0x9442db41738396 0x5d61e98871104a)) (q (w 0x16c408c819b0039 0x16f42b98abb03aa 0x1c0c17087fa82fb 0x152c47f817d0c86) (w 0x5520bec7dd0066 0x1d43e7865f00c6 0x2bfc354887102fa 0x126c3ee8785040e))) (q (q (w 0x1d609185a90066 0x170400980810109 0x47414a407580ea 0x1d6519807482fb) (w 0xcc064c2bd0191 0x1d603a85a90246 0x56a0c1c0130109 0x12018c11d0062)) (q (w 0x32203ac18900ea 0xb72064c0331466 0xcc04085db04a6 0x164c2a680430b82) (w 0x12c00d4043880e 0xcc454801d0e2e 0x26c013800a8037 0xaf40a6400b8272))))) (q (q (q (q (w 0x22ec181404b85aa 0xb5401988cf0116 0x31603380c48103 0x19a413a81390e75) (w 0xea4054418980ea 0x39409889490b72 0x122409b8923052a 0x144a098c5490916)) (q (w 0x2cc37c81db105a 0x62e3da85bd0212 0x13c21b83df0805 0x2cc29a809d0f46) (w 0x62a027c5bd0112 0x1abc43d80750966 0x2572044c18915fe 0x46c0a0409d8132))) (q (q (w 0x964137892901ca 0xe7404e87148283 0x39436f85ab02d2 0x248c14a817d0532) (w 0x81c0a0813109da 0x1abc43d86b10c1e 0x240c35b846715fe 0x2242bf83d30966)) (q (w 0x6240dc820700ea 0x22603a808110b6 0x7f429382410839 0x4e40ab846d098e) (w 0xa2c04ec5bd04ea 0x22403a80230b32 0x1b6c08088768263 0x74247811d0586)))) (q (q (q (w 0x23ec4134141882e 0xdbc1a9810110e6 0x14c1374157882e 0x248c0ab86db02fa) (w 0x152406f8141026e 0x88c096405386de 0xa54072812f02d2 0x1c440cf81371246)) (q (w 0xcc2ce80531476 0xc436d405388ce 0x187c342810f105a 0x16ec14b86f502ea) (w 0x19a41e986b500a6 0x1d406d80870efe 0x14e098857f0112 0x4be32f806302e1))) (q (q (w 0x2bfc3548871002e 0x16740448053010e 0x170404080be802f 0x1d400b818300a7) (w 0x13c3634017800a 0x2922044c01700ea 0x9bc1a9810310c6 0x6c08e80e50dc2)) (q (w 0x2243dc84b30f4a 0x2bfc35386af10f6 0x4243be86fb040e 0x1d42a485bd013a) (w 0x185a00dc0170f76 0x22600b80750102 0x1bec25988ff0f49 0x1df404487b9015a)))))) (q (q (q (q (q (w 0x1d400d87c701b6 0x1d200dc0170f76 0xfc00d408981b6 0x6c0298074813b) (w 0x22a42b081168213 0x152421a827b0876 0x5b43d241178b82 0x72432980630966)) (q (w 0x6c2aa810902d6 0x1df457f86b10bca 0x5c04e87c70112 0x2c0c13f4017800a) (w 0x5a00dc15f050a 0x156c3094017896a 0x22604f880f0ba6 0x2762e080d5017d))) (q (q (w 0xc1c10884ed0279 0x254c49188d8817f 0x41c29181c50036 0x4260b280168037) (w 0x4c6019812102b5 0x42209ec231051d 0x640014109896a 0x203c0dc8207013e)) (q (w 0x154c00585a88007 0x42432740198cd2 0x137c394837e8283 0x211c20d8a3904ca) (w 0x2dc026415f8d4e 0x47408c802502d2 0x93c0b085af10aa 0x286c001404d88ce)))) (q (q (q (w 0x163c2e583d301b2 0x57c2ae8099009a 0x16a435b854f08ce 0x1134084839b0aaa) (w 0x21c4358860f040e 0x640a08aff0d52 0xaa408788e28007 0x13cc1c588750b1e)) (q (w 0x1a4c23383d500d2 0x179410385a90d6e 0x2bfc35488710d62 0xe30b80190006) (w 0x660e7815d03a1 0x3663fd83d30f7d 0x7ec2918b050b61 0xcc0a941419166))) (q (q (w 0x2ee05d867882bb 0x2b8209dc5530275 0x57e3e2889b06f2 0x1362a780990099) (w 0xf5438288ff0379 0x1f8c1e4880702be 0x29404181f682c3 0x137c245806f0252)) (q (w 0x404346810b0c1e 0x1c843738265026a 0x153c233804d05fe 0x14d457b880902c2) (w 0x28cc3c581b9049e 0x1c1447f87b3069e 0xf24403815f07aa 0x32c3d9404d8fc6))))) (q (q (q (q (w 0x1c1447f804d014b 0x1f8c1e4815f07aa 0x106c13e404d900e 0x201c1e4815e8217) (w 0xf2404c80a2826b 0x4d41ea8705049e 0x27c2051c8070fc6 0x42c3fc815f80fe)) (q (w 0x28c3908a330f16 0xf2429a8af71012 0x4d41ea8705100e 0x13451787e3009a) (w 0xe4c29d8a2e809b 0x1cc0b883790792 0xf6438283d30f8a 0x1c12026c7e3009a))) (q (q (w 0x5943e283dd00de 0x13405e880702e2 0x1ca051c9f700e7 0x134051809d02be) (w 0x136004807313f2 0xda039c4390605 0x83418140a389c6 0x5e426e410b8766)) (q (w 0x552098c13108ee 0x5943e241358066 0x31c208811482ab 0x6e40e980d102de) (w 0x31c20c8372822b 0xdc408a822d044e 0x21c442383850a06 0x1a1434185e50bf2)))) (q (q (q (w 0x232422c82ab0d1a 0x56a063c069069e 0xd8a08ac5af0236 0x252c13b804700b2) (w 0xb408e8099022a 0x40c07f86e70e42 0x1ffc026878b018e 0x1ecc3f187050f3e)) (q (w 0x79c0f7404788d2 0x75408c829c80b3 0x21b42a58abb009e 0xe042bf80471012) (w 0x2943d9815500b2 0x9c054404793e2 0x56a052c099009f 0x43c016c02d023a))) (q (q (w 0x1a4136861f0dce 0xd3c02681650f8a 0x201c38282310f66 0x1e2023c7e3008e) (w 0x27c4023407981fe 0x1f1444d80dc808f 0x1a040088478818f 0xe2404d82a9014e)) (q (w 0x28e412c85030f16 0x1fe42708ab512e6 0x106c06385350096 0x21c401987670e42) (w 0x29e34188470d0a 0x1e2c15482651155 0x1fe416a815d029a 0x211c05387ef092a))))))) (q (q (q (q (q (q (w 0x1154342868310e2 0x1c8420d80c7009a 0x2aa053c0330ece 0x1b9c08e805b001a) (w 0x36019834706a6 0x3d4521824d0ccd 0x152c52480ef04de 0x66c046405b8ae6)) (q (w 0x252c4c681d30232 0x13642cb826f044a 0xadc0d282e9061e 0x13942a580330752) (w 0x31c03481b9030a 0x502046c68d0bca 0x3be2a5809b04ea 0x3bc3c5808d08a9))) (q (q (w 0x20402d840d087a 0x34053880910da 0x3fc063838100d2 0x13401987670e42) (w 0x15fc02387e30e0a 0x23615c8a2e80b7 0x28ba053c9f700b5 0x16c2ce80c780fe)) (q (w 0x43202dc047014e 0x7b40768311061e 0x22c05988cf0cf2 0xb5402d880910da) (w 0x16e023857f014e 0x50a045c0330661 0x47c06480330242 0x29e3fc849f0ff2)))) (q (q (q (w 0x1a6440480790e41 0x27e2006c081001a 0x2fc4fc407980fe 0x29c00680790172) (w 0x1c14023805b100e 0x2640c6400d8fc6 0x1e2c1328721085e 0x1f0c12c840d02ce)) (q (w 0x161435c88470e62 0x1fe409288090ace 0x11e05e8807009a 0x4a4373811d0291) (w 0x1a400881f7006e 0x18943e280ab0106 0x8fc2118165004e 0x1ffc0dc8265102a))) (q (q (w 0x183c34c87210f3e 0x1ae442386c30bf2 0x14c40485670b0a 0x2f44038231009a) (w 0x1ecc02381ef00a7 0x16e05e88070462 0x1e609388ef0f89 0x179403c8a330f15)) (q (w 0x12ac2c287ef0d86 0x11c04e88090ace 0x201c118805b007a 0x34382804d017a) (w 0x1cc41328720808f 0x1ae401988470ece 0x1363c5802b093e 0x14a02dc5c101a9))))) (q (q (q (q (w 0x13409387f9007a 0x1b0c51985e50f16 0x201c02d88090056 0x11c00387c5017a) (w 0x15b2003c705001a 0x248c557400d806a 0xd6484811901ca 0x9c47e40478b96)) (q (w 0x12dc003c007009b 0x127c00340538f66 0x1c063805b8ff2 0x2fc517407980a6) (w 0x16c0298a3300f2 0x49a003c009000e 0x52a029c02b10d2 0x4e4012848b09de))) (q (q (w 0x72012c4670aa2 0x1b9c09c848d023a 0x119c09c848a80b7 0x1fe491829480f3) (w 0x12743fc81810195 0x201c3d98007122a 0x2454045808193e2 0x27e204ec007100e)) (q (w 0x201c48a80810572 0x83a040c09d000e 0xa6449f80e50432 0x9ec2da88a9006a) (w 0x46409b83c6813b 0x29c073807e814f 0x1fe13d80eb016e 0x56c136811d0dcd)))) (q (q (q (w 0x2ac03780110e0a 0x1ecc1a787c5004e 0x282008c08102ca 0xc437340a7804e) (w 0x187c342810f105a 0x1f141e9806902ea 0x1222059c0330662 0x414028860305ca)) (q (w 0xbac07b83470d3a 0xbd42a4807f0c02 0x125415482af0ff2 0x22041d083830586) (w 0x162435c86bf103e 0x1bc09a87ef099a 0x103420784130c76 0x1f541b787ff0f3e))) (q (q (w 0x172c13d80df07a6 0x1c142bf844d006a 0xcc19887c50166 0x14600380810022) (w 0x1942c480d70519 0x207c41286630d06 0x14440b80658cde 0xf4c00387d505be)) (q (w 0x4401983310f8a 0x6ac37340518102 0x11342e5807102ae 0x1be39087d50f8a) (w 0xf4c3c5806514dd 0x19ba032c0070faa 0x32440b87ef1372 0x105c037806501b6)))))) (q (q (q (q (q (w 0x2cc38280510e42 0xcc19887c507a6 0x1c3ea801105be 0x1f12028c0810afe) (w 0x16b440b406f8662 0x1fe4f8805080e3 0x61c28a812d027d 0x38c3f781fb03fe)) (q (w 0x43c089854d012e 0x26dc13d86850d82 0x202443888cb0c3e 0x34c49a80690592) (w 0xdbc3cf870507b2 0x2ce00387d500de 0x202420a856700e1 0x189c43f407187a6))) (q (q (w 0x1b7415087d31122 0x103c0dc83d30baa 0x43c06740b78826 0x162436182bd13a2) (w 0x2dc0318067099e 0x81425585d50fde 0xb7c2bf87ff0f3e 0x2de1e980070faa)) (q (w 0x25e3c5809702fd 0x15ac42140b7816e 0x19dc33781590002 0x12ac31b812b00ce) (w 0x18b4338849f102e 0xdbc0dc82050bfe 0x2cc05b809707a6 0x1f543ff879f00de)))) (q (q (q (w 0x1cfc3824001800e 0xa400040678f8a 0x5a41ae80ba8003 0x119c427828300aa) (w 0xe401089f7145e 0x18cc38281010dce 0xf4c03280710f36 0xb7c19887c506de)) (q (w 0x1c8400387d5082e 0x20403f80010052 0xa4198400180a2 0x4041804e8043) (w 0x13e3d984b70073 0x1c403808d1229 0xf4c1ec806680a3 0x1c141b7893480cb))) (q (q (w 0xa41cc817f0f8a 0x1942c286bf1102 0x404180510ace 0x1f54404804f0072) (w 0x8448a4051800e 0x18ec1794065900e 0x81425587ef0572 0x19e041857f0372)) (q (w 0x2304017801b0165 0x105c39080f900fa 0x153400387d5081a 0x6e083852304ea) (w 0x2cc555802f09d1 0x1f14390863b0e0a 0x1c12037c0830732 0x6c037879b0c76))))) (q (q (q (q (w 0x1e2c1cc87c506de 0x1c3ea806500ce 0x13c01c80010106 0x27c4008400180a2) (w 0x201c48a80210023 0x814345401b800e 0x6e404789cd04ca 0x8c447f87048073)) (q (w 0x600880010036 0x1a400380570fa9 0x43f1803f100e 0x45c21a809c8023) (w 0x44404818f0b82 0x1c38281650f8a 0x13400087e3007e 0x6e3d980590023))) (q (q (w 0x16a027c3ef0e15 0x29ec19587f9006e 0x207c42383a50f86 0x1b0c35c82670bf2) (w 0x20240158421109a 0x1a41b787ff0f3e 0x1f14011823107ba 0x1c1400387d502ca)) (q (w 0x20c261872111fe 0x4400d80330152 0xac06d80428057 0x6c00880010fc6) (w 0x460038165122a 0xaf40908a710261 0x1ecc25b80108037 0xfb41af881a8057)))) (q (q (q (w 0x16942e78358806f 0x245201bc037008a 0xae43e2404387de 0xf425580530fde) (w 0xac00087e30022 0x1442c6880680a3 0x2024000802b01be 0xfc40340578e0a)) (q (w 0x1f8c02b87210072 0x1f5440480110002 0xa42614039800e 0x28c53d40298056) (w 0x99c4d286c90bee 0x212c03483dd09e6 0x8440387c50462 0xf43ff879f007e))) (q (q (w 0x43f1802b0022 0x1c3ea88090842 0x863c580290e42 0xa638286e70072) (w 0x10c40380510041 0x1f8c00387050052 0x8637388090002 0x84014c8ff0055)) (q (w 0x401f87e28043 0xe2415482f08073 0x1a41ee89a51196 0x1fbc15c87c506de) (w 0xe440382310956 0x1f54008803d0e0a 0x43f18361000e 0xa40158021005e))))))))) (q (q (q (q (q (q (w 0x41e087e28043 0x3406840298042 0x208403085f703e6 0x2bc30d862104b6) (w 0xdbc03483dd024e 0x201c0a382310f8a 0x6e4047803f0b82 0x1f543ff879f0f16)) (q (w 0x1f8c008803d000e 0x3f4010802b0002 0x1f8c0278914801b 0x58c0bb81448073) (w 0x9d42e0829d0532 0xa4390800d0072 0x43f180070dce 0x1c14010802b0022))) (q (q (w 0x94c18d8054800f 0xdc2e0881b008a 0xa9c014802f06c2 0xb7c00087e3000e) (w 0x8ba003c0210056 0x362e088671526 0x16941ad83f51035 0x1f8c0158007001a)) (q (w 0x600480210002 0x1e391823d0f19 0x92004c55100f1 0x8843fd400d8276) (w 0x1c1c03586fc8023 0x962a782888043 0x1f7a014c1090f1d 0x298a015c4bd1592)))) (q (q (q (w 0x1fca017c0f30b26 0x8c3d240378212 0x17c3e840238f4e 0xf601f87a88073) (w 0x1f32021c1090f6d 0x129c35b81230322 0x65400e40458002 0x1e9c15c8033002e)) (q (w 0x24020800b067a 0x2600085510272 0x83408585930325 0x16a404d85530066) (w 0x11400487dd0f9e 0xba004c0010966 0x1adc1de87cd0066 0x212005c001094e))) (q (q (w 0x12cc04387a70572 0x1a4a00ec00b0002 0x163c029802f809a 0x81c0c087a5007a) (w 0x424025864f0cd2 0x12cc004800b003a 0x2f400d40098002 0x1f3c3f485a90066)) (q (w 0x425380090fba 0x4c0b286c68013 0x2e00080090076 0xcc00d401d8302) (w 0x7401f86170037 0x2401d80130016 0x59430a400b8002 0x241cd803b0016))))) (q (q (q (q (w 0xaec0a6400b8002 0x26c053401d85aa 0x1f5c19780208077 0x12cc000403d8002) (w 0x1060008043007f 0x10415c84a7006d 0x200403640378002 0x73c353881f0c1e)) (q (w 0x1ac42f282070372 0x230a020c00115fe 0x204c0208259044a 0x16742268555015a) (w 0x2bfc3538847082a 0x11c01040418002 0xe6c2ce844d0aaa 0x2c1c08041000e))) (q (q (w 0x4103806b03ce 0x442003c47f006e 0xb4339810f04c6 0x183c40085e5013e) (w 0x81c40f81b90d62 0x2bfc353884714aa 0x423f800b082a 0x21ec41986e90043)) (q (w 0x2c20a8aff0d5e 0x1ed2016c00108fe 0x104003802d0116 0x11fc00580370702) (w 0x7a003c00100d6 0xb600086f5006a 0x172c016800d0d6d 0x1ac2ce844d0aaa)))) (q (q (q (w 0x11fc00580370002 0x3a4334400d800e 0x400688e70d72 0x11fc0058037082a) (w 0x14841d6400d800e 0xcc0a9832d0dea 0xdc20a800d05be 0x36003847f0016)) (q (w 0x343c6813902a1 0x1e000806b000e 0x13437e80a50dd9 0x2bfc35388471046) (w 0xdc23f800b0002 0x11fc005813d000e 0xdc2b38001040e 0xb60178000801b))) (q (q (w 0x1c016801d0079 0x1c04a402d801a 0x14dc4c9402f8002 0x21ec01f87b5036e) (w 0x30c0008aff0d5e 0xbc1bc80a500ee 0x3401b847f0016 0x129c3e6400d805a)) (q (w 0x400682b9003a 0xec334400d800e 0x34000802f00ee 0xcc0a9877e805b) (w 0x1c006802d003a 0x1f2409787d8800f 0x2bfc3548871002e 0x1c23f800b0002)))))) (q (q (q (q (q (w 0x2c03d8040801b 0x81c003801708fe 0x1c6200ec57f0002 0x74016c1c7006a) (w 0x15542bf88230b96 0x211c0dc8207002e 0x2c2268aff0d4e 0x34000800708fe)) (q (w 0x742598022803b 0x22200ec001000e 0x1040bd809107a6 0x1aa4438802b082a) (w 0x12405a857f108e 0x2bfc35382070ace 0x423f800b089a 0x208c2e5802d001a))) (q (q (w 0x81c00b85550afe 0x2bfc35388470372 0x4003844d001a 0x3c2011c47f0016) (w 0x18c00c8021154e 0x5ec13180830142 0x6e410384150ce6 0x21ec35885e50d4e)) (q (w 0xcc0068aff0d5e 0x166400e847f0016 0x40118039000e 0x43c01880f0801b) (w 0x1a41ea81d1105a 0x1ac42f281b9040e 0x457f86af10f6 0x166400e847f0016)))) (q (q (q (w 0x1c00687b90046 0x340268644801b 0x3600380230b32 0xcc16a83490155) (w 0x11fc005800d0006 0x1612006c001000e 0x574327401982e6 0x400380170f1e)) (q (w 0x33439a4017801a 0x1abc074887b0ef6 0x400685570d4e 0x11fc0058017082a) (w 0x1d0400f401d800e 0x1c000877d0272 0x6200fc017001a 0x661e98871104a))) (q (q (w 0xb8c12c814f0ef5 0x205c39688130106 0x6433786850d92 0x16642b3801d07a6) (w 0x24c20a8007001a 0x7c23f800b002e 0x205a007c01f001e 0x21c440f865f00ba)) (q (w 0x155c07086a90d4e 0x7620a809f0002 0x6600e80191535 0x1e1c2cc8567019a) (w 0x574238877d0126 0x1c23f800b001e 0x252007c017001a 0x4007877f02ba))))) (q (q (q (q (w 0x4cc039400f801a 0x16ec44340178132 0xc447e850b01f6 0xd1c00b87110836) (w 0x22ec17782a9002a 0xb543be8029029a 0x9400180330322 0x2c003800d001e)) (q (w 0x16a4001c00108fe 0x120435340078002 0x3e24d87fc801b 0x4001816500ea) (w 0x1d8c06282c0802b 0x2bfc05884f90e72 0x1efc4fd80d9040e 0xb7c0b280030f0a))) (q (q (w 0x42bf8015000e 0x2bfc1b7800c802f 0x1054000857f0082 0x197c0e58556801b) (w 0x1ae433086a70b0a 0x1df4066836f0902 0x420a8017001a 0x542b3857f02ca)) (q (w 0x4c00d85c2801b 0x15fc006800b010e 0x1e00381650002 0x1c006c49b0021) (w 0x24a003c0030002 0x2c3df80d90032 0x79c0b280030fea 0x542b3857f000e)))) (q (q (q (w 0x2e24d8000800f 0x4001800d000e 0x1e001800103ba 0x372006c04d0dd9) (w 0x1efa008c0070a6e 0x1fec38180110182 0x81c001841b0016 0x1d9c387804d0002)) (q (w 0x400380030066 0x4600180010b52 0x239c41180a50019 0x1aa43538825108e) (w 0x81c0088557000e 0x424001800f0002 0x2c004400d8002 0x2600680070736))) (q (w 0xc004880d0001 0xc0f480068007 0x12d40004003804e 0x50006) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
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
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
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
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4157,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1391 u92 92),Z2376,Z3475⟩,⟨(R u66 Z505 66),Z1595,(R u52 Z2600 52),Z3756⟩,⟨Z786,(R u101 Z1901 101),(R u57 Z2923 57),Z3953⟩,⟨(R u85 Z1110 85),Z2117,(R (R Z3179 u58 58) u64 64),Z4056⟩⟩,⟨⟨(R u76 (R u66 Z178 66) 76),(R u85 Z1493 85),Z2401,Z3569⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R u37 (R u1 Z1666 1) 37),(R u52 Z2655 52),Z3835⟩,⟨(R u66 Z925 66),Z1958,(R u121 Z2940 121),Z3978⟩,⟨(R u85 Z1171 85),(R (R Z2194 u44 44) u59 59),Z3231,Z4099⟩⟩,⟨⟨(R u66 Z290 66),Z1533,Z2427,Z3613⟩,⟨(R (R Z670 u69 69) u73 73),(R u66 Z1758 66),(R u37 (R u21 Z2720 21) 37),Z3878⟩,⟨(R (R Z986 u67 67) u81 81),(R u101 Z1998 101),(R u121 Z3026 121),Z4013⟩,⟨(R u121 Z1265 121),(R u101 Z2317 101),(R u96 Z3300 96),Z4118⟩⟩,⟨⟨Z429,Z1570,(R (R Z2486 u80 80) u108 108),Z3707⟩,⟨Z727,(R u52 Z1821 52),(R u56 Z2811 56),Z3907⟩,⟨(R u85 Z1062 85),Z2055,(R (R (R Z3103 u92 92) u108 108) u116 116),Z4034⟩,⟨(R Z1338 u92 92),Z2356,Z3333,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z4166,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,Z1403,Z2380,Z3501⟩,⟨Z528,Z1599,(R Z2641 u116 116),Z3762⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1911 37),(R u57 Z2928 57),Z3960⟩,⟨(R u21 Z1140 21),(R Z2142 u58 58),(R (R Z3184 u58 58) u64 64),Z4060⟩⟩,⟨⟨(R u76 (R u66 Z182 66) 76),Z1507,Z2412,Z3575⟩,⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),Z1712,(R u56 (R u52 Z2659 52) 56),Z3859⟩,⟨Z936,(R u37 Z1969 37),(R u121 Z2944 121),Z3983⟩,⟨(R u96 Z1213 96),Z2214,(R (R Z3236 u59 59) u64 64),Z4105⟩⟩,⟨⟨Z335,(R u96 Z1539 96),Z2432,Z3637⟩,⟨Z683,Z1774,(R u101 (R u85 Z2746 85) 101),Z3882⟩,⟨Z1016,(R u56 Z2017 56),(R u121 Z3036 121),Z4020⟩,⟨Z1294,Z2329,(R u96 Z3309 96),Z4123⟩⟩,⟨⟨Z478,(R Z1577 u32 32),Z2541,Z3713⟩,⟨Z749,(R Z1866 u108 108),Z2824,Z3916⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z2062 u120 120),(R u57 Z3111 57),Z4040⟩,⟨Z1342,Z2362,Z3401,Z4141⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R u21 Z1452 21),Z2385,Z3512⟩,⟨Z532,(R u96 Z1641 96),(R Z2645 u116 116),Z3773⟩,⟨Z894,(R u101 Z1934 101),(R u121 Z2932 121),Z3965⟩,⟨(R u85 Z1157 85),(R Z2165 u108 108),Z3205,Z4079⟩⟩,⟨⟨Z186,Z1519,Z2416,Z3583⟩,⟨Z621,(R Z1735 u2 2),(R u52 Z2663 52),Z3864⟩,⟨Z956,Z1983,(R u121 Z2975 121),Z3995⟩,⟨(R u96 Z1222 96),(R Z2220 u108 108),Z3259,Z4109⟩⟩,⟨⟨Z353,Z1543,(R Z2457 u44 44),Z3651⟩,⟨Z697,Z1796,(R u56 Z2768 56),Z3896⟩,⟨(R (R Z1037 u92 92) u116 116),Z2029,(R u121 Z3040 121),Z4025⟩,⟨(R Z1312 u58 58),Z2340,Z3319,Z4127⟩⟩,⟨⟨(R u76 Z497 76),(R u96 Z1584 96),Z2586,Z3719⟩,⟨(R Z771 u80 80),(R (R Z1870 u108 108) u116 116),(R Z2853 u120 120),Z3943⟩,⟨(R u21 Z1083 21),(R u57 Z2070 57),Z3129,Z4045⟩,⟨(R Z1364 u59 59),Z2368,Z3427,Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u85 Z1481 85),Z2390,Z3525⟩,⟨(R u76 Z545 76),(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u52 Z2651 52),Z3827⟩,⟨(R u66 Z921 66),(R u101 Z1939 101),(R u121 Z2936 121),Z3971⟩,⟨(R u85 Z1167 85),(R Z2169 u108 108),Z3209,Z4087⟩⟩,⟨⟨(R u66 Z284 66),(R u96 Z1527 96),Z2421,Z3601⟩,⟨Z648,Z1752,(R u52 Z2667 52),Z3873⟩,⟨Z971,(R u101 Z1988 101),(R u121 Z2979 121),Z4003⟩,⟨(R u57 Z1239 57),(R u37 Z2284 37),Z3263,Z4114⟩⟩,⟨⟨(R Z404 u80 80),Z1553,(R (R Z2461 u44 44) u64 64),Z3665⟩,⟨(R Z719 u80 80),(R (R Z1813 u67 67) u97 97),Z2799,Z3901⟩,⟨(R u21 Z1045 21),Z2046,(R (R Z3099 u108 108) u116 116),Z4029⟩,⟨Z1332,Z2345,Z3325,Z4132⟩⟩,⟨⟨(R u76 Z501 76),(R u96 Z1588 96),(R Z2591 u116 116),Z3735⟩,⟨(R Z775 u80 80),(R u101 Z1891 101),(R u56 Z2862 56),Z3949⟩,⟨(R u85 Z1106 85),(R u121 Z2093 121),(R u121 Z3143 121),Z4051⟩,⟨Z1381,Z2372,Z3458,Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4158,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R Z1392 u92 92),Z2377,Z3488⟩,⟨Z512,Z1596,(R u52 Z2601 52),Z3758⟩,⟨Z792,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u57 Z2924 57),Z3954⟩,⟨(R u85 Z1111 85),(R (R Z2138 u44 44) u58 58),(R (R Z3180 u58 58) u64 64),Z4057⟩⟩,⟨⟨(R u66 Z179 66),Z1496,Z2402,Z3570⟩,⟨(R (R (R u76 Z613 76) u80 80) u108 108),(R u37 (R u1 Z1672 1) 37),(R u52 Z2656 52),Z3840⟩,⟨Z927,(R u37 Z1959 37),(R u121 Z2941 121),Z3979⟩,⟨Z1180,(R (R Z2195 u44 44) u59 59),(R (R Z3232 u59 59) u64 64),Z4101⟩⟩,⟨⟨Z305,Z1536,Z2428,Z3620⟩,⟨Z671,Z1765,(R u101 (R u85 Z2736 85) 101),Z3879⟩,⟨(R (R Z988 u67 67) u81 81),(R u101 Z1999 101),(R u121 Z3027 121),Z4015⟩,⟨(R u121 Z1268 121),(R u101 Z2320 101),Z3302,Z4119⟩⟩,⟨⟨Z459,Z1571,(R (R Z2487 u80 80) u108 108),Z3708⟩,⟨Z730,(R u52 Z1824 52),(R u56 Z2814 56),Z3908⟩,⟨(R u85 Z1066 85),(R Z2058 u120 120),(R (R (R Z3104 u92 92) u108 108) u116 116),Z4036⟩,⟨Z1339,Z2358,Z3337,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z4167,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,Z1409,Z2381,Z3503⟩,⟨Z529,Z1605,(R Z2642 u116 116),Z3763⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1913 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3961⟩,⟨(R u21 Z1142 21),(R (R Z2143 u44 44) u58 58),Z3198,Z4062⟩⟩,⟨⟨(R u66 Z183 66),Z1510,Z2413,Z3577⟩,⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),Z1723,(R u56 (R u52 Z2660 52) 56),Z3860⟩,⟨Z941,(R u37 Z1970 37),(R u121 Z2945 121),Z3985⟩,⟨(R u96 Z1216 96),(R Z2217 u108 108),Z3245,Z4106⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u96 Z1540 96),Z2434,Z3641⟩,⟨Z687,Z1782,Z2753,Z3883⟩,⟨Z1021,(R u56 Z2019 56),(R u121 Z3037 121),Z4022⟩,⟨Z1300,Z2330,(R Z3311 u120 120),Z4124⟩⟩,⟨⟨(R (R Z480 u2 2) u12 12),(R u96 Z1580 96),Z2551,Z3715⟩,⟨Z761,(R Z1867 u116 116),Z2849,Z3917⟩,⟨Z1076,(R Z2063 u120 120),(R u57 Z3112 57),Z4041⟩,⟨Z1347,Z2365,Z3412,Z4142⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R u21 Z1456 21),Z2387,Z3521⟩,⟨(R Z533 u12 12),(R u96 Z1647 96),Z2646,Z3774⟩,⟨Z898,(R u101 Z1935 101),(R u121 Z2933 121),Z3967⟩,⟨(R u85 Z1158 85),(R Z2166 u108 108),Z3206,Z4081⟩⟩,⟨⟨(R u76 Z187 76),Z1520,Z2417,Z3586⟩,⟨Z622,Z1749,(R u56 (R u52 Z2664 52) 56),Z3865⟩,⟨Z959,(R u101 Z1985 101),(R u121 Z2976 121),Z3997⟩,⟨(R u96 Z1225 96),(R Z2221 u108 108),Z3260,Z4111⟩⟩,⟨⟨(R Z400 u80 80),Z1544,(R (R Z2458 u44 44) u64 64),Z3656⟩,⟨Z703,Z1797,Z2770,Z3897⟩,⟨(R (R Z1039 u92 92) u116 116),(R u56 Z2031 56),(R u121 Z3041 121),Z4026⟩,⟨(R Z1313 u58 58),Z2341,Z3321,Z4128⟩⟩,⟨⟨(R u76 Z498 76),(R u96 Z1585 96),(R Z2588 u116 116),Z3721⟩,⟨(R Z772 u80 80),(R u37 Z1873 37),(R Z2855 u120 120),Z3944⟩,⟨(R u21 Z1085 21),(R u57 Z2074 57),(R u121 Z3132 121),Z4047⟩,⟨(R Z1365 u59 59),Z2369,Z3430,Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u85 Z1482 85),Z2392,Z3563⟩,⟨(R u76 Z548 76),(R u96 (R Z1656 u80 80) 96),(R u56 (R u52 Z2652 52) 56),Z3829⟩,⟨Z922,(R u101 Z1940 101),(R u121 Z2937 121),Z3972⟩,⟨(R u85 Z1168 85),Z2170,Z3210,Z4089⟩⟩,⟨⟨(R u66 Z285 66),(R u96 Z1529 96),Z2424,Z3602⟩,⟨Z654,(R u66 Z1753 66),(R u37 (R u21 Z2710 21) 37),Z3874⟩,⟨Z980,(R u101 Z1995 101),(R u121 Z2980 121),Z4005⟩,⟨(R u57 Z1245 57),Z2299,Z3293,Z4115⟩⟩,⟨⟨(R Z405 u80 80),Z1565,(R Z2482 u108 108),Z3668⟩,⟨(R Z720 u80 80),(R (R Z1814 u67 67) u97 97),(R Z2802 u120 120),Z3902⟩,⟨(R u21 Z1053 21),Z2048,(R (R Z3100 u92 92) u116 116),Z4031⟩,⟨(R Z1335 u92 92),Z2346,Z3327,Z4133⟩⟩,⟨⟨(R u66 Z502 66),(R u96 Z1589 96),Z2592,Z3737⟩,⟨Z776,(R u101 Z1892 101),(R u56 (R u52 Z2865 52) 56),Z3950⟩,⟨(R u85 Z1107 85),(R u121 Z2096 121),(R u121 Z3144 121),Z4053⟩,⟨(R Z1388 u92 92),Z2373,Z3460,Z4152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z4160,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,Z1396,Z2378,Z3491⟩,⟨Z524,Z1597,(R u52 Z2604 52),Z3759⟩,⟨(R (R Z798 u12 12) u32 32),(R u37 Z1908 37),(R u57 Z2925 57),Z3958⟩,⟨(R u85 Z1112 85),(R (R Z2140 u44 44) u58 58),(R (R Z3181 u58 58) u64 64),Z4058⟩⟩,⟨⟨(R u66 Z180 66),Z1500,Z2409,Z3572⟩,⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),(R u37 (R u1 Z1677 1) 37),(R u52 Z2657 52),Z3854⟩,⟨(R u66 Z928 66),(R u37 Z1960 37),(R u121 Z2942 121),Z3980⟩,⟨Z1182,(R Z2196 u59 59),(R (R Z3233 u59 59) u64 64),Z4103⟩⟩,⟨⟨Z308,(R u96 Z1537 96),Z2429,Z3632⟩,⟨Z677,Z1770,(R u101 (R u85 Z2742 85) 101),Z3880⟩,⟨Z989,(R u101 Z2000 101),(R u121 Z3028 121),Z4017⟩,⟨(R u121 Z1274 121),(R u101 Z2322 101),(R u96 Z3303 96),Z4121⟩⟩,⟨⟨Z465,Z1572,Z2511,Z3710⟩,⟨Z736,(R Z1840 u44 44),(R u56 Z2815 56),Z3911⟩,⟨(R u85 Z1068 85),(R Z2060 u120 120),Z3105,Z4038⟩,⟨(R Z1340 u92 92),Z2359,Z3339,Z4139⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R (R Z1420 u12 12) u32 32),Z2382,Z3505⟩,⟨Z530,(R u96 Z1634 96),(R Z2643 u116 116),Z3764⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1932 101),(R u121 Z2930 121),Z3963⟩,⟨(R u21 Z1144 21),Z2161,Z3199,Z4063⟩⟩,⟨⟨(R u76 Z184 76),Z1517,Z2414,Z3578⟩,⟨Z618,Z1726,(R u52 Z2661 52),Z3861⟩,⟨Z944,(R u37 Z1971 37),(R u121 Z2973 121),Z3989⟩,⟨(R u96 Z1219 96),(R Z2218 u108 108),Z3246,Z4107⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u96 Z1541 96),Z2435,Z3645⟩,⟨Z690,Z1785,(R u56 Z2764 56),Z3885⟩,⟨Z1027,(R u56 Z2025 56),(R u121 Z3038 121),Z4023⟩,⟨(R Z1310 u58 58),Z2332,Z3317,Z4125⟩⟩,⟨⟨(R (R Z481 u2 2) u12 12),(R u96 Z1582 96),(R u52 Z2553 52),Z3716⟩,⟨Z762,(R (R Z1868 u108 108) u116 116),Z2850,Z3940⟩,⟨(R u21 Z1081 21),Z2064,(R u57 Z3117 57),Z4042⟩,⟨Z1353,Z2366,Z3415,Z4143⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R u85 Z1475 85),Z2388,Z3522⟩,⟨(R Z534 u12 12),(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u56 (R u52 Z2648 52) 56),Z3778⟩,⟨(R Z906 u2 2),(R u101 Z1936 101),(R u121 Z2934 121),Z3969⟩,⟨(R u85 Z1159 85),(R Z2167 u108 108),Z3207,Z4083⟩⟩,⟨⟨Z261,(R Z1521 u32 32),Z2418,Z3587⟩,⟨(R Z639 u5 5),Z1750,(R u56 (R u52 Z2665 52) 56),Z3866⟩,⟨Z967,(R u101 Z1986 101),(R u121 Z2977 121),Z3999⟩,⟨(R Z1231 u120 120),Z2222,Z3261,Z4112⟩⟩,⟨⟨(R Z401 u80 80),Z1546,(R Z2459 u64 64),Z3661⟩,⟨Z706,Z1799,Z2796,Z3898⟩,⟨(R (R Z1040 u92 92) u116 116),Z2042,Z3052,Z4027⟩,⟨(R Z1314 u58 58),Z2342,Z3322,Z4130⟩⟩,⟨⟨(R u76 (R u66 Z499 66) 76),(R u96 Z1586 96),(R Z2589 u116 116),Z3722⟩,⟨(R Z773 u80 80),(R u37 (R Z1888 u5 5) 37),(R Z2856 u120 120),Z3945⟩,⟨(R u85 Z1103 85),(R u57 Z2076 57),(R u121 Z3137 121),Z4048⟩,⟨(R Z1366 u59 59),Z2370,Z3447,Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u85 Z1487 85),Z2394,Z3564⟩,⟨(R (R Z564 u67 67) u73 73),(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u56 (R u52 Z2653 52) 56),Z3830⟩,⟨(R u66 Z923 66),(R u101 Z1941 101),(R u121 Z2938 121),Z3973⟩,⟨(R u85 Z1169 85),(R (R Z2191 u44 44) u59 59),Z3211,Z4092⟩⟩,⟨⟨(R u66 Z286 66),(R u96 Z1530 96),Z2425,Z3608⟩,⟨(R (R Z666 u69 69) u73 73),(R u66 Z1754 66),(R u37 (R u21 Z2716 21) 37),Z3875⟩,⟨(R (R Z983 u67 67) u81 81),(R u101 Z1996 101),(R u121 Z2981 121),Z4006⟩,⟨(R u57 Z1248 57),(R u101 Z2304 101),(R u96 Z3294 96),Z4116⟩⟩,⟨⟨(R u1 Z408 1),Z1566,(R (R Z2484 u80 80) u108 108),Z3670⟩,⟨(R Z723 u80 80),(R (R Z1817 u67 67) u97 97),(R Z2803 u120 120),Z3904⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2050,(R (R Z3101 u92 92) u108 108),Z4032⟩,⟨(R Z1336 u92 92),Z2348,Z3328,Z4134⟩⟩,⟨⟨(R u66 Z503 66),Z1591,(R Z2593 u116 116),Z3739⟩,⟨Z779,(R u101 Z1895 101),(R u56 (R u52 Z2871 52) 56),Z3951⟩,⟨(R u85 Z1108 85),(R u121 Z2102 121),(R u121 Z3150 121),Z4054⟩,⟨(R Z1389 u92 92),Z2374,Z3467,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z4165,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,Z1398,Z2379,Z3495⟩,⟨Z525,Z1598,Z2639,Z3760⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1910 37),(R u57 Z2926 57),Z3959⟩,⟨Z1129,(R (R Z2141 u44 44) u58 58),(R Z3183 u58 58),Z4059⟩⟩,⟨⟨(R u76 (R u66 Z181 66) 76),Z1506,Z2411,Z3574⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R u37 (R u1 Z1678 1) 37),(R u56 (R u52 Z2658 52) 56),Z3858⟩,⟨(R u66 Z929 66),(R u37 Z1961 37),(R u121 Z2943 121),Z3981⟩,⟨(R u56 Z1201 56),Z2209,(R (R Z3234 u59 59) u64 64),Z4104⟩⟩,⟨⟨Z334,(R u96 Z1538 96),Z2430,Z3635⟩,⟨Z681,Z1773,(R u101 (R u85 Z2745 85) 101),Z3881⟩,⟨Z1010,Z2011,(R u121 Z3029 121),Z4018⟩,⟨Z1288,Z2325,(R u96 Z3306 96),Z4122⟩⟩,⟨⟨Z469,Z1573,(R u121 Z2516 121),Z3712⟩,⟨Z747,(R (R Z1865 u108 108) u116 116),Z2823,Z3915⟩,⟨(R u85 Z1073 85),(R Z2061 u120 120),(R u57 Z3106 57),Z4039⟩,⟨Z1341,Z2361,Z3341,Z4140⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R u21 Z1449 21),Z2383,Z3510⟩,⟨Z531,(R u96 Z1636 96),(R Z2644 u116 116),Z3769⟩,⟨Z883,(R u101 Z1933 101),(R u121 Z2931 121),Z3964⟩,⟨(R u85 Z1156 85),(R Z2164 u108 108),Z3200,Z4064⟩⟩,⟨⟨(R u76 Z185 76),Z1518,Z2415,Z3579⟩,⟨Z619,Z1729,(R u52 Z2662 52),Z3863⟩,⟨Z945,(R u37 Z1974 37),(R u121 Z2974 121),Z3993⟩,⟨Z1220,(R Z2219 u108 108),Z3258,Z4108⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R u96 Z1542 96),(R (R Z2456 u44 44) u64 64),Z3649⟩,⟨Z694,Z1788,(R u56 Z2767 56),Z3886⟩,⟨(R Z1036 u92 92),(R u56 Z2028 56),(R u121 Z3039 121),Z4024⟩,⟨(R Z1311 u58 58),Z2335,Z3318,Z4126⟩⟩,⟨⟨(R u76 (R u66 Z496 66) 76),(R u96 Z1583 96),(R Z2566 u58 58),Z3718⟩,⟨Z763,(R (R Z1869 u108 108) u116 116),Z2851,Z3941⟩,⟨(R u21 Z1082 21),(R u57 Z2067 57),(R u57 Z3118 57),Z4043⟩,⟨(R Z1363 u59 59),Z2367,Z3424,Z4145⟩⟩⟩,⟨⟨⟨(R u66 Z87 66),(R u85 Z1478 85),Z2389,Z3524⟩,⟨(R u76 Z544 76),(R u96 (R Z1654 u92 92) 96),(R u52 Z2649 52),Z3823⟩,⟨Z920,(R u101 Z1937 101),(R u121 Z2935 121),Z3970⟩,⟨(R u85 Z1166 85),Z2168,Z3208,Z4085⟩⟩,⟨⟨Z262,(R Z1524 u32 32),Z2420,Z3598⟩,⟨Z647,(R u66 Z1751 66),(R u56 (R u52 Z2666 52) 56),Z3868⟩,⟨Z969,(R u101 Z1987 101),(R u121 Z2978 121),Z4001⟩,⟨Z1235,(R u37 Z2278 37),Z3262,Z4113⟩⟩,⟨⟨(R Z403 u80 80),Z1551,(R (R Z2460 u44 44) u64 64),Z3663⟩,⟨(R Z718 u80 80),Z1808,Z2797,Z3900⟩,⟨(R (R Z1041 u92 92) u116 116),Z2044,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4028⟩,⟨Z1319,Z2343,Z3323,Z4131⟩⟩,⟨⟨(R u76 (R u66 Z500 66) 76),(R u96 Z1587 96),(R Z2590 u116 116),Z3724⟩,⟨(R Z774 u80 80),(R u101 Z1889 101),(R u56 (R u52 Z2860 52) 56),Z3947⟩,⟨(R u85 Z1104 85),(R u57 Z2080 57),(R u121 Z3138 121),Z4049⟩,⟨(R Z1367 u59 59),Z2371,Z3456,Z4149⟩⟩⟩,⟨⟨⟨Z141,(R u85 Z1488 85),Z2399,Z3566⟩,⟨(R u76 Z593 76),(R u96 (R (R Z1658 u80 80) u92 92) 96),(R u56 (R u52 Z2654 52) 56),Z3833⟩,⟨Z924,Z1957,(R u121 Z2939 121),Z3974⟩,⟨(R u85 Z1170 85),(R (R Z2193 u44 44) u59 59),Z3227,Z4097⟩⟩,⟨⟨Z287,Z1532,Z2426,Z3610⟩,⟨(R (R Z669 u69 69) u73 73),(R u66 Z1757 66),(R u37 (R u21 Z2719 21) 37),Z3876⟩,⟨(R (R Z985 u67 67) u81 81),(R u101 Z1997 101),(R u121 Z2982 121),Z4011⟩,⟨(R u57 Z1251 57),(R u101 Z2311 101),(R u96 Z3297 96),Z4117⟩⟩,⟨⟨(R u1 Z411 1),Z1569,(R Z2485 u80 80),Z3680⟩,⟨Z724,Z1818,Z2806,Z3906⟩,⟨(R u85 Z1060 85),Z2052,(R (R (R Z3102 u92 92) u108 108) u116 116),Z4033⟩,⟨(R Z1337 u92 92),Z2353,Z3331,Z4135⟩⟩,⟨⟨Z504,Z1592,Z2594,Z3742⟩,⟨Z781,(R u101 Z1896 101),(R (R u56 Z2883 56) u64 64),Z3952⟩,⟨(R u85 Z1109 85),(R (R Z2112 u73 73) u97 97),Z3158,Z4055⟩,⟨(R Z1390 u92 92),Z2375,Z3470,Z4156⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
