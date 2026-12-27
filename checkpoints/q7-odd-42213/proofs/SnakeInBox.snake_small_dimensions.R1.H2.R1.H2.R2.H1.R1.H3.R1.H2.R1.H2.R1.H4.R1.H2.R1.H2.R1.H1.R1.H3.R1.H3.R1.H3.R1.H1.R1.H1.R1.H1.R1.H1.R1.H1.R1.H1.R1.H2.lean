import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2722903 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 1107989974220161190) (lf 141302345490653) (lf 85772107743256)) (node (lf 46730922074117) (lf 35738356162593) (lf 8523833435) (lf 46730922074117)) (node (lf 51129505521685) (lf 7449731087) (lf 3277079) (lf 51129505521685)) (node (lf 15906349229) (lf 6376104027) (lf 3473751) (lf 15906349229))) (node (node (lf 7231862348606289805445) (lf 35738221977629) (lf 196819963920422) (lf 123155772080156)) (node (lf 117108257235077) (lf 630853) (lf 139104127525053) (lf 117108257235077)) (node (lf 88521223381137) (lf 6510223377) (lf 3309867) (lf 88521223381137)) (node (lf 11745419407) (lf 53332555702301) (lf 3375461) (lf 11745419407))) (node (node (lf 1677795333) (lf 106115557138589) (lf 8523735087) (lf 138550679928886)) (node (lf 47832446984211) (lf 5839052807) (lf 9445881521099733975230) (lf 47832446984211)) (node (lf 12148056197) (lf 12544200348022960848916) (lf 3506487) (lf 12148056197)) (node (lf 3691421747) (lf 139103322218653) (lf 3457393) (lf 3691421747))) (node (node (lf 1543675923) (lf 69823350956079) (lf 2023603) (lf 139654889193596)) (node (lf 18143619751945) (lf 7315497029) (lf 3227907) (lf 18143619751945)) (node (lf 163831125229612) (lf 8191327264458147414166) (lf 3162443) (lf 163831125229612)) (node (lf 11363464594523139899412) (lf 12913288357932669026382) (lf 3506557) (lf 11363464594523139899412)))) (node (node (node (lf 9798992004) (lf 4228358203) (lf 9445746397716005191888) (lf 105563317338136)) (node (lf 46732801187861) (lf 11806208975238779502624) (lf 16980598971) (lf 46732801187861)) (node (lf 8117288054694580748428) (lf 14966972615) (lf 3473689) (lf 8117288054694580748428)) (node (lf 4228259887) (lf 14967070875) (lf 3277149) (lf 4228259887))) (node (node (lf 4764803079) (lf 68723839311901) (lf 892973) (lf 1490998)) (node (lf 117110136348821) (lf 5704884293) (lf 1139548160517701820) (lf 117110136348821)) (node (lf 123705863938193) (lf 5704933395) (lf 3211569) (lf 123705863938193)) (node (lf 1450033) (lf 68725718556701) (lf 3506533) (lf 1450033))) (node (node (lf 10268778631) (lf 139101174472861) (lf 16040706222) (lf 123158187999296)) (node (lf 100615582834835) (lf 1477224662940811272) (lf 17249067261) (lf 100615582834835)) (node (lf 3691372583) (lf 990910679573217428) (lf 3350935) (lf 3691372583)) (node (lf 3691405331) (lf 139103053652125) (lf 3359091) (lf 3691405331))) (node (node (lf 14161207443) (lf 106115691405495) (lf 137455463973042) (lf 14161207443)) (node (lf 1261021641035644936) (lf 14832738501) (lf 3326211) (lf 1261021641035644936)) (node (lf 12483674284) (lf 9076798001593970114710) (lf 3293515) (lf 12483674284)) (node (lf 103366241173668) (lf 140202699612375) (lf 3408255) (lf 103366241173668)))) (node (node (node (lf 2483200005) (lf 16845889723) (lf 7315431461) (lf 138548666662936)) (node (lf 117108257235091) (lf 141300197728417) (lf 68727732019293) (lf 117108257235091)) (node (lf 35736342732825) (lf 1712209) (lf 3309861) (lf 35736342732825)) (node (lf 7449468967) (lf 53332555816989) (lf 3318163) (lf 7449468967))) (node (node (lf 10134560903) (lf 95509714816837451367415836) (lf 8389500973) (lf 1835104)) (node (lf 7822230220957885309074) (lf 1630279) (lf 1720444884832075870) (lf 7822230220957885309074)) (node (lf 123708011454609) (lf 14295916691) (lf 3424565) (lf 123708011454609)) (node (lf 11215908654132681342992) (lf 105181121531399715726917660) (lf 3424615) (lf 11215908654132681342992))) (node (node (lf 10268844169) (lf 139100905906333) (lf 202317522141232) (lf 123159530176596)) (node (lf 118209782161559) (lf 745549) (lf 141304358772929) (lf 118209782161559)) (node (lf 11745419399) (lf 1761367) (lf 3506497) (lf 11745419399)) (node (lf 12550856883) (lf 53332690034775) (lf 3449251) (lf 12550856883))) (node (node (lf 29138736029715) (lf 140200686117039) (lf 17114783959) (lf 29138736029715)) (node (lf 720660063086346376) (lf 1695823) (lf 3482023) (lf 720660063086346376)) (node (lf 7315267629) (lf 15101272279) (lf 3375445) (lf 7315267629)) (node (lf 1499191) (lf 53332690051153) (lf 3539327) (lf 1499191)))) (node (node (node (lf 13221568645) (lf 68723839311931) (lf 195720318058532) (lf 100066027552796)) (node (lf 86321931657349) (lf 1153027620231053472) (lf 1711436586065559612) (lf 86321931657349)) (node (lf 35736342700049) (lf 663629) (lf 3162411) (lf 35736342700049)) (node (lf 11879702695) (lf 53332555767885) (lf 3473761) (lf 11879702695))) (node (node (lf 13355901063) (lf 103916399665309) (lf 1040495) (lf 105565330604086)) (node (lf 47830433718291) (lf 5839052807) (lf 141304358985951) (lf 47830433718291)) (node (lf 3557138469) (lf 51132995510293) (lf 3359031) (lf 3557138469)) (node (lf 12953460909) (lf 121510733455517) (lf 3285391) (lf 12953460909))) (node (node (lf 26939175837705) (lf 35738356244535) (lf 679987) (lf 138552827412566)) (node (lf 963853893275631750) (lf 1794255) (lf 1157564759124213952) (lf 963853893275631750)) (node (lf 1450149) (lf 1540278906820018198) (lf 3408201) (lf 1450149)) (node (lf 33538661720085) (lf 69825498701903) (lf 3391869) (lf 33538661720085))) (node (node (lf 15944596496389) (lf 1144019871287689390) (lf 2056315) (lf 15944596496389)) (node (lf 972865490711117960) (lf 6375989319) (lf 3178761) (lf 972865490711117960)) (node (lf 12685025453) (lf 123709622493337) (lf 3490133) (lf 12685025453)) (node (lf 1396149973036711958) (lf 12986944728738600452128) (lf 105562780467216) (lf 1396149973036711958))))) (node (node (node (node (lf 1106053) (lf 1107989974220161174) (lf 141302345490593) (lf 1245208)) (node (lf 46732801155093) (lf 35738221944865) (lf 8523833403) (lf 46732801155093)) (node (lf 121506840682645) (lf 100949364644900102929432590) (lf 3375385) (lf 121506840682645)) (node (lf 15906218125) (lf 8255168603) (lf 3490135) (lf 15906218125))) (node (node (lf 1105927) (lf 68723839311925) (lf 1941613) (lf 138548935098396)) (node (lf 117110136316053) (lf 5167947781) (lf 1153060609606910172) (lf 117110136316053)) (node (lf 106113677893785) (lf 1728595) (lf 3326251) (lf 106113677893785)) (node (lf 16040452263) (lf 68725987057693) (lf 3391845) (lf 16040452263))) (node (node (lf 1677860873) (lf 139101174472885) (lf 7449731119) (lf 139650191573046)) (node (lf 47832446984199) (lf 13826056326) (lf 9445881521099197104318) (lf 47832446984199)) (node (lf 99517413499013) (lf 1531274456545656852) (lf 3522871) (lf 99517413499013)) (node (lf 3959857203) (lf 139103053717709) (lf 3482023) (lf 3959857203))) (node (node (lf 10134659219) (lf 69823216705591) (lf 2056403) (lf 10134659219)) (node (lf 10330320810210796666888) (lf 7315628109) (lf 3252619) (lf 10330320810210796666888)) (node (lf 1433773) (lf 9076798002144061571222) (lf 3195211) (lf 1433773)) (node (lf 1387141674136010772) (lf 12913288357382577635406) (lf 3539325) (lf 1387141674136010772)))) (node (node (node (lf 1409359877) (lf 12819341499) (lf 8302034753247350751392) (lf 116558433779736)) (node (lf 46732801122309) (lf 1441187619047604256) (lf 17114816731) (lf 46732801122309)) (node (lf 8117414157133615890572) (lf 16040714439) (lf 3490073) (lf 8117414157133615890572)) (node (lf 7449485359) (lf 1810525) (lf 3293533) (lf 7449485359))) (node (node (lf 2617434119) (lf 68723570810925) (lf 8389501005) (lf 1572928)) (node (lf 117110136283269) (lf 5704818693) (lf 1153060608667254972) (lf 117110136283269)) (node (lf 123708011454621) (lf 6107619411) (lf 3309873) (lf 123708011454621)) (node (lf 4362477615) (lf 68725718491165) (lf 3539301) (lf 4362477615))) (node (node (lf 84122371432581) (lf 103915996946589) (lf 7449976913) (lf 138551351017536)) (node (lf 118207768879251) (lf 180324605132808) (lf 141304359002305) (lf 118207768879251)) (node (lf 3691307015) (lf 972894631594852500) (lf 3375425) (lf 3691307015)) (node (lf 12282405043) (lf 8265136760400524181660) (lf 3391859) (lf 12282405043))) (node (node (lf 7748434236364146507923) (lf 140200686117051) (lf 2089207) (lf 7748434236364146507923)) (node (lf 1261025489527685128) (lf 15906480325) (lf 3350935) (lf 1261025489527685128)) (node (lf 1417261) (lf 123709622509781) (lf 3342667) (lf 1417261)) (node (lf 103366241173652) (lf 140202699579599) (lf 3441023) (lf 103366241173652)))) (node (node (node (lf 4630814725) (lf 1548349) (lf 23891640388) (lf 139648178307096)) (node (lf 99516339626131) (lf 141300197630113) (lf 68727731888189) (lf 99516339626131)) (node (lf 53328528777241) (lf 6510223439) (lf 3211559) (lf 53328528777241)) (node (lf 4228243471) (lf 68725718605909) (lf 3375457) (lf 4228243471))) (node (node (lf 11208302727) (lf 106115557187765) (lf 139104127393965) (lf 2064508)) (node (lf 7822230220957885309060) (lf 5839118407) (lf 1720444884832075838) (lf 7822230220957885309060)) (node (lf 1008894837687255184) (lf 14698602707) (lf 3473717) (lf 1008894837687255184)) (node (lf 12953460911) (lf 105181121517887267174711324) (lf 3457383) (lf 12953460911))) (node (node (lf 86321394720901) (lf 7084401006900703232156) (lf 202317387923504) (lf 138552693194836)) (node (lf 118209782145171) (lf 181425459019852) (lf 17249050849) (lf 118209782145171)) (node (lf 12282290311) (lf 52232641470535) (lf 3522881) (lf 12282290311)) (node (lf 12282388627) (lf 69825498701915) (lf 3187075) (lf 12282388627))) (node (node (lf 46730922074131) (lf 140200551866551) (lf 17114783927) (lf 46730922074131)) (node (lf 972865490711134356) (lf 5436465223) (lf 3514795) (lf 972865490711134356)) (node (lf 4094009381) (lf 123709622509721) (lf 3391829) (lf 4094009381)) (node (lf 34638307680295) (lf 53332690051105) (lf 83572547584016) (lf 34638307680295)))) (node (node (node (lf 11074183301) (lf 68723570860085) (lf 24025874502) (lf 105563585773596)) (node (lf 99516339658901) (lf 1153027620096835744) (lf 14020088513050138345532) (lf 99516339658901)) (node (lf 53328528744465) (lf 794705) (lf 3195179) (lf 53328528744465)) (node (lf 12819243183) (lf 68725987057749) (lf 3490145) (lf 12819243183))) (node (node (lf 13356032135) (lf 139100906021045) (lf 909391) (lf 116560447045686)) (node (lf 30238247673863) (lf 581639) (lf 141304358756543) (lf 30238247673863)) (node (lf 3557072901) (lf 1531274456545771588) (lf 3408183) (lf 3557072901)) (node (lf 106114751766673) (lf 139103053766813) (lf 3375473) (lf 106114751766673))) (node (node (lf 6493974569610265067656) (lf 69823350956091) (lf 203417839091762) (lf 139652339056726)) (node (lf 963870385950048390) (lf 14631420108) (lf 3162371) (lf 963870385950048390)) (node (lf 1351817) (lf 1540282755446259734) (lf 3424585) (lf 1351817)) (node (lf 1387141674136125476) (lf 69825364451415) (lf 3416479) (lf 1387141674136125476))) (node (node (lf 29139004497941) (lf 1144019321196298414) (lf 8523849851) (lf 29139004497941)) (node (lf 119859250954395) (lf 7449731143) (lf 3211529) (lf 119859250954395)) (node (lf 15906250925) (lf 14564368537) (lf 3539285) (lf 15906250925)) (node (lf 1396146124410372118) (lf 1585320401457250336) (lf 116557896908816) (lf 1396146124410372118))))) (node (node (node (node (lf 1204357) (lf 1107986125593821334) (lf 141302345474209) (lf 98966247473176)) (node (lf 29139004465157) (lf 1441187619047702576) (lf 17114833147) (lf 29139004465157)) (node (lf 121508719763613) (lf 14027448519) (lf 3408153) (lf 121508719763613)) (node (lf 1433647) (lf 14967087323) (lf 3539287) (lf 1433647))) (node (node (lf 1543577607) (lf 35738221912093) (lf 1024109) (lf 139648446742556)) (node (lf 99516339626117) (lf 696389) (lf 1153060609606910140) (lf 99516339626117)) (node (lf 123705863938201) (lf 5839167571) (lf 3457327) (lf 123705863938201)) (node (lf 16040583343) (lf 68725718556749) (lf 3424613) (lf 16040583343))) (node (node (lf 9739988966106397196292) (lf 106115557073053) (lf 8523735119) (lf 116561118134336)) (node (lf 10256632912558071889926) (lf 5436399685) (lf 9445881518900173848766) (lf 10256632912558071889926)) (node (lf 98967590576260) (lf 121510599237781) (lf 3277117) (lf 98967590576260)) (node (lf 3557187603) (lf 121510330736797) (lf 3506545) (lf 3557187603))) (node (node (lf 14161191059) (lf 69823216672815) (lf 2056371) (lf 14161191059)) (node (lf 10330320810210796666888) (lf 100344827939109294114897932) (lf 3260675) (lf 10330320810210796666888)) (node (lf 1532077) (lf 9076770979996205891734) (lf 3244363) (lf 1532077)) (node (lf 99517816152213) (lf 140202833862875) (lf 3359103) (lf 99517816152213)))) (node (node (node (lf 2483101701) (lf 12685107355) (lf 9445746397716005126304) (lf 117657945423896)) (node (lf 83417800140907063963435012) (lf 1441187618913386528) (lf 17114816699) (lf 83417800140907063963435012)) (node (lf 1318945) (lf 16040845519) (lf 3522841) (lf 1318945)) (node (lf 4228243495) (lf 53332555817045) (lf 3211615) (lf 4228243495))) (node (node (lf 4764917767) (lf 68723570810909) (lf 8389500973) (lf 1736788)) (node (lf 6641530511650192507012) (lf 14228750533) (lf 2089087) (lf 6641530511650192507012)) (node (lf 123705863905425) (lf 5839151123) (lf 3375413) (lf 123705863905425)) (node (lf 4362477613) (lf 105180088500219139439820828) (lf 3359079) (lf 4362477613))) (node (node (lf 9731907717) (lf 139100905971885) (lf 202317522370640) (lf 139650862661696)) (node (lf 100615582834823) (lf 180325276237832) (lf 17249067233) (lf 100615582834823)) (node (lf 1324087980348203014) (lf 990909030104334484) (lf 3408193) (lf 1324087980348203014)) (node (lf 12550840499) (lf 9298167940976811278492) (lf 3424627) (lf 12550840499))) (node (node (lf 1220629) (lf 106115691372719) (lf 2023639) (lf 1220629)) (node (lf 1261025489527668744) (lf 15906611405) (lf 3416479) (lf 1261025489527668744)) (node (lf 3288703013) (lf 14564384981) (lf 3490125) (lf 3288703013)) (node (lf 99517749035156) (lf 1144037465621479630) (lf 3473791) (lf 99517749035156)))) (node (node (node (lf 9463472261) (lf 35738222026805) (lf 23891640356) (lf 1277980)) (node (lf 117108525670547) (lf 1153027620231151792) (lf 1711436586065690716) (lf 117108525670547)) (node (lf 35736342732817) (lf 663631) (lf 3227943) (lf 35736342732817)) (node (lf 7449600047) (lf 51133398294557) (lf 3408225) (lf 7449600047))) (node (node (lf 13355786375) (lf 106115557187741) (lf 15906472108) (lf 2080894)) (node (lf 1237015) (lf 647239) (lf 1720444884831944766) (lf 1237015)) (node (lf 1008911880453062808) (lf 14430134419) (lf 3506485) (lf 1008911880453062808)) (node (lf 11879702673) (lf 105181121531399715324264476) (lf 3506535) (lf 11879702673))) (node (node (lf 95118293082253) (lf 9298023808194401632412) (lf 1007699) (lf 139652204838996)) (node (lf 118209782145159) (lf 1695949) (lf 17249050817) (lf 118209782145159)) (node (lf 1368229) (lf 1540282755446358086) (lf 3547567) (lf 1368229)) (node (lf 1482805) (lf 53332690001999) (lf 3219847) (lf 1482805))) (node (node (lf 46731190509587) (lf 140200551833775) (lf 16577650871) (lf 46731190509587)) (node (lf 972861642219094152) (lf 6376005711) (lf 3547567) (lf 972861642219094152)) (node (lf 7315234853) (lf 14564384921) (lf 3424597) (lf 7315234853)) (node (lf 34638307581975) (lf 1585320401457348688) (lf 1179664) (lf 34638307581975)))) (node (node (node (lf 13221666949) (lf 68723570860061) (lf 24025874470) (lf 116558702215196)) (node (lf 117108525703317) (lf 1613893) (lf 1711436585126035516) (lf 117108525703317)) (node (lf 53330676293657) (lf 6510223377) (lf 3244331) (lf 53330676293657)) (node (lf 16040468655) (lf 53332555767837) (lf 3514795) (lf 16040468655))) (node (node (lf 1122313) (lf 139100906021021) (lf 909359) (lf 117659958689846)) (node (lf 47830433718279) (lf 5839118407) (lf 9445881521099734106334) (lf 47830433718279)) (node (lf 1315079681447600132) (lf 1531274456545771540) (lf 3424567) (lf 1315079681447600132)) (node (lf 12953460881) (lf 139103322218709) (lf 3408241) (lf 12953460881))) (node (node (lf 7674638256168252850316) (lf 35738356211759) (lf 2056439) (lf 138553498501216)) (node (lf 1253401) (lf 6241787981) (lf 3187075) (lf 1253401)) (node (lf 96768164659336) (lf 122610110881943) (lf 3457353) (lf 96768164659336)) (node (lf 1387141674136125460) (lf 69825364418639) (lf 3441021) (lf 1387141674136125460))) (node (node (lf 46731190542357) (lf 1581121) (lf 8389615707) (lf 46731190542357)) (node (lf 119859250946194) (lf 5302181903) (lf 3326217) (lf 119859250946194)) (node (lf 12684992677) (lf 15101272217) (lf 3359063) (lf 12684992677)) (node (lf 105015642742935) (lf 1585320401323032608) (lf 123154966773776) (lf 105015642742935))))) (node (node (node (node (lf 1204359) (lf 1107989974220062870) (lf 141302345441489) (lf 100065759117336)) (node (lf 46731190509573) (lf 1441187619047702560) (lf 16980599003) (lf 46731190509573)) (node (lf 6936696433977169445004) (lf 16040730831) (lf 3424537) (lf 6936696433977169445004)) (node (lf 3288719399) (lf 14832853147) (lf 3178845) (lf 3288719399))) (node (node (lf 2617319431) (lf 68723839311917) (lf 893005) (lf 1474612)) (node (lf 117108525670533) (lf 5704818693) (lf 1153060609606779068) (lf 117108525670533)) (node (lf 106113677893777) (lf 6107603027) (lf 3178801) (lf 106113677893777)) (node (lf 16040452239) (lf 51132995575837) (lf 3457381) (lf 16040452239))) (node (node (lf 9731907719) (lf 139101174472877) (lf 8523735087) (lf 117660629778496)) (node (lf 10256777027746147745798) (lf 180325276237892) (lf 9408965512754617893054) (lf 10256777027746147745798)) (node (lf 1368103) (lf 990910679573217476) (lf 3277119) (lf 1368103)) (node (lf 3959873587) (lf 139103053717661) (lf 3539313) (lf 3959873587))) (node (node (lf 10403111059) (lf 11732696719620923932718) (lf 1728691) (lf 10403111059)) (node (lf 1261025489527685140) (lf 14027432133) (lf 3293443) (lf 1261025489527685140)) (node (lf 1532079) (lf 9076798002144061472918) (lf 3260747) (lf 1532079)) (node (lf 103915996881045) (lf 140202833862871) (lf 3383707) (lf 103915996881045)))) (node (node (node (lf 4630585349) (lf 12819325083) (lf 9445746396616225063072) (lf 123155503644696)) (node (lf 99516071190675) (lf 106115557105825) (lf 2072701) (lf 99516071190675)) (node (lf 18143888220177) (lf 16040714383) (lf 3227941) (lf 18143888220177)) (node (lf 3154436111) (lf 68725987057755) (lf 3244383) (lf 3154436111))) (node (node (lf 4765048839) (lf 68723570745373) (lf 8389501005) (lf 1753174)) (node (lf 7822122132367603810436) (lf 13691822212) (lf 69826438225983) (lf 7822122132367603810436)) (node (lf 123708011454617) (lf 14430150867) (lf 3391797) (lf 123708011454617)) (node (lf 4362477585) (lf 105181121531399715726983196) (lf 3408231) (lf 4362477585))) (node (node (lf 10268778629) (lf 139100905971869) (lf 202317522370608) (lf 117661971955796)) (node (lf 118207768879239) (lf 180325276221448) (lf 17249067201) (lf 118207768879239)) (node (lf 12282355879) (lf 990910679573102740) (lf 3440961) (lf 12282355879)) (node (lf 12148170899) (lf 1826911) (lf 3252619) (lf 12148170899))) (node (node (lf 15944596496403) (lf 140200686117047) (lf 2023607) (lf 15944596496403)) (node (lf 119307280507017) (lf 15906480269) (lf 3449251) (lf 119307280507017)) (node (lf 4094042157) (lf 119311441764505) (lf 3359055) (lf 4094042157)) (node (lf 103366241058964) (lf 1843297) (lf 3506559) (lf 103366241058964)))) (node (node (node (lf 11074084997) (lf 35738222026781) (lf 23891312676) (lf 98966515908636)) (node (lf 117110136283283) (lf 1153027620231151776) (lf 1711436586065690684) (lf 117110136283283)) (node (lf 53330676293661) (lf 6510223437) (lf 3309863) (lf 53330676293661)) (node (lf 91277957943850287122137102) (lf 68725718605853) (lf 3440993) (lf 91277957943850287122137102))) (node (node (lf 11208417415) (lf 139101174472891) (lf 1957999) (lf 123157382692916)) (node (lf 30238247673875) (lf 712775) (lf 1720444884026638398) (lf 30238247673875)) (node (lf 1351717) (lf 1744981) (lf 3522869) (lf 1351717)) (node (lf 106114751783057) (lf 139103053766869) (lf 3539303) (lf 106114751783057))) (node (node (lf 113261375774854) (lf 1564735) (lf 1007667) (lf 123159664394326)) (node (lf 819738705199775878) (lf 1794253) (lf 17248821441) (lf 819738705199775878)) (node (lf 1450151) (lf 1540282755446358038) (lf 3375433) (lf 1450151)) (node (lf 29140480991253) (lf 69825498701911) (lf 3375485) (lf 29140480991253))) (node (node (lf 46732801122323) (lf 864796144299327662) (lf 17181884632) (lf 46732801122323)) (node (lf 972865490711134344) (lf 7449747535) (lf 3383707) (lf 972865490711134344)) (node (lf 7315365933) (lf 15101272277) (lf 3473749) (lf 7315365933)) (node (lf 1396149973036711974) (lf 1585320401457348640) (lf 100065222246416) (lf 1396149973036711974)))) (node (node (node (lf 13221798021) (lf 35738221977645) (lf 24025546790) (lf 117658213859356)) (node (lf 99516071190661) (lf 5704884293) (lf 141304224522429) (lf 99516071190661)) (node (lf 53330676293649) (lf 663569) (lf 3260715) (lf 53330676293649)) (node (lf 12819226791) (lf 68725987057741) (lf 3539297) (lf 12819226791))) (node (node (lf 1677795335) (lf 106115557138605) (lf 8523735119) (lf 123157516910646)) (node (lf 47832447000599) (lf 47834057990151) (lf 9445881521099734106302) (lf 47832447000599)) (node (lf 12148121765) (lf 1531270608053633044) (lf 3473719) (lf 12148121765)) (node (lf 1466419) (lf 123709890928797) (lf 3441009) (lf 1466419))) (node (node (lf 7674638256168252850312) (lf 69823350956087) (lf 2023635) (lf 139653010145376)) (node (lf 13745439023113) (lf 6241755205) (lf 3195139) (lf 13745439023113)) (node (lf 385069) (lf 9076798002144061571270) (lf 3490121) (lf 385069)) (node (lf 1387137825643986964) (lf 12913153249393756520526) (lf 3473789) (lf 1387137825643986964))) (node (node (lf 29138736029701) (lf 35738356260913) (lf 8389615675) (lf 29138736029701)) (node (lf 1286173) (lf 7449862223) (lf 3178773) (lf 1286173)) (node (lf 15906218149) (lf 1008925627905638552) (lf 3408215) (lf 15906218149)) (node (lf 855784546461073558) (lf 123710025212121) (lf 139647641436176) (lf 855784546461073558))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd52331c2b706a9 0x81a332c2bd07aa 0x165a0ffc1ff08c2 0x7ba103c5070ba2) (w 0x50e05281430496 0x12d2333c1cb0405 0xc941ab466988f6 0x125422a833a8cd7)) (q (w 0x13c42ee85770cdb 0x10642d285a709de 0x5a2278c425054a 0x168a135c26b04e2) (w 0x19c62de866f8bb6 0x140c27b857d06b5 0x19d604181dc8ce7 0xfac1af46778382))) (q (q (w 0x179c2be467988e2 0x14e233ec5570cf7 0x7e428185398bce 0x176233fc1c101ce) (w 0x1a0e2ca86818bb6 0x12f2342c4390965 0x3f2343c45f08c6 0x836084810b041a)) (q (w 0x22344c45703f1 0x7040fc4095812a 0x1a3624284a28d17 0x1a3e047809f0011) (w 0x175c348c5e70bc9 0xd8422f83668d27 0xd9e34085bc86c3 0x77234ac44d092a)))) (q (q (q (w 0x1164110869780f6 0x1a6e264868c8d33 0x1a7626a84d30c91 0x1a7432e84d70c95) (w 0x121426584a68d3b 0x15f42f385708d3f 0x13dc2e4845a8d43 0x1a8e2ed854c8b93)) (q (w 0x1a9626784c90c95 0x1a9433084d50c99 0x1a9e2ea85628d4b 0x129a354c12f0c61) (w 0x90c34f46ab890a 0x1abe2f385928d5b 0x1ace1fd86b18bca 0xfea35ac5d10a61))) (q (q (w 0x1ade2a884f30b36 0x15ca35cc5390a59 0x1af62ca86bb8bb6 0xff2357c6af0af9) (w 0x1afe2b984ed0b2a 0x1b0627b857d06a9 0x166a361c6af06a9 0x1b162a8859b8b3a)) (q (w 0xfe2363c6a30a5d 0x17442ba46c98b36 0x13cc29a81de8d97 0x115425846cd8af2) (w 0x176c2ca46cf86aa 0x1b4e23d84b28da3 0x185236ac4850949 0x179c2eb46d78246))))) (q (q (q (q (w 0x1b6e29c854a8db3 0x7da36ec1b902d1 0x16ea0c7c193031e 0x1b7e2d681938bce) (w 0x114a36dc6db0515 0x16442b446e18ce2 0x1b8e0b082d30a42 0x812372c46d08ed)) (q (w 0x11bc23b46e782a6 0x1bae0e781ea8dd3 0x25c00446ed812e 0xbf418086ce8ddf) (w 0xc0609f81ee85fb 0x148a367c243094d 0xd22291c16109d6 0x11cc10146f1865e))) (q (q (w 0x5a237ac26f0de7 0x10e425b46f78912 0x1bee1e383488df3 0xee61dc83c505b5) (w 0x14ba1e2c1cb03d5 0x167429a46fd8bb6 0xcfa380c5790dff 0x15da366c1c10d9a)) (q (w 0xcfc381c5a70b86 0x93c0f54705882e 0x9ce13981688e0f 0x15e2384c6bf0685) (w 0x494318470b8b3a 0x1c3e2f385ac8e1b 0x812388c4810969 0x812389c45f08ce)))) (q (q (q (w 0xeec16d471588e6 0x1c5e22c833e8777 0x11da290c52102c1 0x64c2f2471988d6) (w 0xb6a38dc4b30327 0x32c004471d85d2 0x72c383471f819e 0x33406480088e0f)) (q (w 0x1772391c6430e43 0x17442ee46b58d6a 0x1c9e35a84988e4b 0x7da377c0ab0ddd) (w 0x152c143472984be 0x191426786548e57 0x1a8e35185d88e5b 0x26407c472f850e))) (q (q (w 0x1cce2e8855a8e63 0x1cde16687358b2e 0x121425e473987f6 0x14f62e8853c8e77) (w 0x173c270473d8bd6 0x8ec12681688e7f 0x439f8564849b 0x176424c473f85a6)) (q (w 0x1a0c24c474189da 0x7b23a2c3fd0e87 0xf5c1aa47478396 0x15cc2ed85588e93) (w 0x1d3612f828a8e97 0x5a23a7c1c103ed 0xeea11ec23d04a2 0x13ac27443bb8792)))))) (q (q (q (q (q (w 0x13b42d184128793 0x294049800889d3 0x18040e581eb09d7 0x84c11182290c0a) (w 0x1d4633d85d68b47 0x1baa3a9c59d0b05 0x7440b446eb8126 0x1d3e12f874e8eab)) (q (w 0x14ba3abc47b0931 0x1a0c1fe46d18da2 0x1b1636282868eb3 0x772361c6c307ed) (w 0xc941aa46d18da2 0x1cbe39784988eb7 0x1d760ee86c7050d 0xfda3afc31b07f9))) (q (q (w 0x12340b447438e86 0x1d8e35184968ec3 0x14323b2c59d0abd 0xc841fd450d89ea) (w 0x1da6152833a8ecf 0x17723b5c07d0c2d 0x115419e476d8d96 0x13cc2ee85790932)) (q (w 0x13ce298853509de 0x138c28ec51d02c1 0x2298c00109c2 0xcf2270c4e309c2) (w 0x177422c84ef0aea 0x138e279849903ba 0x6660cf81990529 0x138e041822309c5)))) (q (q (q (w 0x1252277c0b501cd 0x1b41a142e185c2 0x15e60e581e88aeb 0x222a1c4f50a85) (w 0x13d429b476f839e 0x1dc639a83fc8a6f 0x20c22b84f303b9 0xb1a271c4e30446)) (q (w 0x1db419e44f38636 0x15941694773892a 0x1dd611981688acb 0x1dde125823902d1) (w 0x1a8c24e47798c36 0xcec22a84988d47 0x1dee27685730bb2 0x16642e0c5c30b81))) (q (q (w 0x1dfe1fe84530efb 0xff43c0c735058d 0x1e1618d82a50f07 0x1c223c3c2a5058d) (w 0x176c28247898636 0x19bc2ac478b8a5e 0x114c27a85c68f1b 0x6c0f544f58aa6)) (q (w 0x1e460be81ea8f1f 0x1b6e12f86db0e51 0x14242aec5c30ab9 0x1dae041876a8e53) (w 0xcfa3c9c72901d9 0x44c30d47958e96 0x115c25a4797823a 0x1e6e35d85048f33))))) (q (q (q (q (w 0x136e26e84db0001 0x15c427b857d06b1 0x174428344dd867a 0x12fa283c54f09ef) (w 0x104076479d890a 0xf0c1db82da8f3f 0x1e861988008876f 0x12623d1c45906b1)) (q (w 0x14bc2ec81dd08ae 0x1bfc0ee44ed89da 0xfea297c0e70a16 0x3aa2ecc35b0d5e) (w 0x6fc10146ff8e52 0xcc40e984688f4b 0x1ea618d85d88f4f 0xd8a3d5c4250929))) (q (q (w 0x8ac24b47ad865e 0x1abc1fa47af885a 0xb4c353858c8f63 0x16a1f1c3e30d4f) (w 0x6bc144405b8342 0x1ece116861a8343 0x1dd23dac3d70c69 0x5f412a4775847e)) (q (w 0x1ae635c81dc82fb 0xa9424e876d0675 0x1ee6197834a8f6f 0x10523ddc5e70b41) (w 0x1ef62ee85d10b4a 0x1dd238dc71b089d 0x1efe14c8297036e 0x9aa3e0c07d0c31)))) (q (q (q (w 0x1f0e14b829b0376 0x12c2372c3710dc9 0xea419e47c58872 0x17963dd85e4867b) (w 0x17aa3e3c19308a1 0xddc23b47c98ba2 0x58c0b282788f97 0x1400180d88f9b)) (q (w 0x1f4626b86e48f9f 0x125c392c7250b49 0x15e23eac4190fa7 0x105a3c7c1cb0f1e) (w 0x34c00447d7854a 0x1f6e2ce85b48fb3 0x1f7611a824502d1 0x16b23efc2a5067d))) (q (q (w 0x109420e84970db2 0x157e3ed855e8b5b 0x396166872901c9 0x81236cc5db0b5d) (w 0xb2a394c0390076 0x19f416547db8f1a 0x1f862e885be8cfb 0x16b2019c03301ed)) (q (w 0x13722d6c47b0872 0x7b226ec325056e 0x5e04f80f9002e 0x107a3f1c671089d) (w 0x160e2c1859d0b6a 0xa6414d826d0fb9 0x1f9e2c183588fcb 0x10bc1a0876d0935))))))) (q (q (q (q (q (q (w 0x17442d247e98552 0x1fae38184128b4b 0x16c23f6c4230949 0x170c2d947c98f92) (w 0x15ce36c85728b67 0xcea36cc425092d 0x10943ea47ef8d42 0x170c2d347d5854a)) (q (w 0x7ac105817c8b4f 0x26c0f7417d83da 0x156e3f0855a8fe3 0x1b4253846503d5) (w 0x1f8619d833f0716 0x4dc23287ed0831 0xa6a3f6c1ef03d6 0x8023f9c43502f6))) (q (q (w 0x15f23fac47304de 0xd6420b857d8f76 0xd2a3ddc2b7054a 0xc7c16747f78146) (w 0x1fee19787f68ff3 0x23fec19d097d 0x95c14b43c98792 0x82c13c47ff8426)) (q (w 0x9ce13a827284f3 0x12fc400c1a30401 0x200e239848504ea 0x72c333819f0409) (w 0x11442ad82cc833f 0x9e2402c31f0872 0x7b2403c667033e 0xc06d47918f22)))) (q (q (q (w 0x1e5416540db800a 0x51c12b81fe8f2b 0x154e2aa85529013 0x199a2aac31f08a5) (w 0xadc20f480b84e6 0x72c40381ea901b 0x202e239880a900f 0x203e13784730ccd)) (q (w 0x200e0e588030499 0x11a2408c4d70dd1 0xdc100406580ca 0x16c62e885b09027) (w 0x1d822f9c31f0be5 0x8dc0b44761833a 0x22419e4815848e 0x130c22e84c4902f))) (q (q (w 0x131623786668987 0x7aa3fdc36f0ff5 0xe943f4481988c2 0xbf61ee82fc8fd3) (w 0x2273c4e70001 0x139400044df89be 0x139628c81608003 0x58228cc51b02c1)) (q (w 0x14940cb41618a3e 0x146e2b082d2832f 0xb4a28fc56305a5 0x15a416945258ace) (w 0xb4e2b582d28ac3 0xc0a172c56d05c9 0x172c22d43038ade 0x116e2e6845a8ac7))))) (q (q (q (q (w 0x158a181c5e70605 0x170c0cb45638bb6 0x116e2e8845a832f 0xb92285c59d0a15) (w 0x174c27242e58b3a 0x146e2e9851a89cb 0x146226fc5d509bd 0x175428f45198baa)) (q (w 0x143e2e7850e8a3f 0x228ac5cf0a29 0x16e40b040018b72 0x14962dc852482c3) (w 0x139a2b3c5910b15 0x16442b044e78b22 0x13f62a484fc8ac3 0x152611082230c45))) (q (q (w 0x7160e281c30a61 0x129a2b4c17d0401 0x15b621a856b8302 0x12343c8825503d5) (w 0x9cc379425588ca 0x6bc2128554891b 0x13040d282768aab 0x2213bc4850e76)) (q (w 0x5040f6456f819a 0x222c8c1cb0b17 0x15b4251459d82a6 0x16e61a382eb0adb) (w 0x1d7a2e1c1790ec1 0x6c0f445cb823a 0x173633784148037 0x173e19483270e7d)))) (q (q (q (w 0xb3a2e8c07d0685 0x1f438445d38636 0x1e6c1a145d5873a 0x1dc416745db81da) (w 0x7bc09b84168bcf 0x10d2379c34300da 0x19bc379476182fe 0xbb43b047718d76)) (q (w 0x1aec38b81dc8f37 0x5ec37b47178dfa 0x11da0bdc4ab094e 0x130237bc46d06da) (w 0x6dc0b4481b890a 0x2dc27041b78376 0x1c461e987108377 0x207621b83cf0979))) (q (q (w 0xfea298c1c70a61 0x167c2e38451095e 0x207e0008500895f 0xf4c38886b107ed) (w 0x7240fc4821871a 0xe3419d41c9816e 0x20961e983f69047 0x18d2413c4711035)) (q (w 0xb6a414c62904de 0x5842a2482b87d2 0xe4441242318462 0x209617684a68a8b) (w 0x139a2adc55b059d 0x10e420d406f80de 0x20be265881a905b 0x17d20ddc0bb0375)))))) (q (q (q (q (q (w 0x11ec36c4831824e 0x99c0b085469067 0x11fc24c41618412 0x1f6210ec21d0413) (w 0x62c259426781aa 0x132c36a45478312 0x10c40b7849c906b 0xb6016841e906f)) (q (w 0x188a41cc2ff0835 0xf1241dc2430482 0xac01643c58486 0x20f61898564805b) (w 0x125a41fc4230945 0x220b7c43102de 0xc741674841803e 0xac41e78360863b))) (q (q (w 0x211624184b29087 0x211e1a582e90799 0x1cd61fd8735059d 0x3b239bc73707f9) (w 0x1c9420945078a0e 0xd8615883608e4b 0xd241a582e9055d 0xd2438e834a9093)) (q (w 0x212e2a185b68e3b 0x8a4397484d83ee 0x1d8c143472f8746 0xf641e985608ec7) (w 0xf641e98564909f 0x208e193882290a3 0x214e197836d0691 0x114a36ac4c90da9)))) (q (q (q (w 0x11940f64855884a 0x2166093829a90af 0x216e076820707f5 0x13a242ec39b0c81) (w 0x2a430a485f884a 0x218e12081ee90c3 0x21962a5853903f1 0xa32433c47d0929)) (q (w 0x1a8e113842d0d46 0x7aa35ec6bd0685 0x694224401b8036 0x209e413873b10d3) (w 0x7aa412c8250da9 0x13c2435c0a90eee 0x10c18e486d8736 0x20e615a8838863b))) (q (q (w 0x21be150842f0825 0x21c62d4870b0675 0x1aec21782a90cd9 0x5240fb466d8d02) (w 0x52c0fd487384ba 0x147427381bb10eb 0xbcc20d48778a42 0x13400442f785ee)) (q (w 0x5402e404d808e 0x53c100401580be 0x21e61f4835e80bb 0xd0a0bac1750279) (w 0x125a43dc2ab0102 0xdd423b487d8446 0xc6c1fa487f88da 0x428080c49103))))) (q (q (q (q (w 0x31604d81ea8003 0x140621c847b0d29 0x1b6234ac4d308ed 0x1c62441c5e90d02) (w 0x11ec38d4885899a 0x11bc34a471b884a 0x156c2aa488786fa 0x115424d455b863e)) (q (w 0x169c38585df0682 0x20121a0c4130b52 0xdf4442449b856e 0x1c662678718900b) (w 0x22262c9867b06ad 0x88c21287250939 0x222644483f69117 0xd8a446c4230825))) (q (q (w 0x132c3ce488f81a2 0x224e02580f89123 0xb0a44ac4d508ed 0x22661b188978612) (w 0x226e236833506ca 0x227621d82b50835 0x227e228877d07f9 0x3da450c2a50e11)) (q (w 0xc407c48a3819e 0x1d6424e48a581e6 0xa943f786628eb3 0x20060d288008fdf) (w 0x1312453c32f06c9 0x204e0e5846f1026 0x1a7a2e8c2a50ba1 0x1bda454c249078e)))) (q (q (q (w 0x2f41e448ab89aa 0xbf418148ad8172 0x1a4433d843f0566 0x49c0db829a85fb) (w 0x22be16a83ca8607 0xd1a0c9c1930899 0xa9438248b1853a 0x22ce26784c08e0b)) (q (w 0x1bc224dc0430935 0x10c3fc48b586d6 0x22de387841a8ff3 0xcfa45cc7c90965) (w 0xa941a148bb8fd6 0x22261958888917b 0x127245fc38f07a2 0x10ac3af86838d06))) (q (q (w 0x2fc1ac48c1873e 0x23160e081dc9187 0x231e1a3801d0691 0xff2398c04f0e61) (w 0x73c42048c98226 0x39a420c1ef03d6 0x47407348cb80f6 0x233e420834c919b)) (q (w 0x772367c4d50d9d 0x2240ee47018e02 0x234e29b81dc91a3 0xd9246ac5370b55) (w 0x3ca184c3630612 0xd8a46bc37d025e 0x77246cc46d06da 0x3c246dc5c90a5a)))))))) (q (q (q (q (q (q (q (w 0xba41a548dd80a2 0x211c1a442e98692 0x237e1f588d8908f 0xd8a432c865050d) (w 0x3f2470c35f0072 0xdb447043898712 0xd92471c46d065e 0x19c422648e5806e)) (q (w 0x21a426046718826 0x21a623584bd897a 0x238237dc09d0df5 0x1aa473c45d08c6) (w 0x32c04781cf066a 0x70412f81f891d3 0x238619988e091d7 0x15fa476c6b3096d))) (q (q (w 0x45c14348ef89d2 0x23ce161835e91e3 0xba41e682d9070a 0x28c1b786f091eb) (w 0xf3c188840c8de3 0x132423b440d8716 0x23e61bd847691ef 0x20fe209838b107d)) (q (w 0x3d247dc1d70ac5 0xfb200ec019003a 0x11d43d648fd85ae 0x23fe11182868f5b) (w 0xb4a36ec1b30db9 0x1b8a480c2e30702 0x532481c26304ca 0x241620d841f0322)))) (q (q (q (w 0x180a483c11f0be9 0x22c1e44909823a 0xe6c3bd490b80ee 0x60410581688ef7) (w 0x7720c0c4a70946 0xccc43c41c5838a 0xc943dd433388e2 0xe8c11487428f77)) (q (w 0x19610880648e87 0x172108c31b0e6d 0xdec3fb473784da 0x162e055858a90f3) (w 0x7b2373c0d50dcd 0xf3c261490d88ce 0xdc4442490f886e 0x244e1e787c49223))) (q (q (w 0x245623d83d70961 0x3b248bc3a307f9 0x60c21a4919821e 0xb741d9418385de) (w 0x11cc137889085df 0x246e02780f89123 0x236248ec7c90f89 0x11ac47b48d9865e)) (q (w 0x237e19788de91ef 0x1b9a459c46b1165 0x121412a46e788ea 0x19b61d2866c84ab) (w 0x209244dc0071135 0x45c3974825890a 0x209e23888268e5f 0x1a8a2eac1130ba9))))) (q (q (q (q (w 0xf7417e46a3835a 0x2c400280b285fb 0x2ce26488248163 0xb4a17ec31505f9) (w 0x1ba412c38d0732 0x23ec19f406f80f2 0x1fbe19287ee91f7 0xd6248fc13b03bd)) (q (w 0x248615b832d0172 0x77e0ef88d5082d 0x1072491c09f0e41 0x7c15749258316) (w 0x28c3fb82e9003f 0xc6c21287588fef 0x24a60248008924f 0x532495c2b70835))) (q (q (w 0x17342ca4027804e 0xf82496c4250ebe 0xd62497c51f0b1a 0x109c2094931856e) (w 0x13fc04649338542 0x27c449408d89b6 0x32c04780f289ff 0x3d447a80da9127)) (q (w 0x11840278003118e 0x7bc12082430396 0x162c23380a30282 0x1ed4317458b86f6) (w 0x23d60a8815c8f6b 0x57447c845f0fed 0x2122148c28f0522 0x1fde05181eb08ce)))) (q (q (q (w 0x5540ad829101f1 0x162c1bd87f70146 0x1b7447a81688523 0x7b40e780090092) (w 0x1fdc11f82330522 0x8ce1bd858b0146 0x232148c4c90e75 0x162e05f80c10186)) (q (w 0x6460c3819108a1 0x31a3fbc6b30f89 0x31e0fc81f70056 0x1b8a3e3c7c7096d) (w 0x19d247ac3db07ba 0xb741fb46758386 0xdec306493587f6 0xa84209460d86da))) (q (q (w 0xdd430549378dc6 0x14942c449398c9e 0xfb2177c2ef1277 0x145c0a643ed870a) (w 0x24f6030802d09ce 0x53249cc60d1271 0xa420a6c51d0a2a 0xf7425b493f88d6)) (q (w 0x250e1b886949283 0x11423e3c31b0f8d 0x12407b49458636 0x25263908009128f) (w 0x252e18982b3058d 0x128a217c42f0dc5 0x1ec30e494d88ca 0x1f6c209494f8106)))))) (q (q (q (q (q (w 0x1eb606887ac8fb7 0xeb628d85870759 0x59e0b1816704a5 0x146e1ea83d10ac9) (w 0x12342c3c14f0ea9 0xa7c39f475583fe 0x70405f81f892a3 0x25561eb87ee92a7)) (q (w 0x255e07b806301f1 0x8b41d484250681 0x256623d86848683 0x23ca38dc4390e35) (w 0x256e23688e3065e 0x12fa1b0c3610841 0x20b24aec4cf08d6 0x28407c495f8562))) (q (q (w 0x258e15b82c692c3 0xca1abc0c106ad 0x34407b4033806e 0xe541d3856492cb) (w 0xd8a046c4e1011a 0x5dc20a43638e26 0x87c291417382e6 0x1b1c1424177842a)) (q (w 0x138e1cd84e28d8f 0x1472389c2c1083d 0x125209ec13d0a1e 0x24aa4b3c47d0726) (w 0x7a24b4c7870896 0xec472496b88c2 0x25b6387880c91cb 0x1b8a01dc03b0585)))) (q (q (q (w 0x1c3c495496f887a 0x10e418d83fb0b26 0x88c36c497187ae 0x25642f4868108f6) (w 0x139c28b497384be 0x95c4ac4517920a 0x17ac2d8892a92eb 0x11ec44184b28b63)) (q (w 0xf5c1fa48838872 0x9fc34249778636 0x16ec2f686d9089e 0x16bc38785b30d02) (w 0x25e623d8439084a 0x25ee209878d058d 0x25f621484270dc5 0x1da24bfc8b70a05))) (q (q (w 0x25e441649818eda 0x10e42d887c49307 0x261605b80e68b63 0x5d620b81750825) (w 0x11161ec84450961 0x261e04182a50e2d 0x125a4c4c25b1089 0x1f124c5c47f0436)) (q (w 0x5c422647c588f6 0x47447f498d88a2 0x263e1cc83fc91ff 0xbd617a82f9058d) (w 0xbe6130825b0a41 0x13824c8c4390839 0x52c38949938186 0x6340ca841c8e27))))) (q (q (q (q (w 0x31e40f80c6832b 0x138240fc2a50ee1 0xb041ac49958116 0x14942c483b0932f) (w 0x1864407861a8763 0x11e425845258c4a 0x11fc24b44b18952 0x266609586308b13)) (q (w 0x114a4cdc25f0965 0x4e40f1499d835e 0x8642c4499f843e 0x264440486f88b13) (w 0x9a413681689013 0x1cfa4d1c2031343 0x1cfe0438395074e 0xbce17982fb0899))) (q (q (w 0xbee30283c50c0d 0xf161d283930ac9 0x20ba292c5250c2d 0xd6230bc47304de) (w 0x9bc260482f8182 0x1d439f49a588e6 0x60308000934f 0x1882030c6a90c05)) (q (w 0x1482354c123025e 0x240c49749a984ba 0x26b604186269357 0x9aa4d7c1b30fb9) (w 0x914135423f847e 0x26ce35089309363 0x180a4dac14f0ee9 0x6e413549ad935a)))) (q (q (q (w 0x24ba4dbc2970536 0xa621c1c3831072 0x1b7241cc26b0dba 0x9a614d829704d2) (w 0x1272482c02d1209 0x87c29049b98446 0x20c31b49bb842a 0xa0422946378c1e)) (q (w 0x18040448604937b 0x30c4cb46058ed6 0x1c3638686148ed7 0x265e30a81210be9) (w 0x25ea20cc4250831 0x9cc02e49bf856e 0x11cc0e5824b0ef2 0x9cc3bb83008ef3))) (q (q (w 0x54c38a430184ea 0x8d412288388e2b 0x24ba11ac4d1136e 0x26b2122c3a50702) (w 0x4ac11a483983aa 0x185e30b862a846b 0x1d52000c08b0001 0x47c3b3475584e6)) (q (w 0x1f063e086068ecf 0x57238ac1cb0e29 0xbec30849ad8062 0x18c00442fb8c12) (w 0x270e01e815c9383 0x1b740a8804902b9 0x1b76153895082a3 0x254603980810791))))))) (q (q (q (q (q (q (w 0x3c24e2c0bf0c05 0x3c603680890e1a 0xd524e3c441089d 0xb1a33ec2b70cfa) (w 0x26bc3f249c985ba 0x56c07c426984d2 0x15a60e585688fcb 0x4dc4d7c0b50f75)) (q (w 0x189c2378747100e 0x272e036827d095a 0x4dc3bb89af033d 0x72c237874703d6) (w 0x23be4778930935f 0xdf407949cd884a 0x1df422849cf824a 0x11a4034800893a3))) (q (q (w 0x189403e861280d3 0x1b40f888070e46 0x180c03e861493a7 0x188403e860e93ab) (w 0x9cc409806893af 0x5044e982551016 0x26bc23787470f22 0x189c13e806d0396)) (q (w 0x90431540699396 0x15a24e5c1cb03d6 0x221c1be81551022 0x18c44ea874708de) (w 0x55603683d71396 0x95c3a985ef0969 0x11ec05a82010cd6 0x1ddc3258807029e)))) (q (q (q (w 0x7ac25687070482 0x268c40345698396 0x1c82383c1cb0f22 0x8024e5c7470282) (w 0xea412b861b136a 0x72c23d84990cd2 0x20ec30d46698426 0x272c33482fb00fa)) (q (w 0x15fc3a986810bde 0x15a438380b50cd6 0x72c0aa846f03d6 0x556256806d03e2) (w 0xbee09584d704d1 0x19320aac1550c4d 0x15a607f82410ef2 0x202c03e87210c11))) (q (q (w 0x1dd2334c64d0c36 0x15a433487378e6e 0x1d1c0f587910282 0x189c03681cb08de) (w 0x156a034c06902aa 0x2ba0aac2a50086 0x1c840cf455b8f9e 0x3143a387770282)) (q (w 0x31623781cb0136 0x8040cd89ad01b1 0x11bc0e58777029e 0x366049835103ce) (w 0x4dc0f3c3250e09 0x36606c85790ad3 0x29406c859d0409 0x1a406289af0126))))) (q (q (q (q (w 0x1d1a062c46f0396 0x156a06cc0690ad2 0xcdc06c80631246 0x2206cc0c506a2) (w 0x334057455b8f1e 0x5f2057c0630006 0x15c20bec1eb049a 0xc9430a833d12da)) (q (w 0x8140a3824d0c66 0x15a60e5846f033e 0x4fc0b480650011 0x5f42b4878f0af2) (w 0x13140cf820502a6 0x9f423780c501b2 0x172032c1cb00d2 0x7ac3c887751342))) (q (q (w 0x1cda034c46f0396 0x2bc2ad80d98396 0xcdc315806900c6 0x4fc2bc406988de) (w 0x1a431580d91346 0x72c03280c508de 0x132435540658c4e 0x3162b9882c80d3)) (q (w 0x1b620bec1950511 0x160c461428986ce 0xe0e1c1875a86cf 0x13163b4831b0d7d) (w 0x156e19289b30ed1 0x12622b4c24f0fe1 0x22943b745739302 0x49404d873103da)))) (q (q (q (w 0x17843d5458386fa 0x18541d487690e16 0x1da2334c32508f6 0x1afe21286ab8fd6) (w 0x19a431287218752 0x19a64028325054a 0xcfc3b58941134d 0x1aec3a985ed0ed2)) (q (w 0x20b42d785b50b66 0x1cde12f82b70872 0x160e2c186690c65 0xdf4092809b0fc9) (w 0x18541d484f08cd3 0x160c09b86690c66 0x10be218842e8b07 0x614334c47d08fe))) (q (q (w 0x84c3bb85730f6e 0x104a2b9c09b03de 0x15dc2d3876f884a 0x18fc1cd86be8ef3) (w 0x1f3e1928641054a 0x160c318839b12a9 0x1c3c1c185c88fd7 0xadc20985a10cf6)) (q (w 0xe0e21287b7074a 0x252a3f8c2a5064a 0xe6c3bd85730ab2 0x84c19282a50fe2) (w 0x26c0f681bf03de 0x7ac0df85c88ae7 0x1fc23eac7d50426 0x16843ea84570926)))))) (q (q (q (q (q (w 0x26c19284f10832 0x15cc09b886d054a 0x1c8431044198fd6 0xc9435f4493854a) (w 0x124c278c2a50736 0x10662c18419064a 0x162a249c04f1251 0xcfc20b89310022)) (q (w 0x155c35d866f0cf6 0xc9415b82c70ab2 0x106620c86328023 0x15ce2eb869112b1) (w 0x160e04d877703dd 0x25c22c5c37d0d29 0x186431f8639022e 0x192415287368e43))) (q (q (w 0x131239bc3250c42 0x20b2262c39d022e 0xadc33185810b66 0xf5c3f5c3250fab) (w 0x1c8639087370fe3 0x104c1e786c10b41 0x128c16a842310d2 0x1894360c4c90ada)) (q (w 0x1cde192838b073a 0x24ac163844b0825 0x1c3c2ae85a70897 0x1cdc3b485710aee) (w 0x1cde19282a5056e 0x7bc11d824304ed 0x18c211dc1ed08c2 0x90c2b487210e6e)))) (q (q (q (w 0x11842c5846503de 0x31419f456983da 0x31619282a5056e 0x112a390c2b71059) (w 0x1c3c2ae85a7056e 0xa9419f85710aee 0x15a62b4806d064a 0x1e1a2e3c5530b8d)) (q (w 0xc6c15b84170f1a 0x162e2c582a50c7e 0x1c0e3f687030fc1 0x1da417a800b0119) (w 0x1d94385875b0596 0x30c2d085a90cf6 0x1c143dd84170182 0x2361528325056e))) (q (q (w 0x1b5239bc13701ba 0x105a3f0c0b3086a 0x1cdc2c547ed90e2 0x19420c8569026e) (w 0x1c3c49e880c8b17 0x1eec20b80870b42 0xa9419286190e0a 0x4dc06e8065011a)) (q (w 0x20641268185049e 0x10642b4858b0832 0x1b40f3418580ca 0x10642b48137030a) (w 0x1abc3a4418580ca 0x7cc4ac41e792ee 0x260c31c424d883a 0x184220cc2b70c82))))) (q (q (q (q (w 0x158c3a9847b1186 0xadc41685af0b6a 0x162e387882c8ad3 0x1062357c06d0189) (w 0x15a406287c10482 0xc940f781ed037e 0x10660c280650d5e 0x1c2c49880df067d)) (q (w 0x1f6c2d085a90cf6 0x181c21282b70826 0x37e1928641054a 0xe0a2b4c0bf1399) (w 0x7bc0f68213037e 0xe0e15283ef064a 0x1b4357c779067d 0xe0e15283250706))) (q (q (w 0x19bc2ae85b30895 0x24c4225c57f0b02 0xe0c30880bf056e 0x106406f8325054a) (w 0x26fa1c1c18500ca 0x25ea20cc4250636 0x183a382c31b084a 0xa9419285690832)) (q (w 0xc6c2ea80108833 0xa9420c865d0c22 0x61403283830f9e 0xc9415286ae8707) (w 0x23405f87ba8833 0x151e2a389c68ad3 0x614032856901bd 0x1c0a06fc383026e)))) (q (q (q (w 0xe0e03687c1049e 0x15dc387855d12d1 0x15a645d833f0ae2 0xc9426982b70706) (w 0x3840624383854a 0x190c1eb89710cfa 0xe0c1bf863f11ee 0xc941a883370c0e)) (q (w 0x250439f4383854a 0x1d4c2f687690ed6 0x16bc2da85b30d76 0xc9412f8439105a) (w 0x8ea03ac075056e 0x1d430986c107fe 0x119430486010d2a 0x7b4121824f08c2))) (q (q (w 0xa94192806d0e06 0x4dc2b482b709a6 0xadc1528325011a 0x7b203ac065030a) (w 0x104c0368423129a 0xe2c35d866f067e 0x1eec2ad857f026e 0xadc03a80bf1186)) (q (w 0x1d6152832509a6 0x79c18d81010021 0x183c30980c512e2 0x4615b82a5064a) (w 0xadc008844b1185 0xe0c03a837f11ee 0xc941a88337054a 0x4606f818500ca))))))))) (q (q (q (q (q (q (q (q (w 0x1f9a032c16d089d 0x107203ac2c10296 0x189a046c43d0292 0x171c14540118022) (w 0x40641f833a81bf 0xc943b486a10ed5 0x79e0d5828a830b 0x7211dc55d0599)) (q (w 0xe141e5401d81b6 0xe1615286aa8707 0x1eec2bf86bb11f5 0xffe15283251262) (w 0x158c19f81d7082d 0x1b320ebc6bb0cde 0xb4c270890b0276 0x112e1c983a5078a))) (q (q (w 0x109419282a511dd 0x1c2c2f089b88ac7 0x24ba2b4c8170752 0x17041ac866b05e6) (w 0x1d943c345e18cf6 0x112c2d483150566 0xc9415287b70826 0x177a225c4250446)) (q (w 0x178619285d70bc2 0x6ac1698443089d 0x4ec09c81c5115a 0x177c3de85370b82) (w 0x158a221c0bd0bc6 0xfbc38680f3016a 0xc94212856906fa 0x6ac4e3466b8022)))) (q (q (q (w 0x1b8c15f83548cfb 0x70c33e81c511ea 0x1b43ef42bf83ba 0x1b642ee86cb0cd6) (w 0xd560088223064a 0xa94079806d1175 0x112a335c7310e46 0x112e2b180c10186)) (q (w 0x15a431281250cd6 0xdf41aa847b084a 0x3a21aac011064a 0x20e40084563807e) (w 0x184c22185e08ad3 0x267c1c982ab057e 0x15a43b987e9067e 0x14dc33d86cb0b82))) (q (q (w 0x178c2eb85dd0bbe 0x109411183250db2 0xa9435f42bf8022 0x15a62ac87868887) (w 0x112e008844b0c7d 0xc9421289811371 0x112e225839b0022 0x22f0c8b90839)) (q (w 0x1c3c19f8359005a 0x15642ab86bb0cf6 0xa9418d82b70f0e 0xf40784001864a) (w 0xcfe0d4845081e3 0x19ae1d283930dc5 0x198a0b0c18d02c1 0x104a0c6c31b0f62))))) (q (q (q (q (w 0xa941ff855b0922 0xc94498857f0cde 0x1246283828687ff 0xd54309847b057d) (w 0x180a15fc62b07de 0x255c2b74355900a 0xd5415f450781ee 0x22ec07887da857f)) (q (w 0xafe15f863281e3 0xafc1aac0830831 0x2fc31442bf8022 0xafe15f86328833) (w 0x7c400880010c61 0x138c3184001857e 0xafc000862b0022 0x415f844a8003))) (q (q (w 0x146c09d84e08897 0x1fbc43787ed0182 0x169c0c282a507fe 0xc941cd87690aee) (w 0x192400086390022 0x582000c44b057e 0x431941618456 0x61604483408003)) (q (w 0x1e5215fc7dd136d 0x235c07b806d007a 0x18021a0c37d025e 0xd04301444b8752) (w 0x2d415b82a5064a 0xa94078434187fe 0x2d41a0860f084a 0x4419282b707fe)))) (q (q (q (w 0x48c15f40018002 0xafe28a851a81e3 0xa62000c4f10001 0x3c607882710366) (w 0x18cc00883550001 0x3c609180f08003 0x1142091c7c90df1 0x6bc14542718642)) (q (w 0x47c35b8341823e 0x9644d443218642 0x4269863086ab 0x426486350fe2) (w 0xcec18c83b087ff 0x1c3c2b88557058e 0xc941528721056e 0x440448001091e))) (q (q (w 0xec61ed83dd07ae 0x1faa271c70f0e41 0x402062c0c50762 0x1aec33781d708f2) (w 0xf3c21b82908203 0x15fc2d7875b1256 0x11ac19282a50202 0x31431a4101856e)) (q (w 0xffc00880010202 0x11343be83fa8003 0x4060cd817a818b 0x206a0ebc2490d3d) (w 0xa4624284bf061a 0xfd20d1c1a30891 0x1c3c4c843b18b2a 0x13c63c581e287ff)))))) (q (q (q (q (q (w 0x1e722adc1110c41 0x1f8c20a44498892 0x112614884488adf 0x26ea129c20b04a5) (w 0x10ec4b7467d8356 0x1bf43cc81dc8d3f 0xa142a5854d0d22 0x97c36381dc8d43)) (q (w 0x11b44a146ab8382 0x1ade1b787ac8d5f 0xd8a35fc36d12b5 0x30c03a436388ea) (w 0x1b060a4892480eb 0xaba363c24f0dd5 0xd34467800305d6 0x7ac23284a908ce))) (q (q (w 0xd3612780a9078e 0xd1c17588c7055d 0xef4251837708be 0xef626987cb08ba) (w 0x782269c7f30949 0x212c20f41e191aa 0x1c0e08880e68d9b 0x1802386c4810dc5)) (q (w 0x148a391c117023a 0x1d5239bc1ad0356 0x2d4475473f816a 0x19ce33980e68e93) (w 0x267c0f1813b0389 0x121e243856c838b 0x1d7a2b6c9d107f5 0x9bc148475b8716)))) (q (q (q (w 0x1dae10380e68523 0x15ae242856b0d19 0xa2a346c2570f49 0xbe4145c2870cfa) (w 0xa5c080829a8cfb 0x1df6484862a8203 0x14220cdc19b02d1 0x6b417c423b8476)) (q (w 0x1e1e4dd81c48a13 0x85e10b82250a41 0x89614385090519 0x109c150831905c9) (w 0xb9e17382ae85cb 0x19f4112815f1375 0x8960e181dc82bf 0x87c0f1816d0519))) (q (q (w 0x87c0d686aa82db 0xb6e18282da8a13 0x20f21abc32d06ad 0x19f649a83fb0a8a) (w 0x244355c0a10011 0xa4623982908f2b 0x1e2e073878b1189 0x2fc089807b0a5d)) (q (w 0x90c313452f8382 0x58c0b2827a8f33 0x9ee1bd889482c7 0x3b211dc23b01d9) (w 0x13c6110807b09e2 0x7ea37fc6ff0599 0x10c2ff46cd8d9a 0xd9c22c86cc8f4b))))) (q (q (q (q (w 0x1b3605f878a86cf 0x2b21b3c0bf06cd 0x1ae44a9478b80c6 0x1ba61bd86e88d73) (w 0x243a3d6c4591261 0xe841fe47b184ae 0x45c30a43a1862e 0x16c422a87d48f6f)) (q (w 0xa1c0d683548b63 0x24ec1d947bb851a 0x10ec15e841a8767 0x85c12e81e68f7b) (w 0x28c31341e78f76 0x8ce11986268f83 0x1eea060c0c11325 0x185c31447c9842e))) (q (q (w 0x137c196882e8c2f 0xb34007804509f6 0x1f3e15b8713058e 0x180a3eac0bf1195) (w 0x1c41e447db8226 0xd4c20d47e380fe 0x85e037821686a7 0x444381806f0f91)) (q (w 0xadc49085168fcf 0x1fa608886148a2f 0xb2a3f5c2c1116d 0x163426f82a30082) (w 0xcac17f83e1125e 0x1c4c46188b706b6 0x248415b870f017e 0x1e7c27342ff8cf6)))) (q (q (q (w 0xf5c2d8406f80de 0x19ec38785168e27 0xfc02085930a2f 0x120c13184b48f3f) (w 0x1fb6152885e896b 0x160c0da805b02b9 0x14409080530282 0x6d601d81fe80b7)) (q (w 0x15e436a80b30ec1 0xdac1af45839006 0xdd447b4761865e 0x95c1e784b68fdf) (w 0x6121b1c1ff06c6 0x20c0734185854a 0x1fce1d189268fe3 0x200e13281490bc1))) (q (q (w 0x1c060448701102d 0x17d240bc0010c5d 0x91c25541198232 0x20be02185fa9037) (w 0x104a41cc3bd0c59 0x205c41c483b854a 0x80241fc6af107b 0x223425541998332)) (q (w 0xc06b484b8cde 0xf6421f84b681af 0x14be116852e90db 0x21c6075800b01cd) (w 0xb060a582c106cd 0xc9441d857d0cc5 0x22361c782d28afb 0x22d220fc029083d))))))) (q (q (q (q (q (q (w 0x34c03548ad8152 0x18ea035c33503a6 0x68a0e9c63d0002 0x1194459895d061a) (w 0x68e13786f503fe 0x1132186c2b70f51 0x20741ad46f58d3e 0x1ae23d4c67b116e)) (q (w 0x1a6449846b98382 0x141428186fd0cf6 0x20aa40ec07b0e06 0x11f434f482b87d6) (w 0x22e616f89c8916b 0xf7a1d6c2e30759 0x225c1b243df8d4e 0xcbc23a80d10d6e))) (q (q (w 0xad416346a786de 0xaba17bc2f7112f 0x22c06348bb85d2 0x2652063c1c100ee) (w 0xc6c48b48c380ee 0xda616183689197 0xec206fc0df1289 0x6c21d8c39b0fda)) (q (w 0xec228cc5190a52 0x1af41fa43b18636 0x1af613188448a53 0xe3c43348cf92fa) (w 0x23561df834e90cf 0x10e423d8289089d 0xce424e4289884a 0x22b61df88ac91af)))) (q (q (q (w 0x14c2209c2c50825 0x21c40e481f9007e 0x14c627b853d01d6 0x6c229ec89d0dc5) (w 0x20427348718086 0xdb41a5407380e6 0x72c3ba81ea8103 0xdae1b583468eeb)) (q (w 0x80a477c4cf0ded 0x11ac13789a508ca 0xa642e1829691eb 0xefc1a342978986) (w 0x9fe13f85308b87 0x15a247dc3771109 0x23522b4c31b0fda 0x11541ac437986f2))) (q (q (w 0xcec3a5896286b3 0x11541c2433b864a 0x203c01b87f4870b 0xe1424a40378396) (w 0x1c560668714870b 0x137a3a5c2bb0b9d 0x7c1a5480f80e2 0x1c0200fc1ef05d2)) (q (w 0x22ec43c4701845a 0x4b42ff487986f6 0x2dc03787c89177 0x10401f851680df) (w 0xc5c1cf83fc8a2f 0x13c608884f08f93 0x17661ea83130bb1 0x76c46ac4570db1))))) (q (q (q (q (w 0x16ac2d385370bbe 0x2020edc425082a 0x19c0834081865e 0xe1c07e406380c6) (w 0x8bc216849c80cf 0xde604e8378845f 0x19721c3c37b01e5 0x1e82485c8f7110a)) (q (w 0x229407c83490032 0x6609283bf06f2 0xd2616a82d90799 0xde614487ff0e35) (w 0x84c12b8573092d 0xde40d4829b0532 0x15a1bcc47b084a 0x169441d4057834e))) (q (q (w 0x27400c41a78bba 0x13a42de401986fa 0x1c6e21286708ae7 0x2b23d0c59b0b51) (w 0x6bc24d40ad8006 0xb2e15d82ca8937 0x1c3c2d284130835 0x1d7a209c5d70bba)) (q (w 0xe123ffc7ed0b2a 0x1dac1fe41a7834e 0xccc47082c28ed7 0x15e18780568587) (w 0xcce020803f09c1 0x19e2270c475111d 0xc1618383050d0e 0x21d2332c6650dc5)))) (q (q (q (w 0xe341f14687805a 0xac420d43e387f6 0x266a43ac32306be 0xbc0a646898d12) (w 0x223e16a88fc805f 0x15562aa84250ae5 0xaba470c4d90ded 0x29c04a48fd911e)) (q (w 0x238c4e088d8812b 0x2b600380ac921f 0x1bfa33ec8510cf9 0x122c25e49178086) (w 0x248e25d81fe897b 0x13040c081a50e75 0x243c4294181890a 0x696197836d118e))) (q (q (w 0x113a260c3330ac9 0x203a2b9c4390ae6 0x5e40cd480f80fe 0x1d0a0bcc15d0416) (w 0x24141ad419b822e 0xeba105c70f0cf6 0x1872168c3b505a2 0x201a1d7c6450452)) (q (w 0xed60e58791091a 0x2462246c3250e01 0x10cc40d470180f6 0xa4626582908e87) (w 0x170a265c4d510fd 0x133c47a45c386ee 0xc161f583048f23 0x21e22c1c4c90b05)))))) (q (q (q (q (q (w 0xacc2ec40a38146 0xbbe16e82ee8567 0x126623e83810931 0x3b407580bb12a1) (w 0xc5e18b898e8bb3 0xfc1e489511309 0xda22ecc5d90082 0x1e23a800701a6)) (q (w 0xda61e0824f0215 0x1a5a1e0c47b0f55 0x239c4794697845a 0x1eae231845d05aa) (w 0x15942e783330595 0xb2e193832905ee 0x16cc2a185ed0d11 0x1f5a193c25f0b6e))) (q (q (w 0xb8c2e743298cde 0x16de15283430fbe 0x109418c86e110dd 0x8640e388648d13) (w 0x19ec3d181f8838f 0x8a43f946e18a72 0x11543a047a3822e 0x165418b47418b2a)) (q (w 0xad43c1466d8cda 0xcac36147838626 0xe8c46446c387a2 0xfea40dc31b100f) (w 0x2ec2b148658626 0x12f616c84bc8ac7 0x113422881710a31 0xb8616f82e082e3)))) (q (q (q (w 0x172a28cc39d0ca5 0x189a362c11d0d8a 0xfa425e425584aa 0x18bc000861c90f3) (w 0x52436081969193 0x63e132818f088e 0x1ee20cbc8a50011 0x1e6c0f747b99082)) (q (w 0x90e12188350d5a 0x1872134c12704d1 0x21f23cdc39b0746 0x1db41c248e788ae) (w 0x88c08e8926870b 0x23ce427815e8edb 0xac41e7832306bd 0xe6c2b483b10886))) (q (q (w 0x13be28684ee8763 0x176c282838b1095 0x89c291456981da 0x212e47381dc844f) (w 0x10941d483850ba1 0x20461bb8810870b 0x1ffa473c3c710a5 0x10942e648f58736)) (q (w 0x19e0338106920b 0xd1a083c3b9118d 0x218a48cc32f06da 0x1c0a431c6270152) (w 0x5840ee4703817e 0x150429a895303f6 0x21220b0c1c1017e 0x88c4624107820e))))) (q (q (q (q (w 0x71e12c81c683f7 0x30e06182b906b5 0x23aa015c02b018d 0xf3c05a84b70e7a) (w 0x31e12f835f06ca 0x7040fc802b03ed 0x1600280d68057 0x189a06bc173126d)) (q (w 0x1bcc31341738f72 0x1f0c11f87be83ef 0x7ae0f58626847f 0x224c04d84ff032d) (w 0x84c3bd419786ea 0x60215cc39b0ee2 0x65c31341818992 0x1f43b941978242))) (q (q (w 0x2fc31744b78752 0x109439283c089ff 0xc5417982c68de7 0x23b2392c5bd0ab2) (w 0xdc4318473d887e 0x19241b886468ee3 0x1dee15286f28ee7 0x22223dcc6330736)) (q (w 0x18b21c8c3d10722 0x8543ae47bf8106 0x1ee63dc862c9113 0x231242cc1bd10b1) (w 0x8b4475c4970d6a 0x1a4c419492580f6 0x235c0ee46938f8a 0x235e37e868109d2)))) (q (q (q (w 0x19ac34f82f30835 0x12742c48967074a 0xb7434f42f3884a 0xde2229c44f08a6) (w 0x25d21bcc4d7025e 0x235446b449d8d22 0x18a246ac4250d02 0x4e42b748d792e6)) (q (w 0x189a2b7c1ad0852 0x8fc31342418482 0xb5e16b8486847f 0xf9623583e50979) (w 0x77a243c4cf0f85 0x520efc2ab0276 0xc2c39d4015833a 0x67623883eb0cf2))) (q (q (w 0x105200dc01b0c4d 0x82a032c42900ca 0x22b4313420b856e 0x2a605486268557) (w 0x1302185c4cd08ed 0xe3c36143eb9242 0x70c0c486648983 0xe3c47f828d08b2)) (q (w 0x19ec2a881dd02da 0x140c28586fd09da 0x116608e82230a0a 0x13b204dc09b0c4d) (w 0x19962828459073e 0xb0e16c83e90585 0x189a1f4c31b0f01 0x116407641cf839e)))))))) (q (q (q (q (q (q (q (w 0x1e3c3134459823a 0x92e12586268d87 0x189a09fc13f0c4d 0x7b431341e983d2) (w 0x50e0a1862683db 0x189a333c6670c4d 0x29431341ef83de 0x24e0498626814b)) (q (w 0x189a047c08f0c4d 0x27c3134097812e 0x2ae0558626813f 0x189a0a0c1410c4d) (w 0x79431341cb8396 0x7360e6862683cb 0x51211cc2390c4d 0x93c313414583aa))) (q (q (w 0x15e62bc8626849f 0x189a39dc7770c4d 0x1fec31347478e8e 0x1e0640586268eef) (w 0x189a0cfc19f0c4d 0x16443134017802e 0x1ab635686268b23 0x189a3c7c86b0c4d)) (q (w 0x204c31346ef8dde 0x1fee43086268f87 0x189a405c8410c4d 0x23a431346cf8d9e) (w 0x1a3e34786269027 0x189a378c6f10c4d 0x224c31348199032 0x2c60ea80b09083)))) (q (q (q (w 0x59a430c96b0c4d 0x1c1c313416783aa 0x18de0ea86368e0f 0x181206cc0d90c4d) (w 0xc04313460583aa 0x1bae37586268603 0x189a1a6c34d0c4d 0x75412946c78d8e)) (q (w 0x16e02d862684a7 0x1e2a2c1c5830c4d 0x28c313478b83aa 0x7e00f86268147) (w 0x189a38ac7150c4d 0x1bb431347758eea 0xde01b86268ddb 0x189a1dac3b50c4d))) (q (q (w 0x75405644eb89d6 0x7561b48626815b 0x189a1b4c8570c4d 0x90c3134857921a) (w 0x207e40f86268487 0x234215cc2b90c4d 0x10c38046278382 0x3f41c484bc8087)) (q (w 0xe263c985d281fb 0x12f60a481ab0db5 0xe2236dc55311e5 0x1b8c03f80410546) (w 0x1a440e486bd10ee 0xf4c1ec81c10a72 0xa8e21c831b11da 0x172c22681771201))))) (q (q (q (q (w 0x152c2c985bb050e 0x23b40d683d90546 0x10e408e84bd01be 0xa8e0e0831b04be) (w 0x7aa1c4c8170c59 0x1ad4179446788ce 0x76c09c845703ba 0x88c46a85bd0b5e)) (q (w 0x38c013841e85e7 0x71428e802d0a2a 0x21f42f185370cea 0xa340d582f311d6) (w 0x76c09c8083084a 0x23542d785050a9a 0x864113402d8446 0x8ac09c81da81c7))) (q (q (w 0x1bf4340884a83b7 0x190c37986408433 0x874009813c844f 0x109434085cd10be) (w 0x4f623081ec8027 0x11da033c0670215 0x2114386413d827a 0xc5418c86910d0a)) (q (w 0x19c42d081ab035a 0x10e4152883b0ae6 0x14fc2d9841c843b 0x69a179c74f0872) (w 0xc661cd81a7884a 0x3e220bc5a7082d 0x13fc31e441f8136 0x9cc25f44618832)))) (q (q (q (w 0x10ec15e88b6897b 0xf2601483c8897f 0x60227fc31b11d9 0x47427f418188d6) (w 0x14c052810a89ff 0xc5618a844c8217 0xb6a015c0830055 0x118c1af84090f56)) (q (w 0x61e0c3841c85b7 0x23c20cac1950a79 0x244c43a446384be 0x11229ec43908aa) (w 0x159427d82f50ece 0xa403b88c309be 0x208c2e98399058e 0xc5c16940298636))) (q (q (w 0x16a4286859b0bb2 0x22bc0c044fb8b56 0x11b42648879104e 0xe7408b87888b9b) (w 0x58e0b182948ceb 0x182a35ac6910d79 0x18b2302c94f0c0a 0x5040f746f38f82)) (q (w 0x1041d382ca8e03 0x1c2c07685d10fbe 0x16a4286870f0eca 0x1f415285ab0b42) (w 0xb2e05f867280fb 0x12142248167094d 0x112648e882c82cf 0x22f415284170aed)))))) (q (q (q (q (q (w 0xb1c00583c8882f 0xe7430042c7859e 0x16ae42e863a8793 0x18cc339c39b0c59) (w 0x1e6c28c86228e1b 0xdcc097891a8a33 0x1040dd867c8e9f 0x166c07680e70742)) (q (w 0xb641e547678a16 0x108c06242d585aa 0x64c25942d98d36 0xf2e18f899c8327) (w 0x18c2380c09f0e01 0x1d3e317809f0e9e 0xdcc09788410011 0x1d3e317874f0c62))) (q (q (w 0x1e6435682ed1069 0x4bc1b9894685db 0x18bc3a780cf0c62 0x23c0e781ec86e7) (w 0x1d3e1ce8614839f 0x123c3dc47898c5a 0x1cb23c9c3ef0466 0x11b443f87930762)) (q (w 0xfbc119827d06ea 0x18ca1b9c62f06e6 0x18bc1b984cb8996 0x67e068819e86e7) (w 0x7de36585a503ed 0xd92396c70f1139 0x33c07a803508ce 0x2e005804488cf)))) (q (q (q (w 0x9ac0b487fd0529 0x1e4e1d481a684d7 0x4bc1be87e50279 0x441b9412f89ae) (w 0x4bc119862c827b 0xdcc00886f3027a 0x159406086288023 0xf4426e80b50346)) (q (w 0xa5c45940c187aa 0x1d436e412f899e 0x1dc36b812f1052 0xa7c15380c10112) (w 0xcec1e783d107aa 0xc94008831b031a 0x18fa03ac39b095a 0xf3c3c88627100a))) (q (q (w 0x2d429b867b0cc6 0xcf426e857b0ae2 0x4411680890752 0x185203ac075064a) (w 0x1d603a84cf01e2 0xc941a887b50319 0x18d2060c39b00ea 0x1d431a40f18e26)) (q (w 0x1d6060863106f2 0x18bc23683750761 0x133c32f40c180ea 0x1c7c4a3413d89ae) (w 0x21fa119c7310012 0x1d431780c1027a 0xdd4065889a80eb 0xa5e1bc8630827b))))) (q (q (q (q (w 0x18ba03ac0750182 0x1d603a80010996 0xaba060c5b90945 0x6e40b1401d803a) (w 0x5420b1c4a1086a 0x91c11b8815028a 0x2843ca8163094a 0x3041e1801d0696)) (q (w 0x1ba41bd84cb0022 0x11ac22f845d09aa 0x1d4316863304f6 0x1d603a862c803b) (w 0x720a2c68307f1 0xa743b74151884a 0x1d41bd801d069e 0x188426b829a82c7))) (q (q (w 0x113c18d81a90d52 0xe2c0b1809d089a 0x125c24a8213045a 0x742eb85a10b76) (w 0xa5a008c0750022 0x284487862f122a 0x21220b1c075003a 0x246c45280090662)) (q (w 0x1d41bd80dd00c2 0xcbc4af835e80c3 0x1841eb862f08da 0x1c3c03a837b02c6) (w 0x4434887c5079e 0x7423d843902a2 0xdec38c86348023 0x2562008c01100ea)))) (q (q (q (w 0x1a444c587af032a 0x16f42dd86810e1e 0x1404226839f071e 0x10e418d847b084a) (w 0x8040a7873a803b 0x18c03340618396 0x1560b2824b00aa 0x16e30a805b0011)) (q (w 0xed2031c09f0b21 0x24064808f08e6 0x180c38a827d00c6 0x22033c7e900c7) (w 0xc040a981430126 0x19c33382050f02 0x18b2033c4730396 0x18bc47d80758002))) (q (q (w 0x101c02b8014813f 0x3f424582c3098e 0x424106873b0472 0x14c05283e70216) (w 0x541c581a6802b 0x1540ea82730c66 0x18b400480a500a6 0x27c15580d301aa)) (q (w 0x19c31884730232 0x18540868063023a 0x180a00ac0630222 0x18c2029c6150222) (w 0x156c30740559212 0x12c2fa40578e46 0x32430a8009022a 0x43407988a501f2))))))) (q (q (q (q (q (q (w 0xcc23782048097 0x12c3e0868f015e 0xce08681cb06fa 0x12e019809b139d) (w 0x3bc0e580170011 0x43402580cd0192 0x12c1be80f88097 0xce08680330136)) (q (w 0x16a025c9070c61 0x3240258631022e 0x1c1a02dc033019a 0xcc318406388de) (w 0x27e04d87b680cf 0x19c04f88dd0095 0xce02d8033021a 0xe2202dc1cb0dcd))) (q (q (w 0x1bac00480a901aa 0x19e0e586c303d6 0x5431a82571105 0x84c127863300c2) (w 0x1672030c46f00ce 0x18c1028093014a 0x18400a81cb08de 0x18ca00ac03300a6)) (q (w 0x13341f240338d5e 0x18623882c280a7 0x1a031c37d0615 0x11cc25e4007866a) (w 0x24e223880280cf 0x61a04fc08b03bd 0x88c10c40a58316 0x33622e82da815f)))) (q (q (q (w 0x2092069c2230cc9 0x3be1fe83fb07b2 0xdaa07ec5b51059 0x10ec18a4109865e) (w 0x229c18481b48217 0x11da08ac475065e 0xd9401d81ff0976 0x46623580d109c2)) (q (w 0xeda0a1c0a7121d 0x34408a4151833a 0x58e44c88a6822b 0x1c3c348853d0b91) (w 0xf3c0a38360830f 0x1c3c348880906c6 0x210c2c5418b8872 0x141a0cac6910df2))) (q (q (w 0x48c416419d92c2 0x229c46c82b1079e 0xcbc0b1412388da 0xe4063863e82c7) (w 0xc401a88a68073 0x56c0e78008806b 0x1f0a024c049009e 0x50409f800904e6)) (q (w 0x98422386d2809f 0x6d6490833282b7 0x6e621881390829 0x73e11584310fa6) (w 0xed2098c131047d 0x2522064c0c9011e 0x57200bc1cb002e 0xb4a023c153008e))))) (q (q (q (q (w 0xce401441d58e6e 0x1dc19c82c68053 0x47400a860680ef 0x83641e863283bf) (w 0x184210cc1290be9 0xb841f54239907e 0xc6c25f8963059a 0x9c2125c67b056e)) (q (w 0x11f42294271835e 0x88c21286d91372 0x49420f425984b2 0x5e60fe817884f7) (w 0x7f630383850c31 0x82214bc0d10ccd 0x2dc46642098436 0x5ca039c4e700e6))) (q (q (w 0x1bc43e0849f08ce 0xdbc08a417386de 0xa7e0d489c2822b 0xa9e30789270c21) (w 0xba2037c06f0fcd 0xb0e197836f0f82 0x18aa163c2230f65 0xf2430542db8f6e)) (q (w 0xba61ae88f685c3 0x1d52180c1c31111 0x1a447b825106ba 0x161a128c38b0302) (w 0xc2e10181ff02d6 0x18cc31482510c69 0x10fc27f42518736 0x10e406f431587b2)))) (q (q (q (w 0xc0418a833183aa 0x10fc0624315823a 0x108c17c86e3109e 0x8f40b484a902d6) (w 0x7fc23281d1029e 0x98412d82570406 0x167c47983fa82d7 0x1fc4285850d0aa2)) (q (w 0xc6c18a816b016a 0x74623a811d0106 0xcc2101c3d90e79 0x153c39980770602) (w 0x80c412856102be 0x1de18d8399071a 0x113438b841103c5 0x1f1c29b85c10506))) (q (q (w 0x10fc2f885e90bda 0x5da0f1c31b10da 0x7543e386a10882 0xe641c681e3104a) (w 0x78e112817787e6 0x166c0f1808b0051 0xa0c29b86bb0e66 0x17c42f485eb0bde)) (q (w 0xfcc21c86f90f8e 0x896068860283c7 0x251203bc1e300ed 0x51c1ff84390b76) (w 0x95c0b581ff0502 0xe641c6838b00ee 0x744112831b08ea 0x9441cc838d0716)))))) (q (q (q (q (q (w 0x166c07e407783e2 0x75429182b501de 0x15b2077c31b035a 0x10e407784af0db6) (w 0x3be130825b0636 0x5ae1a085c704e1 0x147415a83330475 0x19fc0d581d5016e)) (q (w 0xc0410f869f01be 0x4740e0831b0eba 0x1cc0b6835483a3 0x1042a9850d0a6e) (w 0xfec42d859f007e 0x18d2039c11d0106 0x1cc1e781e38302 0x94404181d10636))) (q (q (w 0x1ce1c5838d0732 0x18d4264887f0c05 0xa62cd802883a3 0x153c2a886bb0e66) (w 0x7420ffc08b0a9a 0x110406f407380e6 0xc520e8c1d50dc6 0x3be041811d01de)) (q (w 0x7fc180850903a1 0xe34101856102be 0x17c20afc31b0732 0x5dc25a821511a6) (w 0xa20bbc3f30382 0x14fc2a086bb0aba 0x5dc015808b0a76 0xe64077862902be)))) (q (q (q (w 0x18a2014c351071a 0x1cc014802b84be 0x14dc0b6402980ee 0xc4c39e40738aa6) (w 0x1194254407787b2 0xa6014862c8117 0xfbc175869b111d 0x6944638919055e)) (q (w 0xfea077c36d065e 0x229a0afc31b07d2 0xfec158859f09de 0xa20afc31b02be) (w 0x94a014c38b01de 0x132441581670866 0x11b434d818100d2 0x3be014878880d3))) (q (q (w 0x2b63c580ad02c5 0xdb4463806911f9 0x3bc19781a51232 0xfbc13e838b0052) (w 0x99c49186f68053 0x11b40af860281df 0xf3c1f7805506da 0x1b448c829d034a)) (q (w 0xe8c30a8853013a 0xa433986330716 0xbe2014c0290c66 0x3020afc2570616) (w 0xdb419784850992 0x48c133803882cf 0x197c21c856f05f2 0x231c04a81670d5e))))) (q (q (q (q (w 0x11b4197836d10a6 0xe435786508073 0xe2c24782d10ace 0x1a4a01cc0ff0052) (w 0xf9c31a83cf0446 0x25631981a50c62 0x102418280cd10d1 0x14e266805307ce)) (q (w 0xe2c01c80950c59 0x1d240ca40398052 0x1d5204ac25f0a72 0xa431840cd85d2) (w 0xb20b6c6af02cf 0x88c44182890502 0xdc4029402d8c06 0x5de016863500a7))) (q (q (w 0x5dc092813d0465 0x5b4319816706e2 0x2b201cc38b0072 0xcbc1b68853118e) (w 0x49631680ad88da 0x18920b3c0330c61 0x14c0b383a9005a 0xa41c581250c62)) (q (w 0x124c451402d8072 0x23e404887950806 0xdd423681a510a6 0x496318862d0123) (w 0x15840ea82f90509 0x16bc2f482f71312 0x10e438b854d0ab2 0x197c21c856f054a)))) (q (q (q (w 0xea4110863300d2 0x18840448395074e 0xf7a034c27d0716 0x18944bc8693113a) (w 0x15241d48393074a 0x1a402986af0c66 0xd4401c802d024a 0x94a014c0290716)) (q (w 0x1c34318402d8f9a 0x14e25688fc8073 0xa41b688950c55 0x9b40cc406988da) (w 0x49621c81928113 0x5ec0b6c29504ae 0x119423c84230112 0x92425384ab0636))) (q (q (w 0x11b41c5861509aa 0x13ec41d4177873a 0xc6c3fb862907b2 0x40423c8423021a) (w 0x185412484a70956 0x18b41c6839d02ee 0x1a431584d50716 0xa9433841778052)) (q (w 0x122421183030be6 0x180412484a70956 0x5dc3058439073a 0x1a431584d50716) (w 0x1e3441d41778052 0x12ac2fe84230ff2 0xa9426a824904d2 0x11c01080088327)))))))))) (q (q (q (q (q (q (w 0x1d0c0bf804d055a 0x3ec0db816900d6 0x12240c181330112 0x129c255810108ca) (w 0x2c426a846d05ae 0x20ec09b81e08043 0x2534026842302ba 0xa641008133037e)) (q (w 0x6cc0a7826d00d6 0x84c11b881501f6 0x183c0c980b10042 0x11b416b86510c6e) (w 0x2664080402189aa 0x20ea035c249008f 0x404211810d00fa 0x20ea03ec4d50956))) (q (q (w 0x1c2c343889d0b6e 0x14d429d85af0b4e 0x84c33b89870a66 0x27c035862100fa) (w 0x18dc010863f0382 0x13540bb860f0ca2 0xa41c580690c56 0xdb446388fc80d3)) (q (w 0xe2c19781a51232 0xbc07e406b895a 0x1ac01c407d87fe 0x1e942b4403980d2) (w 0x404152810d024e 0x20c30a824903ae 0x18ac37b862d073a 0xa424786a50716)))) (q (q (q (w 0x75c05682e080d3 0xe2c03486090c26 0x23bc31a40698052 0xa4034862b0e1a) (w 0x1f201cc6310072 0x166c24184290312 0x3142b688ed0b26 0x1a621c83fb0fee)) (q (w 0x1ae18986b30889 0x1f619981bb01d5 0xa431587d10071 0x226225860a8073) (w 0xe400880290c55 0x1af402181708053 0x17bc2da86c10a1a 0x1d9c44f859f0b8a))) (q (q (w 0x1ec08984390ebe 0x219c37a40398636 0x2b639388c48087 0x10427383550515) (w 0x1cc0768563016e 0x154c18d811d0ed6 0x1062e5859f0a1a 0x118a039c1510181)) (q (w 0x2c611080950a96 0x187205bc313112d 0x233a01cc60b0072 0x169c21c883b031e) (w 0xf4c2a1870f0d22 0x15ec2b8857707b2 0xc6c15288bd0a52 0xe60e086050072))))) (q (q (q (q (w 0x114409b8147053d 0x10e420b841d0ba6 0x15dc387855d0b82 0xc6c15288bd0ae2) (w 0x18d401c86308183 0x1814060862c8073 0x6f4026815c8183 0x1f5c0a385fd026e)) (q (w 0x169c003841d0ff2 0xb541f6870f0aba 0x10e401085710aee 0x188431f85d1054a) (w 0xdb4060860f0ca2 0xdc401c863506e2 0xa942ea400786da 0x1824322861b0636))) (q (q (w 0xdb41a880070ee6 0x170419f829a800f 0x1c2421c8577021a 0xa9418d8083117a) (w 0x92426a862d0c06 0x1af40b8402186da 0x14ac0c881b08073 0x1704427841d08a2)) (q (w 0x18aa026c4270e1e 0xdc431880070042 0xc7442c85fe8043 0xa9445e85770aba) (w 0x1a9432a80830492 0x84309864d0cbe 0x123c1b8836d000e 0x861b6862c800f)))) (q (q (q (w 0xc6c041811d1141 0x26240c885228183 0x1a442e082d3083a 0x15dc1ec83d30e1e) (w 0xc6c45e85290ae2 0x180a075c2a50872 0x1dc401480210182 0x2282003c029000e)) (q (w 0x69c31940218636 0x3ee014836d0c5a 0xc6c111847b0e89 0x4ce3058653023a) (w 0x121a003c00701f5 0x18ac2fa86150492 0x434089811b023a 0x53e010862c81f7))) (q (q (w 0xdb407d81518052 0xc643194171800e 0x5c60b8836d0c5a 0x5de49681d9124d) (w 0x180c1b687bf02e1 0x1734066863e82e3 0x84c12482470cee 0x169c41d84230daa)) (q (w 0xd0c2bd85770a6e 0x5f2066c651054a 0x176c01f81c50356 0x14dc2b8870f0aa6) (w 0x15415283430af6 0x20ec21186d50426 0xa941a185770b4e 0x183c1a880cd0ee6)))))) (q (q (q (q (w 0xdc41b686510c6e 0xa943bc8342819b 0x18dc066865d02fb 0xdb401481710ca2) (w 0x18d2003c00706e2 0x11b444a8633003a 0x5c61d88632819b 0x13ca066c0070199)) (q (w 0xc2415883b71162 0x165c05a8733114e 0xcbc18d875f0ed6 0x29c029834682ff) (w 0x1e5c47383c70286 0xcbc1f7846d02fe 0x1a9408e817e80a7 0x123c23686f700a6))) (q (q (w 0x18ec05a818a80a7 0x47415185930ed6 0x14c32a86450b96 0x1852029c31b0052) (w 0x1b403d862d11ce 0x14e066800700a6 0x4e42b8804d0aed 0x105c45e85290ce2)) (q (w 0x30401082a50236 0x136041831b0872 0xa94326811d0e11 0xc6c0298083009a) (w 0x192a029c029019a 0x1bdc099401d803a 0x1db4326401d803a 0x13400e40a78cc2)))) (q (q (q (w 0x14c1f784d9014e 0x7630180cd0052 0x1ca026c989005d 0x542029c485065e) (w 0x132407d80530f7e 0x13b2029c01d000e 0x165402086410446 0xac433c40418b96)) (q (w 0x1c38c407389e6 0x21bc02140a7803a 0x8ac33786810b82 0x249c2ca85990436) (w 0x1df4212831b0ebe 0xc07740438c96 0x23640b180410076 0x1dac05a88a711be))) (q (w 0xee08e831b08da 0xd2c38e829d00e5 0x165c399803b00da 0x18419780430b96) (w 0x77 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,712789),(2,100065759912069),(3,119311441264693),(5,9739988968855646052358),(8,1581209),(9,126035128795203274958798877),(10,100609676443681),(11,7969817686545534173236),(12,123709353599129),(13,103366039478324),(14,1144032513053433909),(15,7969952822024494809140),(16,436899747094331412),(19,1324087980348203017),(20,14429167669),(21,100064081485887),(22,9371810785588952662069),(23,2619698896935045136423),(25,15101255804),(26,9076770979996406718599),(27,1148524020133584948),(28,7748791630851305558614026398056464),(29,347129889322757310570676223397399177371673),(35,77380587498735597725655136),(36,10268778548),(37,123154966519841),(38,7748194938612996358362109109960743),(39,1148518521367576628),(41,9335020858786311479321),(42,123155503390753),(43,1008892088639037473),(45,118209782014004),(46,1107989974220161199),(48,140202431152343),(49,140204243165337),(50,202334031167533),(51,9445881521099196784812),(52,4685909895568496705568),(53,4686022487209388138528),(55,6491064339237608266386073052192774),(58,1736791),(59,572010484292108320),(62,119996218021148796307783684),(64,118211795779732),(68,7822122132365992763416),(69,1139540462862303411),(70,24025423919),(71,84122639949876),(72,1013430876867567769),(73,69827176095791),(74,124829560836994048050257973),(75,117107988783156),(77,86321931657268),(79,46732801359877),(81,959382179619569716),(82,24025374767),(83,968380032958079029),(84,117108525670452),(85,117107988668468),(86,37783433282875301598502932),(87,15385147566805177770004),(88,534855081419998444698462494749),(89,140204712763580),(91,180326417162308),(97,1540282755446136839),(98,4058770138308480204832),(99,40878142403238244656329596767354413109),(100,9076662876009137332276),(105,695760084589306870859936505876),(107,107598382847788769322942510),(108,1107991623890296884),(109,117659959222405),(111,4058720581118245339168),(113,1842040971433844782),(114,24181099080591836279111688),(117,314466089824196001898552459284),(120,17046446167),(126,28723634246),(128,9445872497404247769248),(131,7969952822025702842516),(132,1013430876867567812),(133,24696946767),(138,968391030625198233),(140,77076990962261834845315225),(145,7969961830870466682942),(146,572024230133760062),(151,1148539963723727008),(152,9445881507352281227316),(158,14429659283),(159,11611185204),(160,11074052148),(162,309517654397566402960028041248),(166,2140065532221906542598),(167,954816453490769940),(170,562996687027773457),(173,1720444885033033775),(175,122110584403403015448961087),(176,8681183309034956741965301579718676),(179,14429421664),(181,495449289687285777),(182,633883637721679581682416320592),(183,1711436586065207341),(184,9298267017419632156757),(185,77682819070744941636558900),(186,1603442000605380612),(187,4612122918172334751765),(188,7047507517102942773384),(189,9445872497403912134830),(190,68725651447828),(192,140204712902876),(194,68725181423645),(195,124830667646190452923646002),(197,15237983500613383798911),(198,436900847076171858),(200,202315508604967),(203,968360241816281140),(205,4612235510914549817373),(206,7969952807179208827016),(207,9076766458802043297844),(208,11806208975238779371537),(209,140200686051478),(210,122060556394709),(211,8389361749),(218,1788117074393112585),(220,195721458786349),(227,4611978784842451255318),(228,1396149973036507155),(229,12282388532),(230,12550823988),(231,68727664451629),(233,117661972742198),(234,3320765255824458596401),(237,8389042221),(239,5608247083309310836769),(241,139103120883838),(242,98417364869172),(243,14906410399175895416861),(244,103366039732276),(245,103366039601204),(246,97867541938228),(247,103365100077108),(251,15533005237376627802164),(253,11363757335096324431892),(254,6715317487943419600950),(259,2892057),(260,1711436584052023349),(261,1860148280622243894),(262,15101247612),(264,436899746087698440),(267,19647295278696244109811718),(268,123705863938064),(270,572016532008738878),(274,118209782145048),(275,9372080996612282286134),(279,1711436584051908637),(280,37478951172067865758367772),(282,140202833617053),(284,123705259687960),(287,9445881489757880590388),(288,106115556941876),(289,1148557006153613364),(290,38085775436277043662856270),(293,8377576099874526218009644723003417),(294,115465624213979741758611507),(295,139100905775156),(298,9408969986661927780404),(300,7708226811037879024426041846661164),(307,118209782145156),(308,1153027619761135761),(309,633902378359595161836838142124),(313,140200551833772),(315,633902378470275642222282490038),(316,1144019871287713966),(317,8302007697010741805108),(319,69951941785850744500964606805230690326),(328,1148557007093506231),(331,9076766462650870865972),(339,76170591461664384807600152),(341,1013428127953821748),(345,436896997912608790),(348,15385147560759206117428),(351,1328615222764298316),(352,47832447000583),(353,968391031631585332),(355,864776898751209525),(357,28412966809694823700963348),(361,224306412503116),(362,1008927826794635420),(364,631425892710697407217689821216),(365,105563586043937),(370,235851418804236),(371,14027366532),(374,1148557006959288372),(375,37480131907821365780660252),(377,571992890495377446),(378,180326282944580),(380,1819524072808636460),(381,123708011634845),(382,227057674674255),(383,124833692506829151200010265),(388,9076770979996205965462),(390,436900846740176918),(395,1585320400853245984),(396,8389402709),(400,436900845264027665),(403,13245334262553636167702),(404,27985092644),(409,218254735982601),(420,1135030266232430748),(422,139102516387892),(425,1612349146114220115),(427,1540282755446136851),(428,1540298698364862486),(435,391851654179504153),(436,137999716352052),(449,8265145769249046364316),(450,68725181227033),(451,959354691829022868),(452,1753300),(456,3579078225696647258134),(464,1585320400316006429),(470,32946770778245046251143196),(471,7822284264151601283133),(472,9076770979990500810837),(473,37480131907821365579317276),(474,9076662876008936013876),(475,139103053717710),(476,121510330744989),(477,139103053660317),(478,16980386005),(480,208915733127260),(482,1783494178157273166),(485,202317387800593),(497,58488587638334836838133572096808812576),(502,1144037465621504206),(511,27717001254),(518,9445746363622755115089),(521,209464347951185),(524,100061396803607),(535,4612176960270029504558),(545,68725651447890),(548,69827176415302),(556,2535541387121020941247239757660168),(557,231455385600050),(560,117659958190103),(563,609131789255612997773428842548),(579,1148524020469334161),(582,4612077878327770497053),(584,19647332235236435579535368),(585,10268852361),(588,1711436584253612092),(589,572004985794142225),(590,227061969969277),(600,945862663279975253389777682526),(602,1720444882952609847),(603,37783433354946641343520793),(608,4612122917624860950560),(609,1153061708313116862),(610,436895898602577949),(617,77380587633849634196521120),(621,213856219611140),(623,216055242866692),(625,27717001303),(626,213858904293420),(627,222652312633348),(628,27985281092),(629,86321663098932),(630,15385147558008749203476),(632,2398315440155648008200),(634,176478864670768),(635,3449113),(638,3350793),(640,572025879401300048),(645,3514649),(646,3547417),(647,3252517),(650,3252519),(651,1860034478483906569),(652,1135023664799686749),(653,1783478785128718412),(655,216060075294796),(656,222105241501740),(658,47153641555681391724101660),(663,37782510923150869070585881),(664,1042364253457843256099583762454),(667,3547445),(668,3383607),(673,3547447),(674,12987079838376621506589),(675,14094969866804146307119),(676,1134992872366907445),(681,3547457),(682,68724040671249),(686,3481929),(687,2941257),(688,222657145061452),(693,1153061709319733421),(694,4058720597062371901472),(697,69826236678192),(698,1531305793096949828),(700,103366375276596),(702,59379936845909),(705,140204712583220),(708,1711436585125814331),(709,27717001286),(717,3514721),(721,55313964661118766353457176),(722,3449189),(723,3481957),(725,9298113876332685008950),(726,69827377463334),(728,8523595863),(729,3481959),(736,3481969),(737,1013427028241186973),(741,1585320401322909721),(743,3136320334185749331972),(746,3579051200253008257049),(748,15090697706923012390937),(752,572024230267830310),(754,3137893),(755,3579082725450399875080),(774,119311306506264),(779,1148557008099082294),(795,8264825944947502260245),(817,188022797295698),(820,563017580701925422),(821,37782363340203724858834988),(822,563003285440143392),(823,3416421),(824,60480387940420),(826,3579051193655737163796),(828,9408812373322977894598),(829,3383639),(830,119696643221686663910785053),(831,18740379584583234373206036),(832,3416445),(834,210015244730430),(836,8389238832),(837,1396149973036736534),(838,1107986123713929267),(840,3383679),(841,69827377741884),(842,139104731537624),(843,11363757328498918924313),(844,11363568183911840456729),(845,140204713017564),(846,141295566454848),(847,499949041762123820),(849,563000535318634528),(851,968391030155190406),(853,959350843269857414),(854,1148557007965921332),(855,16980386007),(856,3137889),(858,1860056472474837047),(859,999917329071923353),(860,26296424243129542303227924),(861,3416405),(863,122060220833998),(866,3579082717203660242969),(867,139098758209588),(868,15827743316089871400992),(869,3449173),(870,26296350433634148407255060),(871,1139548159443738676),(872,1589803657367797780),(876,208915598884924),(879,3023207),(880,15237402456538739040278),(881,3320765255823988736044),(882,17181712599),(884,140751784042649),(885,103364630306868),(886,117110606028852),(887,117107988676660),(888,990910129816936500),(891,17181630677),(893,9335025395928627650713),(894,3416373),(895,2951794321361308139528),(896,103364361756724),(897,84628017399257081986621460),(898,68725986869316),(899,9372053975568166846516),(903,3383655),(904,1720444883154198590),(905,8523620439),(908,17114529985),(909,68726859366468),(910,8043753310768959438996),(911,118207768879236),(912,24026013783),(913,702645111263600673),(914,228705666981956),(916,1107994922022486151),(917,1855518784765788192),(918,3383375),(919,4612235510912603635741),(921,3449161),(922,3579091732649654616072),(924,3579091732649788833800),(925,103915527053364),(927,140200014872599),(928,1589839394113216572),(930,37783433305410893599178784),(931,100616321007668),(933,3136320334185749864452),(934,11806488200064608370720),(935,85768417288277),(936,3121495),(937,3514711),(939,1711437685778513980),(940,37782916796576829731733536),(941,193528878342176),(943,193520556802080),(944,9076811516241478590662),(945,37783433354935644885319712),(946,3514697),(947,1062190940680545106213036302356),(948,186923151433810),(951,23891779652),(953,977386678698819648),(954,869295345074602036),(955,968391031027605556),(957,69827377725525),(959,3984933619668022067232),(961,436899746691973152),(962,436899747094642720),(963,122112871268190067653509126),(967,959364588843016244),(969,8389304349),(970,117108257235078),(971,864776896871931929),(972,139101174472756),(974,9445881522749001547966),(975,1589818500841676809),(976,2924897),(977,68725986828317),(979,1126035161068527763),(980,1022615853111144956078341013526),(982,188022327238678),(984,1153061699789250623),(986,139652338819167),(988,138552693219425),(989,14906410399176231149600),(990,24025686095),(992,117108257234996),(994,210015244755038),(996,1585335794821341216),(997,140753998979285),(998,139650863194285),(999,886468443387365297127413710864),(1000,15101255873),(1002,84628017354219986402648089),(1003,23891451940),(1004,968374535333134468),(1005,83569393541149),(1006,106115557081245),(1008,140204712624300),(1009,1842001386330562566),(1013,227056533823495),(1014,27985420373),(1015,140204712845465),(1017,563003283762053149),(1018,1148524020133937318),(1019,4686022487209388146720),(1020,180324470562833),(1021,117107988004892),(1023,563003285909970976),(1024,1108016912255041711),(1026,17114603673),(1027,12987070831176628543513),(1029,887312490618208308),(1030,24025686054),(1031,1769943792292634630),(1032,123709353894071),(1033,968358592548855860),(1035,1753173),(1036,135802303709236),(1037,1585335794820947993),(1038,3210026231940245561366),(1039,1878104404881219636),(1040,4685909893919564873760),(1041,1531277205727518788),(1045,140202699579596),(1046,24026013766),(1047,954842291477094409),(1048,106113677893648),(1049,208915733127228),(1051,1711436584051941421),(1052,16980385876),(1053,23891640405),(1055,2072801),(1059,623989487689483388551901184148),(1060,972894631594459268),(1062,1616826354777866278),(1063,1824027674583752780),(1064,1783495277937418316),(1066,202318528774192),(1067,116009483796532),(1071,27985420356),(1072,135802303840308),(1073,959372834509135924),(1074,1585320401457242144),(1075,1711436585126076507),(1076,1153061709118423246),(1079,23891779661),(1080,91880723694654925561864201),(1081,1396151622304153647),(1085,1531274456545304581),(1087,17181630617),(1088,193520556818524),(1089,69827377479740),(1090,17114603736),(1091,139103321907353),(1093,563000535520124981),(1094,15053106167432971141196),(1095,139653010940109),(1096,1148557009173881015),(1102,2932815),(1103,4058720595962860273696),(1104,3579082728199984250900),(1107,9076770979996407218326),(1108,1148557007496159389),(1109,139102651064513),(1114,4612240022209550565420),(1115,27716862022),(1116,180326148710470),(1117,9371959387881565306896),(1119,4612122917624860639254),(1120,563003284903133216),(1122,1387141674270367764),(1123,990910679573217413),(1124,117661972529180),(1125,1585335794820972573),(1131,819724959558934581),(1132,122060220833942),(1133,4501374882143480987668),(1135,1148536116775346326),(1136,9372081019710282047680),(1137,122060220833927),(1138,9076770979996205637767),(1142,38387453493361538668937248),(1143,140202162692289),(1146,68725986992160),(1147,17114833112),(1148,140753998880921),(1149,17114603733),(1150,1144037465621307524),(1153,38386715538020300621275180),(1154,27985420324),(1157,140202229071968),(1159,999917329071644804),(1160,17114603735),(1163,2951794321361308139537),(1164,120960709206212),(1165,972865490711117957),(1167,1387137825643855877),(1170,37783433354930146722947097),(1171,563003285909766176),(1173,24025874519),(1175,4649011904371877331020),(1176,188022327492630),(1177,2916429),(1180,119302783664152),(1183,140204713033950),(1186,202317522280496),(1192,1842018978516606982),(1196,210015244755006),(1201,180325746081860),(1202,7969961814378463568008),(1206,27716673574),(1209,572025876515315765),(1212,197370861035585),(1213,59378997182532),(1214,490941842641600558),(1215,18858491974),(1217,69827377545281),(1220,1720444884026400827),(1221,1711436585125765173),(1222,202317522141229),(1227,88520953921552),(1234,9445881521098123124919),(1237,237713202851774116047855476780),(1240,1148524020670898333),(1244,14020088505352482988085),(1246,13577290070994813706273),(1248,83023128215684),(1250,83568722632727),(1259,8264843990133075779605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722903,get4 s2722903 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722903 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x10632583b10c89 0x53c04181770ca5 0x29c01d8041023a 0x74003846d0052) (w 0x20b2003c60300a6 0x48c15880b5064e 0xcbc236825f018e 0x1abc318401d8872)) (q (w 0x19a44dc403b800e 0x16bc2f18873113a 0x2b427685370a76 0x10611181c103f6) (w 0x10941e084130a01 0x14e32f80438872 0x14a039c0430c99 0xac44c140538fa2))) (q (q (w 0x1a443e283cf0ec2 0x238431a87570bae 0x11b402980730446 0x244431840538c66) (w 0x1c01d8053014f 0x20c0be40538052 0x18cc02186550107 0x30402186128183)) (q (w 0x14c01d86330052 0x194431b817c8183 0x20e0418644818f 0x222a063c911018d) (w 0x31c06040cd854a 0xa401d863300a6 0x1b2407e4007800e 0x229c07b82b1021a)))) (q (q (q (w 0x14e008862a8077 0x11b446c83cf0075 0x74314403b86ea 0xdd401d80d100a6) (w 0xb421a808a8077 0x1ca41db87cd111e 0x1a9c35b88a70612 0xcbc37d80d1022a)) (q (w 0x18d418d803a805b 0x1c09e84930052 0x1c7c04c86148077 0x5ac4cb80f901ee) (w 0x18a421c825f0162 0x124c00883750c56 0x1b44504099827a 0x18b44b280f5021a))) (q (q (w 0x124c1ba809901a2 0xa431a831b027a 0x18fa01dc03b000e 0xdd4236802d003a) (w 0x7600886490cbe 0x115417a82b50891 0x52c21387690b9e 0x27c10e85570ae2)) (q (w 0x70412f809505e6 0x15c42ba402d854a 0x18fc068818b01ea 0x7432882a5005a) (w 0x192432f80430cba 0x441ba80290076 0x76003813d0926 0x2741e782c70289))))) (q (q (q (q (w 0x3dc07a88d9021a 0x1b8a016c01106ea 0x219c41b805905ca 0x177c16488550412) (w 0x169c21e85590b7a 0x217c2fc82b10b52 0xbc433c876f0e36 0x3e4083829d0242)) (q (w 0x24050834b108e 0x192c212802d019e 0x18409e84930022 0xc6c197837511ee) (w 0x152436883f88077 0x434036809d079e 0xdd407b80f511b2 0xa74445863280b3))) (q (q (w 0x33c00480a10696 0xcbc1ba81c100b2 0xd2a02cc4930636 0xb414e80cf0d56) (w 0xdd432084251116 0x462016c32f0926 0xcbc1ba80d111be 0xec02c802c812b)) (q (w 0xdd447b813d0636 0x5c4316402d812a 0xb41ba88f708da 0x1b40fd863e805b) (w 0x178c04080950a6e 0x69c4dc829d0ca2 0x192431984251116 0xa400e88f7005a)))) (q (q (q (w 0x76003801106ea 0x1014471879501f1 0x1f2c016c0910802 0x4f4249837508da) (w 0x10c06686548077 0x1a54319801100e6 0x201401d837508da 0x1e0038029003a)) (q (w 0x212438e800511bd 0x161b68061065e 0x14b421682fd1205 0xeac34b89250d72) (w 0x70423d807b072e 0x151c06b401d845a 0x16ec2f686d91316 0xf742d985d70b42))) (q (q (w 0x16c439084e30702 0x19c2014c42508f6 0xecc17782e305be 0xb7c16e86708077) (w 0xaf41ee844880b3 0xb8c02c408188f6 0xb34070816080b3 0x2fc15b831b061a)) (q (w 0x1f8c06980e68123 0xacc37f82d3007e 0xfe15b811d0982 0xb4c19987e308b1) (w 0x47426083d50a36 0x154c3dd4095856e 0x24c204cc4e70b0a 0x27e19584990ea2)))))) (q (q (q (q (q (w 0x10405785591171 0x24bc2c6842b101e 0x88c05f809f07c2 0xa32020c2b70582) (w 0x1eb40ee409f89ea 0x141428186fd0cf6 0xeb424b40a181d2 0xa32057c47b0eae)) (q (w 0x1bf42a887870312 0x4ec282850b09ce 0x88427880ed0922 0xa3c0bd40b180f6) (w 0x632060c2930366 0x31e18d83f50e82 0x30c2738085123d 0x14dc33d87bb06ae))) (q (q (w 0xfec2cf85930aa6 0x70411081170636 0x8b41d18744810b 0x18bc07886308187) (w 0x25fc3ea40cd800e 0x34e3cf821081a3 0x8b403d801d0159 0x1c4c326401d88f6)) (q (w 0x10dc0688602815b 0xc3206bc3cf127e 0x18a415b80d7138a 0xb6206bc0070c5e) (w 0xdfc1e783b7086e 0x1c644d282911122 0x185a070c4850992 0x1ce2073c1f1079e)))) (q (q (q (w 0x182407383fb0f3e 0x17d2073c2b703e2 0x6a40d7803d00be 0x4d4183889f0422) (w 0x21a421b830f0716 0x13241e7893f0302 0x11201ec31b090a 0x136c12b84f90342)) (q (w 0x1a6421b800f0f3a 0x198c4958963065a 0x14dc33d870f0e66 0x164c2cb80250aa6) (w 0xfec18687390b3e 0xadc0738221007a 0x18bc235831b01c2 0x33406b80070992))) (q (q (w 0x1d6c0c0403d8fb6 0xc343d483cf0b26 0xadc24284c908d6 0xf601e8614808b) (w 0x132423588f90c89 0x1c31780110002 0x21a447c82d480bf 0x1214264846b0302)) (q (w 0x35c1e7808481af 0x18bc01e80cd00be 0x23e40e9405f800e 0x1c264846b00be) (w 0x18b202fc0cd007a 0x23e446440858dd2 0xf4042846b00be 0x18bc06684c90002))))) (q (q (q (q (w 0x18ba01ec631000e 0x1ec433f405f800e 0x1ec05f80d10596 0x8b41d182a6810b) (w 0xadc26780850c22 0x2fc40e864a810b 0x1e8c30440d18a5e 0x21604280d10c22)) (q (w 0x44325822d0fe5 0x3443d1863281a3 0x4416d4085810a 0x33404281130c06) (w 0x201a042c03d00be 0xc6c08980d381a6 0x18e206bc3a3056e 0x35c30380110f46))) (q (q (w 0xf402f80850c82 0x7c406b8632810b 0x17040c8841c81af 0xf54217869f0e1e) (w 0x10b421585930b32 0x1d641fe80c708fe 0x8b41d180c30982 0xc6c15b80d70c22)) (q (w 0x31c1e7812e8187 0x182411683a304de 0x43408981170c22 0xe8c06940c38186) (w 0x30c06640c78226 0x21601e805f010a 0x8843f9803d0c65 0xb6c01e808501a2)))) (q (q (q (w 0x18c430a80850022 0x19340088612807b 0x182c0088644810b 0x34641f86328187) (w 0x10ec1f040d3807a 0x741ad858f0656 0x2840da8931116e 0x14b433d80bf056e)) (q (w 0xfbc116807b118a 0xf402f80d30c52 0x1ee4088074803b 0x221403980290c99) (w 0xea4041402986ee 0x34403d80290c8a 0x1ce01e801d00be 0xf6c1d581cf1205))) (q (q (w 0x112402180811106 0x8b4442808508f6 0xddc003862f056e 0x1ec246860a80f7) (w 0x18bc00886070382 0xf403980d1000e 0x614316407b8c56 0x18ac00882391022)) (q (w 0x1ce01e807300f6 0x17c31980011071 0xa1c346869680f7 0x444110854b0a5a) (w 0x44428b80b08103 0x207405e80b903e2 0x11bc40e80b50102 0xf400e807b00be))))))) (q (q (q (q (q (q (w 0x201431a401d80e6 0xf403d88d70c06 0x672040c01d00e6 0x106a028c12d00a2) (w 0x6e436c8589116a 0x16ec33786810e1e 0x6bc1e586890b7a 0x184c21280510bfe)) (q (w 0xadc1bb88851306 0x1c317822100ea 0x1cc01e808100f6 0x11a00ec615003a) (w 0x18cc34e8249078e 0xf631a862f0e26 0x18bc01e80ad0c91 0x18ac4548632807b))) (q (q (w 0x18b4003801d007a 0xf6003862f0002 0x18d2023c7130c61 0x47402380bf008a) (w 0x146003862f007a 0x14432184610089 0x474003862f008e 0x1cfc0224051807a)) (q (w 0xf1c06684c90ad6 0x474003862f003a 0x18cc3188051007a 0x1ce1e381e280a3) (w 0x1a6c0fc84231379 0x160431a85430b82 0xf3c186835b0b0a 0xadc1e381c100e6)))) (q (q (q (w 0x1ca03dc31b0e26 0x19c3144081879e 0x108c2dd844d086e 0x132434d87a90ad6) (w 0x1ec31a846b090a 0xf1c15b87130636 0x7d419087ce80cf 0x19ec387896d0e66)) (q (w 0x1ee18d85930b2e 0x43402a809d070d 0xf3c03d83fb00ab 0x2d418d871300e6) (w 0x3c26f407380ce 0x198c2898963065a 0x165c33d820b0e66 0x1ce41fd80250b26))) (q (q (w 0x154007c31b056e 0x19c05a80730102 0x18c400e862f0e26 0x18cc01e800700a2) (w 0x940038388804b 0xa52012c007041a 0x20043fa87dd02ae 0x9bc4d284c308ca)) (q (w 0x10e4212844c807b 0x11c02f40518b76 0x15608d8916808f 0x17d409789b1090d) (w 0x15441883cf0f6a 0x18ac18d80bf056e 0x15602f801d000e 0x18a423584cf0079))))) (q (q (q (q (w 0xf3c00e80070f6a 0x24201ec62b00aa 0xd6c2c087530aba 0xc3202ac2b7017e) (w 0x133c134400f801e 0x46c31486350bea 0x11c01e8055001e 0x18ac00e802500be)) (q (w 0x2f404a403d8c62 0xc6c460803f0172 0x17c08e80250446 0x2fc007403f807a) (w 0x17c01f800f861a 0xf6318803d023a 0xfe3de86df0215 0xd6c03f80710131))) (q (q (w 0x76c12c40478d9a 0x1a042e0868b0502 0x16142bf85810a86 0x15615b80bf06b6) (w 0x180a029c0530c05 0x9a033c03d06f6 0x20343e782cd087a 0x19ec38787331256)) (q (w 0xfcc4dc85d70bba 0x109418d82b7023e 0x1b419188da804f 0xd3c1a3847f0386) (w 0x27c14e838b03aa 0xadc18d8705124e 0x1c611188c1084a 0x1c415082bf004d)))) (q (q (q (w 0xadc1ea83d10e0a 0x18bc318805300ce 0x9e012803d000e 0xd2c1c583230319) (w 0x274382829d069e 0x18bc00e82b70c06 0x1c01e8631004a 0xb9a013c067004e)) (q (w 0x1f2c22f85c3118e 0xddc09584d7081e 0xa4012403d877e 0x9c01e80070c8e) (w 0x109401f4029803a 0xf64b983ef0082 0xb0401e8055008d 0x17c11180bf056e))) (q (q (w 0xf60128029004e 0x16b4130825b005d 0x196c0ed89831106 0x1e1118007110a) (w 0x56c4c4898d0299 0x1a443f585c10842 0x2bc02885df0e1e 0xf741ed8439056e)) (q (w 0xf3c20583110b62 0x3fc24d85b10432 0x88c003863507de 0x7419b83bf0052) (w 0x940138377007a 0x1e0138377110a 0x7400380190c05 0x17c000862d004e)))))) (q (q (q (q (q (w 0x110c206897a800f 0xc9421282a50afa 0xf640354019856e 0x6c4427852a803b) (w 0x9e0898766804b 0x1072014c83f0ca5 0x1962017c41b005e 0x21942b0403d907e)) (q (w 0x45c1d08545109e 0x1061cf888c807f 0x1c43f846d02e5 0x1460718040808f) (w 0x92a02ac00710c5 0x1344098405f86b2 0x1ae370872a80cf 0x1a0433d873300bd))) (q (q (w 0x232c2ca85930b2e 0x19a02fc2b70722 0x38c04f4067800e 0x12a020c3f10082) (w 0x9f41f782db032e 0x49c11f404b800e 0x1c0f44071800e 0x1ee00381ec80e7)) (q (w 0x7ba03fc00703d5 0x1c0544081800e 0x216003808e8107 0x2aa047c007012d) (w 0x1c0e54091800e 0x25e00381e4812b 0x1e6204cc0070399 0x1c127409d800e)))) (q (q (q (w 0x2860038578813f 0x1d1a054c0070e75 0x1c3bb40ab800e 0x2be0038254815b) (w 0x1ab2058c0070461 0x1c3c740b9800e 0x33600387fa817b 0x202a00dc0070035)) (q (w 0x1c36740d1800e 0x35e003881281a7 0x2062070c0070de1 0x1c43040e7800e) (w 0x3b6003852481d3 0x1baa077c0070e0d 0x1c36340f1800e 0x3e6003858281ef))) (q (q (w 0xd3207dc0070555 0x1c05140fd800e 0x7e003801e8147 0x1bb2083c0070ee9) (w 0x1c01b410b800e 0x45600383b4806f 0x1bba08bc00702e9 0x1c1b44119800e)) (q (w 0x4860038856823f 0xae2091c007103d 0x1c04d4127800e 0x4ae00387c08137) (w 0x8fa096c0070481 0x1c275412f800e 0x4e00380128263 0x90a099c00703ed))))) (q (q (q (q (w 0x1c1764135800e 0x4ee00384668273 0x5209ec0070281 0x1c09f4015800e) (w 0x506003819e827f 0x1c02024c0070091 0x1c13d4143800e 0x5e0038016828b)) (q (w 0x13a064c0070191 0x1c02d404f800e 0x36600380d880b7 0xb0a0a5c00703bd) (w 0x1c14b414d800e 0x1fe096807e800f 0x53e2a5850300dd 0x178422b884d0839))) (q (q (w 0x55e3e8864482a3 0x10e42c5804d07fd 0x1f433e404d8d22 0x166c01383a100f2) (w 0x24409e807a804f 0x24047811480f3 0x25402d807904ce 0x414073407b88ea)) (q (w 0x246a03ec0f30612 0x32c0688009020a 0xcbc1dc807d019e 0xdbc05680e10256) (w 0x1bc103803e80fb 0x9a037c11d03ce 0x154429c84f70392 0x14c2013c54b0a9e)))) (q (q (q (w 0xfc03785970176 0x1d340f381ad0356 0x9e08e825f004e 0xfe1fd86b10969) (w 0x204107813f02d1 0x50c004808501ae 0x4f4040406f84f2 0x42c08c80818012)) (q (w 0x2060988080810b 0x13a203fc08300fd 0x1f22047c2a9084e 0x19c2056c86f0f42) (w 0x11e425484230872 0x4f43ec40bb854a 0x16c09880ab01de 0x57c39740ab88da))) (q (q (w 0x19b40cd8225109e 0x11b449c86010c0e 0x49a065c14b08f6 0xfdc30e8595054a) (w 0x21ec08b40cf8336 0x1d5c2ee86cb0b4a 0x2144169850f01c6 0x56a068c3d907a6)) (q (w 0xa9409380d10bd2 0x32c067862d0cda 0x32e23d85190296 0x142067c3191271) (w 0x10c4418093003a 0x7608e825f08f6 0x33c00e83190c89 0xa94113401d8c66)))))))) (q (q (q (q (q (q (q (w 0x11dc00e85ab0c76 0x12b423680ab0dee 0x24e18d806880a3 0x18ca028c0510c5d) (w 0x192a00ec01d0196 0x11dc28c801d0086 0x14423686f710fe 0x7625684d90c5e)) (q (w 0xe4c1d281d50ae5 0x1dec15282b504b6 0x260c37b8651043a 0x192431984d9084a) (w 0x76256801d0cae 0x231c48c88fd0349 0x32e023860280a3 0xdb419784ad00a1))) (q (q (w 0x7c01380cc80a3 0xdb437b832f093e 0x21200fc0cb00a2 0x1bdc47181a5093e) (w 0x1c8c00f8092804f 0x9c1e7804701fa 0x1cb44be401f8c5e 0xfc240859304ca)) (q (w 0x1fdc1fd88ed018a 0x18e43cb84390636 0x9c1e7801f0c12 0x18bc03d80fd008e) (w 0x26c09d401f803a 0x17a2013c46d06ea 0x1a1401fc1370652 0x12a4045847900e6)))) (q (q (q (w 0x262438881d4808f 0xbc42df85eb128a 0x11c1c583bb0266 0x97c3388423084e) (w 0x181c152831b0872 0xea042c09f0c16 0x108c023403b8872 0x123c1c5803b043a)) (q (w 0x2c435a85928077 0xf4c01d86c50ebe 0x1dc06f88ed035a 0x10e40a881490636) (w 0x47407f848f04be 0x3dc0408027010a 0x12b400f80ab013e 0x3aa023c01d0c5e))) (q (q (w 0x15844a882f90076 0xf64213842905a6 0xa94034867107a6 0x11c31d84390636) (w 0x2ac07f8085023a 0x2040138023095a 0x74317809f01ee 0xfc039403b803e)) (q (w 0x2ec04584b3007f 0xb4c4a880210716 0x10e418d80771042 0x15b44388734808f) (w 0x13942908527109e 0x108c023826304ca 0x10e43388429084e 0xfc25840478636))))) (q (q (q (q (w 0xfe1c583f30116 0x16f42f4808d0071 0x46c01f81230b5e 0x10e43388423008e) (w 0x182415286390636 0x8c013803b0c8a 0x3dc055809f0102 0x74317801f095a)) (q (w 0x1c0a0806e803b 0xaec0d7800a800f 0x1e1444f85e70042 0x208416984fd0e9e) (w 0xa9410e842700ee 0xc6c21c825f0c5a 0x1f5c00681168017 0x1342ab85a1059e))) (q (q (w 0x144417c80df0356 0x1a42138429109e 0x2c31682a50ce2 0x2e18d84390096) (w 0x1e0c04384270e95 0xe7433a86710f0a 0x182c30082a5098a 0x10e418d800b0e46)) (q (w 0x2e00e862f003e 0x18b415285d50c29 0x7400f800b0636 0x1afa005c6310c56) (w 0x2122006c1a50692 0x1ee4197836d0106 0x4b407880810006 0x23f448c40038016)))) (q (q (q (w 0xdb419784ad118e 0xd241f6401d801a 0xc00684ad003a 0x33c1d880c2801b) (w 0x76236827d0c66 0x194c15285d50c45 0x146418d801d0086 0xe0058003001a)) (q (w 0x104c0b789ab0c7d 0x15cc05587c512b2 0x18842f487250ce2 0xe143f682a50726) (w 0x1641c580510ca2 0x109421c847b0086 0x12b400186330c1e 0x5b2001c00b0022))) (q (q (w 0x12ac23c80c10846 0x135404e80d30202 0x25140528024801b 0x109c21487f91102) (w 0x15642ca85af0b7a 0x18b415281230ce2 0x10e4301800d0716 0xc6c04e801104fa)) (q (w 0x2c00188ab0c62 0x1c0a001c7130c5e 0xb042818149042e 0xadc370836700d6) (w 0xc318400b817e 0x18bc07d86148007 0x191403d8638801b 0x16c23a8006803b)))))) (q (q (q (q (q (w 0x4430d40078022 0x8741d7401f8c02 0xac441842504fa 0x21fc0248145005a) (w 0x18bc1b886af0c66 0xb1442f40218006 0x260c4ac81250bd2 0x1abc319847b084a)) (q (w 0x18bc010860704be 0x12b400340218006 0x3542d18882800f 0x51c100820504ae) (w 0x1c21c8979083a 0x8404a86950c66 0xc317846d06e2 0x860198002800f))) (q (q (w 0x872011c5e50edd 0x340014025884a 0x10e4032802e801b 0x177c38785a50b82) (w 0x98412d85d70bba 0x8a43b1883304be 0x11ec212800d0222 0x92006c0070042)) (q (w 0x96010862d04be 0x98412d81ad0cd5 0x8740218573113a 0x9431d82a512f2) (w 0x36010800d084a 0x2ac30a83850c59 0x8413e84ad00f6 0x1e3178007001a)))) (q (q (q (w 0x3600180330079 0xb400f83a902ad 0x18240248043028a 0xfbc3e887730dca) (w 0x1f1200fc0070006 0x4241e7829d0046 0x61a010c003034a 0x16843878691049a)) (q (w 0xe2c01081571076 0x1dcc23684390086 0x109423d83ef0c72 0xc3e88003000e) (w 0xe1430d4021801a 0x7c4256801d0156 0xc003801f0fa2 0x1e317800d0042))) (q (q (w 0x1c82006c3bd0005 0x34319800712f2 0x7603a8006801b 0x834001400d801a) (w 0x116a00fc00706a2 0x17740f9870f06a6 0x220c34985ad0bae 0x10e423d80071066)) (q (w 0x8e006862a8043 0x105414a849d0b41 0x84c074813702b2 0x135c3e584250042) (w 0x18a4001801f0046 0x2044315401d803a 0x86006801d0006 0x1852011c00d00a5))))) (q (q (q (q (w 0x18ac19282fb096e 0x7400380030c5a 0x8c212800d08f6 0x173a001c01f0042) (w 0x21c15d8595011e 0x19d43c2878307fa 0xc6c152839d098a 0x172c18b83e2800f)) (q (w 0x36001831b023a 0x1764499882305a5 0x165428686bb0cde 0x474152800d0b3e) (w 0x22742af80b6801b 0x1841e6400d801a 0x18340a6807d01c2 0x2405787a6803b))) (q (q (w 0x9d402e40098232 0x18d200fc473012a 0x11cc00440218006 0x4fc0bc80a08013) (w 0x814100803104e6 0x1e405e800902a6 0x2600f8473012a 0x1a8c3bf81ab04fd)) (q (w 0x165c18d8425124e 0x3d2011c11d0ebe 0x21a2012c12b06f6 0x129c05982d50706) (w 0x18ba013c4c9090a 0xdec47b8805003a 0x24c4482857e803b 0x28c1918121026e)))) (q (q (q (w 0xd4409580b501b6 0xdec47b8633003a 0x7631680250042 0xdd431983b10c61) (w 0x8423588050fde 0x12400e8817003a 0x754020401d8c06 0x47420c8044804b)) (q (w 0x18cc47b836d0c5e 0x53a015c01d0042 0xb0400587a904ba 0x15c31080bf056e) (w 0x121426486570c7e 0x18cc1b6837701fa 0x7406e802b1216 0x9da005c02108d6))) (q (q (w 0x1f8405981651056 0x2c316402b813e 0x5740d488548017 0x11a42cc80970b82) (w 0xd41e784b907f6 0x464048890f11ca 0xcbc37b836d000a 0xc6c08e846b01ba)) (q (w 0x18bc00e80210016 0x71c0128022800b 0xd9c0a48425023a 0xacc15b800f015a) (w 0x47400580bf117e 0x163148005003a 0x8400288fb0c61 0x9f401540058c5a))))))) (q (q (q (q (q (w 0x32005c4c908da 0x74321800d854a 0x3e00180050002 0x1400e80010019) (w 0x1c00586188003 0x205c00780010c82 0x23d400e811d000a 0x6002801d023a)) (q (w 0x40028167102d 0x405380208017 0x168417f862e801b 0x3400182a50ede) (w 0x400587ed0ab2 0x62006c01d000a 0x13342fb863d0252 0x18fc0fe81551222))) (q (q (w 0x4005800d0c86 0xc00e80dd000a 0x284078804e8003 0x16000801f0152) (w 0x194c1d78519124d 0x8407c8009000a 0x2e000801504fa 0x1c31280ab102d)) (q (w 0xc0058001002a 0x14643ff8632800f 0xcdc00380f9000a 0x1e00080150016) (w 0x9f401080090c59 0x22ec00b40098002 0x324319837d0aaa 0x4237827d110e)))) (q (q (q (w 0x1c32f8009054a 0xcc40b400b8006 0xf84105400d8012 0x147c28a865b0b1a) (w 0xe4c1d283c50156 0x69c31285a10e4a 0xe14212876f0fda 0xa940058613001a)) (q (w 0x1c00081f10cbe 0x1882005c0030012 0x2240d3400d8f26 0x9142be400f866e) (w 0x1fb4392861f034e 0x3c21282a5070a 0x18cc00680631222 0x2400580f9000a))) (q (q (w 0xc000846f000e 0x14a002c62b0003 0x4fc13540078002 0x1fc096805508ca) (w 0x1a0411780128013 0x2c387808c8017 0x4d2005c5950b26 0x1438c80b9068a)) (q (w 0x1fc04c8008801b 0x2600284cf08d6 0x18ca007c11300bd 0x206a006c021001a) (w 0x18f430f83a30016 0x3c00486148017 0x2fc06380ec801f 0x2c15b800f016a))))) (q (q (q (w 0x2400288ef0002 0x3400180070636 0x134a000c6310042 0x2e409a80270206) (w 0x133c04e84850272 0x18b2001c0050042 0x270408340018002 0x68c01b80d90036)) (q (w 0x11ac0028095003e 0xcdc00186328013 0x2e01080090002 0x43408d812f0be9) (w 0x1c0028021099e 0x3447a800a801b 0x2e01080090002 0x275c31083a902f9))) (q (q (w 0x1d943fc85fd00e2 0x18cc152876f0b52 0xcdc001800b0c1e 0x8426780090002) (w 0x47a000c0050022 0x19bc3d48415026e 0x3942ac855700da 0xc7c15b8425059a)) (q (w 0x193c014861d021e 0x8d441785fb08c2 0x11ac004806711f6 0x426b87d10042) (w 0x205a001c007000a 0xc00280010fa2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h20 h28 h44 h58 h59 h64 h79 h92 h116 h122 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u84 := (R (R (R Z3963 u15 15) u20 20) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u124 := (R (R (R Z3978 u15 15) u60 60) u79 79)
  have u115 := (R u124 (R u116 (R u84 Z2682 84) 116) 124)
  have u114 := (R u124 (R u116 (R u84 Z2688 84) 116) 124)
  have u120 := (R u124 (R u116 (R u84 Z2691 84) 116) 124)
  have u100 := (R u124 (R u116 (R u84 Z2693 84) 116) 124)
  have u36 := (R (R (R Z3969 u15 15) u79 79) u100 100)
  have u50 := (R (R (R Z3973 u15 15) u79 79) u114 114)
  have u51 := (R (R (R Z3974 u15 15) u79 79) u115 115)
  have u56 := (R (R (R Z3977 u15 15) u79 79) u120 120)
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have u113 := (R (R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115) u117 117)
  have good : Claims4 f s2722903 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1389 u92 92),Z2464,Z3918⟩,⟨Z474,Z1614,(R u57 Z3117 57),Z474⟩,⟨Z684,(R u37 Z1974 37),Z3427,Z684⟩,⟨(R u85 Z1111 85),(R u37 Z2278 37),Z3721,(R u85 Z1111 85)⟩⟩,⟨⟨Z87,Z1512,(R (R (R u51 Z2619 51) u52 52) u59 59),Z3952⟩,⟨Z500,(R u50 (R u36 Z1724 36) 50),Z3204,Z500⟩,⟨Z814,(R u56 Z2031 56),Z3524,Z814⟩,⟨(R u85 Z1167 85),Z2344,Z3775,(R u85 Z1167 85)⟩⟩,⟨⟨(R u36 Z156 36),Z1538,(R u56 Z2815 56),Z4063⟩,⟨Z528,(R u51 Z1785 51),Z3260,Z528⟩,⟨(R u84 Z923 84),(R Z2142 u58 58),Z3578,(R u84 Z923 84)⟩,⟨(R u57 Z1239 57),Z2371,Z3829,(R u57 Z1239 57)⟩⟩,⟨⟨(R u1 Z408 1),Z1562,(R u121 Z2938 121),Z4167⟩,⟨Z576,(R u37 Z1911 37),Z3321,Z576⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2218,Z3661,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1313 u58 58),(R Z2406 u15 15),Z3878,(R Z1313 u58 58)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1449 21),Z2482,Z3925⟩,⟨Z478,(R Z1630 u64 64),(R u121 Z3138 121),Z478⟩,⟨Z719,(R u101 Z1995 101),Z3436,Z719⟩,⟨(R u21 Z1131 21),(R u101 Z2317 101),Z3746,(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z92 1),Z1516,(R u56 (R u50 Z2766 50) 56),(R (R Z3965 u15 15) u79 79)⟩,⟨Z504,(R u50 Z1729 50),(R Z3209 u122 122),Z504⟩,⟨Z818,(R u57 Z2074 57),Z3546,Z818⟩,⟨Z1182,Z2348,Z3782,Z1182⟩⟩,⟨⟨(R u84 Z175 84),Z1542,(R (R (R Z2855 u115 115) u117 117) u120 120),Z4070⟩,⟨Z541,(R (R u36 Z1841 36) u52 52),(R u124 Z3291 124),Z541⟩,⟨(R u51 Z954 51),(R Z2166 u122 122),Z3613,(R u51 Z954 51)⟩,⟨(R u57 Z1251 57),Z2375,Z3833,(R u57 Z1251 57)⟩⟩,⟨⟨(R u65 Z447 65),Z1580,(R (R u121 (R Z2945 u113 113) 121) u122 122),(R u65 Z447 65)⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1936 101),Z3327,(R (R Z589 u28 28) u44 44)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2222,Z3668,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1336 u92 92) u122 122),Z2420,Z3882,(R (R Z1336 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1488 85),(R u50 Z2560 50),Z3938⟩,⟨Z489,Z1648,Z3166,Z489⟩,⟨Z789,Z2011,Z3495,Z789⟩,⟨(R u21 Z1142 21),Z2333,Z3756,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1525,(R u50 Z2771 50),(R (R Z3972 u15 15) u79 79)⟩,⟨Z508,Z1765,(R (R Z3232 u59 59) u64 64),Z508⟩,⟨Z823,(R u121 Z2100 121),Z3566,Z823⟩,⟨(R Z1203 u20 20),Z2353,Z3787,(R Z1203 u20 20)⟩⟩,⟨⟨(R u84 Z184 84),Z1546,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4115⟩,⟨Z548,(R u37 Z1875 37),Z3300,Z548⟩,⟨(R u84 Z968 84),Z2170,Z3618,(R u84 Z968 84)⟩,⟨(R u121 Z1274 121),Z2383,Z3861,(R u121 Z1274 121)⟩⟩,⟨⟨Z462,Z1588,(R u121 Z3037 121),Z462⟩,⟨(R Z612 u92 92),Z1958,Z3335,(R Z612 u92 92)⟩,⟨(R u21 Z1080 21),(R u124 Z2255 124),Z3707,(R u21 Z1080 21)⟩,⟨Z1341,Z2437,Z3886,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1504,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3945⟩,⟨Z496,(R Z1657 u92 92),(R (R Z3181 u58 58) u64 64),Z496⟩,⟨Z794,(R u56 (R u36 Z2023 36) 56),Z3517,Z794⟩,⟨(R u85 Z1156 85),Z2340,Z3761,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1532,(R u56 (R u51 Z2811 51) 56),Z4050⟩,⟨Z516,(R u36 Z1774 36),Z3240,Z516⟩,⟨(R u50 Z901 50),Z2135,Z3572,(R u50 Z901 50)⟩,⟨(R u84 Z1219 84),Z2362,Z3823,(R u84 Z1219 84)⟩⟩,⟨⟨Z365,Z1554,(R u57 Z2928 57),Z4131⟩,⟨(R Z560 u79 79),(R u101 Z1895 101),(R Z3314 u120 120),(R Z560 u79 79)⟩,⟨(R u116 (R u84 Z1028 84) 116),(R (R Z2194 u44 44) u59 59),Z3653,(R u116 (R u84 Z1028 84) 116)⟩,⟨Z1305,Z2390,Z3874,Z1305⟩⟩,⟨⟨Z470,(R Z1603 u79 79),Z3105,Z470⟩,⟨(R Z617 u92 92),(R u37 Z1969 37),Z3351,(R Z617 u92 92)⟩,⟨(R u85 Z1104 85),Z2262,Z3713,(R u85 Z1104 85)⟩,⟨(R (R Z1364 u28 28) u59 59),(R Z2459 u64 64),Z3903,(R (R Z1364 u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1390 u92 92),Z2471,(R (R Z3919 u15 15) u79 79)⟩,⟨Z475,Z1620,(R u57 Z3118 57),Z475⟩,⟨Z710,Z1983,Z3432,Z710⟩,⟨(R u85 Z1112 85),(R u37 Z2290 37),Z3722,(R u85 Z1112 85)⟩⟩,⟨⟨Z88,Z1513,Z2753,Z3959⟩,⟨Z501,(R u36 Z1725 36),(R Z3205 u122 122),Z501⟩,⟨Z815,Z2064,Z3525,Z815⟩,⟨(R u85 Z1168 85),Z2345,Z3776,(R u85 Z1168 85)⟩⟩,⟨⟨(R u36 Z159 36),Z1539,(R u56 Z2816 56),Z4064⟩,⟨Z532,(R (R (R Z1814 u97 97) u100 100) u115 115),Z3261,Z532⟩,⟨Z926,(R (R Z2143 u44 44) u58 58),Z3579,Z926⟩,⟨(R u57 Z1242 57),Z2372,Z3830,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z434 65),Z1566,(R u121 Z2940 121),(R u65 Z434 65)⟩,⟨(R Z586 u28 28),(R u37 Z1913 37),Z3322,(R Z586 u28 28)⟩,⟨(R u85 Z1060 85),Z2219,Z3663,(R u85 Z1060 85)⟩,⟨(R (R Z1314 u28 28) u58 58),(R Z2408 u15 15),Z3879,(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1475 85),Z2483,Z3929⟩,⟨Z479,(R (R Z1631 u28 28) u64 64),(R u121 Z3143 121),Z479⟩,⟨Z723,(R u101 Z1996 101),Z3437,Z723⟩,⟨(R u21 Z1133 21),Z2329,Z3747,(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1518,(R u56 Z2767 56),(R (R Z3966 u15 15) u79 79)⟩,⟨Z505,(R u50 Z1732 50),(R Z3210 u122 122),Z505⟩,⟨Z819,(R u57 Z2076 57),Z3550,Z819⟩,⟨(R u56 Z1191 56),Z2349,Z3783,(R u56 Z1191 56)⟩⟩,⟨⟨Z178,Z1543,(R u56 Z2862 56),Z4077⟩,⟨Z542,(R (R (R u36 Z1842 36) u44 44) u52 52),Z3294,Z542⟩,⟨(R u51 Z956 51),(R Z2167 u122 122),Z3614,(R u51 Z956 51)⟩,⟨(R u121 Z1265 121),Z2377,Z3835,(R u121 Z1265 121)⟩⟩,⟨⟨Z455,Z1583,(R u124 (R u121 Z3026 121) 124),Z455⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z1937 101),Z3328,(R (R Z590 u28 28) u44 44)⟩,⟨Z1076,Z2250,Z3670,Z1076⟩,⟨(R (R Z1337 u92 92) u122 122),Z2425,Z3883,(R (R Z1337 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1500,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3939⟩,⟨Z491,Z1652,Z3168,Z491⟩,⟨Z790,(R u36 Z2016 36),Z3500,Z790⟩,⟨(R u21 Z1143 21),Z2335,Z3758,(R u21 Z1143 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1527,Z2799,(R (R Z3979 u15 15) u79 79)⟩,⟨Z511,(R u36 Z1770 36),(R (R Z3233 u59 59) u64 64),Z511⟩,⟨(R Z825 u79 79),(R u121 Z2102 121),Z3568,(R Z825 u79 79)⟩,⟨(R u84 Z1213 84),Z2354,Z3789,(R u84 Z1213 84)⟩⟩,⟨⟨Z284,Z1547,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4122⟩,⟨Z554,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u124 Z3302 124),Z554⟩,⟨(R u84 Z970 84),Z2181,Z3619,(R u84 Z970 84)⟩,⟨(R u121 Z1277 121),Z2385,Z3866,(R u121 Z1277 121)⟩⟩,⟨⟨Z463,Z1592,(R u121 Z3038 121),Z463⟩,⟨(R Z614 u92 92),(R u37 Z1959 37),Z3337,(R Z614 u92 92)⟩,⟨(R u21 Z1081 21),Z2256,Z3708,(R u21 Z1081 21)⟩,⟨Z1352,Z2439,Z3895,Z1352⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1507,(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59),Z3946⟩,⟨Z497,(R Z1658 u92 92),(R Z3183 u58 58),Z497⟩,⟨Z795,(R u56 (R u36 Z2028 36) 56),Z3519,Z795⟩,⟨(R u85 Z1157 85),Z2341,Z3762,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1533,(R u56 (R u51 Z2812 51) 56),Z4054⟩,⟨Z520,(R u51 (R u36 Z1775 36) 51),Z3247,Z520⟩,⟨(R u50 Z903 50),(R (R Z2138 u44 44) u58 58),Z3574,(R u50 Z903 50)⟩,⟨Z1222,Z2365,Z3826,Z1222⟩⟩,⟨⟨Z400,Z1557,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),Z4132⟩,⟨(R Z564 u79 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3317,(R Z564 u79 79)⟩,⟨(R u116 (R u84 Z1031 84) 116),(R (R Z2195 u44 44) u59 59),Z3654,(R u116 (R u84 Z1031 84) 116)⟩,⟨(R (R Z1310 u28 28) u58 58),Z2394,Z3875,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z471,(R Z1605 u79 79),(R u57 Z3106 57),Z471⟩,⟨(R (R Z668 u69 69) u79 79),(R u37 Z1970 37),Z3352,(R (R Z668 u69 69) u79 79)⟩,⟨(R u85 Z1106 85),(R u124 Z2265 124),Z3715,(R u85 Z1106 85)⟩,⟨(R (R Z1365 u28 28) u59 59),(R (R Z2460 u44 44) u64 64),Z3907,(R (R Z1365 u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1391 u92 92),Z2477,Z3923⟩,⟨Z476,(R (R Z1628 u28 28) u64 64),(R u121 Z3132 121),Z476⟩,⟨Z713,(R u101 Z1985 101),Z3433,Z713⟩,⟨Z1129,(R u101 Z2304 101),Z3724,Z1129⟩⟩,⟨⟨(R u1 Z90 1),Z1514,(R u56 (R u50 Z2764 50) 56),Z3960⟩,⟨Z502,(R u50 (R u36 Z1726 36) 50),(R Z3206 u122 122),Z502⟩,⟨Z816,(R u57 Z2067 57),Z3540,Z816⟩,⟨(R u85 Z1170 85),Z2346,Z3778,(R u85 Z1170 85)⟩⟩,⟨⟨(R Z162 u20 20),Z1540,(R u51 Z2823 51),Z4068⟩,⟨(R Z533 u15 15),(R u36 Z1819 36),Z3262,(R Z533 u15 15)⟩,⟨(R (R Z934 u81 81) u114 114),Z2156,Z3602,(R (R Z934 u81 81) u114 114)⟩,⟨(R u57 Z1245 57),Z2373,Z3831,(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z441 65),Z1571,(R u121 Z2941 121),(R u65 Z441 65)⟩,⟨(R Z587 u44 44),Z1931,Z3323,(R Z587 u44 44)⟩,⟨(R u85 Z1062 85),Z2220,Z3665,(R u85 Z1062 85)⟩,⟨Z1322,Z2411,Z3880,Z1322⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1481 85),Z2485,Z3930⟩,⟨Z480,(R (R Z1632 u28 28) u64 64),(R u121 Z3144 121),Z480⟩,⟨Z777,(R u101 Z1998 101),Z3439,Z777⟩,⟨(R u21 Z1140 21),Z2330,Z3752,(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1519,(R u56 Z2768 56),(R (R Z3970 u15 15) u79 79)⟩,⟨Z506,(R (R (R Z1759 u97 97) u100 100) u114 114),Z3211,Z506⟩,⟨Z821,(R u57 Z2080 57),Z3563,Z821⟩,⟨(R u56 Z1197 56),Z2351,Z3784,(R u56 Z1197 56)⟩⟩,⟨⟨(R u84 Z179 84),Z1544,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4078⟩,⟨Z546,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u124 Z3296 124),Z546⟩,⟨(R (R Z957 u17 17) u20 20),(R Z2168 u122 122),Z3615,(R (R Z957 u17 17) u20 20)⟩,⟨(R u121 Z1268 121),Z2379,Z3837,(R u121 Z1268 121)⟩⟩,⟨⟨Z459,Z1584,(R u124 (R u121 Z3028 121) 124),Z459⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z1939 101),Z3331,(R (R Z591 u28 28) u44 44)⟩,⟨(R u21 Z1077 21),(R u124 Z2252 124),Z3677,(R u21 Z1077 21)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z2432 u79 79),Z3884,(R (R Z1338 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1501,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),(R (R Z3940 u15 15) u79 79)⟩,⟨Z492,(R Z1654 u92 92),(R (R Z3179 u58 58) u64 64),Z492⟩,⟨Z791,(R u56 (R u36 Z2017 36) 56),Z3501,Z791⟩,⟨(R u21 Z1144 21),Z2336,Z3759,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1529,(R (R (R Z2802 u114 114) u117 117) u120 120),(R (R Z3980 u15 15) u79 79)⟩,⟨Z512,(R u51 (R u36 Z1771 36) 51),(R (R Z3234 u59 59) u64 64),Z512⟩,⟨(R Z826 u79 79),(R u121 Z2106 121),Z3569,(R Z826 u79 79)⟩,⟨(R u84 Z1214 84),Z2355,Z3791,(R u84 Z1214 84)⟩⟩,⟨⟨Z287,Z1550,(R u57 Z2924 57),Z4123⟩,⟨Z558,(R u101 Z1889 101),(R u124 Z3303 124),Z558⟩,⟨(R u116 (R u84 Z1019 84) 116),(R (R Z2191 u44 44) u59 59),Z3620,(R u116 (R u84 Z1019 84) 116)⟩,⟨Z1288,Z2387,Z3868,Z1288⟩⟩,⟨⟨Z466,Z1597,(R u121 Z3041 121),Z466⟩,⟨(R Z615 u92 92),(R u37 Z1960 37),Z3339,(R Z615 u92 92)⟩,⟨(R u21 Z1083 21),(R u124 Z2259 124),Z3710,(R u21 Z1083 21)⟩,⟨Z1358,(R (R Z2456 u44 44) u64 64),(R (R Z3897 u15 15) u79 79),Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1510,(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59),Z3950⟩,⟨Z498,Z1712,(R (R Z3184 u58 58) u64 64),Z498⟩,⟨Z796,(R u36 Z2029 36),Z3521,Z796⟩,⟨(R u85 Z1159 85),Z2342,Z3763,(R u85 Z1159 85)⟩⟩,⟨⟨Z141,Z1536,(R u56 (R u51 Z2813 51) 56),Z4055⟩,⟨Z521,(R u51 Z1782 51),Z3258,Z521⟩,⟨(R (R Z904 u17 17) u20 20),(R (R Z2140 u44 44) u58 58),Z3575,(R (R Z904 u17 17) u20 20)⟩,⟨(R u84 Z1225 84),Z2367,Z3827,(R u84 Z1225 84)⟩⟩,⟨⟨Z403,Z1558,(R u121 Z2935 121),Z4139⟩,⟨Z565,(R u37 Z1907 37),Z3318,Z565⟩,⟨(R (R u84 Z1036 84) u92 92),Z2203,Z3656,(R (R u84 Z1036 84) u92 92)⟩,⟨(R (R Z1311 u28 28) u58 58),Z2399,Z3876,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z472,Z1606,(R u57 Z3111 57),Z472⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 Z1971 37),Z3359,(R (R Z670 u69 69) u79 79)⟩,⟨(R u85 Z1107 85),(R u124 Z2268 124),Z3716,(R u85 Z1107 85)⟩,⟨Z1384,(R (R Z2461 u44 44) u64 64),Z3909,Z1384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1392 u92 92),Z2478,Z3924⟩,⟨Z477,(R (R Z1629 u28 28) u64 64),(R u121 Z3137 121),Z477⟩,⟨Z718,(R u101 Z1987 101),Z3434,Z718⟩,⟨(R u21 Z1130 21),(R u101 Z2311 101),Z3742,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z91 1),Z1515,(R u56 (R u50 Z2765 50) 56),(R (R Z3964 u15 15) u79 79)⟩,⟨Z503,(R u36 Z1727 36),(R Z3207 u122 122),Z503⟩,⟨Z817,(R u57 Z2070 57),Z3545,Z817⟩,⟨(R u85 Z1171 85),Z2347,Z3780,(R u85 Z1171 85)⟩⟩,⟨⟨(R u84 Z173 84),Z1541,(R u51 Z2824 51),Z4069⟩,⟨(R Z534 u15 15),(R (R (R u36 Z1839 36) u44 44) u52 52),Z3263,(R Z534 u15 15)⟩,⟨Z936,(R Z2164 u122 122),Z3610,Z936⟩,⟨(R u57 Z1248 57),Z2374,Z3832,(R u57 Z1248 57)⟩⟩,⟨⟨(R u65 Z443 65),(R Z1577 u15 15),(R u121 Z2944 121),(R u65 Z443 65)⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 Z1932 101),Z3325,(R (R Z588 u28 28) u44 44)⟩,⟨(R u85 Z1066 85),Z2221,Z3666,(R u85 Z1066 85)⟩,⟨Z1331,Z2414,Z3881,Z1331⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1487 85),Z2487,Z3931⟩,⟨Z488,Z1646,Z3158,Z488⟩,⟨Z788,(R u101 Z2000 101),Z3491,Z788⟩,⟨(R u21 Z1141 21),Z2332,Z3753,(R u21 Z1141 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1520,(R u50 Z2770 50),(R (R Z3971 u15 15) u79 79)⟩,⟨Z507,(R (R (R Z1761 u97 97) u100 100) u114 114),Z3231,Z507⟩,⟨Z822,(R u121 Z2093 121),Z3564,Z822⟩,⟨(R u56 Z1202 56),Z2352,Z3786,(R u56 Z1202 56)⟩⟩,⟨⟨(R u84 Z181 84),Z1545,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4114⟩,⟨Z547,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u124 Z3297 124),Z547⟩,⟨(R u84 Z967 84),(R Z2169 u122 122),Z3616,(R u84 Z967 84)⟩,⟨(R u121 Z1271 121),Z2382,Z3854,(R u121 Z1271 121)⟩⟩,⟨⟨Z460,Z1586,(R u124 (R u121 Z3029 121) 124),Z460⟩,⟨Z600,(R u101 Z1941 101),Z3333,Z600⟩,⟨(R u21 Z1078 21),Z2253,Z3680,(R u21 Z1078 21)⟩,⟨(R (R Z1340 u92 92) u122 122),Z2435,Z3885,(R (R Z1340 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1503,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3944⟩,⟨Z495,(R Z1655 u92 92),(R (R Z3180 u58 58) u64 64),Z495⟩,⟨Z793,(R u36 Z2022 36),Z3505,Z793⟩,⟨Z1154,Z2339,Z3760,Z1154⟩⟩,⟨⟨(R u65 Z128 65),Z1530,Z2806,Z4041⟩,⟨Z515,(R u51 (R u36 Z1773 36) 51),(R (R Z3236 u59 59) u64 64),Z515⟩,⟨Z883,Z2117,Z3570,Z883⟩,⟨Z1216,Z2361,Z3792,Z1216⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1553,(R u57 Z2925 57),Z4124⟩,⟨(R Z559 u79 79),(R u101 Z1891 101),(R u124 Z3309 124),(R Z559 u79 79)⟩,⟨(R u116 (R u84 Z1022 84) 116),(R (R Z2193 u44 44) u59 59),Z3652,(R u116 (R u84 Z1022 84) 116)⟩,⟨Z1296,Z2388,Z3873,Z1296⟩⟩,⟨⟨Z469,(R Z1600 u79 79),(R u124 (R (R Z3101 u92 92) u122 122) 124),Z469⟩,⟨(R Z616 u92 92),(R u37 Z1961 37),Z3341,(R Z616 u92 92)⟩,⟨(R u21 Z1085 21),(R u124 Z2261 124),Z3712,(R u21 Z1085 21)⟩,⟨(R (R Z1363 u28 28) u59 59),(R (R Z2458 u44 44) u64 64),Z3902,(R (R Z1363 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1511,(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),Z3951⟩,⟨Z499,(R u36 Z1723 36),Z3200,Z499⟩,⟨Z797,(R u56 (R u36 Z2030 36) 56),Z3522,Z797⟩,⟨(R u85 Z1166 85),Z2343,Z3764,(R u85 Z1166 85)⟩⟩,⟨⟨(R u36 Z150 36),Z1537,(R u56 Z2814 56),Z4056⟩,⟨Z522,Z1783,Z3259,Z522⟩,⟨(R u84 Z920 84),(R (R Z2141 u44 44) u58 58),Z3577,(R u84 Z920 84)⟩,⟨Z1235,Z2368,Z3828,Z1235⟩⟩,⟨⟨Z404,Z1560,(R u121 Z2937 121),Z4140⟩,⟨Z567,(R u37 Z1910 37),Z3319,Z567⟩,⟨(R u21 Z1044 21),Z2217,Z3658,(R u21 Z1044 21)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z2404 u15 15),Z3877,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z473,Z1608,(R u57 Z3112 57),Z473⟩,⟨Z671,(R u37 Z1972 37),Z3412,Z671⟩,⟨(R u85 Z1109 85),(R Z2271 u100 100),Z3718,(R u85 Z1109 85)⟩,⟨(R Z1388 u92 92),Z2462,Z3917,(R Z1388 u92 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
