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
private def s2349990 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 1441187619047702576) (lf 1144045712428351662) (lf 139653412798566)) (node (lf 172037) (lf 7315496973) (lf 3252619) (lf 172037)) (node (lf 1008894837687255184) (lf 122609976533143) (lf 3359055) (lf 1008894837687255184)) (node (lf 16174686353) (lf 7315677253) (lf 3506559) (lf 16174686353))) (node (node (lf 1543577607) (lf 565253) (lf 9445818464106941382832) (lf 1543577607)) (node (lf 100615582834823) (lf 14966972615) (lf 3490073) (lf 100615582834823)) (node (lf 15503515783) (lf 6376087635) (lf 3318163) (lf 15503515783)) (node (lf 1396149973036711974) (lf 13208364209916567142438) (lf 117657945423896) (lf 1396149973036711974))) (node (node (lf 40133852209157) (lf 127007083520135) (lf 8255152189) (lf 40133852209157)) (node (lf 720660063086346376) (lf 132505178595529) (lf 3375413) (lf 720660063086346376)) (node (lf 12685025453) (lf 69825498701915) (lf 3457383) (lf 12685025453)) (node (lf 1548349) (lf 15638257865) (lf 1638472) (lf 1548349))) (node (node (lf 7674638256168252850316) (lf 8560262138234951729288) (lf 140754603065566) (lf 7674638256168252850316)) (node (lf 53328528744465) (lf 5570600981) (lf 3506497) (lf 53328528744465)) (node (lf 16040583343) (lf 1843297) (lf 3539315) (lf 16040583343)) (node (lf 69823350956079) (lf 69826572574799) (lf 126456722931776) (lf 69823350956079)))) (node (node (node (lf 9798992004) (lf 141300197744801) (lf 62129856913489) (lf 9798992004)) (node (lf 1237015) (lf 1695823) (lf 3350935) (lf 1237015)) (node (lf 303109) (lf 118761685827734) (lf 3391829) (lf 303109)) (node (lf 417811) (lf 7046996005) (lf 1179664) (lf 417811))) (node (node (lf 4764917767) (lf 56630151028807) (lf 1007667) (lf 4764917767)) (node (lf 118209782145159) (lf 16040714383) (lf 3211553) (lf 118209782145159)) (node (lf 127554490237064) (lf 761947) (lf 3440993) (lf 127554490237064)) (node (lf 11437260579116744491030) (lf 130857454854310) (lf 139648178307096) (lf 11437260579116744491030))) (node (node (lf 84122371432581) (lf 1035941177416278150) (lf 208915397312572) (lf 84122371432581)) (node (lf 972865490711117960) (lf 123709085556881) (lf 3506485) (lf 972865490711117960)) (node (lf 12684992653) (lf 69825364451415) (lf 3285391) (lf 12684992653)) (node (lf 4362575917) (lf 1908937) (lf 1966192) (lf 4362575917))) (node (node (lf 10134659219) (lf 745549) (lf 17249067249) (lf 10134659219)) (node (lf 10625756950164750401552) (lf 186922480205844) (lf 3227975) (lf 10625756950164750401552)) (node (lf 62126769446957) (lf 1585320401457348640) (lf 3375485) (lf 62126769446957)) (node (lf 106115691405495) (lf 69826438291503) (lf 123158724870216) (lf 106115691405495)))) (node (node (node (lf 4630683653) (lf 1153027620231053472) (lf 13577312605488242360368) (lf 4630683653)) (node (lf 47830433718279) (lf 6375989319) (lf 3514795) (lf 47830433718279)) (node (lf 56628540203047) (lf 119311441666201) (lf 3539285) (lf 56628540203047)) (node (lf 3422855189) (lf 1603338648525766692) (lf 123154966773776) (lf 3422855189))) (node (node (lf 11208302727) (lf 47834057990151) (lf 1666398938913718322) (lf 11208302727)) (node (lf 963870386017198214) (lf 62128917192783) (lf 3227943) (lf 963870386017198214)) (node (lf 163831125229612) (lf 6510321693) (lf 3391845) (lf 163831125229612)) (node (lf 12282282134) (lf 7584161895) (lf 109961632350236) (lf 12282282134))) (node (node (lf 10268844169) (lf 12101532526851584983048) (lf 1720444884832075870) (lf 10268844169)) (node (lf 85837127663780156267462668) (lf 132506252353681) (lf 3424567) (lf 85837127663780156267462668)) (node (lf 4228243495) (lf 12913288357382577635406) (lf 3441009) (lf 4228243495)) (node (lf 106115557187741) (lf 7584194605) (lf 117659958689846) (lf 106115557187741))) (node (node (lf 1677893651) (lf 1794255) (lf 141304358772929) (lf 1677893651)) (node (lf 123705863938201) (lf 52232641372183) (lf 3408201) (lf 123705863938201)) (node (lf 16174686383) (lf 9445746397716005191888) (lf 3473789) (lf 16174686383)) (node (lf 140200686117039) (lf 132507192058063) (lf 123159664394326) (lf 140200686117039)))) (node (node (node (lf 13221568645) (lf 5167980613) (lf 141303419363505) (lf 13221568645)) (node (lf 10256632912558071889926) (lf 7449731087) (lf 3277079) (lf 10256632912558071889926)) (node (lf 12282355879) (lf 15101272217) (lf 3473751) (lf 12282355879)) (node (lf 169328146415636) (lf 56631493189671) (lf 1245208) (lf 169328146415636))) (node (node (lf 13356032135) (lf 118211393167559) (lf 1007707) (lf 13356032135)) (node (lf 1261025489527685140) (lf 53331750363153) (lf 3260715) (lf 1261025489527685140)) (node (lf 7315234853) (lf 123709890863261) (lf 3539301) (lf 7315234853)) (node (lf 12819341499) (lf 16175145191) (lf 131951865233436) (lf 12819341499))) (node (node (lf 9887797121270329483268) (lf 128106595147913) (lf 14093884496544365527102) (lf 9887797121270329483268)) (node (lf 1318945) (lf 745555) (lf 3350935) (lf 1318945)) (node (lf 12819243183) (lf 140202833862863) (lf 3359091) (lf 12819243183)) (node (lf 35738356244535) (lf 1957999) (lf 139650191573046) (lf 35738356244535))) (node (node (lf 1677893637) (lf 6241787981) (lf 141303419248833) (lf 1677893637)) (node (lf 106113677861009) (lf 1540282755446259734) (lf 3195211) (lf 106113677861009)) (node (lf 106114751766673) (lf 9445746396616225063072) (lf 3383707) (lf 106114751766673)) (node (lf 1581121) (lf 140203773452495) (lf 126458870415456) (lf 1581121))))) (node (node (node (node (lf 1106053) (lf 1441187619047702560) (lf 1974385) (lf 139654083887216)) (node (lf 86321931657363) (lf 14027432133) (lf 3260675) (lf 86321931657363)) (node (lf 1351717) (lf 122060287959238) (lf 3244369) (lf 1351717)) (node (lf 132504104607889) (lf 7315677221) (lf 3539327) (lf 132504104607889))) (node (node (lf 2617319431) (lf 13691822212) (lf 9445818463007429755056) (lf 2617319431)) (node (lf 118207768879239) (lf 16040714439) (lf 3522841) (lf 118207768879239)) (node (lf 1035927981531652230) (lf 8255168603) (lf 3342687) (lf 1035927981531652230)) (node (lf 1396149973036711958) (lf 128108608413863) (lf 123155503644696) (lf 1396149973036711958))) (node (node (lf 40133852274697) (lf 127008023109831) (lf 7315628093) (lf 40133852274697)) (node (lf 972865490711134356) (lf 132506252353743) (lf 3391797) (lf 972865490711134356)) (node (lf 15906250925) (lf 53332690001999) (lf 3506535) (lf 15906250925)) (node (lf 4362575931) (lf 16175145161) (lf 1753174) (lf 4362575931))) (node (node (lf 7674638256168252850312) (lf 8560262142083443769480) (lf 140754603065534) (lf 7674638256168252850312)) (node (lf 53330676293657) (lf 6241689621) (lf 3522881) (lf 53330676293657)) (node (lf 16040452239) (lf 53332690051153) (lf 3252619) (lf 16040452239)) (node (lf 69823216705591) (lf 69826572574767) (lf 131954281152576) (lf 69823216705591)))) (node (node (node (lf 1409359877) (lf 869299194305052832) (lf 62129722499121) (lf 1409359877)) (node (lf 30238247673875) (lf 5436465223) (lf 3416479) (lf 30238247673875)) (node (lf 11611185285) (lf 123709622509769) (lf 3424597) (lf 11611185285)) (node (lf 3959873587) (lf 7315431461) (lf 105562780467216) (lf 3959873587))) (node (node (lf 4765048839) (lf 56630687899719) (lf 811091) (lf 4765048839)) (node (lf 819738705199775878) (lf 1712209) (lf 3293473) (lf 819738705199775878)) (node (lf 127555161342088) (lf 794717) (lf 3490145) (lf 127555161342088)) (node (lf 104465886920854) (lf 1071984270166769830) (lf 1277980) (lf 104465886920854))) (node (node (lf 10268778629) (lf 1035945575865442438) (lf 1711434935858593852) (lf 10268778629)) (node (lf 1270064576834265106) (lf 132506252353737) (lf 3522869) (lf 1270064576834265106)) (node (lf 15906349229) (lf 69825364418639) (lf 3342703) (lf 15906349229)) (node (lf 532541) (lf 1941613) (lf 2080894) (lf 532541))) (node (node (lf 10403111059) (lf 181425459019852) (lf 17249067233) (lf 10403111059)) (node (lf 10625756967207516209168) (lf 1531274456344330260) (lf 3293511) (lf 10625756967207516209168)) (node (lf 62126769446929) (lf 1585320401457250336) (lf 3391869) (lf 62126769446929)) (node (lf 140200686117051) (lf 13503521126143398363182) (lf 126457259802696) (lf 140200686117051)))) (node (node (node (lf 4630814725) (lf 1153027620096835744) (lf 13577312604388730732592) (lf 4630814725)) (node (lf 47832447000599) (lf 7449731143) (lf 3547567) (lf 47832447000599)) (node (lf 56628540137479) (lf 14564384921) (lf 3359063) (lf 56628540137479)) (node (lf 4093943829) (lf 1603340847951675428) (lf 126453501706256) (lf 4093943829))) (node (node (lf 13355786375) (lf 56630687883271) (lf 2105561) (lf 13355786375)) (node (lf 1253401) (lf 53331750395977) (lf 3309863) (lf 1253401)) (node (lf 1433773) (lf 761933) (lf 3424613) (lf 1433773)) (node (lf 104465886920854) (lf 7047274569) (lf 117658213859356) (lf 104465886920854))) (node (node (lf 110511187435657) (lf 12101532530700077023240) (lf 1720444884832075838) (lf 110511187435657)) (node (lf 8117288054694580748428) (lf 8265082710607389065360) (lf 3506487) (lf 8117288054694580748428)) (node (lf 7449468967) (lf 123710025195735) (lf 3457393) (lf 7449468967)) (node (lf 106115557073053) (lf 893005) (lf 123157516910646) (lf 106115557073053))) (node (node (lf 172051) (lf 14631420108) (lf 17248952545) (lf 172051)) (node (lf 106113677893777) (lf 1540282755446358086) (lf 3424585) (lf 106113677893777)) (node (lf 106114751783057) (lf 9445746397716005191840) (lf 3506557) (lf 106114751783057)) (node (lf 140200551866551) (lf 132507192058031) (lf 126458199326806) (lf 140200551866551)))) (node (node (node (lf 11074183301) (lf 598085) (lf 9445818464107210014928) (lf 11074183301)) (node (lf 10256777027746147745798) (lf 100949364644900102929432590) (lf 3375385) (lf 10256777027746147745798)) (node (lf 15503581351) (lf 14564270233) (lf 3490135) (lf 15503581351)) (node (lf 1387141673934684180) (lf 13208364209916567371846) (lf 100065759117336) (lf 1387141673934684180))) (node (node (lf 1122313) (lf 127007486189767) (lf 1007675) (lf 1122313)) (node (lf 1261021641035644936) (lf 62127843385361) (lf 3309867) (lf 1261021641035644936)) (node (lf 7315365933) (lf 123160135155916) (lf 3359079) (lf 7315365933)) (node (lf 12685107355) (lf 16175145191) (lf 139648446742556) (lf 12685107355))) (node (node (lf 86321394720901) (lf 119311039013001) (lf 141304358887647) (lf 86321394720901)) (node (lf 18143888220177) (lf 679955) (lf 3375425) (lf 18143888220177)) (node (lf 16040468655) (lf 140202699612375) (lf 3391859) (lf 16040468655)) (node (lf 69823350956091) (lf 69826572574823) (lf 109964048269376) (lf 69823350956091))) (node (node (lf 1677893637) (lf 7315529805) (lf 1157564758318907584) (lf 1677893637)) (node (lf 123705863905425) (lf 122610110881991) (lf 3244363) (lf 123705863905425)) (node (lf 132504104607917) (lf 843875) (lf 3408255) (lf 132504104607917)) (node (lf 35738356260913) (lf 140203773452463) (lf 131956428636256) (lf 35738356260913))))) (node (node (node (node (lf 1204357) (lf 11806208975238779502624) (lf 62129856946257) (lf 1204357)) (node (lf 86321931657349) (lf 15906513101) (lf 3293443) (lf 86321931657349)) (node (lf 3020201989) (lf 999917878962077846) (lf 3342673) (lf 3020201989)) (node (lf 450611) (lf 6644342821) (lf 83572547584016) (lf 450611))) (node (node (lf 4764803079) (lf 1630279) (lf 1007715) (lf 4764803079)) (node (lf 118209782161559) (lf 13893165199) (lf 3244315) (lf 118209782161559)) (node (lf 15637733513) (lf 1810525) (lf 3375457) (lf 15637733513)) (node (lf 1396146124410372118) (lf 131407143297191) (lf 126454038577176) (lf 1396146124410372118))) (node (node (lf 10268778631) (lf 127008023044231) (lf 208915397443676) (lf 10268778631)) (node (lf 972861642219094152) (lf 132505178579145) (lf 3424565) (lf 972861642219094152)) (node (lf 12684992677) (lf 69825498701911) (lf 3539303) (lf 12684992677)) (node (lf 4362575931) (lf 1974505) (lf 1835104) (lf 4362575931))) (node (node (lf 7674638256168252833928) (lf 8560262142083443753096) (lf 140754602934462) (lf 7674638256168252833928)) (node (lf 53330676293649) (lf 186923151409220) (lf 3547567) (lf 53330676293649)) (node (lf 1450033) (lf 53332690051105) (lf 3449251) (lf 1450033)) (node (lf 69823216672815) (lf 62129856700463) (lf 139650862661696) (lf 69823216672815)))) (node (node (node (lf 4630585349) (lf 1153027620231151792) (lf 13577312605488510992464) (lf 4630585349)) (node (lf 47830433718291) (lf 6376005711) (lf 3449251) (lf 47830433718291)) (node (lf 11544076420) (lf 15101272279) (lf 3473749) (lf 11544076420)) (node (lf 3691405331) (lf 1603340847951921220) (lf 109960827043856) (lf 3691405331))) (node (node (lf 9597689991) (lf 47833655336967) (lf 811059) (lf 9597689991)) (node (lf 963853893275631750) (lf 53331750412361) (lf 3326241) (lf 963853893275631750)) (node (lf 127555161325704) (lf 6510321693) (lf 3514795) (lf 127555161325704)) (node (lf 12752183462) (lf 127558852591782) (lf 100066027552796) (lf 12752183462))) (node (node (lf 110511187370117) (lf 1646665) (lf 208914457788476) (lf 110511187370117)) (node (lf 1286173) (lf 123709085524113) (lf 3359031) (lf 1286173)) (node (lf 4228259887) (lf 12913153249393756520526) (lf 3375473) (lf 4228259887)) (node (lf 499757) (lf 925805) (lf 105565330604086) (lf 499757))) (node (node (lf 1220629) (lf 1695949) (lf 17249067201) (lf 1220629)) (node (lf 88521223381137) (lf 186923151294484) (lf 3342663) (lf 88521223381137)) (node (lf 11216124826914795126800) (lf 1585320401323032608) (lf 3416479) (lf 11216124826914795126800)) (node (lf 106115691372719) (lf 13503584177088541343790) (lf 131954818023496) (lf 106115691372719)))) (node (node (node (lf 10000343173) (lf 1613893) (lf 132507192107217) (lf 10000343173)) (node (lf 47832446984211) (lf 5302181903) (lf 3383707) (lf 47832446984211)) (node (lf 1324087980348203014) (lf 15101272265) (lf 3408215) (lf 1324087980348203014)) (node (lf 169328817618980) (lf 1892455) (lf 139647641436176) (lf 169328817618980))) (node (node (lf 11208417415) (lf 12027664488512367419398) (lf 17181769944) (lf 11208417415)) (node (lf 18143619768329) (lf 62128917192781) (lf 3195179) (lf 18143619768329)) (node (lf 12483674284) (lf 761885) (lf 3457381) (lf 12483674284)) (node (lf 4228358203) (lf 62129454243913) (lf 123155772080156) (lf 4228358203))) (node (node (lf 13490069641) (lf 12101532530700077006856) (lf 1720444884831944766) (lf 13490069641)) (node (lf 8117414157133615939732) (lf 8855446076609906966672) (lf 3522871) (lf 8117414157133615939732)) (node (lf 7449600047) (lf 123710025162959) (lf 3482023) (lf 7449600047)) (node (lf 105565801365676) (lf 892973) (lf 126456051843126) (lf 105565801365676))) (node (node (lf 1946361877) (lf 1679437) (lf 17248952513) (lf 1946361877)) (node (lf 123705863938193) (lf 1540282755446358038) (lf 3457353) (lf 123705863938193)) (node (lf 12953460909) (lf 9445746397716005126304) (lf 3539325) (lf 12953460909)) (node (lf 140200551833775) (lf 140203907735759) (lf 131955757547606) (lf 140200551833775)))) (node (node (node (lf 13221666949) (lf 4899512325) (lf 9445818464107210014896) (lf 13221666949)) (node (lf 100615582834835) (lf 14027448519) (lf 3408153) (lf 100615582834835)) (node (lf 12282290311) (lf 1008925627905540248) (lf 3539287) (lf 12282290311)) (node (lf 169328817504276) (lf 13208364209916567371814) (lf 105563317338136) (lf 169328817504276))) (node (node (lf 13745036271623) (lf 127008023060679) (lf 8523833435) (lf 13745036271623)) (node (lf 1261025489527685128) (lf 62128917192721) (lf 3326251) (lf 1261025489527685128)) (node (lf 7315234829) (lf 1826911) (lf 3408231) (lf 7315234829)) (node (lf 12819325083) (lf 15638257865) (lf 1490998) (lf 12819325083))) (node (node (lf 113261375774854) (lf 8560262142083443769540) (lf 141304358887615) (lf 113261375774854)) (node (lf 53330676293661) (lf 5839151123) (lf 3408193) (lf 53330676293661)) (node (lf 12819226791) (lf 140202699579599) (lf 3424627) (lf 12819226791)) (node (lf 35738356211759) (lf 62129856897103) (lf 117660629778496) (lf 35738356211759))) (node (node (lf 204821) (lf 6241755205) (lf 3195139) (lf 204821)) (node (lf 123708011454617) (lf 122610110881943) (lf 3293515) (lf 123708011454617)) (node (lf 12953460881) (lf 7315726435) (lf 3441023) (lf 12953460881)) (node (lf 35738356260897) (lf 1080995317645164718) (lf 139653010145376) (lf 35738356260897))))) (node (node (node (node (lf 1204359) (lf 1441187618913386528) (lf 62129856946225) (lf 1204359)) (node (lf 85771907383428) (lf 15906480325) (lf 3326211) (lf 85771907383428)) (node (lf 368677) (lf 122060287959190) (lf 3375445) (lf 368677)) (node (lf 483379) (lf 7315726373) (lf 85771570872336) (lf 483379))) (node (node (lf 2617434119) (lf 47834058006599) (lf 1007699) (lf 2617434119)) (node (lf 118209782145171) (lf 16040845519) (lf 3490077) (lf 118209782145171)) (node (lf 127555161342116) (lf 6510321755) (lf 3408225) (lf 127555161342116)) (node (lf 1396149973036613654) (lf 130857454854342) (lf 131951596797976) (lf 1396149973036613654))) (node (node (lf 13490004103) (lf 963883583378350214) (lf 208915397443644) (lf 13490004103)) (node (lf 972865490711134344) (lf 132506252353741) (lf 3473717) (lf 972865490711134344)) (node (lf 15906218149) (lf 69825498701903) (lf 3211631) (lf 15906218149)) (node (lf 499771) (lf 16175145161) (lf 1884262) (lf 499771))) (node (node (lf 1543675923) (lf 647245) (lf 140203706269886) (lf 1543675923)) (node (lf 10625612834976674545680) (lf 186923151409172) (lf 3211591) (lf 10625612834976674545680)) (node (lf 62126769446959) (lf 1585320401457348688) (lf 3219847) (lf 62126769446959)) (node (lf 11732696719620923932718) (lf 69826438291535) (lf 117661166649416) (lf 11732696719620923932718)))) (node (node (node (lf 2483200005) (lf 1153027620231151776) (lf 13577312605488510992432) (lf 2483200005)) (node (lf 30238247673863) (lf 7449747535) (lf 3482023) (lf 30238247673863)) (node (lf 1368103) (lf 14564384969) (lf 3490133) (lf 1368103)) (node (lf 4094058517) (lf 1603340847951921188) (lf 117657408552976) (lf 4094058517))) (node (node (lf 10134560903) (lf 56630687948871) (lf 679987) (lf 10134560903)) (node (lf 963870386017198226) (lf 62127843434569) (lf 3211559) (lf 963870386017198226)) (node (lf 483375) (lf 6510321741) (lf 3375461) (lf 483375)) (node (lf 12752183446) (lf 1908841) (lf 105563585773596) (lf 12752183446))) (node (node (lf 13490004101) (lf 12101532530700077023300) (lf 2089087) (lf 13490004101)) (node (lf 85837127663781805736280084) (lf 132505178546321) (lf 3408183) (lf 85837127663781805736280084)) (node (lf 7449485359) (lf 12913288357932669026382) (lf 3408241) (lf 7449485359)) (node (lf 499741) (lf 7584194637) (lf 109963377180726) (lf 499741))) (node (node (lf 1677893651) (lf 1794253) (lf 141304358904001) (lf 1677893651)) (node (lf 106113677893785) (lf 1761367) (lf 3375433) (lf 106113677893785)) (node (lf 12953460911) (lf 123710025179297) (lf 3441021) (lf 12953460911)) (node (lf 140200686117047) (lf 140203907735783) (lf 139651399532616) (lf 140200686117047)))) (node (node (node (lf 11074084997) (lf 5167980613) (lf 141303419363537) (lf 11074084997)) (node (lf 47832446984199) (lf 7449862223) (lf 3244301) (lf 47832446984199)) (node (lf 1324114368627269638) (lf 123709622395033) (lf 3424599) (lf 1324114368627269638)) (node (lf 169328817618964) (lf 61029808365639) (lf 85772107743256) (lf 169328817618964))) (node (node (lf 13355901063) (lf 12027736546106405347334) (lf 1040507) (lf 13355901063)) (node (lf 10330320810210796666888) (lf 62128917192777) (lf 3244331) (lf 10330320810210796666888)) (node (lf 3288703013) (lf 123709890977949) (lf 3506533) (lf 3288703013)) (node (lf 4228341787) (lf 7584161865) (lf 126454307012636) (lf 4228341787))) (node (node (lf 13490135177) (lf 119310502125705) (lf 1720444884026638398) (lf 13490135177)) (node (lf 8117414157133615890572) (lf 712787) (lf 3277119) (lf 8117414157133615890572)) (node (lf 11879702695) (lf 140202833862871) (lf 3506545) (lf 11879702695)) (node (lf 1564735) (lf 15906472108) (lf 131953610063926) (lf 1564735))) (node (node (lf 1946361877) (lf 5436448837) (lf 17248821441) (lf 1946361877)) (node (lf 123708011454621) (lf 1540278906820018198) (lf 3490121) (lf 123708011454621)) (node (lf 16174686381) (lf 9445746397715736690848) (lf 3359103) (lf 16174686381)) (node (lf 1144019321196298414) (lf 140203907735727) (lf 139652339056726) (lf 1144019321196298414)))) (node (node (node (lf 1105927) (lf 630853) (lf 9445818464107209818288) (lf 1105927)) (node (lf 118207768879251) (lf 16040730831) (lf 3424537) (lf 118207768879251)) (node (lf 15503646887) (lf 6376104027) (lf 3211615) (lf 15503646887)) (node (lf 1499191) (lf 13208337187768711561254) (lf 109961363914776) (lf 1499191))) (node (node (lf 40133852209159) (lf 118210990497927) (lf 8255283293) (lf 40133852209159)) (node (lf 1261025489527668744) (lf 101553901283135817486237712) (lf 3211569) (lf 1261025489527668744)) (node (lf 11879686309) (lf 53332690034775) (lf 3424615) (lf 11879686309)) (node (lf 104466222637210) (lf 1908967) (lf 1572928) (lf 104466222637210))) (node (node (lf 97316510998665) (lf 8560226109437932765320) (lf 141304358756543) (lf 97316510998665)) (node (lf 35736342700049) (lf 6241804309) (lf 3440961) (lf 35736342700049)) (node (lf 16040452263) (lf 1144037465621479630) (lf 3506547) (lf 16040452263)) (node (lf 69823350956087) (lf 62129856897071) (lf 123158187999296) (lf 69823350956087))) (node (node (lf 237589) (lf 7315628109) (lf 3227907) (lf 237589)) (node (lf 123708011454609) (lf 119311441649815) (lf 3342667) (lf 123708011454609)) (node (lf 16174817457) (lf 7047241765) (lf 3473791) (lf 16174817457)) (node (lf 35738356162593) (lf 1144046262788145326) (lf 131956831289446) (lf 35738356162593))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbca302c22b05e5 0x1152303c22f0686 0xb5c17a4609886e 0x7ac0f881348c17) (w 0x1836213845483d7 0x153c307c56d0a61 0x125428982f88c23 0x65a309c0bd0936)) (q (w 0x185e0c2861580fa 0x144a30cc35d0605 0x1876277861b8af2 0x126c30fc5790999) (w 0x18860c280b90346 0x15b42b5462380fa 0x1114313c5270c4b 0x18ae04980b88c53))) (q (q (w 0x126a316c3db08a5 0x10a40d1462f8c36 0x12442be84d308aa 0x18c628b851b091a) (w 0x68a319c42f05e9 0xb5c1734635830a 0x18e62bc85768c6f 0x18942a7463b8ad2)) (q (w 0x18fe20684450c7b 0xe6a320c075032d 0xc642f4464386f6 0xc542d146458636) (w 0x141a322c6450b3e 0x192628986478af2 0x156624a85590861 0x13e2325c56d09b9)))) (q (q (q (w 0x15e4292464d8ace 0xba2328c5770c9f 0x159426246538c92 0x15042aa85188cab) (w 0x196630f84c08caf 0x173c32dc3c90869 0x197e21583908cbb 0x1422330c65b0b81)) (q (w 0x199629386638ada 0xdb2327c64f0a25 0x682333c48b0a4e 0x199c2844669899a) (w 0x19ae32782f28ccf 0x14aa336c11f0759 0x192c261466f8a5a 0x19c611e83088c97))) (q (q (w 0x142a339c43708a1 0x13240cc46758aca 0x114233bc50f0922 0x19ee1798679884e) (w 0x17f2334c4950cd1 0x115233ec5ef062e 0x1a0621b867f83be 0x16aa341c57909b5)) (q (w 0x15e42b4468581de 0x1a2630f84da8d0f 0x4d2345c3c30869 0x6140cc468d82ea) (w 0x1a462bc854c8d1f 0x124425346938a76 0x1a560bf841c894f 0x9ac25d852109f9))))) (q (q (q (q (w 0x4740d846978262 0xa5414c867a8d33 0xa660eb81ae852b 0x12f609884890979) (w 0xbca33dc1ef035d 0xa0c131469b8c1a 0x15b4261428384c2 0x143c29684c88d3b)) (q (w 0x61433b82e88d3f 0xc6c18985e68cef 0x14d42aa850c8d43 0x1a961c882e90d47) (w 0x15da0f9c1f30269 0x192c10346838d06 0x1aa633382ec8d4f 0x4b2355c52d0a1d))) (q (q (w 0x3bc2ef46ad82fe 0x3c42e246af81e2 0x1ace2bc853a8d63 0x4c235ac42f05d1) (w 0x1a442bb44bb8976 0x84235bc4530d23 0x27c00446b982fe 0x107235ec0a30d77)) (q (w 0x1afe1e3812d028e 0x1b06050809d0011 0xf1e1e3817f0255 0x179a361c6c10bb1) (w 0x80a362c2430476 0x19542b746898d12 0x1b1e2b2856e8cab 0x17da364c3310891)))) (q (q (q (w 0x10dc1e685f508d2 0x15a2365c449089a 0x77c22481a10c3e 0x77c0d046cd886e) (w 0x125426d82028d9f 0x20c00446d181b2 0x1a240d046d3810a 0x21406446d583be)) (q (w 0x9ac32685468daf 0x146c34d46d987d6 0x134c24684910afa 0x77c1a281a109a2) (w 0x15f42b285168d37 0x19fc36ec2f30db7 0xd1434d8429085e 0x1b7e2b284f28d37))) (q (q (w 0x159426846e18a52 0x11540d084d18afa 0x13ec2b1847e8dc7 0xd9a372c26b0002) (w 0x189c22446298c52 0x1b9e0c281948c4f 0x13c2374c34505e5 0x93c375c5090ada)) (q (w 0x1bbe0c281a08ddb 0x121a378c65108a9 0x10ac1c644878912 0x142429882e50913) (w 0x19bc1b345318916 0x186c2b446f38b02 0x1bde296851a8deb 0x7f430446f989a6)))))) (q (q (q (q (q (w 0x15a42be83690892 0x145c24a848d0a4a 0x10dc16b82f30a26 0x77c37741fd8656) (w 0xcb403f82e68df7 0x1bfe21b84488dfb 0x118417dc2fb0869 0x19ae33583688e03)) (q (w 0xbea381c21b0bb5 0x75c37742fb8746 0x16f42838495099a 0x10d412b812c8e0b) (w 0x40c2ee81eb02ea 0x130430b81990396 0x17440d084cd092a 0x1c14173842f05ae))) (q (q (w 0x75c150832b048e 0xe408782fb00fa 0xf342eb42fb8746 0x1c1e16b82f28e0b) (w 0x16641d282fb08c5 0x65c325820285f7 0x125426686ee8e13 0xbec230470b8ad2)) (q (w 0x189c1b442fb874a 0x10840a1841a8e1b 0x1c3e32783688287 0xf5a17dc11f05f5) (w 0x1b520a1c41b0286 0x1c460c280e30396 0xbe4389c6f90349 0x13da38ac093030a)))) (q (q (q (w 0x124c25144f78a5a 0x174411e85ce8947 0xb9c17682d70436 0x1c6634a87048e2f) (w 0x15ba38dc21b05c9 0x1c7e176871d8cea 0x143c224842705cd 0x132424684910ade)) (q (w 0x72c30b8721898a 0x1aac38b47238bca 0x72c38884490ae6 0x1c4621b807d0656) (w 0x120425bc4b70261 0x23c392c00108fe 0x1c5c38581a503ca 0x6640e681c70026))) (q (q (w 0xb9c21782db032e 0x1334262850b05da 0x15a42b78495091a 0x1a542f6401380fa) (w 0xf342e1823d0bb6 0xf2c1d283a30436 0x1f417382d705da 0x11fc00047278656)) (q (w 0x42439247298902 0x1cae0f2808b011e 0x13240d081a50332 0x143c24a8491099a) (w 0x1f40c287270a0e 0x11240e381cd0e22 0x43c08f8013088a 0x1732393c4370656))))) (q (q (q (q (w 0x11141e587270e32 0x43c21b87110026 0x47c19583a50746 0xf3434a86028e23) (w 0x70430b46958796 0x12340eb84c5041a 0x19a2262c56f0e16 0xb9c106850703ae)) (q (w 0x111422684270382 0x61403e832b098a 0x18ac2fb44c58d2a 0x12342f7849f047a) (w 0xdb435485290436 0x165430180e1057a 0x43c262817d02fe 0x176403e832b074a))) (q (q (w 0x1c8c1d18711023e 0x47c03e87110bb2 0x142c17344c58656 0x15bc2178669891a) (w 0x1a563908449032e 0xb5c17386490dd1 0x106e155841a8e17 0xbee2cc82fb0989)) (q (w 0x1074210828507ad 0x13161e685ec850b 0x1c4603e81cb0d29 0x173a38cc4bd0a95) (w 0x124c26a47238436 0x10dc388859889ab 0x1f434747278656 0x124e24984ca8d1f)))) (q (q (q (w 0x1c14246856f0889 0x173438b84750a16 0x11fc0848000891b 0x1cac347447f8902) (w 0x133426481a1034a 0x141c28784950922 0x71c0e681850903 0xcac03e84370d2a)) (q (w 0xf3400984448e2f 0x86c21b810f0bda 0x43c23a871705da 0xbb2009c32b00fa) (w 0x71c00987030902 0x12340c28695039a 0xcac21b810f00fa 0xbec2cc823d023e))) (q (q (w 0x1c840cb40138e4e 0x1f4246c4290903 0x1792388c7110396 0x1bb4176471788d2) (w 0x180c1db82b70436 0xadc12746ed8bde 0x123c27a85db076e 0x1c0c2f182ed0a1a)) (q (w 0x1c5a247c6ed08da 0x4c247c48f08ea 0x1664112807d0e22 0x4e17d832b047a) (w 0x111438bc71d05cd 0xb9c21384448e43 0xe32393c5070ad2 0x11d42df472b884a))))))) (q (q (q (q (q (q (w 0x13ee27d826a8e5b 0x93c222862509e1 0xedc15b83cd0436 0xb9421384488e5f) (w 0x1cc624585090ad6 0x93a2a9c5550aa5 0x86c1db836d0dc2 0xedc12746e1856e)) (q (w 0x15b424e47338436 0x183c27847358986 0x1ce60b2812c8e6f 0xba227ac55509e9) (w 0x10a422a473b8dd6 0x1cfe331849c8e7b 0x1d0601d81030259 0xbda3a1c61b0981))) (q (q (w 0x24c0c287458e26 0x1d260f784628e8f 0xbe20fec34503f9 0x11b42ec474b8112) (w 0x1c443a3870b0b9a 0x1d3616b832b00fa 0x1d3e173873f0171 0x43c112811f0e99)) (q (w 0x166400982fb0b86 0xbee2b586ca8027 0x141c24a851305ed 0x159424f449585ce) (w 0x1c3c374449f89be 0xb5c3a744df868a 0x1c3e04985d68d97 0x180c3a6c2d70dd1)))) (q (q (q (w 0xadc2fa474f8bea 0x81c24f80bc8ea3 0x12462488572893f 0x1d4e0cb84290891) (w 0x122e24584c30ad6 0x130e12187510d89 0x1d4a362c1030e71 0xe4a39cc5730992)) (q (w 0x16f23a8c52d0a6e 0x1a6e112810f0d36 0x170a031c05100c5 0x199c37e469b8d36) (w 0x10d2196c2d7065a 0x36406446678636 0x73c03f84808ea7 0x1b406c80c28eab))) (q (q (w 0x2242e5870b09be 0x614112810f0e8a 0x170c21982d70656 0x10dc2e547578026) (w 0x11d439785c88eb3 0x1d6419585c10b7e 0x1b342e5472f844a 0x8f4195872f0396)) (q (w 0x16f408781850eae 0x1d5e1e684448e5f 0xfaa397c11f0e5d 0x71c14781550e32) (w 0x1144304813b080a 0x15f4222844906ce 0x15e42b285690a4a 0x10dc3a685130a2e))))) (q (q (q (q (w 0x111a28bc3450656 0xd9a1e8c3d1039a 0x102c10347198c9e 0x193428f4759889a) (w 0xb641a8864d84d6 0x159410a850b05ca 0x1d64029856f04ca 0xaf435085e70b1e)) (q (w 0xaac14682b5056e 0xa36195836906da 0x1a842f380530191 0xd46072858f01b2) (w 0x1b4c1a882b70e65 0x149c14680dd0b66 0xbec2b684dd09e2 0x8942fa85dd0396))) (q (q (w 0x752146c32b0072 0x35c06981410376 0x10cc06440d380c2 0x1b4c069806300be) (w 0x3642d5805f88da 0x12c004406381ba 0xcec031858881a7 0x9b4138829d054a)) (q (w 0xd8401c824d048e 0x15c064406381ca 0x1b4c0ddc31b01af 0x4c01c85870b1a) (w 0x37607280dd01b2 0x1ce20eac31b0191 0xb9c17dc50f0a5a 0x4c02981d500da)))) (q (q (q (w 0x3742e080538656 0x11b414682d700c6 0x4c397844f08d2 0x18e06c81cb0746) (w 0x37637e807f05f5 0x16aa029c2d700a5 0x4c02980ed01ba 0xcb2029c2d70656)) (q (w 0x17242e085ab056e 0xcac06e41d581da 0x17a06ec1cb05ae 0x16ac152829d0072) (w 0x9c419d81d501ba 0xe4029824704da 0x11a4236828d06c2 0xe8c009872f089e))) (q (q (w 0x1622029c0630396 0xcac295836d057a 0x8140b5858880bf 0x19ac19e846703ae) (w 0x172402f852d09c2 0x8940e5806300a6 0xa3416b832b074a 0x1cbc227846908da)) (q (w 0xbda029c3a30026 0x16fa02fc1a90df2 0x14e397846d00a6 0xc4c18380a50b79) (w 0x133436880c880c7 0x22435e81a70096 0x1b4233830703ae 0x43c03181850902)))))) (q (q (q (q (q (w 0x18e19581cb0626 0x113406ec3cd0b91 0xda4295852d0ae6 0x1b40e580c301b2) (w 0x72c23481850902 0x17220d4c33d0656 0x7561b385c1056e 0x109c17281af0e45)) (q (w 0x15b42b985090892 0x75429585270a5a 0xcf4180845f0352 0xc4c234832b00c6) (w 0x12c3a941a98396 0x123c35e86e100da 0x18c2f185db060e 0xc4c2368469089e))) (q (q (w 0x13cc39940638656 0xadc1b385290aca 0x6a419e85e30bb6 0x14c11e832b00c6) (w 0x894397846908da 0x1d5a029c013074a 0xd142e540638ae6 0x75634d85ca8353)) (q (w 0x7542f285170bb9 0x130c39941d5844a 0x14543a7874d0d42 0x11242b5856d09e2) (w 0xa361958225086e 0xa342dd807f0dd9 0x8940e8828d8656 0x89414642a58382)))) (q (q (q (w 0xa9409a81d3051b 0x6f40fb42a58382 0x1b4c07780d5041e 0x16ec28b85b281ab) (w 0xa9406a828d039e 0xcec230814303aa 0x9b413882a1053a 0x10d4189831b048e)) (q (w 0xe8c01c8225072a 0x14c0098361074a 0x10d2009c11f0236 0x3562fe80538632) (w 0xc6c23082a1048d 0xe406a84350e02 0x46e16b874681ab 0x174a0a1c659032d))) (q (q (w 0x19142f8811f0e2a 0xa84123824d062a 0x10d43808461067a 0xe8c01c8225021e) (w 0x17da0dec013074a 0x89421a830d0236 0x43c2d485fd0bb2 0xe9400980d5037a)) (q (w 0xb9206ac11f0746 0x46e10d844d0e3a 0x17120dec3350ea9 0x4c06a85cb08d6) (w 0x7562bc852e81ab 0x14cc0cc842d071d 0x15bc27285650996 0x1adc20741f78aea))))) (q (q (q (q (w 0xe6c2128458851b 0xbdc215839a854b 0xcb61ed845085f7 0x15f219dc33505cd) (w 0xc05643518aca 0x13c412a43a3800a 0x116637582548867 0x111c240c6c70a65)) (q (w 0xd54181448f8726 0x132e1a983028987 0xb9a266c0a70011 0x4d2270c60b0c92) (w 0x14ea285c1d103a6 0xf341ce84470d0e 0x1c5c224452986f6 0x1dc295c437066a))) (q (q (w 0x15ae07b82128a77 0x6c22f3c56d0a79 0xffa32cc0370072 0x1cdc128466b8546) (w 0x1a6e215839e8d0f 0x154230ec61d04a1 0x14fc20785518aca 0xf6c29446a1873a)) (q (w 0x8ac24a4529886e 0xf34350449585ae 0x103a350c37b07b6 0x150c1cf46b78c22) (w 0x146e28d842d0a5a 0x84410981ed0a15 0xbdc28d805e8a87 0x146e38e844a80bf)))) (q (q (q (w 0x87c1e986c785d6 0x14ce2b285328da3 0x14fa351c6a30719 0x191c2bb435186a2) (w 0x15062aa85408aef 0x14261cf85e70a11 0x111a026c04d0dad 0x192417245e7879a)) (q (w 0xcf40eb86088c8f 0x86c1e6848e8dc3 0xf343a8850e891f 0x14d62aa85348ddb) (w 0x5606380150185 0x11cc2aac3b90869 0x13ce2a884f28e03 0x43c2a8c2250759))) (q (q (w 0x1a6e34d82f68e2f 0x6b2397c1e90269 0x754289474783de 0x86c17b839103ab) (w 0xeb2289c37b0456 0xaec12a474f8066 0x121e24380008ea3 0x1d4e0e081d7041d)) (q (w 0x7ca3aac22b0741 0xcd422441f383ea 0x1d660af81ac83eb 0x9423adc37b0739) (w 0xf64233473b8e76 0x138e27284e28ebb 0xe7a272c2bb0825 0x2ba3afc22b06f6)))))))) (q (q (q (q (q (q (q (w 0xba2057c0b1000e 0x159429f40b18dda 0x1bb603f833a8a7f 0x1132270c2d709c1) (w 0x1a2a248c50f0922 0x1d7a287c473062a 0x5dc35f468b8766 0x1a861d886a08d7f)) (q (w 0x1b42294c3b10a51 0xd2c14a46d18666 0x123e1db848e852b 0x2242c4850001) (w 0x120c000447d88fa 0x120e25a81308003 0x9aa098c4b90261 0x13f413544b589f2))) (q (q (w 0x9ae27f826a8973 0x10c214dc5010535 0x157421844f98ab6 0x13fe2b0843089fb) (w 0xa6a218c55f0861 0x15b427c429b8af2 0x13f62b284fc89f3 0x11f2250c52d0941)) (q (w 0x159c241447d8ace 0x12d62b384b48907 0x13a2258c5630961 0x152400044e98ac6) (w 0x4c62a481308003 0x13aa255c5210955 0x148424244eb8a42 0x12e629084b8890b)))) (q (q (q (w 0x144a256c4d90959 0x61c39244d98766 0x13540d145018312 0x4fc08645138b06) (w 0x7cc0d745218252 0x5ac1e684e48a5b 0xb74116872889cb 0x17ba2a4c2f505f2)) (q (w 0x18c4305455b8436 0x157e0f882108abb 0x1cba2b0c6a70329 0x84c107817302f2) (w 0x5e639f82ec82e7 0x1ad40cb4563817e 0x1a522b2c69d0cc6 0x22c394448d891a))) (q (q (w 0xac415a826a8acf 0xf6419e84608adb 0x1a5600084988af3 0x68a353c65106d1) (w 0x7bc2e5472f831a 0xd6c139473f8b7a 0x1d7e11c861886b7 0xe6a279c4f304a9)) (q (w 0x1923b0c37b07b6 0x23c2b3405b80b6 0x1d8e07985888acf 0x135a3b2c4370bcd) (w 0x4c60da81e70262 0x13320f3c43b0891 0x53c22944cd8152 0xa41cf414f829a))))) (q (q (q (q (w 0x1d9e14b839a89af 0xe3226bc02709ad 0x7bc106476986f6 0x1db611e83a68ed7) (w 0x15623b7c37b09ad 0x111a3b8c43f0706 0xae412a472b8e56 0x140e28182be8ee7)) (q (w 0x1dd611f80a90611 0x11923bbc2d905c9 0xe323bcc46f03d6 0x1a9c30444818902) (w 0x1dee21b870c8d4f 0xd061a3834109f5 0x14c23bec3cd0825 0x1dfe1958531879a))) (q (q (w 0x84a3c0c60f0719 0x51c1eb41838306 0x136c30f81a28f07 0xa0c11182608f0b) (w 0x98c14182d48f0f 0x98c00c825c8f13 0x1e2e111825c8033 0x19961b4866505cd)) (q (w 0xc123c6c16107f9 0x1142054c23f0152 0x118a11fc3690ca2 0x10c3b9430587ee) (w 0x1946114876688c7 0x86610c83d30719 0xb9211ac02b0469 0x6823b3c5370d56)))) (q (q (q (w 0x6923b9c1dd0222 0x12142b3878f8226 0xe6a3c8c4bb096e 0xfb2147c28f0516) (w 0x43c09543ed8a8e 0xe9c06a83a88a8f 0x72c2234793889e 0x424c80988f2b)) (q (w 0x6ae04481aa8f2f 0x1e662bd86250bcd 0xa323cdc2a10495 0x1392146c3cd086e) (w 0x1caa279c2bb09e6 0x10ac363479d879a 0x109c22546c7884a 0x14d4355857105d6))) (q (q (w 0xbaa3cfc38d0a6e 0xe3421385370d56 0x9223d0c6c70896 0xc43a747a38066) (w 0x40c249819a8e9f 0x149430d82f48f4b 0x6c401880c48f4f 0x1e760e5879c8f53)) (q (w 0x72c1e684810899 0x1e9e3d383688903 0x1c323d5c0a5060d 0x198c37681cf084e) (w 0x1c3619583690a4e 0x10d23d6c0a50611 0xaf420947af88d2 0xc1c15082488827)))))) (q (q (q (q (q (w 0x8a41cd47b18612 0xbc06447b387ba 0x15e41cd402f8186 0x18122bcc22b0c0a) (w 0xea2323c21b0c8e 0x1d623dac3a70026 0xa9c1fe475982c2 0xf2c155841e87fb)) (q (w 0x119417e81ae8f6f 0x1bc41b442fd83de 0x23404884868de3 0x89c14a829a8f73) (w 0xa5631c861b07c2 0xbe414dc6570735 0xcb4348840c8caf 0x86c352469187b6))) (q (q (w 0x1ef623684648f77 0xbea3a8c0430ea1 0x114a17dc61b0d66 0x1a8c17447bf86a2) (w 0x1f0e19e860a8f83 0xcd419d871d0f41 0x1f1e10d82ec8f8b 0x1f261bd83b1071d)) (q (w 0xb9a3e5c2cb06ed 0xbda190c31f0642 0x6140cb47cd8126 0x5e60bc80b88f9f) (w 0x2e236bc04b0dad 0x1a7c0cb47d181c6 0xb2c18583708d3f 0x1f4e03f81968597)))) (q (q (q (w 0x1e2a3eac0570189 0x124c29c40198032 0x18be31780b88f17 0x1f5e18382a10611) (w 0x1f6618c80fd0185 0x80a317c62f05ed 0x10d23c2c1cb0f0a 0xc1a3edc31908ee)) (q (w 0x185a3eec303006e 0xd418447df8396 0xe34308840c806b 0x11843c684648c23) (w 0x1f861a286808f1b 0x8423f1c18509f1 0xba23f2c12702ba 0x15c13147e78d3e))) (q (q (w 0x6140ef81a28fd3 0x10423f6c0930fd7 0x10d215dc16b0576 0xc7421a4411878a) (w 0x1fc608f81288fdf 0xdd23d4c0a10f51 0xdd6192833d0556 0x6c23f9c19109f1)) (q (w 0xcc3d647f5823e 0x1fde02b80c68f5b 0x692315c07d0c55 0xd9437147f98c66) (w 0x77c21b86d50d9a 0x56e0ad83fe86cb 0x9aa346c16f0d19 0x1a5a3fdc27f063e))))) (q (q (q (q (w 0x4523fec1e303ca 0x1ffe1cd839f02a6 0xcac11fc437047d 0x1ece1da87b29003) (w 0x121a401c0e30b31 0x1cc2402c0730102 0x14040cb47318656 0x10dc0e786c88a03)) (q (w 0x65409c844c8d93 0x201e312869d039a 0x1362404c28b046d 0x10e42ac44d985ae) (w 0x203610d83909017 0x6fc08e806b0159 0x19e417a406b835a 0x6fe3d680c6815b))) (q (q (w 0x114a33cc71305e9 0xd14228471389a2 0xcac31b47ad886e 0x36e06d80be8c6f) (w 0x91a35cc1ef0d71 0x1e4a407c3a90546 0x124c0ca43ef87de 0x35e18b80d69023)) (q (w 0x85411282ab04b9 0xfbe1dc83ee84bb 0x982409c30d0869 0xcac2464815844a) (w 0xa7c20048178396 0x1d8240cc41d0846 0xedc27247618762 0x1ec600387b089cb)))) (q (q (q (w 0x13ca3f2c16f0fc9 0xd2c14a44f3876e 0x743c34295855e 0x1fcc174401d84c2) (w 0x14f428a85789037 0xfe41ac84608af3 0x152c1e683ea86b3 0x6d40f2813b097a)) (q (w 0x111422482270456 0x15cc179860908a2 0x141c355861b0c72 0x4ee16b821b05ca) (w 0x1fe20dac1090331 0xe421fcc61f0c36 0x1252304c1990f16 0x8ac1cd478b8126))) (q (q (w 0x45240ec37b0ff3 0x47409441158046 0xc043411d808a 0x8bc3724007800e) (w 0x21e30582f3011a 0x147e25a851f069d 0x69240fc22b05ed 0x170a0c6c095031a)) (q (w 0x72c1b248218352 0x193c3054365830a 0x1d1a327c32b06ce 0x9c04d4823823e) (w 0x114204dc1a30342 0x8da0d0c43d0692 0xd2c34b482589da 0x138c10048278692))))))) (q (q (q (q (q (q (w 0x61c30a48298aea 0x20ae15584228c2b 0x12ce24284b3022d 0x4b2384c07d0e11) (w 0x115a416c3c900ae 0x114063482f8696 0x1eea419c0091063 0x63c27c47bb86f6)) (q (w 0xb9422484450702 0x15ec331862505ce 0x63e16b84370f5a 0xe061568227049d) (w 0x1b1a2b5c50b0ad5 0x156441ac19b0706 0xbac28885070926 0x20d62168834906f))) (q (q (w 0xfa40f287130ddd 0x29c18347138222 0x4ac00b8126814f 0x1a1e343838c802f) (w 0x48609082450759 0x9161a1833f09f5 0x1b92233c1f308cd 0x24c0d146e5842e)) (q (w 0xcc1234839830a 0x13ec27482368067 0x20f605281b09077 0x4ee21b83450275) (w 0x1a606380690191 0x73c19a83cd0f3d 0x20fe21b862c8f3f 0x93a146c3db0519)))) (q (q (q (w 0xef421a48418456 0x211604983f89087 0x2092423c09305f1 0x8943a54825890e) (w 0x10bc3e641b38366 0x25417a474b834a 0x212e05280c69093 0xa32325c64b0401)) (q (w 0xcac388428d8762 0x8cc04b869a909b 0x10e419484448d37 0x6ae0eb81aa909f) (w 0x92201ac0390069 0xf7c34b48518072 0x1a26344883890a7 0x117e0d7845f060d))) (q (q (w 0x189421b81cb0bcd 0x21560ef883f0af6 0x114a42bc1d7107d 0x1e661ed84370f32) (w 0x18b242cc34506cd 0x15fc2f3840f03f6 0x1acc2a086250a9a 0x10dc1ed83cd0a7a)) (q (w 0xe3439b824e83f7 0x18c431985128c5b 0x144e0ef80930d02 0x1114318c71d0e35) (w 0x1cde36e832c8c67 0x15f4215853f0ff1 0x8ac1ed832d0e6e 0x20a641485e690b7))))) (q (q (q (q (w 0x1a0e41f86830401 0x211a42ec21b05d1 0x22c05c4847868a 0x9543a0839090bf) (w 0xd1c1f384508e83 0x1f410d856490c3 0x86c194877690c7 0x21961a5826a8eef)) (q (w 0x15b2433c0930c15 0xc9e1b4836b064e 0xdae21d81c7088d 0x1d2a434c4370659) (w 0x1d2e04980250046 0x21ae08b8483095d 0x76e0f081db0975 0x1a6a436c0970e51))) (q (q (w 0x1a5404d469b8226 0x1a5618887f68137 0x1ca232fc21b0cbd 0x25c243486f8102) (w 0x121c11982f690e3 0x202417948738f72 0x9ac3bb823690eb 0x9ca11bc48709da)) (q (w 0xeb219bc3370672 0x10ec2234877821e 0x21ee07b85c490f3 0x67243ec1df08a5) (w 0x21e243fc1c9020e 0x7b409a41c5838a 0xa4c20641ed83d2 0x10f4135428b8516)))) (q (q (q (w 0xccc19484fa8527 0x22060f7846490f3 0x1264148809905ed 0xb5c402800104d6) (w 0x1cba000c0730102 0x62c2ac4099812a 0x19e03387968317 0x16d20c5c43b0315)) (q (w 0x147a24cc0ef01fa 0x77425d472f8522 0x22163fe851e9107 0x1d6a443c16f0a15) (w 0x192440f4889821e 0x21ee43d85aa9117 0x7aa446c07d0b31 0x223e107821302ea))) (q (q (w 0x48a448c07f0931 0x194428f4893808a 0xd3a191c4250646 0x842133c26704d2) (w 0x1a32134c1eb0d1a 0x84c107834f83d2 0x225610f82448ca3 0x4d244bc07d0b35)) (q (w 0x1ffa035c52d00d6 0x72c226452d89ae 0x226621481948fff 0x112244dc07d0b45) (w 0x8b417b48999132 0x227e1bd8390913b 0x165a450c07d0b4d 0xbda451c07d00fe)))))) (q (q (q (q (q (w 0x25c44e4815902a 0x1ac635885aa913b 0x165a028c0510191 0x147a452c5ad0f9a) (w 0xc7e18f832b0666 0x223c0e881d304d1 0xf405e426988e2 0x5c40bb8134807b)) (q (w 0x11c607b85be82e3 0x1732453c0f704d1 0x16ba134c5ad04d2 0x1caa454c0fd01e2) (w 0x1b0c06348ab8ee2 0x17bc456c6d700ae 0x5d403548af8cfa 0x1ae0f7820d02de))) (q (q (w 0x1182033c08100cd 0x45c37741758546 0x173407b826888c3 0x1702134c0cd0ba6) (w 0x41c0ca48b18e36 0x9a42d641c98392 0x16fc39f81ae84d3 0x3ec2c348b38112)) (q (w 0x1fdc2f748b581e2 0x54408b467d8cfa 0x22e61e58686916f 0x121a372c21d0dc9) (w 0x1702038c07100f6 0x84128407b81ae 0x1fc35880c081af 0x4e40ca40c180da)))) (q (q (q (w 0x53e0a782008273 0x21e21f1c3e3081d 0xb9403980810e52 0x187417948bb85d2) (w 0xa43cb461d8456 0x22fe1458824917b 0x230600b810d024d 0x1002461c4b109f5)) (q (w 0x9e412748c58582 0x1944443854284f3 0x146a463c0ef110f 0x146e3768335039e) (w 0x203e1df880f0759 0x30a464c3150cb5 0x221a465c0f10632 0x1d72466c0f708ee))) (q (q (w 0xd441d0475d867a 0x179a1a8c3db107e 0x18c437f43a18c7a 0xb5c445871a8c7b) (w 0x82e079820a9117 0x10d2318c6310891 0x23461e288cf88e6 0x4ea469c63b0d01)) (q (w 0x23562e2813b8656 0xfee1df83fb0f25 0x181c135869b090d 0x15a431c883e91af) (w 0x1d9e3b3839091b3 0x69c01d810f0251 0x169c0ef80930176 0x69e25184d50bc6))))) (q (q (q (q (w 0x207412783d90835 0xac412441b8456 0x237601d80ba91b7 0x17e119811300bd) (w 0x180246fc51510e5 0xe72470c5e108da 0x4321efc3df0222 0x4ac09f880f0006)) (q (w 0x1a8c17248e38252 0x1486290812a8d47 0x1a8c355842500c5 0x22031c3cd05ca) (w 0x1d2c05d48e580d2 0x1c6c324889c8e97 0x15cc222464985ae 0xb9435186ab084a))) (q (q (w 0x12ca44ec3d3043e 0x160415248e78046 0xbcc28c86f70a82 0xa96117834b07ce) (w 0x221a28cc31911a1 0xf2c351454181ee 0x1acc10d837b0836 0x1c6c28684f50a0e)) (q (w 0x86c35148e985ae 0x23ae18d865a8d47 0xa12476c06d09c1 0x23be28581d307ee) (w 0x136428a86631035 0xdec10d82d7103e 0xba40c8839089b3 0x646331860f09f2)))) (q (q (q (w 0x9ac08188050f75 0xec147810f0252 0x944127868b09ae 0x8ac0c884f10a7a) (w 0x86c16b837b09b2 0x201408486768723 0xccc43c826b0e52 0x1b6c38346778652)) (q (w 0x19dc1a582270d02 0x1fea340c095012e 0x182c0c4834b10e6 0x145428381090ee2) (w 0x64417486a50f82 0x1f41bd843705ae 0x6741c587948db7 0x147428a84930c4a))) (q (q (w 0x9441d47718396 0x2ec30582f70696 0x1eee16b849d0a2a 0x1a0610d82d70d01) (w 0x14040a7c1e1029d 0x124c0ce887f0212 0x159426e857b0a22 0x1cc11b41e185d2)) (q (w 0xbdc174828b045a 0x15c430d86750aa6 0x136408485690ade 0xccc10d848f0bce) (w 0x123e16b83cd0236 0xbdc145822d046d 0x186c355854f103e 0x20429785370c1e))))))))) (q (q (q (q (q (q (q (q (w 0x10943e0838d00e6 0x86c08d8333091e 0x1ffa11bc3cd05ae 0x1bb419a86ab0ae6) (w 0x182c145831e891f 0x131c30d855305ee 0x22fa40dc1970982 0xdec01580730102)) (q (w 0x154c0d2819705ee 0x1354249861b0ab2 0x179c2ba85690ae2 0x22fe0c283cd05ae) (w 0xbdc305828b1109 0x153c478c1a30392 0x183c26a84930c36 0xe3419985390a5e))) (q (q (w 0x6141e682d70902 0x8dc45f8439084a 0x154c47848f38396 0x15c426a84930c36) (w 0x61416b85750ad2 0x182c145851e91e3 0x23d630d855305ee 0xb8c0cb84c1098e)) (q (w 0x23cc10f88f10ffe 0xb5c11b88bf0872 0x23c60c283cd0396 0xabc11384f70e65) (w 0x46c1c686770a6e 0xf340e582d70436 0x15a447a857089ef 0x10a440d48f385ae)))) (q (q (q (w 0x72c16b88f30f2a 0x1c44194833300fa 0x9ac1f2840e9037 0x41c28087b902ce) (w 0x7dc24985530212 0xf9604885750ae2 0x23d62dd80f1115d 0x30c044823700f5)) (q (w 0x123c18c83610d62 0x1ee0e582d7079a 0xbca1f1c16707c5 0x140441386970462) (w 0x61e0cb818707c6 0x614084821b11ea 0x7dc174887f0652 0x1b424686d1032e))) (q (q (w 0x186c33a855300f6 0x15a42b785710926 0xf342f3848f0aea 0x72c1b082d70b92) (w 0x30c03687c080f7 0x1b5c45786c30436 0x25c27b867c8463 0x8c44788089012a)) (q (w 0xf3424785bb01e2 0x1ec21284370c06 0x1ee1b082d70632 0x1274048803f0175) (w 0xb5c10d886303c2 0x159436d87ba8463 0xca416b84370da2 0x98425088dc8acb))))) (q (q (q (q (w 0xbdc0ce82250992 0x159410a87710716 0x10dc118871105ae 0x1fec04345658396) (w 0x17fc0eb8873054a 0x180c16b87f5035e 0x1dc4387846b08e6 0x23404881e10442)) (q (w 0xb5c36885650112 0xc541e487110652 0x180c21b82310bda 0x21e23981cb08d6) (w 0x1eec305887310c9 0xfa441741e185ae 0x140413585ff03ae 0x2443dc87f5035e))) (q (q (w 0x175c0c481e10112 0x186c31c81a7032e 0x40c08481070926 0x7dc2ba85690c4a) (w 0x17b41e48087088e 0x1c4436883290462 0x228430185a7086e 0x11cc23581f905ae)) (q (w 0x8b406b40878396 0x8dc318868100ce 0x15bc36f82d70436 0x35e0e585e700fa) (w 0x1b3c42a80970965 0x16a41f288f2834f 0x21fc1948221030e 0x223439086d105d2)))) (q (q (q (w 0x124c30d86750aa6 0x15d42b4856f0ae2 0xf340e582d70bce 0x1804145852c83c3) (w 0x154c3fa8879095e 0x1764394847d0d66 0x24426084c70442 0x1f040448093011a)) (q (w 0x1f4388881b032e 0x10a421284370b52 0x1ec04383cd03c2 0x11cc235836105ae) (w 0x69c45f40878396 0x20444b80d7030a 0xf8c2ba84d500e6 0x10dc2f385710aa6))) (q (q (w 0x61a06bc3cd0396 0x7dc43f83290212 0x154c06b848d0da2 0x15a42b884930c36) (w 0xb5c21b85e70aea 0x92a06bc3cd0396 0x61e1308265053a 0x195a0d3c3d90755)) (q (w 0x1e520fbc34b045e 0x4740c3424b880e 0x1f241c68103042a 0x2208ec37b00ae) (w 0x1cbc30542a5806e 0x47c40743e385ee 0x20c042883287cb 0x13c41c0826a8107)))))) (q (q (q (q (q (w 0x19243988439100a 0xcac44e821b0c62 0xe2c3ff44c785ae 0x1a743128731032a) (w 0x15960c2832b0396 0xd9c28280e5057d 0x181c19f880506d2 0x1cc16b88d70d36)) (q (w 0xa4446d42bf8102 0xb5c17b860b034a 0x1c1c40483668a0b 0x1bd43054657848a) (w 0x20842e5867d8dfe 0x1a6e17785c50656 0x123231ec63d0bb1 0xb5c31e84c7898e))) (q (q (w 0x19f231ec32b0396 0x1a6a33ec32b068a 0x1b0e04481cb08d2 0x182c20781d70eb9) (w 0x138c30d854f040a 0x1b4629c852f0c1e 0x6b208ec11d0bf1 0x47408f879308ba)) (q (w 0x3b42c8816b0da2 0x19141e481bb01b2 0x72c17782370bd2 0xf3424785b50166) (w 0x123c2da808505ae 0xb5c00485fb079a 0xc6c30d8814810b 0x8542e085690792)))) (q (q (q (w 0x18c11b804b0ffe 0xb5c2e48009079a 0x17aa08ec32b0396 0x2122c8c3bf0792) (w 0x224050809d023a 0x23c42fd40858d86 0x614282411d8ba6 0x1ca411985bd0a0b)) (q (w 0x182c173824500e6 0x135430d867505ee 0x8842ba85690ade 0xf3411b80630ffe) (w 0x72c195889d0b92 0x474368c08905ae 0x1b0c23d844f010a 0x21604381f90112))) (q (q (w 0x1b4a34dc1cb0d35 0x191402b80c50d32 0x16d41c886998bd2 0x2cc19983350652) (w 0x15c06082e68d87 0x18c42b785e90cea 0x10dc2fc86c30dfe 0x72c16b85fd0fea)) (q (w 0x1fe40a9868a8d87 0x1fd41c086010d2e 0x1cc41ea84f10a7a 0x109421b84390876) (w 0x2274318821b0236 0x19a21c0c2d70656 0x1bfc014856f00ce 0xcac0e582d703fa))))) (q (q (q (q (w 0x894087850887ab 0x1b400e81b105ce 0xc6c02b80c506f6 0xcac16b83810bde) (w 0x1b0c1ea87f50c02 0x2cc0e5819f0d36 0xe0c223401d878a 0x1a7431284f9032a)) (q (w 0xe0e34086308703 0x43c09580570bd2 0x80436781a302ca 0x77c1c084dd099e) (w 0x174c2fe8185086e 0x123221dc1cb05ae 0xc6c02b80c500da 0xf52284c1cb0bde))) (q (q (w 0xd1433e86ff11a6 0x2cc0e5863d0a12 0xf1400e843b0656 0x21404381f908f6) (w 0xabc35588ba803b 0xe3431680210a6e 0x17e41bd822b0d0e 0xf3416b821b0fea)) (q (w 0x1a62010c4690bf6 0x8411b45098166 0xf3424785b50a12 0x11a40e582d70bf6) (w 0x411985c68043 0xbdc30582e7067e 0x15a42b7861b0cea 0x1fd42e483cd0ffe)))) (q (q (q (w 0x22740cf84690166 0x616b80210656 0x1cc3cb876f0b8d 0x15bc359867505ce) (w 0x18c3ff82210ad2 0x43fa85c9079a 0x67c23480b305ae 0x1cca000c0210656)) (q (w 0xabc113802189e2 0x46c21286770702 0x72c16b84f70436 0x1fda113c3cd030a) (w 0x1ac411385e90c8a 0x61404a8097037a 0x2cc2e985fb023a 0x22c418d87d4823b))) (q (q (w 0x15bc33a82e700da 0xb5c2e483cd0ffe 0x408e82278656 0x21400e844f08d2) (w 0x1efc3ad4001810e 0x21604385c4803b 0x1662043c291063d 0xf5433e431f909a)) (q (w 0xc7c04243d58396 0xb5c32340018002 0xbdc26b8066810b 0x198c30d86b305d2) (w 0x8ac39984f109de 0xdec16b821b056e 0x13de01d80c080cf 0x4b409481570245))))))) (q (q (q (q (q (q (w 0x18941e687fe8a13 0x2040398505099e 0x191e19581cb091a 0x42e284770b7d) (w 0x19de1e687c08cd3 0x135414a87fd1071 0x144428383330652 0xca434b4295839a)) (q (w 0x1c840fb867d8666 0x10dc16b83cd06f6 0xa5417441f787b6 0xf3410d82370e42) (w 0xa5621b807d05ae 0x7de21b871303ed 0xba229dc1cf0a75 0x198c27c868f070a))) (q (q (w 0xccc19487bb0d3a 0xb5c1e681f70e42 0x7340e3818500fa 0x7de21b8093117e) (w 0x4c2031c21b00c5 0x1a060d2813182a2 0x181234cc0010b7d 0x16a34dc2b70e32)) (q (w 0x11d42e4405b82fa 0x1634025805a8d87 0x2740dd85b10012 0x1014222405b8142) (w 0x16c2d484370f5a 0xadc15e86250b02 0x145437b80d90556 0x1e9c327806d00fe)))) (q (q (q (w 0x22441084e10c16 0x16e19582d705de 0x171a0d4c46d0351 0xcac16b869b0fea) (w 0x6ee0dd85c08b1b 0x6ec104c209035d 0x101439046cf80da 0xcac16b84370f5a)) (q (w 0xf2418d87e88db7 0x89415586db0bde 0x18e429382f306ce 0xb9c28386630c36) (w 0x11b416b858d0d9e 0xbce334832b0d32 0x1fd42d283db031d 0x16c0d482f30b52))) (q (q (w 0xcac34c846d0d86 0x12ac25d405b8cd2 0x145415e880701ce 0x1e9c32781e503c6) (w 0x18a0c7c55d0c16 0x18a2179c32b05ae 0x1b6c1b344ab879a 0x141c33186390a4e)) (q (w 0x163619582d705ce 0x1b403f86850375 0x6a42e582f30b1a 0x6a6334869908da) (w 0xd1419582d7031d 0x20220c7c185037a 0x39c26f880107b6 0xd1419582d7057a))))) (q (q (q (q (w 0x11f427684a90956 0x2040c78097100a 0xd142c681bd00e6 0x16a40c2813b086e) (w 0x16c2e481a90b36 0x11b433480010656 0xa6a000c69908ea 0x216c1158605084a)) (q (w 0x39e1a2858c80b7 0x38607082bd06d9 0x1f42e480e70b95 0x11b423a8001031f) (w 0x133a000c6690d32 0x72c16b81a30702 0x6a60ef8185086e 0x10dc0e582d70705))) (q (q (w 0xa6e21f838c8377 0xdec10d84d91116 0xb5c40f85150c1e 0x1bfc31d87e085e7) (w 0x1ca427386568703 0xafc282809708fa 0x133c28a85270a7a 0x1cc16b8565113a)) (q (w 0x72c195848d0102 0xe0e43a8366857f 0x11141b383d90f6d 0x12ae21b83450f5a) (w 0x8c20d4c0930351 0x16fc03e84370396 0x23242e585990b82 0x16f226cc5190002)))) (q (q (q (w 0x86c3f345058352 0x18a618a87ca8b1b 0x1f34305808705cd 0x1304264861b0d56) (w 0x1f416b858c810f 0x14642cc458d830a 0x195e17985c68c9f 0x218c334c53d0d15)) (q (w 0x2240d885c7021e 0x195e2e081cb0cae 0x446483ef0b7e 0x16f2342c64f09b2) (w 0xcf4433458d8b1a 0x170426086290c36 0x72c2c685bd0c2e 0x432786850b7e))) (q (q (w 0x18ac39a86168b1b 0x23241f786568c53 0x18a42de46858002 0x193c2df81cb0d0a) (w 0x13662c680d909b2 0xdec20d83cb0f81 0x16a421b81e08b1b 0x18a61b0807b0b4e)) (q (w 0x16fa342c3bf0869 0x34a314c4d90c52 0x1ac406180c9013a 0x1ea403f806d06c2) (w 0x34e03685990632 0x1e742ff837b0af1 0x198c35585350ae6 0xb5c10d82e90a1a)))))) (q (q (q (q (q (w 0xc6421a83bf0d33 0x31c09281b08d63 0x3c436b86c1024b 0x1ac4262848f0b62) (w 0x232416b8319086a 0x14d42b988aa891f 0x141c28686ab085a 0x86c17480b10f82)) (q (w 0x169c2cf8063079a 0x232416b80d3091e 0x19da058c0010396 0xefc2c885ff0436) (w 0xdec3c0857881a7 0xf3421a83bf0bc2 0x178c2ed87030632 0x232431480b10b3a))) (q (q (w 0x2c626c800105ae 0x1ec2d380d70b51 0xbcc04488ca80f7 0x1fc03685ff0b72) (w 0xec27988b4891f 0x8dc04480c50186 0xc640e5821b091e 0x23c2247c07f00da)) (q (w 0x17b42d888cb0112 0x1b41b0848f0b9e 0x1a64330448f80fe 0x232421a83bf091e) (w 0x166422780010632 0x13dc343407b80f6 0xdec044848f8f82 0x1c0c1e6822b05e6)))) (q (q (q (w 0x176c21a83bf0bc2 0x16742f188c90632 0x416b80b100f6 0x8c203dc4d906c2) (w 0x72c03e8603086e 0x78421287c08163 0x2c416b83cd0436 0x2c603e80b306c2)) (q (w 0xd643f880330cd9 0x1a940818657077e 0xbbc10d87e7085a 0x4464807d05ae) (w 0x1ec26c80b10396 0xce00088c90b82 0x47c1f2874f11c5 0xdec2f080b1877e))) (q (q (w 0x178c38183cd0f82 0xb5c17788c90066 0x1ec03e84d90002 0x78604985bc8067) (w 0x172406b83cd1036 0x21a06bc0b306c2 0x16fa043c09305ae 0xcc26c807b01ae)) (q (w 0xccc19483908067 0x10dc1ea86310bf2 0x23a203dc1cb05ae 0x1ec2fe86010656) (w 0x183c14d819080f7 0x171c474837b0af2 0x93410d80b100f6 0xf140cf82d705de))))) (q (q (q (q (w 0x23ac2cc407b8002 0x1ec118c5c101af 0xcac031407b8002 0xd662fc85ff0537) (w 0x67c2e280670b91 0x2c42e082d706b2 0x406b807b05de 0x14b410c88c280cf)) (q (w 0x14d403dc343067e 0xdec11580850d66 0x1784283850d05e6 0xcac2ed80b10e36) (w 0x19c2ce85df11d6 0x67c01982d705de 0x21342e240678002 0xcc03385bf01af))) (q (q (w 0x644359832280cf 0x187427884ef04ce 0x304291803b04a2 0x6ec04b87e7100a) (w 0x8ac0c2837b0112 0x174c2fc821b05e6 0x72c16b85a30bd2 0xcac0e584c68183)) (q (w 0x17541e2841a8323 0x13c429e81910bae 0x18c08d87310796 0x72c00082d70436) (w 0x1b4411341bb8656 0x173c2cf82bf0806 0x30606081bb044f 0x113446b880b0ad1)))) (q (q (q (w 0x145429e80730102 0xdec44e848d079a 0xcac0c282bf0aca 0x23ac2d1859b0b4a) (w 0x416b80c1049a 0x22408e40c18396 0x113c1f785fb046e 0x72c2d185e90876)) (q (w 0xfbc2eb411d877e 0xb5c031863d0322 0x47608e82270656 0x1ca427682450705) (w 0x2043238097090e 0x123428a852700e6 0xcac15f8565113a 0x93447585a30b36))) (q (q (w 0xb5c0608395023a 0x185a060c1cb0002 0x21342e981a9010e 0xcc0e580c100fa) (w 0x11fc12240c180ce 0x21410c8767012a 0x192410d837b05e6 0xcac38d850d0a6a)) (q (w 0x18c2f1411d85ae 0xf643d685e507de 0x4742f083bf0f6a 0xb5c38d85070c72) (w 0x177c19580670b9a 0x167447585db0066 0x4c2031c0c10002 0x20e4098c1a5039a)))))))) (q (q (q (q (q (q (q (w 0x1aac1a284d50e72 0x24c17384e10a22 0x614195806300fa 0x19c06085cd0bbe) (w 0x1f12019c03305ae 0x70410d83cd00fe 0x19442f585ff0b6e 0x3f44648519119a)) (q (w 0x492031c5f90b4a 0x19e3ed831901fa 0x169c060c3c511d1 0x228c2cb83350f3e) (w 0x86c1bd8067119a 0x16d2092c2f30112 0x17ea0c8c499110e 0x1fc19a879f0182))) (q (q (w 0x86c09285a30322 0xcf444040c186f6 0xcd429584e10bde 0x3242d881c100da) (w 0x1b0402586d70ca2 0x167c07e80670112 0xb5c322865b0bd2 0x304058806280cf)) (q (w 0xb5c1778067049a 0xcd40e7883680c7 0xefc3ed859880cf 0x4960b082848183) (w 0x84410981d30a16 0x1fc44885b50323 0x7e435781908353 0x64403385b48323)))) (q (q (q (w 0x223a033c17f0352 0x7e435781918a16 0x73c363879e8353 0x16d40ddc07f066a) (w 0xfec2fd83cd0352 0x174c46a85fd07de 0x86c03180c10b46 0x164421a40c18b8e)) (q (w 0x1cea060c0c10c8a 0x1f64063806d0076 0xb5c2cc831901fa 0xbcc044822b0436) (w 0x86c24741a98182 0x23a421f806683a7 0x74c1e685fb078a 0x6a42d185d3030a))) (q (q (w 0x86c11582f30112 0x3041bd806305ae 0x1914000866080c7 0x18e019800100c6) (w 0x19e1e283bf0bfd 0x3062ea83ef0bb1 0x6a6077850b0425 0x1d040e9c3cb1055)) (q (w 0x73c41a87a10433 0xfcc0d485bb00fe 0x12ac2e387b507de 0x1444249821b02fe) (w 0x15cc286853509ea 0x18e433185270d56 0x19c195871b0a0e 0x642113c2d70536))))) (q (q (q (q (w 0x89c2e4419181de 0x18c14d80330002 0x1ec042422785ae 0xdec08e822b05e6) (w 0x143429a85070d66 0x1ee19582d70e36 0x1ec03382270fdd 0xb5c177824d0536)) (q (w 0x18e03183610002 0x1702033c1cf0921 0x5bc108407b91d6 0x1afa08ec19103e2) (w 0x646210828504b6 0x142c04488a309c1 0x220403581af067a 0x8c2035c2ef03de))) (q (q (w 0xff2031c00100c6 0x1d1c44087490232 0x146c41a821883df 0x14442498335039e) (w 0xba4286853509ea 0x23342db42198436 0x4cc09242278162 0x49607b856b0422)) (q (w 0x894118c8770349 0x16dc45281850126 0x144426a80b30b5a 0x89c11bc5070c36) (w 0x86c17484370432 0xc740bf807d05ae 0x93417783c5086a 0x1f0c44042198166)))) (q (q (q (w 0x2c430082459166 0x141c30d81f9033e 0x1f416b821b05d2 0x8da128c24d05de) (w 0x9440608617039e 0xba428884930432 0xf1403e82d70436 0x10d418e81250b1a)) (q (w 0x2cc17783c502fe 0x13d428386b3049a 0xb5c10d82e90a1a 0xa54300421980fa) (w 0x16dc2ea88a70126 0xf34212851b044e 0xbbc2fc85ff01a6 0x864126807d05ae))) (q (q (w 0xefc000803300c6 0xdec06e87c081a7 0x37603e82d70436 0x7bc113853b0c01) (w 0x10d418e82d70162 0x16f2113c0b305de 0x74410781d71072 0x1f9400b810c83a3)) (q (w 0x15ac108813302ba 0x74607b81d10d1a 0xb5c0e8853b046d 0x185a0e8c51109aa) (w 0x61404988390262 0x4c6288849309aa 0x9a41c684250a35 0x14d409885d90e0a)))))) (q (q (q (q (q (w 0x1f416b82e90a1a 0xc7411381d1046f 0x86406e80d3086a 0xbbc126821b05d2) (w 0xcc0fc800105ae 0x34e031807d0166 0x108c3ac82c30801 0x146c1e580dd883a)) (q (w 0x17ba0e8c44f086e 0x173c05881d1048a 0x141c249861b0c2e 0x16c437681cf0a22) (w 0xb5c17785e9024a 0x4961e2817f03f2 0x47c33682570255 0x86646485c483a3))) (q (q (w 0x492113c0d90425 0x18c01980010432 0x7bc2f7412581a6 0x86646685b10a76) (w 0x862122c1f70bd9 0x2c616b82ef0162 0x4c445386ed0b61 0x2c42e782450bde)) (q (w 0x7e400082d70bd2 0x49406980630066 0x16d443d88868163 0x7ba10cc2d70a76) (w 0x8642fe81ef9046 0x7de0fb85fa8433 0x156406c849b0c55 0x7041c28441111e)))) (q (q (q (w 0x8dc30b868f05ce 0x7dc04385fd0262 0x232410c85d3030a 0xb5c06981250162) (w 0x1f401981f90002 0x1e0c093408780c6 0x9b4160810f0846 0x1804200837b073a)) (q (w 0x1d641ec817f00d6 0x141c35980b303a2 0x64416b807d05ce 0x51c211406b82fe) (w 0x5c095810d04b6 0xdec1ce810f024e 0x6441ec806b0182 0x12ac21a8131063a))) (q (q (w 0x417783c502fe 0xd84059803303f2 0x149c28386390d66 0xb9c35585730cc6) (w 0x18c03e80870656 0x113c0c7406b85ae 0x7bc09885bc8163 0xb9c03580b1031e)) (q (w 0x18c03e80870656 0xcc0fc800105ae 0xce32785c48003 0x18e2e988c90b9d) (w 0x69a035c0ef0239 0xaac1274087844a 0x44c11987448163 0x34e0ec88828183))))) (q (q (q (q (w 0x4b2089c2c704e5 0xe8c086411d80aa 0x4c618c8376824b 0x171202dc3db00b5) (w 0x1f6c2e2418f8a32 0x30604b80c08323 0x1d120d3c6ab0df9 0xea41d3810f044a)) (q (w 0x7de293836683df 0x230210cc73f0419 0x55c20e42378232 0x43c043415782be) (w 0x91635b87c8810f 0x65a128c3dd10a5 0x99e0c281df0c96 0x1ae20fdc3b103f5))) (q (q (w 0xf040e8426988de 0x17e04b805e83a3 0x216a14ac07f0f3d 0xed402d429b876a) (w 0x9161d8824480b7 0x207215fc46f11dd 0xf0c33342c18766 0xf841ed8824858f)) (q (w 0xbce03f85b085d3 0x5a60b481670979 0xc8e30d85510dd1 0x6b21acc8bd05e9) (w 0x14020f9c11f03e6 0xdde43f819d0212 0x19b21c1c0f30a85 0xde1df83e5006e)))) (q (q (q (w 0x49c00b81470219 0x5660ac81348723 0xeaa1d1c2470755 0x11440eb83d90366) (w 0xd1419184270c1a 0x4d20d9c6390c36 0xb341324323828a 0xfe404380ac859b)) (q (w 0x24c30d8639108e 0x11c42d74087868a 0xeec08f81b2815b 0xb7616e88488367) (w 0x24c05c87350f9d 0x50e0a188388173 0x16e14d842700b5 0x190a14dc2dd10e1))) (q (q (w 0xfaa1d5c3dd045e 0x8421ddc45102aa 0x25443643c181b2 0x12d40a983ec812b) (w 0x8c20a9c2c10d16 0x9aa118c22505e2 0x70c0ca427584ea 0x12cc25781090906)) (q (w 0x68c04b81c9022e 0x135424986ef0132 0x86c3bf4099830a 0x142c1064117876e) (w 0xbc618983088583 0xe9a14ac21b0529 0x5fc16043d5877a 0x92c22942c18232))))))) (q (q (q (q (q (q (w 0x130424986390aea 0x10dc0c2819704ce 0x16614080588497 0x91a133c3c50f5d) (w 0x6c41f882ff0cb2 0x72123c3a9075a 0x112a00ec1e50222 0x1fc19a81970caa)) (q (w 0x1aac42e4281839e 0x1a7c37643e185ae 0x1f7412443e580fe 0xfb6307876887d7) (w 0x1aea1f8c21b0ed1 0x19c21fcc0c3005e 0xed442040ab8156 0xfc40ea860487f7))) (q (q (w 0x941cf41d585ae 0x77c21b882887fb 0x4e00981b08837 0x83a216c3190e01) (w 0x1fc2107c0f70a16 0xc34468443b877e 0x50e0c281428883 0x1ab2225c3350d95)) (q (w 0xd741ad4471878a 0x9e613e827886b7 0x93a13ec64d0699 0x20404d42298452) (w 0x21ba04dc18500e6 0x11d4163434d80e6 0x20fc0d582fa858f 0x7da0d5c63907b6)))) (q (q (q (w 0xbee15b832b022e 0x8d61ce82350735 0x1f321aec4771191 0xe84207439b8e86) (w 0xf341d883db086e 0xb8e171844c873b 0x37e0b580df040d 0x11221d0c30d0605)) (q (w 0x6143c2447f8652 0xe9c0af83fe891f 0xd5c1d04491875a 0xadc08b80208957) (w 0xe4c0c9872a8043 0x198c307862510ba 0xd4c3ee41178436 0x131e21382f68727))) (q (q (w 0xb5c17286eb07f5 0x109c21286a287f7 0x11f226cc445084b 0xe6c30b44ed80de) (w 0x8ec00c439b85ae 0x189444c44f3877a 0x73c1f244f78d3a 0x183c32f82e487cb)) (q (w 0xcbc1b645238cc6 0x4fc0a3881886db 0x1cd405e452d8266 0x179a29dc0930dce) (w 0x15c40ca85658852 0x1f2429c85350926 0xa9c181456b879a 0x90c26142a7874e))))) (q (q (q (q (w 0x130e148883a874f 0x12fc048803d02d9 0x53425d8483090a 0xdc201ec2070406) (w 0x66a048c2c308e6 0x14d424985710aca 0x5361e687c90a72 0x14220b6c17f024d)) (q (w 0x1dea01ac129006a 0xa7c2794203868a 0xb0e1ea849104da 0x186c422871705f1) (w 0x1d4c14642f98126 0x2364223428d873a 0x84c10881c103ae 0x10dc1e6828d02ca))) (q (q (w 0x1760b1805c851b 0x58e2b7853307e1 0x1d8225dc4250c65 0x58409a44bf83f6) (w 0xd0421e832c826b 0x10f627384e9096a 0x1e32079c0f30305 0xd5c1818239047a)) (q (w 0x4d20c1c30b08d6 0x6e421184210296 0x14d4081880c826b 0xc2e1a284e08473) (w 0xf34270c3b10ed1 0xcac16b866489cf 0xcac313836689d3 0x3bc2af81a889e7)))) (q (q (q (w 0x157e187865a8a73 0x23022aac4750aa9 0x10f411a45798266 0x16363598639087b) (w 0x1362208c4750821 0x24c2ae416382c6 0xc5442144d9868a 0xc34342455d88ee)) (q (w 0xaa402e459188ee 0x10401f872880bb 0x175e18887aa8553 0x7ca306c29d0c31) (w 0x135c3c7413f827e 0xeee1dd845483e7 0xd1e1a382ad06cd 0x153a051c0a30d29))) (q (q (w 0xecc27283cd07da 0x1156349840c87db 0x139630786250e55 0x21720b0c16107fd) (w 0x198c10d83cd0912 0x9fc25c44898c1e 0x111c224834b03b6 0x15d40d0867308a6)) (q (w 0x10dc26084930c72 0x9fe03c84ec8343 0x5060dc814102b1 0x1f5c18482590f45) (w 0xc022852082b3 0xefc18d8313101e 0x9660de85b0808b 0x16e42fa82d707c9)))))) (q (q (q (q (q (w 0x36e03a80da88a7 0x13b60d188b70349 0xbc202cc13d00b1 0x11b4440413d814a) (w 0xa9e12182a685e3 0x6fa09ac1410269 0x4cc11b41418142 0x8de10d8522837f)) (q (w 0x98a03bc0770895 0xeea131c057062e 0xa4c2a5826b0692 0x2f404780708527) (w 0x1c442f4317817e 0xc5c020803f090e 0xc5e21b875680e3 0x22121ddc1cf0c81))) (q (q (w 0x1f3441c82f50522 0xa46049861f0c36 0x24c3e684c305e9 0x4760be811c85eb) (w 0x6140d18753032d 0xb5c329881e8347 0xfae1f583028897 0x142261c3b70001)) (q (w 0x744123405181f6 0x5f410540fb823e 0x5c296810c8417 0x5b60bf874702da) (w 0xcfc135856d06d9 0x172193c3270686 0xb60308065005a 0x31c02680690549)))) (q (q (q (w 0x9dc427869680bb 0x1961a2851280c3 0x8419e82250605 0x9ec222402185f6) (w 0x1af2063c32f06ce 0x48a13bc695009a 0xc6093812d0062 0x9ee2fb88210d4d)) (q (w 0x1c84331840503ed 0x4020fbc32b05ce 0xbee10682a58a16 0xb1e2e482c70b81) (w 0xb9a0d1c0930345 0x574191436d8656 0x4d412d83c708e2 0x196c10882130372))) (q (q (w 0x4d61e1847502fe 0x75c0f086230e7d 0x734185868082bb 0x6143e780931072) (w 0x144424984d50656 0x17220dcc07d0c6e 0x1cd406d4135826a 0x4d42e040db8776)) (q (w 0x17c40f08076826b 0x1f3c2e8407781b2 0xcc42ba82030926 0x1d40e780770d92) (w 0x6e443d407781b2 0x1f4274432383f2 0x170c1918063068a 0x13a2031c0d900ee))))) (q (q (w 0x1f443d8077868a 0x75c13d432381b2 0x17c42d9832b0582 0x157c1ae80d90646) (w 0x11d41e1816d089e 0x108c462841c82db 0x105435f83d684f7 0x402160c2c504b6)) (q (w 0x9b41eb852d023a 0x9ec16084210802 0x196c1ae816d019a 0x5fc0df844f08ea) (w 0xd7403181d10786 0x11d432d855f02fe 0xc7 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,852055),(3,10470203527),(9,1040440927611699297),(10,972865490711134341),(11,127555161342085),(12,8560262142083645120710),(14,38387896273771601955577903),(16,972895724596109385),(22,8818480512723420586124),(23,972865490711117959),(24,8560325178182897877156),(25,16174022680),(26,70126184012818127753871496),(27,1040449175090028695),(30,3568500366626807825299474953578387378423349252),(34,127008156991641),(38,7969898751339095335045),(40,1013428673683030161),(41,140753059455129),(44,1207024624592855044),(45,4685981958111276752969),(46,65289410746611903988179080),(47,31435871731117794429165575),(48,940867073842742462559977586732),(49,596747854579157303180707561497),(50,4685909891719199383577),(51,187473981046813),(52,972865490711109768),(53,1153061705292685465),(56,15090697700325942624281),(59,572010484828733460),(61,17181122632),(65,7969714102104837243029),(66,463922444840394825),(67,1022608598670229528097451335705),(72,8892344075504718643407),(74,1787976884513071108),(76,130869983500923550780809262),(77,93694924139367854160125958),(81,968384431541919879),(83,999917878961954963),(84,8191327264457543311495),(85,571993588077110152264798060678),(86,1013415480079679516),(87,117659959230615),(88,12102005421855090458692),(92,3210003715041821663252),(96,3800421137435417001991),(99,14021110830164813267021),(105,1819489987813892140),(106,127006949040254),(107,15032918041),(109,225195925964988424),(110,5192925804921273141655916256878768),(111,11806425149670160539665),(112,12987016787981905371153),(115,572019281593294868),(121,9445818439364976550033),(125,8892375605649710964912),(137,1085491219885859022),(138,1324087980348203017),(139,1878060425221390409),(141,486439342794416188),(142,1044945627421900945),(144,127558852731015),(146,963864889331482775),(152,9445746397715199426713),(154,106113610416200),(156,1387168612640768045),(157,572010484829069367),(158,118210789040281),(159,1148544910854856869),(160,7969961814378463568007),(161,3210012724991398977556),(166,508963386768523284),(167,115464222261428487545389103),(169,7261414632850921311462992053370953),(171,9445818463007429484711),(172,8597218685024631701641),(173,1144046262788145329),(174,58337718272366421981003801),(176,1144046262788145343),(177,486445941273624649),(180,1842034374364053553),(184,16174760113),(185,9445602263833748177041),(186,1153061707239252167),(188,3394507171931082637332),(193,1148549861476065481),(195,574473699433001609407595872390),(197,1860040527677186103),(198,1396163716931960851),(199,16174489696),(200,127556302086240),(208,93394205533668618101293100),(209,6288309625574591244845477653585940),(211,235851754389533),(212,9445602257236074406041),(213,8377088302537625830236600247443526),(217,124830483246286118052438103),(218,169328146284549),(220,436896996906164249),(221,508966138500644893),(222,409629),(223,127555631186095),(226,208914457567291),(228,169329153163309),(232,1040450824424579248),(233,9445818460804647592017),(234,3984965150913667457097),(237,1819524072808636460),(240,100061396803607),(243,208913383784507),(245,140200686117036),(246,106115691372716),(247,589329584920166279649178304534),(249,886458763716739102561779728391),(250,208915397050397),(251,36876406962359739448180756),(253,1616862092798517313),(254,572010484829044801),(257,4685909894469454888992),(260,1157531219388539030),(261,869299194304897169),(263,9445746381771072979101),(268,9445602263833278136374),(275,1153027620096835617),(276,99135754595081671299113028),(280,767592950577297070781524009010),(282,7261909808262209505806627541467208),(283,1878058225392754724),(284,1914120558321877065),(287,4685968444013859799072),(290,4169459615997909925924),(291,72846340961482433365467302),(293,38387564029693199322112020),(296,34156250045217882449068076),(300,109961632350258),(302,8560262138227098968133),(305,8560302674480090103961),(307,17114734808),(308,1148550409084133536),(309,224306412503116),(314,224314130120782),(315,7969961824274068250777),(316,12101532537847171063878),(317,5192925804921273141655914646208686),(318,3542202753600629358668),(319,216055712751622),(320,67077457461277),(321,8560262140434176327816),(322,9445818464106941120684),(325,13577312604388730724423),(326,9445602248436826906727),(327,13208337187768711651407),(328,8376872877999723722237931883429913),(329,1010274529158620955365293539404),(330,508963939074777117),(332,12282150975),(333,123625283051928447866822660),(338,67706967192907683560882320),(339,1044962121640239311),(340,1787969185918369801),(349,111225344864159680946511889),(351,77077913376017366998450333),(352,9445818463556178944201),(353,76775645027646454818742470),(355,106113140654152),(357,77380144799411771899830473),(358,70125999545369695016329352),(366,1540282755446136851),(369,1711427236659691541),(372,314470926228392185669124931588),(376,140202632290487),(377,109961632350229),(378,56826565848440230270574403359164538886),(380,124830151204843860328374297),(381,5192851514010108830776721180655760),(382,9445881502955711504567),(386,1153061708514181295),(389,4685909894469454577684),(395,208915733028956),(399,10201342017),(400,186923352809492),(403,15054128493344745775136),(406,14093884496544566927454),(411,123709890871453),(413,186922479886356),(416,1783495277937418316),(419,12987079838376689000521),(422,26642391046),(423,106115691372721),(424,38387564205356125449076774),(428,6936816843473419098913175859511300),(429,140202699579596),(430,15101141185),(434,572010483352526886),(437,25502253115),(438,186923486953492),(442,9445746363622755115089),(443,11363487116369298882566),(448,38386973855493774786396215),(449,9445602261084499320977),(456,130307698589862),(457,1013430327178879111),(461,391851654515187737),(462,572019281995726896),(464,123709958054086),(465,589329584920738304981307015302),(467,1040455223477985487),(469,13208377720715449393231),(477,169328146358297),(480,1153027620231053345),(488,208915397484589),(490,130857387499718),(495,108203030288100962167349295),(496,235851083227156),(497,846789071576698202802960826390),(498,5503336477),(501,8486502191785355886792),(502,4169428071556716175377),(503,17114734823),(504,1603340847951962185),(508,7969961801733610045572),(509,34155954847771458196283460),(510,108202698242201282962071559),(520,16175005889),(521,111225344855152483302244369),(525,4685981937218273861680),(530,554002134774546505),(534,132506655137945),(536,1927607717301207090),(537,15348159487672958091272),(541,127005875273864),(542,34897343597548064126255090714082087544032741392456),(544,16175079639),(549,3800421132488486862868),(553,1080981568782991410),(554,13245271212161739063376),(556,12581147876616525348872),(559,9482774990553374711958),(560,93702598165050352799694854),(561,99135754568056224505602065),(563,1148548761762848940),(568,132504104501384),(574,216055242866692),(575,208915397304380),(576,4169432588901849530433),(577,216057927548972),(578,222652312633348),(579,224851335888900),(580,1878063174000386068),(581,229254348898324),(582,6174507028),(583,292768064330792982),(584,9372026980913873797318),(585,3547445),(586,3800443658183540654100),(588,869283249036984348),(591,19647258394216945212899336),(592,3514649),(593,3547417),(595,3514653),(597,140202833797318),(598,3350817),(600,3252519),(601,3763342978061292322820),(602,216060075294796),(603,217707194990636),(604,222657145061452),(605,486445940535345225),(606,224854020571180),(607,572019281995808833),(609,7584014409),(610,131954817998920),(611,1540298698364862486),(613,1013430327178879174),(614,118209782145156),(616,3137847),(618,3547447),(619,13208337187768711176199),(620,4685909891718998056985),(623,38386973855493775927328800),(624,1603343596999467076),(625,3547457),(626,1878060425221275708),(627,195720653889604),(629,3318087),(630,93702598165046504173256710),(633,549492487162036284),(634,3481929),(635,229254348898340),(636,1878068121400131634),(637,217709342736460),(638,1896082519909613618),(639,1945622115810689074),(640,93089501926805065055649796),(641,119687788577355255106830352),(642,819724957008797721),(644,8560325178182092259462),(645,106115557081245),(647,16175079625),(651,572013234279342150),(652,16175079577),(653,67077457723421),(655,4649011904371877331020),(660,572019281995726886),(661,572002236679561236),(664,1878063174000541764),(665,3449189),(666,3481957),(668,9445881489758954430617),(669,26296350433624802558418952),(671,3449191),(672,1153045212618481821),(673,9445602261084499345565),(675,127555161096231),(676,119998505593084561550655492),(680,127558852329543),(681,3481969),(682,132506655064257),(684,1860053722890649650),(685,139651399532613),(686,127008694149313),(687,17181630665),(688,2398346973050896154656),(689,3394507171931082620936),(690,208914793070643),(691,1787959290313760772),(693,62129319673892),(694,1837530776884428881),(699,3137877),(700,127555161415846),(710,4605276765716546278507565233328279688766390344),(712,127008694264001),(747,999917328266616985),(755,208915397484604),(770,12618036868861838114889),(771,12618036870511105556559),(772,3837364157481820127252),(773,188022797295638),(774,1148536666665394383),(775,3416421),(776,34156213174255431224787012),(777,28412966809682178847457288),(778,169328817692697),(779,169328817659929),(780,1148536666665377990),(781,3383639),(783,3383607),(784,2287643980713353723924),(786,3416445),(789,1261055728110796825),(790,32644834493759068150743108),(791,26297162157915840696205332),(794,170428463505430),(795,186923486994452),(796,3383679),(797,3137917),(799,36876406957862187805933648),(801,1612349146718330950),(810,3121461),(813,17181638857),(814,1153040264077049910),(817,3416405),(820,1873554075674026022),(821,1144046262788087982),(822,127558852591799),(823,3514721),(826,3449173),(828,28412966863738020437475350),(829,140200686051478),(830,418877650191630380),(831,14093884496543291547703),(833,38387564200831634563891248),(834,17181761752),(835,32644834493755219658702856),(836,26296534932603932728623129),(839,169328481959961),(840,314473646385435442613838397520),(842,968384431541919894),(843,3320765255823988736044),(845,279805582297442758076450619465),(846,3416373),(848,572019281995628582),(852,3579082725450399875092),(853,3514709),(857,3383655),(858,186921540542484),(862,118207768879236),(866,127552476028965),(867,3984942626866471600148),(868,208915732897821),(870,38386789266441003673731110),(873,86321931657350),(874,38385793119740276106379296),(875,972865490979594373),(876,33854018585810625662386222),(878,1724930340168548422),(880,210021687746687),(881,38387896201690914952200230),(882,3320765254175459262470),(883,169328817659940),(887,170428463505446),(888,38387896215219308503482400),(889,1724931989905834064),(891,3514711),(892,2810167),(893,1396185707835744294),(894,186923486953501),(895,208915732856892),(896,132506655138008),(897,109964048244800),(899,188022797295686),(900,2398355985747843219481),(901,4685909894469454970900),(902,53332622442525),(904,6174547993),(906,3468379737511575207961),(909,186923151409225),(910,3121493),(911,209463139663892),(913,109963377156150),(914,2140029502323630850052),(915,226506643832852),(916,218254266122244),(918,17248952384),(920,229254684508220),(923,314473646385412919117069566022),(926,1720444882952634419),(927,106115690905654),(930,26297162157928486757777430),(933,6937351691901245574964989965533191),(934,1540300898059345990),(935,127558852092039),(936,99136086640974748669124625),(938,108202919607636519171989542),(939,208915397484636),(943,1148536666665377993),(944,1612358493171146822),(945,106113677893648),(946,208915733028924),(949,9445881489759759950000),(950,1071984270166909129),(953,11437445232199360462895),(954,972895730502393991),(955,22817759305),(956,1148550411030372524),(958,1657386792259289136),(963,8560262138234951237764),(964,4868352776762445137906007257776264),(965,31133234447839567253020692),(966,9445881515601102094542),(968,51509674068472335329081600336944316420),(969,140203706351847),(970,208915397443649),(972,572019281995743292),(973,1035950524204638342),(978,1950149352387657748),(979,29319919527919614859411478),(981,999917878961954969),(982,1720444884026662999),(984,8486475169636828758163),(985,13208377720165357969481),(986,130857454854241),(990,140202632290494),(995,186923151335444),(996,1603343596999467044),(999,169328817659924),(1000,10330613566177009647636),(1001,169328817618973),(1005,127558449897625),(1007,169329153204249),(1009,1878068121400131639),(1013,1396185707835744278),(1014,11437553330685716389913),(1017,15385134050509878239253),(1018,15503646870),(1021,1837528577726980174),(1022,38386715538020300621275180),(1023,208914457788481),(1024,572017632325910560),(1025,83569393803297),(1030,1603338648525807652),(1032,238048294354980),(1033,140753059455191),(1035,6510092308),(1036,633902075796053850299794063534),(1039,12618036865013211799574),(1040,139652338819167),(1042,30830486416546749686530052),(1046,110512731095193),(1048,972865490711134343),(1052,1396163717401862169),(1054,118209782268057),(1055,1720444884228038718),(1061,7969961814378463568008),(1062,6510092313),(1063,25502253147),(1064,1035941177416278183),(1066,572019281995767863),(1067,1720480069539733607),(1068,12987079838376689066064),(1070,186922480246804),(1072,14093884496543895789647),(1073,229253073829913),(1076,1720444884228038750),(1077,3763397025106856566790),(1081,1012738319093439253095324467204),(1084,26575872078),(1085,106113677393948),(1086,14093884496544365289527),(1087,169329153122324),(1088,1153061707239137463),(1092,1612380483202383975),(1093,463921344993107990),(1095,1153061705292939424),(1097,8486322024707295223945),(1098,1783478785128718405),(1101,123155503644693),(1103,1603338648861311012),(1105,10470227989),(1107,140202833617053),(1108,1013398437112578076),(1110,628938829367544149517739737142),(1116,71632692176327010542977032),(1123,1153027619761135769),(1124,17181712585),(1126,123708011634845),(1127,132506722246872),(1128,16175079640),(1135,1030089729150913121982588534788),(1136,1157551556527964224),(1138,7969714099904673005700),(1139,3763342978061292347396),(1141,17181515929),(1142,671088027699437590)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2349990,get4 s2349990 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2349990 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc023810d08e1 0x4d416380628203 0x52c10c40638b82 0x1084200826d07ae) (w 0x6fc07d827b0582 0x1444251862b0bb2 0x17dc2fe807d0c6e 0xf0c32d817f06ba)) (q (w 0x1daa086c4750abe 0x1540238123054a 0xa1c12f404786ba 0x1de41eb81010f36) (w 0x57c0238471028e 0x5fc16083910842 0x11d432d855f0786 0x7ac17d404787de))) (q (q (w 0x5742e14101859e 0x4040a2876b041a 0x107412d83f708e2 0x18c08680470846) (w 0xd740bf855f0cb6 0x36416385c10786 0x1c92023c475026a 0x7340e381550052)) (q (w 0x1e9c03980810de2 0x137c21b82031002 0xcac16b834500ee 0xb1c023859880c7) (w 0xb6c27c40478b92 0x29434a40778f22 0x4361a982ca8203 0x48e23a846d07fd)))) (q (q (q (w 0x18da09ac1c30c29 0x18e43d6414580fa 0x57638685ba82ab 0x1e520b6c4290f29) (w 0x4fc21d41bf8caa 0x744151825702b6 0x47c1df866d0752 0x196c22e8160827f)) (q (w 0x19b41d4813f0546 0x4fe08f83bf035a 0x58417f845d0869 0xea43fa82a3006e) (w 0x47c1df81ad0cda 0x176c26185dc82c3 0x4fc0b041c38bc6 0xedc25d413f8b7a))) (q (q (w 0x90c30c4161879a 0x80e164837883a3 0x65a10cc4f10ea1 0x8f4161416d82da) (w 0x116c121c3bd061e 0x8f43da8303086a 0xba212dc3bd061e 0x1d343d6860b0052)) (q (w 0x1240044029868a 0x30c064802f013a 0x141c0fb81548093 0xd1416b814500fa) (w 0x204c057409d886e 0x171409f83b908e6 0x2be2e2813f085a 0x1c04287830d006d))))) (q (q (q (q (w 0x1fd42e2813f015e 0x49421d40378b7a 0x1fd411e825702ee 0x1141d680fb048e) (w 0xee42de811f086a 0x15dc3d64045827e 0x1f42f285dd0c6e 0x1cb402240af909a)) (q (w 0x4c09e40fb827e 0x170c2de8037014a 0x3ec18f80368027 0xcac37f40138026) (w 0x4fc2de81b30ad2 0xdc00980fb0396 0x11409f84690b96 0xde42681b88027))) (q (q (w 0x186c250874b05e9 0x132419983290c3e 0x1f430b87110982 0x1160e582d70126) (w 0xee409983f30509 0x47e01282f481f7 0x4dc25e83270079 0x19bc26d8195040e)) (q (w 0x134c30f869d0942 0x1e403780e3099e 0x1fec224403d8396 0x186c26384bd0f2a) (w 0x126c09b83430c4a 0x14ec24f8613093a 0x12cc011802b017a 0x7740ec803d034a)))) (q (q (q (w 0x38c04981cb0d12 0xe5403c806f030a 0x1f3a01ec5bf0026 0x127434e80bd8396) (w 0x4c049803d0fa2 0x7e40dc403d8b7e 0x4960a888e681c7 0x38e00980e30079)) (q (w 0x23ac035816104b1 0x11b416b832b0b32 0xfbc2e48013030a 0xe1c40885108267) (w 0x72c08d80010e36 0x23ac1f785e30bda 0x4c0c2832b05ae 0x172209fc1330b32))) (q (q (w 0xa209fc13f08d2 0x19d416e82e50022 0x15a42b7861b0c72 0xea41ec887c8023) (w 0x1b342b4810f0c72 0x1212014c4370dfe 0x7240698097001e 0x6940c68195032e)) (q (w 0x61426a84930dde 0xb5c1958010801f 0x1d5c09d834501ce 0x4c09985cb086e) (w 0x17d2008c5c30656 0x34e008813307de 0x86c03f871f0d91 0x5fc07d81a90b66)))))) (q (q (q (q (q (w 0x172c09d85f508ea 0x1664008804701a6 0x1b1a008c0130656 0x124c2ac819b070a) (w 0x73c22485750ad2 0x1662069c33500fe 0x4600883bf0322 0xf3419a84250a35)) (q (w 0x10b42e440fb876e 0x15ec0a780988267 0x6143f184ff09ba 0x77c21b81cb05ae) (w 0xdf40df86e68133 0x72c21b809906fe 0x171409985988133 0x11ac01485ca8267))) (q (q (w 0x4c0c283bf086a 0x14c2cc41558396 0x20bbc3bf08d6 0xe540bb85cb0132) (w 0x1442c740998026 0x106c125816b00da 0xc6423585cb03be 0x4c1df85a100a6)) (q (w 0x4cc2e280990396 0x15c02e82c280a3 0x16bc45481c3077e 0x61421b83cd01a6) (w 0x14c18c846b0b96 0x1442ee859d05ae 0x4c09984030b8a 0x1132028c011077e)))) (q (q (q (w 0x72c1958053879a 0x41c482e480bb 0x15bc2498675032a 0x172c09f805d0aea) (w 0xcac0c281cb0702 0x16fc02882d70026 0x26a008c5c30022 0x13443f54027804e)) (q (w 0xc2419e808908ae 0x1faa028c1df0606 0x1bfc2ba84d5004e 0x9e0e581df06ca) (w 0x32406c81cb0ac1 0x4a40b281030036 0x27c004804b002e 0x116c181830701aa))) (q (q (w 0x4c0c285cb0f26 0xefc0908313086a 0x56c1d285788037 0xa5c36c404b8cd6) (w 0x8040a7887d080e 0x189426d85830f2a 0x1b8c267861f09aa 0x12c1d4810f0df6)) (q (w 0x55421b83330652 0xe54248847b0396 0xefc21a818503f2 0x17600981df089e) (w 0xcf436b86bd060d 0x1b5437185b501b2 0x43c0e581bd086e 0xefc0c287b50752))))) (q (q (q (q (w 0x4c00d81df0626 0x124c0e581948133 0xc1c19e84570b06 0x5c0818009013e) (w 0x106402883a5024e 0x174239809907b2 0x484153801b03be 0x6142cc8313086a)) (q (w 0x5e00883bf0026 0x166418985550b7d 0x124200dc0170022 0x842ed405d8096) (w 0x96c02e846d0bc6 0x5c21a87b50036 0xefc2cc8313054e 0xb7c08b401b8022))) (q (q (w 0xedc1e685310912 0x5e00b85be8133 0x126436986d707f1 0x86c1db81bb0b6a) (w 0x17ec12183cd0bd2 0x5c2c8855508da 0xc4c21a81210036 0x461df80110b32)) (q (w 0x14cc1c6842b02c1 0x1d3c13040178ade 0x3d4101401b8482 0xf3400b83168137) (w 0xabc145824e802f 0x1772069c54f09e2 0x5a06ac5df061a 0xcac00bc21b076e)))) (q (q (q (w 0xd041b441178b92 0x22c15985270552 0x5e42b186a90cc6 0x177a090c21b0f8e) (w 0x1772099c5f1008a 0x4cc008803d109a 0xf60088013072a 0xef41ea84170031)) (q (w 0x57c0918684827f 0x48e1ea83bd075a 0xe00182230035 0x15421a813f05a9) (w 0xef41ea8019053e 0x14055803c8037 0xa7c091801b0f0e 0x4c0cf83d50032))) (q (q (w 0xc12680110166 0x93401e4003877a 0x24c16b81ee800b 0x4c0c287b50be2) (w 0x8c43540198022 0x128c31a80bb02a2 0x7340e3851d09aa 0xb5c1cd82f70e8a)) (q (w 0x6142f8809300fa 0x1a14236804a8037 0x8f401b801a8047 0xe540098011044a) (w 0x11c2018022807b 0x6c01e884d0bba 0x89411d823d0032 0x4400983950006))))))) (q (q (q (q (q (q (w 0x172a001c3bd049a 0x11b402e401988b6 0x11c20186850f6a 0xc13683bd049a) (w 0xc0c1f7835e8047 0x9b4002823d04b6 0x16011800304de 0x1412683950265)) (q (w 0x48a011c0130022 0x9b42f88023007a 0x62011c0050006 0xf642ef830300a2) (w 0x8f43b68123086a 0x9b41de80130046 0x112001c0050006 0x9340088013072a))) (q (q (w 0xbe2002c5bf0b86 0x185c260861f0462 0x124200cc1850736 0x8f415384ab0882) (w 0x157400183bd000a 0x154417b40038006 0x44049810f077a 0x71c43540058026)) (q (w 0x9fc0cc87cf020e 0x20e42768151095e 0x1428e84d50926 0x440498185072a) (w 0x38c00d40058026 0xc3c18a8011072a 0x1200dc0130006 0x163a002c01b0056)))) (q (q (q (w 0x1a3c0708103023a 0x11c24985270047 0xdb42ee85110cc6 0x17c4195884d00fa) (w 0xc541de80110026 0xae1268003061e 0xc8405d8333023d 0x198c049807d05ce)) (q (w 0x133c26984a10dee 0x6c00281a50cf2 0x6141ca802b0126 0x1612680110026) (w 0x15cc249866f0045 0x177402387570aea 0x4c2f8832b109a 0xc3c18a83bd0022))) (q (q (w 0x14213824d0006 0x1182001c00505ae 0x344065812f036e 0x125c25284af00b2) (w 0xa04110856708fa 0xf94176842705b2 0x2ec045808f066a 0x73c03a839501b6)) (q (w 0x129c25084c10c3e 0x6141dd84c90d56 0x1bba002c0110026 0x32c09781b70966) (w 0x2d42b380cf094a 0x187c0e78075011e 0xeec26484a70982 0x49431a401b830a))))) (q (q (q (q (w 0xb6c006801b034a 0xcd41f282ed05b2 0x130430f8075072a 0x6141dd84c90d56) (w 0x1600280110026 0x36008884d0b7d 0x13ec3fe85670c69 0x111421883d305b2)) (q (w 0x149c26a8437068e 0x6d435585730cc6 0x124c3478107030a 0xcac03e87c70a22) (w 0x172c08b85c08037 0x70411340238006 0x1f4195848d0242 0x100c23a817f008e))) (q (q (w 0x4c00885cb0046 0x10c3b185aa8047 0x223a015c0d9017e 0x1f3c0e0802b08da) (w 0x1f1c28884a30926 0x44009807d0656 0x3400185c10046 0x16442e2400d800a)) (q (w 0xc9406c83728047 0x72c0ef8029091e 0x2b41b94029830a 0xc1c0448029066e) (w 0x218c2bd4029874e 0x16fc2e081cb0cfe 0x11cc21b8029067a 0xc00880130772)))) (q (q (q (w 0x1c2014c5ab061a 0x9ac3a884a901d6 0x13c41998329096a 0x26400b80d3093a) (w 0x178c38183b7079a 0x92c2e440178bb6 0x5c0ef81cb00fa 0xc00880130052)) (q (w 0x72c38440178046 0xdcc0eb80d90b7e 0xd5c0e8833708ca 0x61400b85cb08d6) (w 0x16ac18680110026 0x1400685c50046 0x19543e740058b86 0x11dc2e24017888e))) (q (q (w 0xca40e682908047 0x58400c85070666 0x4c03e82d710ba 0xefc00680050022) (w 0x13b200cc0030b82 0x10401f85490df2 0xa241d140298126 0x1eb4149810f07b2)) (q (w 0x7c11685810e2a 0x12dc2a487290dee 0x24c1778395097a 0x31c26c81e503c6) (w 0x14941a284370ad2 0x7e03c806f010e 0xae0e68139088d 0xe5400f80290175)))))) (q (q (q (q (q (w 0x12dc24d83450126 0x13040158483095e 0x61421b80870ad2 0x7e26c81e303ca) (w 0xf8426987ed0b7d 0x21ec0d1402980fa 0xf841f284d30992 0x1704014807d05ae)) (q (w 0xc0c2836108e6 0x172c0098011000a 0x4400f85c48053 0x6400980050006) (w 0x176a00fc0290b96 0x7c02385e900ca 0xc00880130052 0x17242e58019000a))) (q (q (w 0xfbc00fc3bf0032 0x72c45385e28053 0x1f41f084c90c2e 0x3401485fb08a6) (w 0x4400282ef030a 0x1600f80190026 0x7c00283ef0bd9 0x1702001c0030032)) (q (w 0xfaa002c46b1192 0x361ab830302ea 0x1d92008c1cf03e9 0x182009c8690c76) (w 0x1a44270836b0516 0xf6c1e68761003a 0x154c2be853f0c1e 0x189421b83d10afe)))) (q (q (q (w 0x16fa00cc8690af6 0xec400c401f86ba 0x139417181968033 0x190a014c69d0c4a) (w 0xccc33e82510516 0xf3422681c5109e 0x142e5402b8762 0x13ac09b81da807b)) (q (w 0x8d441f87c9081e 0xa3c31c85330aa6 0x18fc2b4856f0ae2 0xf6c0fd837b062e) (w 0xfe21b83b1079a 0x10623b80fd0519 0x98415582150c21 0x1692025c05704c6))) (q (q (w 0x215a028c00310aa 0x43c2b481ad0c72 0x166c0e585290bce 0x10dc00185a500a2) (w 0x12fc112804a80a3 0xf6c1bd83cd0762 0x12e2e083150792 0x12c02cc0030b8d)) (q (w 0x7c2e0404b80a2 0x14642e4404b8096 0x14446885a680a3 0x12e2e083150096) (w 0x1461bd83b10901 0x16002804b0b95 0xf3431285650051 0x138412e840c8053))))) (q (q (q (q (w 0x171c1ed84bf0762 0xf342f3856f0a66 0x17240e5854f086e 0x12e00183c9062a) (w 0x65c223838b0d69 0x1a743318625033a 0x72c21b807d0096 0x1401e85c10a1e)) (q (w 0x163201ec5c1003e 0x1d5c31f8569056a 0xdec1ed83cd0762 0x164430804b886e) (w 0xf3404e87270c72 0x1f402384370656 0x1762df803d0b8a 0xcbc1b184550879))) (q (q (w 0xdec43488610096 0x12e1e684370762 0x18608080a50411 0xd408187c90b8d) (w 0x14cc001805700c2 0x196c1e684450ade 0x12a030c3c9086e 0x1962d2804b87b6)) (q (w 0x194030804b0be5 0x11142b486390006 0x18621b8047079a 0x1eb442c84090001) (w 0x15cc31c866f00c2 0xf3419584450ad2 0x1742df8047086e 0x1860b2882c8003)))) (q (q (q (w 0x4a40b2810f0d41 0x19602b83c9105a 0x59435988890255 0x40c3e482450a5e) (w 0xec41e6805700ca 0xc2fc85a307b6 0x11c02e80010792 0xb92000c03d0b7e)) (q (w 0x26a02ec2d70656 0x1bcc43440658672 0x12c31d831680df 0x88408486088097) (w 0xac41a1836680e3 0x1e60e5848c80eb 0x1f4a043c4770261 0x1c017408b830a))) (q (q (w 0xbe126803c800f 0x10a40cb86550055 0x153c29e856b020e 0xae0e583b10052) (w 0x12c405b811507f9 0x18541bb84b709ae 0x5c3ca85750926 0xf3410381670056)) (q (w 0x15ac083837b00fa 0xa429e849d09ba 0x15aa015c1cb0762 0x5b2047c1cd020e) (w 0x49a04dc69d0c4a 0xa52055c12d1126 0x1e2056c3b506f6 0x58a013c32b004e)))))))) (q (q (q (q (q (q (q (w 0xcac05ac3b5079a 0x2ee29a889e816f 0x2fe19580b70095 0x31e134836f1101) (w 0xc12065c05704c1 0xf6c11f40cf88de 0x9424340d1868a 0x6842ba83d0804b)) (q (w 0x1032069c4370926 0xe4c12440db855e 0x93a071c30d0996 0x94a075c2170566) (w 0x9c40714107822a 0xe2c27b40e38006 0xcac0e587ff0e62 0x110c17641158c4a))) (q (q (w 0xecc05d850c822f 0xc5a05dc7c70436 0x15ec2cb8625066a 0x476146883f01ee) (w 0x11fa08fc1cb0051 0xecc1f841218872 0x93c00580248247 0x8e4286400b84aa)) (q (w 0xc02585ea804b 0x23ac2f4404b8bde 0x49623680b3000a 0x16c4262806705cd) (w 0x11b4475806b05e6 0x49419582c70806 0x2542de406785ae 0x1254044867b09f6)))) (q (q (q (w 0x1b9204ac343067e 0x1ef40eb873f00be 0x85c10e809500e6 0xfec19e833f0686) (w 0xb5c1da82b70d36 0xcac0338059089e 0xf143d280aa80bf 0x16ac28881cf00fe)) (q (w 0x17240bd85390e36 0xb5c00181f103d6 0x17c195806708da 0x21202fc185033e) (w 0x16402f87bd067a 0x16b202fc32b00ce 0x21419e806b05e2 0xbc42de409588da))) (q (q (w 0x141c30d8605067a 0x17c04a807f0676 0x19c02c82d70656 0xebc39180b080bf) (w 0x174c07e87db010e 0xcf4178808b049a 0x124c30d84f50c0a 0xcec28885070a1a)) (q (w 0x8ac16b81cf00fe 0x17e02f806700b2 0x17c236806b0b55 0x16ac46385bc80bf) (w 0x21e1a2808480cf 0xc2db85b10b76 0x16ec06885b88117 0x3bc24c85b70656))))) (q (q (q (q (w 0x1242c3409581b2 0x1bc036831b057a 0xcac1a280e70116 0x16d42d685bb0b72) (w 0x11d404a84770b6e 0x1be001805f00ce 0xcb42bd86250ead 0x22e1a284370656)) (q (w 0x164c2f5831b0091 0x12600182bd056e 0x2164292861b06b1 0x22c2ea85170092) (w 0x39c03680730102 0xb5c00180b3068a 0xc6c45640498656 0x17bc410869a8157))) (q (q (w 0x7e402488e10156 0x11d404a82d705de 0x1bc001805f00ce 0x21c2ff40498656) (w 0xcac02482c70c06 0x19c23a805f0006 0x14aa011c0670046 0x12603f81cf05ae)) (q (w 0x2b401e40678046 0xc03385fd0c02 0x180a033c02300be 0x19c02485fd0a32) (w 0xfc2024c02300be 0xcfc1d9815307a6 0x14d435982c70c0a 0x1b2430086070a1a)))) (q (q (q (w 0x17c00186ab0ae6 0x8c37e85070c36 0x15cc029804905ae 0xcd402486fd0d56) (w 0x8e16b8023039e 0x171c02f808b0b95 0x4ec2e540498006 0x8c02f8049058e)) (q (w 0x10402f85ca8047 0xc2e385190b92 0x12a011c0230b8a 0x113c00085e90656) (w 0x1ac12c403d807a 0xf40c285ef08da 0x8c2e18313058e 0x28c472404983f2))) (q (q (w 0x73c2dd80ef009a 0x238401a81030ad6 0xf24475805708da 0xc0fc803d0092) (w 0xb1c01185c30626 0x5640344035833e 0x4042ec403d813e 0x1fc0a640498bde)) (q (w 0x29432e404b839e 0xd40038009002a 0xc4c2368435007a 0x1ac00180230b86) (w 0x2fc2e9400788da 0xc08085d50082 0xb1c01a80070092 0x22003c0230b86)))))) (q (q (q (q (q (w 0x2940a087b1002a 0xc4c00180070b9e 0x1e01a80230b86 0x170418981f90001) (w 0x104a000c0230b86 0x15c4081855300c2 0xcac0e7844d0096 0x17f42dd83cd0762)) (q (w 0x19ec00086010b2a 0x17041638003014a 0x1c07e80ef01f2 0x1972000c0230b86) (w 0x174c05f85d908da 0x1c07e80010baa 0xc4c00182c7006a 0x82000c0230b86))) (q (q (w 0x401185c30626 0x170c1898410800f 0x1c2e480158046 0x11dc23685fc800f) (w 0x2435e88308043 0xf42dd80358dae 0x17f430180fd015a 0x8421a80030c02)) (q (w 0x8c2e18313000e 0x2b42fd403d8002 0x3403585f90b6a 0x9341898003007a) (w 0x170c00380210002 0x170c18984110046 0x27c3d840018046 0x1722010c3130006)))) (q (q (q (w 0xc2e385c50082 0x600a8001000e 0x1e0e783310899 0xeaa00ac8030b89) (w 0x7c406740238762 0x106001878c807b 0x72024c3b303a9 0x204038401d87d2)) (q (w 0x1360e5809a8097 0x442b982d7034d 0x10fc3f94011886e 0x112c1bd888b0246) (w 0x207c28a860f113e 0x14e10d83b305ae 0x1f1a02fc3110195 0x198c11b87310326))) (q (q (w 0x54a030c21b0656 0x45c431406781d6 0x198c03e821b0246 0x74c12a40698c1e) (w 0x4b429a803b0246 0x1be08c850a80d7 0x1782038c10b0251 0x21e00185a50002)) (q (w 0x36a045c32b0ffd 0x135403b409587ba 0x8943b085450a7a 0x12c19e81c70606) (w 0x6400e8017011e 0xf3421b807d030a 0x214200bc3b106f6 0x1eac41e813d0542))))) (q (q (q (q (w 0x20c06140198006 0x1de10d83ec803b 0x34a041c3b506a1 0x5c420f409b87b6) (w 0x7b40a58149005a 0xb440b9821103d2 0x5a4135402d81fe 0x28e0878754813f)) (q (w 0x48427d83cf0899 0xe428440ab90f2 0x1bc09540398252 0x1be0be80550416) (w 0x3dc108816f041d 0x26610d8098815b 0x79a058c34d0a01 0x1b242d540c3838e))) (q (q (w 0x33e34e887e8197 0x1334180804f0505 0xc3c1e4843508be 0x43407140d186b6) (w 0x102069c11308e6 0x11ac1ab83710c1a 0x36e19585c48083 0x1e641ce81ff0055)) (q (w 0xae2e485990396 0x39e22080030b8e 0x172c020c30d0081 0xd2073c44101ce) (w 0x39c07882770042 0x8619280db061a 0x1041b8809101a5 0xd6186846b06ae)))) (q (q (q (w 0x16dc2dd84410055 0xc942e28035066a 0xae01080030656 0x9f2020c3350b69) (w 0xdec0fd80130f66 0x16dc2dd85b9000a 0x72c19a83290666 0x2cc02080350a32)) (q (w 0xbbc00180210056 0x177a009c32b064a 0x1a421940218656 0xfaa015c21b0766) (w 0xc1d08371053a 0x2642d84041861a 0x16ec2db88690af6 0x171a048c3350b72))) (q (q (w 0x86204cc5c9051a 0x17fc2c984890436 0xd3c2a140d38006 0x1654021802a81cf) (w 0xc03e80d30132 0x16a408e85a68057 0x5c2f740998b4a 0xac2f685cf0bd6)) (q (w 0x75c15580e70132 0x19407b80ad06f2 0xcf41aa82730122 0x10d407183af0082) (w 0xc3400184770abe 0x16fc19280db006a 0x36c18688d10026 0x400985be802f))))))) (q (q (q (q (q (q (w 0x11e40164013802e 0xae10a8050802f 0x8a2016c2990e79 0x2d402c4035855a) (w 0x10600985c90b82 0x1f1a032c45905d9 0x42df40919136 0x172c17780be8133)) (q (w 0x11ec2af40b580b2 0x2d605a85c4817f 0x2d42df84770abd 0x2d40fc80be816b) (w 0x15416640bf8082 0x34e2ca821500ab 0x85402a803f0b25 0x1f40cb842f05d6))) (q (q (w 0x138c126800301be 0x15bc33a85750926 0xfe1e481cb0dfe 0x34a02ac24d0009) (w 0x122c26e805101be 0x15401f860100fa 0xbbc05a80bf0396 0xf2418780030026)) (q (w 0x157a01fc5c90082 0xfc2df805588da 0x62c25b40b58082 0x124c05e80b105c2) (w 0x15d42b4877303e6 0x12c3ff84cf0a7a 0xf34028808f0052 0x16940e583b106f6)))) (q (q (q (w 0x2d40c280030e22 0x1c423340298026 0x190c1cf83d9021e 0xf34393804f0d66) (w 0x89400483b106f6 0xc0c05480a700fa 0x16742f085cd01a2 0x15418783c90006)) (q (w 0xe3c362877c8097 0x99429985530556 0x1ffc10a856f0ae2 0xdec1e68051009e) (w 0x2a405380090762 0x1c442d2859b01a2 0x12c18783c90006 0x10401f80130052))) (q (q (w 0x1423d40098b92 0x157c00080b3049a 0x40c01c805e8053 0x15c27387c9042a) (w 0x151c1cf4039879a 0x1e243be822502ca 0x9dc25e80ed0ada 0x113442785af039a)) (q (w 0x15c41ef80c3000e 0x183c29a86b30a9e 0x15c2e680390a5e 0xf341bd83b10bbe) (w 0x3442eb403f8b92 0xc01f80868097 0x1d7c0c180010166 0xa4025830f0792))))) (q (q (q (q (w 0x14cc01c85c6807f 0x17241e687ff0ade 0xf24014804b007e 0x4c02080090006) (w 0x11c00d85988013 0x1672014c37b0806 0x172c01485db0036 0x6e004805906f6)) (q (w 0x15cc2c483830195 0x1f1c27886ab08c6 0x16f403e821b00c2 0x1aa014c3b30b32) (w 0x2ec286810309ea 0x16a403e821b0f8e 0x11c23a83b30052 0x16fc1e2840302fe))) (q (q (w 0x4c004801b00b2 0x49c0ab88188037 0x227c09181030796 0xecc10d850d0a6a) (w 0x11d418685f90122 0xc0bf8411008e 0x177a014c3c50806 0x6c01480d5119e)) (q (w 0x241e2801305de 0xfd413a82d28037 0xae420e84230016 0x1ddc0f58585028e) (w 0x1aac01a820d01e6 0x1cc29b84f1057e 0x203411b807d1146 0x86c01881030176)))) (q (q (q (w 0x67c02c837b0766 0x5fc1b084690006 0xf1401e8403008e 0x1f408180ba8017) (w 0xbf42cd85d50062 0x1044023803d0016 0xf14201800302fe 0xec032400b88d2)) (q (w 0x604211812d0556 0x118c091858b0796 0x143408184f50a6a 0x1c0c1d987c70176) (w 0x176c2ce85e100fa 0x11a41e280030016 0xecc01280308017 0xf417e809106f6))) (q (q (w 0x1044023830d0bf2 0xf14201800302fe 0x342ef402588d2 0x11a4005802501aa) (w 0xc00982ef0036 0x1c442cc400b8012 0x16fa005c00b0026 0x9340048403008e)) (q (w 0x166400987110016 0x3601385bc8017 0xc4c17780190b96 0x99c0c780990166) (w 0x9c2e540198626 0x6e04c80b305de 0x3605982ef0019 0x2940d786e10bad)))))) (q (q (q (q (q (w 0x1bfc2b48639001a 0x3604c80190396 0x36419e86d302b9 0x1dd442585d7018a) (w 0x6c00685d9014a 0x63c00c831300ae 0x24005831304ce 0x28c0d540098026)) (q (w 0x2e11583db0d66 0x36117834b0e6d 0x76c067810511bd 0x67404f81890d06) (w 0x72c04d8135032e 0x9ac25c82d700fa 0x15cc1e680068027 0x147c30540078d56))) (q (q (w 0xe6c260822f0c36 0x136200cc1cb0fbe 0xb5c28d401b83ae 0x15cc03a80aa804b) (w 0x17439886ab0a4e 0x1b7422840278656 0xe6421c84fc8053 0xa6c00788250ada)) (q (w 0xd9c2ba856f012e 0x22c305870700ea 0x4541e685150a4e 0x1cc0e582d7030a) (w 0x3e19580790102 0x1454199832907c5 0xc616b804d00f2 0x16a201ac0090b85)))) (q (q (q (w 0x18da01cc5e50002 0xd42e4807f000e 0x3ea003c5c50b56 0x172401a85c105ae) (w 0xec01780068077 0x155c04a8696800f 0x110c0e381cd0222 0x1d141f083330652)) (q (w 0x614049878b0736 0xbe1da822b05ae 0x1662003c0070b55 0x42ed403b8132) (w 0x11dc05640018b3e 0x16405b85c0807b 0x1bc2ca403f8b8a 0x5f42c440418bb2))) (q (q (w 0x1d8c020846d0422 0x3842df83c90e7e 0x51419586630a4e 0xfc0038037013a) (w 0x10601d85c5006a 0x24c00c404b909a 0x21cc011826a8033 0x145429e8109011a)) (q (w 0xec408f856b0062 0xccc16b81cb079a 0x1712011c7110652 0x205c02040318096) (w 0x2254007404b8b8a 0x614060834d004e 0x3e16b81cb049a 0x61a013c0310b31))))) (q (q (q (q (w 0x3142de80a10056 0xc013831b00ae 0x3c03683c90656 0x17142e180590096) (w 0x172401f80410012 0x133c1db8488801f 0x15040eb85d51072 0x178403e8477007a)) (q (w 0x9e00180870bd6 0x9c2de807d005d 0x9e01a8007001e 0x3c01388cd0b7d) (w 0x9e2e0803b000e 0x7e013801f001d 0x1c4419483330025 0x4e16b8437001a))) (q (q (w 0x4c1b0807d0045 0xd400f800f00b2 0x59c20581068027 0x12e40ed8083040a) (w 0x3a41da80ab0962 0x9e415d87fb095a 0x153437f879507a2 0x2c26d856909de)) (q (w 0x16c00683490b7a 0xd8406683b50456 0x10dc42a82d70396 0x4c02c800507b6) (w 0x1c007801f006a 0x7404480528017 0x3d403b8584801b 0xc64006402381e2)))) (q (q (q (w 0xdd4316400d8b52 0xdec10d804902c2 0x8ac1da82d7079a 0x164011800d08d6) (w 0x3c00f80350026 0x4c002800b000e 0xccc00c4005801e 0x1722003c7110652)) (q (w 0x75c1e04005800a 0x21ea005c1430172 0x73c109820d0036 0x16f403e800b0382) (w 0x3601a800502fe 0x86c1d980430d0d 0x16dc2c3822b06f6 0x5c06e83cb004a))) (q (q (w 0x113c21b800d0a82 0x5fc01a83c50006 0x240598411063a 0x142018047049a) (w 0x2c24a85d4801b 0x3e03e81cf066a 0x83406c81d70c41 0x1f400581c10426)) (q (w 0x176445385ac8017 0xc0f0800f0016 0xecc02188b88017 0x165406e822b06f6) (w 0x5c06386010ab6 0x93418e800d0016 0x24023841102fe 0xf1405984030006))))))))) (q (q (q (q (w 0x2e2df8035000a 0xe5c31c802d0ab1 0x2bc28380890b9a 0xc2c3858037068a) (w 0x177c2f0843705ce 0x11cc23a85e50042 0xb5c03e800b08d2 0xd400280030012)) (q (w 0x2c28280348017 0xf840038044801b 0x213403e87df0992 0x2c01a800d0b7a) (w 0x3606b800a800f 0x6c408780690cd1 0x8ac317800f8112 0x1f416b80030b8e))) (q (q (w 0xd4006850f0b82 0x14a006c007000a 0x170400185c7001e 0x1c00680150a1e) (w 0x2c00280350166 0xf9c11780288007 0xc2cc40078696 0x1acc27a80668017)) (q (w 0x141c286833f0686 0x8ac1d9871b010a 0xd1419582d7010e 0x142018087010a) (w 0x2400185c30656 0xf4c29e8152801b 0x46c398833f0686 0x8ac0fe821b010a)))) (q (q (q (w 0x100c00681cb00b2 0x170c19582d7000a 0x1400180330012 0x17438e808a801b) (w 0x23b2007c21f07a6 0x36400e80c90112 0xd1400880630b5e 0x11c02b82670072)) (q (w 0x170c19580050806 0x34000831b0012 0x62e2800b0006 0x1e4072834d0a05) (w 0x1c031823309e6 0x100c21b81fd068a 0x72c195800d05ae 0x142e28001001e))) (q (w 0x1642e580090b86 0x4234807a8003 0x1464006800b000a 0x50016) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h15 h20 h28 h44 h58 h59 h64 h79 h92 h122 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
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
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u26 := (R (R (R Z3964 u15 15) u79 79) u90 90)
  have u42 := (R (R (R Z3970 u15 15) u79 79) u106 106)
  have u50 := (R (R (R Z3973 u15 15) u79 79) u114 114)
  have u62 := (R (R (R Z3979 u15 15) u79 79) u126 126)
  have good : Claims4 f s2349990 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1628 u28 28) u64 64),(R Z2858 u117 117),Z4153⟩,⟨(R u42 (R u26 Z479 26) 42),(R u37 Z1915 37),Z3322,(R u42 (R u26 Z479 26) 42)⟩,⟨(R Z825 u79 79),Z2214,Z3680,(R Z825 u79 79)⟩,⟨(R u84 Z1227 84),(R u50 Z2547 50),Z3885,(R u84 Z1227 84)⟩⟩,⟨⟨(R u1 Z90 1),(R u50 (R u42 Z1732 42) 50),Z2910,(R u1 Z90 1)⟩,⟨Z546,(R u101 Z1995 101),Z3437,Z546⟩,⟨(R u84 Z972 84),(R u37 Z2287 37),Z3756,(R u84 Z972 84)⟩,⟨(R (R Z1363 u28 28) u59 59),(R Z2619 u59 59),Z3930,(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨Z156,Z1801,(R u62 Z3168 62),Z156⟩,⟨(R Z612 u92 92),Z2043,Z3563,(R Z612 u92 92)⟩,⟨(R u85 Z1104 85),Z2385,Z3789,(R u85 Z1104 85)⟩,⟨Z1500,(R u84 Z2683 84),(R (R Z3969 u15 15) u79 79),Z1500⟩⟩,⟨⟨Z403,Z1868,(R (R Z3258 u123 123) u125 125),Z403⟩,⟨Z795,(R u42 Z2126 42),Z3618,Z795⟩,⟨(R u85 Z1170 85),Z2435,Z3841,(R u85 Z1170 85)⟩,⟨Z1562,Z2814,Z4072,Z1562⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1642,Z2865,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z512,Z1958,Z3328,Z512⟩,⟨(R u50 (R u26 Z903 26) 50),(R (R Z2220 u105 105) u123 123),Z3708,(R u50 (R u26 Z903 26) 50)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R u50 Z2557 50),(R (R Z3897 u15 15) u79 79),(R u57 (R u26 Z1245 26) 57)⟩⟩,⟨⟨(R u1 Z103 1),Z1771,(R u57 Z2925 57),(R u1 Z103 1)⟩,⟨Z558,(R u101 Z2000 101),Z3470,Z558⟩,⟨(R (R u84 Z1039 84) u92 92),(R u62 (R u42 Z2335 42) 62),Z3760,(R (R u84 Z1039 84) u92 92)⟩,⟨(R Z1367 u59 59),(R (R Z2642 u113 113) u123 123),Z3939,(R Z1367 u59 59)⟩⟩,⟨⟨Z178,(R Z1814 u97 97),(R (R u62 (R Z3181 u58 58) 62) u64 64),Z178⟩,⟨(R Z617 u92 92),Z2052,Z3569,(R Z617 u92 92)⟩,⟨(R u85 Z1110 85),Z2394,Z3823,(R u85 Z1110 85)⟩,⟨(R u26 Z1511 26),(R u124 (R u84 Z2693 84) 124),(R (R Z3977 u15 15) u79 79),(R u26 Z1511 26)⟩⟩,⟨⟨(R u65 Z434 65),(R u37 Z1875 37),(R u124 Z3295 124),(R u65 Z434 65)⟩,⟨(R Z799 u15 15),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3645,(R Z799 u15 15)⟩,⟨Z1197,(R (R Z2458 u44 44) u64 64),Z3873,Z1197⟩,⟨Z1580,Z2824,Z4105,Z1580⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1657 u92 92),(R Z2884 u64 64),(R u1 Z44 1)⟩,⟨Z521,(R u37 Z1969 37),Z3337,Z521⟩,⟨Z954,Z2258,Z3715,Z954⟩,⟨(R u26 Z1296 26),(R (R u50 Z2565 50) u58 58),Z3909,(R u26 Z1296 26)⟩⟩,⟨⟨(R u65 Z117 65),Z1783,(R (R (R u57 Z2929 57) u58 58) u59 59),(R u65 Z117 65)⟩,⟨(R Z563 u79 79),Z2019,Z3501,(R Z563 u79 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u62 Z2345 62),Z3776,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),(R u50 Z2648 50),Z3949,(R (R (R Z1391 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u84 Z184 84),(R Z1842 u44 44),(R (R Z3232 u59 59) u64 64),(R u84 Z184 84)⟩,⟨Z696,Z2057,Z3575,Z696⟩,⟨(R u21 Z1140 21),(R Z2408 u15 15),Z3828,(R u21 Z1140 21)⟩,⟨Z1529,(R u62 Z2768 62),Z4055,Z1529⟩⟩,⟨⟨(R u42 Z463 42),(R u101 Z1895 101),Z3300,(R u42 Z463 42)⟩,⟨Z816,Z2188,Z3653,Z816⟩,⟨(R u84 Z1215 84),Z2482,Z3877,(R u84 Z1215 84)⟩,⟨Z1588,Z2838,Z4124,Z1588⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u50 Z1724 50),Z2894,(R u65 Z65 65)⟩,⟨(R Z533 u15 15),(R u37 Z1974 37),Z3427,(R Z533 u15 15)⟩,⟨(R u84 Z967 84),(R u124 Z2268 124),Z3721,(R u84 Z967 84)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z2610,(R (R Z3919 u15 15) u79 79),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z130 65),Z1796,(R u62 (R u57 Z3111 57) 62),(R u65 Z130 65)⟩,⟨(R (R Z588 u28 28) u44 44),Z2029,Z3522,(R (R Z588 u28 28) u44 44)⟩,⟨(R u21 Z1083 21),Z2370,Z3783,(R u21 Z1083 21)⟩,⟨(R u85 Z1475 85),(R u124 Z2678 124),Z3957,(R u85 Z1475 85)⟩⟩,⟨⟨(R Z270 u5 5),Z1854,(R Z3237 u59 59),(R Z270 u5 5)⟩,⟨Z777,(R u57 (R u42 Z2070 42) 57),Z3613,Z777⟩,⟨(R u85 Z1157 85),Z2416,Z3833,(R u85 Z1157 85)⟩,⟨Z1554,Z2806,Z4064,Z1554⟩⟩,⟨⟨(R u26 Z473 26),(R u37 Z1907 37),Z3310,(R u26 Z473 26)⟩,⟨Z820,(R (R Z2195 u44 44) u59 59),Z3663,Z820⟩,⟨Z1222,Z2487,Z3881,Z1222⟩,⟨Z1606,Z2849,Z4134,Z1606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1629 u28 28) u64 64),Z2859,Z4164⟩,⟨Z486,(R u101 Z1932 101),Z3323,Z486⟩,⟨Z883,(R (R Z2217 u105 105) u123 123),Z3691,Z883⟩,⟨Z1228,(R u50 Z2548 50),Z3886,Z1228⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1763 u97 97) u106 106) u114 114),Z2911,(R u1 Z91 1)⟩,⟨Z547,(R u101 Z1996 101),Z3439,Z547⟩,⟨(R Z988 u81 81),(R u37 Z2290 37),Z3757,(R Z988 u81 81)⟩,⟨(R (R Z1364 u28 28) u59 59),Z2630,Z3931,(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨Z159,Z1808,(R u62 Z3178 62),Z159⟩,⟨(R Z614 u92 92),Z2045,Z3564,(R Z614 u92 92)⟩,⟨(R u85 Z1106 85),Z2387,Z3791,(R u85 Z1106 85)⟩,⟨(R u26 Z1501 26),(R u124 Z2690 124),(R (R Z3971 u15 15) u79 79),(R u26 Z1501 26)⟩⟩,⟨⟨Z404,Z1869,(R (R Z3259 u123 123) u125 125),Z404⟩,⟨Z796,(R u42 Z2135 42),Z3619,Z796⟩,⟨(R u85 Z1171 85),Z2437,Z3854,(R u85 Z1171 85)⟩,⟨Z1566,Z2815,Z4075,Z1566⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1653 u92 92),Z2875,(R u1 Z37 1)⟩,⟨Z515,(R u37 Z1959 37),Z3331,Z515⟩,⟨(R u84 Z921 84),Z2254,Z3710,(R u84 Z921 84)⟩,⟨(R u57 Z1248 57),(R u50 Z2560 50),Z3903,(R u57 Z1248 57)⟩⟩,⟨⟨(R u1 Z104 1),Z1773,(R u57 Z2926 57),(R u1 Z104 1)⟩,⟨(R Z559 u79 79),Z2011,Z3473,(R Z559 u79 79)⟩,⟨(R (R u84 Z1040 84) u92 92),(R u62 (R u42 Z2341 42) 62),Z3762,(R (R u84 Z1040 84) u92 92)⟩,⟨(R (R Z1388 u89 89) u92 92),(R Z2643 u113 113),(R (R Z3940 u15 15) u79 79),(R (R Z1388 u89 89) u92 92)⟩⟩,⟨⟨(R u84 Z181 84),(R Z1817 u97 97),(R u62 (R Z3183 u58 58) 62),(R u84 Z181 84)⟩,⟨(R (R Z644 u5 5) u15 15),Z2054,Z3570,(R (R Z644 u5 5) u15 15)⟩,⟨(R u85 Z1111 85),Z2399,Z3825,(R u85 Z1111 85)⟩,⟨(R u62 (R u26 Z1513 26) 62),Z2753,(R (R Z3980 u15 15) u79 79),(R u62 (R u26 Z1513 26) 62)⟩⟩,⟨⟨(R u65 Z443 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u124 Z3296 124),(R u65 Z443 65)⟩,⟨(R Z801 u15 15),(R (R u42 Z2142 42) u58 58),Z3649,(R Z801 u15 15)⟩,⟨Z1202,(R (R Z2460 u44 44) u64 64),Z3874,Z1202⟩,⟨Z1583,(R Z2829 u53 53),Z4107,Z1583⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1658 u92 92),(R Z2885 u64 64),(R u1 Z45 1)⟩,⟨Z522,(R u37 Z1970 37),Z3339,Z522⟩,⟨Z956,(R u124 Z2259 124),Z3716,Z956⟩,⟨(R u26 Z1305 26),(R (R u50 Z2567 50) u58 58),Z3911,(R u26 Z1305 26)⟩⟩,⟨⟨(R u65 Z118 65),Z1785,(R u124 (R u122 Z3090 122) 124),(R u65 Z118 65)⟩,⟨Z565,Z2022,Z3505,Z565⟩,⟨(R u85 Z1060 85),(R u62 (R u42 Z2346 42) 62),Z3778,(R u85 Z1060 85)⟩,⟨(R (R Z1393 u89 89) u123 123),(R u50 Z2650 50),Z3951,(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨Z185,(R Z1843 u44 44),(R (R Z3233 u59 59) u64 64),Z185⟩,⟨Z719,Z2059,Z3578,Z719⟩,⟨(R u21 Z1142 21),Z2409,Z3829,(R u21 Z1142 21)⟩,⟨Z1540,(R u62 (R u50 Z2770 50) 62),Z4056,Z1540⟩⟩,⟨⟨(R u42 (R u26 Z469 26) 42),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u124 Z3307 124),(R u42 (R u26 Z469 26) 42)⟩,⟨Z817,(R (R Z2191 u44 44) u59 59),Z3654,Z817⟩,⟨Z1216,Z2484,Z3878,Z1216⟩,⟨Z1592,Z2839,Z4126,Z1592⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u50 (R u42 Z1726 42) 50),Z2906,(R u65 Z69 65)⟩,⟨(R Z534 u15 15),Z1983,Z3432,(R Z534 u15 15)⟩,⟨(R u84 Z969 84),(R u124 Z2269 124),Z3722,(R u84 Z969 84)⟩,⟨(R (R u26 Z1313 26) u58 58),(R Z2615 u59 59),Z3924,(R (R u26 Z1313 26) u58 58)⟩⟩,⟨⟨Z141,Z1797,(R u62 (R u57 Z3112 57) 62),Z141⟩,⟨(R (R Z589 u28 28) u44 44),Z2030,Z3524,(R (R Z589 u28 28) u44 44)⟩,⟨(R u21 Z1085 21),(R (R Z2376 u106 106) u126 126),Z3784,(R u21 Z1085 21)⟩,⟨(R u85 Z1481 85),(R u84 Z2680 84),Z3960,(R u85 Z1481 85)⟩⟩,⟨⟨Z284,Z1862,Z3245,Z284⟩,⟨Z788,(R u57 (R u42 Z2074 42) 57),Z3614,Z788⟩,⟨(R u85 Z1159 85),Z2420,Z3835,(R u85 Z1159 85)⟩,⟨Z1557,Z2811,Z4067,Z1557⟩⟩,⟨⟨(R u42 Z474 42),(R u37 Z1908 37),(R Z3314 u126 126),(R u42 Z474 42)⟩,⟨Z821,Z2201,Z3665,Z821⟩,⟨Z1223,(R u57 (R u50 Z2490 50) 57),Z3882,Z1223⟩,⟨Z1608,Z2850,Z4137,Z1608⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1630 u64 64),Z2862,(R u65 Z21 65)⟩,⟨Z496,(R u101 Z1934 101),Z3325,Z496⟩,⟨(R u26 Z900 26),(R Z2218 u105 105),Z3696,(R u26 Z900 26)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R u50 Z2551 50),Z3895,(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R u1 Z92 1),Z1765,(R u57 Z2923 57),(R u1 Z92 1)⟩,⟨Z548,(R u101 Z1997 101),Z3445,Z548⟩,⟨(R u84 Z1025 84),Z2329,Z3758,(R u84 Z1025 84)⟩,⟨(R (R Z1365 u28 28) u59 59),Z2639,Z3933,(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨(R u84 Z175 84),Z1811,(R (R u62 (R Z3179 u58 58) 62) u64 64),(R u84 Z175 84)⟩,⟨(R Z615 u92 92),Z2049,Z3566,(R Z615 u92 92)⟩,⟨(R u85 Z1107 85),Z2388,Z3792,(R u85 Z1107 85)⟩,⟨(R u62 Z1504 62),(R u124 (R u84 Z2691 84) 124),(R (R Z3972 u15 15) u79 79),(R u62 Z1504 62)⟩⟩,⟨⟨Z405,Z1870,(R (R Z3260 u123 123) u125 125),Z405⟩,⟨Z797,(R (R (R u42 Z2138 42) u44 44) u58 58),Z3620,Z797⟩,⟨Z1182,Z2439,Z3861,Z1182⟩,⟨Z1571,Z2816,Z4078,Z1571⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1654 u92 92),(R Z2880 u64 64),(R u1 Z39 1)⟩,⟨Z516,(R u37 Z1960 37),Z3333,Z516⟩,⟨(R (R (R Z934 u81 81) u90 90) u114 114),(R u124 Z2255 124),Z3712,(R (R (R Z934 u81 81) u90 90) u114 114)⟩,⟨(R u57 Z1251 57),(R (R u50 Z2562 50) u58 58),Z3906,(R u57 Z1251 57)⟩⟩,⟨⟨(R u65 Z115 65),Z1774,(R u57 Z2927 57),(R u65 Z115 65)⟩,⟨(R Z560 u79 79),Z2016,Z3475,(R Z560 u79 79)⟩,⟨(R (R u84 Z1041 84) u92 92),(R u42 Z2342 42),Z3763,(R (R u84 Z1041 84) u92 92)⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R Z2644 u113 113) u123 123),Z3945,(R (R (R Z1389 u89 89) u92 92) u123 123)⟩⟩,⟨⟨Z182,Z1818,(R (R u62 (R Z3184 u58 58) 62) u64 64),Z182⟩,⟨Z671,Z2055,Z3572,Z671⟩,⟨(R u21 Z1131 21),(R Z2404 u15 15),Z3826,(R u21 Z1131 21)⟩,⟨(R u62 (R u26 Z1518 26) 62),(R u62 (R u50 Z2764 50) 62),Z4050,(R u62 (R u26 Z1518 26) 62)⟩⟩,⟨⟨Z459,(R u101 Z1889 101),(R u124 Z3297 124),Z459⟩,⟨Z814,(R (R (R u42 Z2143 42) u44 44) u58 58),Z3651,Z814⟩,⟨(R Z1205 u20 20),(R (R Z2461 u44 44) u64 64),Z3875,(R Z1205 u20 20)⟩,⟨Z1584,(R Z2830 u53 53),Z4110,Z1584⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1712,Z2888,(R u65 Z63 65)⟩,⟨Z528,(R u37 Z1971 37),Z3341,Z528⟩,⟨(R (R Z957 u17 17) u20 20),(R u124 Z2266 124),Z3718,(R (R Z957 u17 17) u20 20)⟩,⟨(R (R (R u26 Z1310 26) u28 28) u58 58),Z2594,Z3917,(R (R (R u26 Z1310 26) u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1787 u33 33),(R u124 (R (R Z3103 u92 92) u123 123) 124),(R u65 Z128 65)⟩,⟨Z570,Z2025,Z3519,Z570⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u62 (R u42 Z2348 42) 62),Z3780,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u21 Z1449 21),Z2653,Z3952,(R u21 Z1449 21)⟩⟩,⟨⟨(R u84 Z186 84),(R Z1844 u44 44),(R (R Z3234 u59 59) u64 64),(R u84 Z186 84)⟩,⟨Z720,Z2061,Z3579,Z720⟩,⟨(R u21 Z1144 21),Z2413,Z3830,(R u21 Z1144 21)⟩,⟨(R (R Z1548 u90 90) u126 126),(R u62 (R u50 Z2771 50) 62),Z4058,(R (R Z1548 u90 90) u126 126)⟩⟩,⟨⟨(R u26 Z471 26),Z1905,(R u124 Z3308 124),(R u26 Z471 26)⟩,⟨Z818,(R (R Z2193 u44 44) u59 59),Z3656,Z818⟩,⟨(R u84 Z1219 84),Z2485,Z3879,(R u84 Z1219 84)⟩,⟨Z1597,Z2840,Z4129,Z1597⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u42 Z1727 42),Z2907,(R u65 Z70 65)⟩,⟨Z541,(R u101 Z1985 101),Z3433,Z541⟩,⟨(R u84 Z970 84),(R Z2271 u106 106),Z3724,(R u84 Z970 84)⟩,⟨(R (R (R u26 Z1314 26) u28 28) u58 58),(R Z2616 u59 59),Z3925,(R (R (R u26 Z1314 26) u28 28) u58 58)⟩⟩,⟨⟨Z146,Z1799,(R u57 Z3117 57),Z146⟩,⟨(R (R Z590 u28 28) u44 44),Z2031,Z3525,(R (R Z590 u28 28) u44 44)⟩,⟨(R u21 Z1086 21),Z2382,Z3786,(R u21 Z1086 21)⟩,⟨(R u85 Z1487 85),(R u124 Z2681 124),(R (R Z3965 u15 15) u79 79),(R u85 Z1487 85)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1865,Z3246,(R (R Z352 u69 69) u79 79)⟩,⟨Z793,(R u57 Z2080 57),Z3615,Z793⟩,⟨(R u85 Z1166 85),Z2425,Z3837,(R u85 Z1166 85)⟩,⟨Z1558,Z2812,Z4069,Z1558⟩⟩,⟨⟨(R u42 (R u26 Z475 26) 42),(R u37 Z1910 37),Z3319,(R u42 (R u26 Z475 26) 42)⟩,⟨Z822,Z2203,Z3668,Z822⟩,⟨(R u84 Z1225 84),(R u50 Z2542 50),Z3883,(R u84 Z1225 84)⟩,⟨Z1609,(R Z2855 u117 117),Z4140,Z1609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1632 u28 28) u64 64),Z2863,(R u65 Z25 65)⟩,⟨(R (R Z510 u90 90) u106 106),(R u101 Z1937 101),Z3327,(R (R Z510 u90 90) u106 106)⟩,⟨(R u50 (R u26 Z901 26) 50),(R (R Z2219 u105 105) u123 123),Z3707,(R u50 (R u26 Z901 26) 50)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R u50 Z2554 50),Z3896,(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨(R u1 Z102 1),Z1770,(R u57 Z2924 57),(R u1 Z102 1)⟩,⟨Z554,(R u101 Z1998 101),Z3456,Z554⟩,⟨(R (R u84 Z1037 84) u92 92),(R u62 Z2332 62),Z3759,(R (R u84 Z1037 84) u92 92)⟩,⟨(R (R Z1366 u28 28) u59 59),(R (R Z2641 u113 113) u123 123),Z3936,(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨(R u84 Z177 84),(R Z1813 u97 97),(R (R u62 (R Z3180 u58 58) 62) u64 64),(R u84 Z177 84)⟩,⟨(R Z616 u92 92),Z2051,Z3568,(R Z616 u92 92)⟩,⟨(R u85 Z1109 85),Z2390,Z3820,(R u85 Z1109 85)⟩,⟨(R u62 (R u26 Z1507 26) 62),(R u84 Z2692 84),(R (R Z3974 u15 15) u79 79),(R u62 (R u26 Z1507 26) 62)⟩⟩,⟨⟨(R u1 Z408 1),(R u37 Z1873 37),(R (R Z3263 u123 123) u125 125),(R u1 Z408 1)⟩,⟨(R Z798 u15 15),(R (R (R u42 Z2140 42) u44 44) u58 58),Z3644,(R Z798 u15 15)⟩,⟨Z1191,(R (R Z2456 u44 44) u64 64),Z3868,Z1191⟩,⟨(R Z1577 u15 15),Z2823,Z4104,(R Z1577 u15 15)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1655 u92 92),(R Z2881 u64 64),(R u1 Z43 1)⟩,⟨Z520,(R u37 Z1961 37),Z3335,Z520⟩,⟨Z936,(R u124 Z2257 124),Z3713,Z936⟩,⟨(R u26 Z1294 26),(R (R u50 Z2563 50) u58 58),Z3908,(R u26 Z1294 26)⟩⟩,⟨⟨(R u65 Z116 65),Z1782,(R u57 Z2928 57),(R u65 Z116 65)⟩,⟨(R Z561 u79 79),Z2017,Z3500,(R Z561 u79 79)⟩,⟨(R u21 Z1050 21),(R u62 Z2343 62),Z3775,(R u21 Z1050 21)⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z2647,Z3946,(R (R (R Z1390 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u84 Z183 84),(R Z1839 u44 44),Z3211,(R u84 Z183 84)⟩,⟨Z694,Z2056,Z3574,Z694⟩,⟨(R u21 Z1133 21),(R Z2406 u15 15),Z3827,(R u21 Z1133 21)⟩,⟨(R u62 (R u26 Z1519 26) 62),(R u62 Z2767 62),Z4053,(R u62 (R u26 Z1519 26) 62)⟩⟩,⟨⟨(R u26 Z462 26),(R u101 Z1891 101),Z3299,(R u26 Z462 26)⟩,⟨Z815,Z2170,Z3652,Z815⟩,⟨(R u84 Z1213 84),Z2468,Z3876,(R u84 Z1213 84)⟩,⟨Z1586,Z2837,Z4113,Z1586⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u42 Z1723 42),Z2893,(R u65 Z64 65)⟩,⟨Z532,(R u37 Z1972 37),Z3375,Z532⟩,⟨(R (R Z959 u17 17) u20 20),Z2267,Z3719,(R (R Z959 u17 17) u20 20)⟩,⟨(R (R (R u26 Z1311 26) u28 28) u58 58),Z2606,Z3918,(R (R (R u26 Z1311 26) u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1788 u33 33),(R u62 (R u57 Z3106 57) 62),(R u65 Z129 65)⟩,⟨(R Z586 u28 28),Z2028,Z3521,(R Z586 u28 28)⟩,⟨(R u21 Z1077 21),Z2359,Z3782,(R u21 Z1077 21)⟩,⟨(R u21 Z1461 21),(R u50 Z2659 50),Z3954,(R u21 Z1461 21)⟩⟩,⟨⟨(R u84 Z187 84),Z1853,(R (R Z3236 u59 59) u64 64),(R u84 Z187 84)⟩,⟨Z723,(R u57 (R u42 Z2067 42) 57),Z3610,Z723⟩,⟨(R u85 Z1156 85),Z2414,Z3831,(R u85 Z1156 85)⟩,⟨Z1553,(R (R (R Z2804 u114 114) u117 117) u126 126),Z4061,Z1553⟩⟩,⟨⟨(R u42 Z472 42),(R u37 Z1906 37),(R u124 Z3309 124),(R u42 Z472 42)⟩,⟨Z819,(R (R Z2194 u44 44) u59 59),Z3658,Z819⟩,⟨(R u84 Z1221 84),Z2486,Z3880,(R u84 Z1221 84)⟩,⟨(R Z1605 u79 79),Z2841,Z4132,(R Z1605 u79 79)⟩⟩⟩,⟨⟨⟨Z88,(R u50 (R u42 Z1729 42) 50),Z2909,Z88⟩,⟨Z542,(R u101 Z1987 101),Z3434,Z542⟩,⟨(R u84 Z971 84),(R u37 Z2278 37),Z3752,(R u84 Z971 84)⟩,⟨Z1341,(R Z2618 u59 59),Z3928,Z1341⟩⟩,⟨⟨Z150,Z1800,(R u62 Z3166 62),Z150⟩,⟨(R (R Z591 u28 28) u44 44),Z2034,Z3546,(R (R Z591 u28 28) u44 44)⟩,⟨(R u85 Z1103 85),Z2383,Z3787,(R u85 Z1103 85)⟩,⟨(R (R Z1496 u89 89) u125 125),(R u124 (R u84 Z2682 84) 124),(R (R Z3966 u15 15) u79 79),(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨Z391,Z1867,Z3247,Z391⟩,⟨Z794,(R u42 Z2124 42),Z3616,Z794⟩,⟨(R u85 Z1168 85),(R Z2432 u79 79),Z3840,(R u85 Z1168 85)⟩,⟨Z1560,Z2813,Z4070,Z1560⟩⟩,⟨⟨(R u42 (R u26 Z478 26) 42),(R u37 Z1913 37),Z3321,(R u42 (R u26 Z478 26) 42)⟩,⟨Z823,Z2205,Z3670,Z823⟩,⟨(R u84 Z1226 84),(R u50 Z2545 50),Z3884,(R u84 Z1226 84)⟩,⟨Z1614,(R Z2856 u117 117),Z4150,Z1614⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
