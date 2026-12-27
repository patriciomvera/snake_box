import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2743073 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326257) (lf 57349) (lf 57349)) (node (lf 1333091880732508196) (lf 16644571200) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 1614019) (lf 128108608659625)) (node (node (lf 7379454313395251101828) (lf 3424613) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12819226767) (lf 16644964464) (lf 12819226767) (lf 12819226767)) (lf 6241787981) (lf 140203907735783)) (node (node (lf 30238247673863) (lf 98966247473176) (lf 30238247673863) (lf 30238247673863)) (lf 1396146124410372118) (lf 14161584277) (lf 16712016057)) (node (node (lf 6510092317) (lf 15033720928) (lf 6510092317) (lf 6510092317)) (lf 103916399665309) (lf 1826911) (lf 141304224686273))) (node (node (node (lf 2483200005) (lf 3277119) (lf 2483200005) (lf 2483200005)) (node (lf 8560118009301034123400) (lf 2031811) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8412634141899923931268) (lf 9150666052579048063176)) (node (node (lf 113809185431687) (lf 3408241) (lf 113809185431687) (lf 113809185431687)) (lf 132503030849705) (lf 6375989319) (lf 1657386792662171696)) (node (node (lf 1253401) (lf 10469228572) (lf 1253401) (lf 1253401)) (lf 136901614297269) (lf 1843415) (lf 2072701)) (node (node (lf 55528357437477) (lf 117659019165736) (lf 55528357437477) (lf 55528357437477)) (lf 1564735) (lf 140202699579599) (lf 3326211))) (node (node (node (lf 2617434119) (lf 3195211) (lf 2617434119) (lf 2617434119)) (node (lf 4094042157) (lf 15772336214) (lf 4094042157) (lf 4094042157)) (lf 44535120453641) (lf 62129722662989)) (node (node (lf 14161191059) (lf 3416479) (lf 14161191059) (lf 14161191059)) (lf 3959857203) (lf 1712209) (lf 9445818464106941382832)) (node (node (lf 119859250954395) (lf 16644276252) (lf 119859250954395) (lf 119859250954395)) (lf 7084382990303170461848) (lf 6376104027) (lf 1139548160517701820)) (node (node (lf 125906229436549) (lf 123157382692916) (lf 125906229436549) (lf 125906229436549)) (lf 106115691405495) (lf 1603340847750594628) (lf 3490073))) (node (node (node (lf 40134925950983) (lf 3178845) (lf 40134925950983) (lf 40134925950983)) (node (lf 8707709976289488437388) (lf 131956697071716) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 876621) (lf 139104127590573)) (node (node (lf 12147925139) (lf 92368640737296) (lf 12147925139) (lf 12147925139)) (lf 1387141674136010772) (lf 123709085556881) (lf 1859795)) (node (node (lf 990895282651824268) (lf 876574) (lf 990895282651824268) (lf 990895282651824268)) (lf 1548349) (lf 68725718491165) (lf 9445881518900173848766)) (node (node (lf 100617059377319) (lf 126456051843126) (lf 100617059377319) (lf 100617059377319)) (lf 106115691389105) (lf 1612349146651181094) (lf 3309863)))) (node (node (node (node (lf 1335429) (lf 3473717) (lf 1335429) (lf 1335429)) (node (lf 1333091880732491784) (lf 14362001475) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 1613893) (lf 136904835915977)) (node (node (lf 95117487743109) (lf 3359079) (lf 95117487743109) (lf 95117487743109)) (node (lf 1450033) (lf 17047683198) (lf 1450033) (lf 1450033)) (lf 7315628109) (lf 140203907735727)) (node (node (lf 47832446984211) (lf 13087473688) (lf 47832446984211) (lf 47832446984211)) (lf 101717107859607) (lf 120960373522580) (lf 8389615707)) (node (node (lf 6510092305) (lf 1925283) (lf 6510092305) (lf 6510092305)) (lf 106115557138589) (lf 53332690001951) (lf 141303419248833))) (node (node (node (lf 10000343173) (lf 3547567) (lf 10000343173) (lf 10000343173)) (node (lf 1433773) (lf 123158724870216) (lf 1433773) (lf 1433773)) (lf 47833655336967) (lf 9150666052578913616040)) (node (node (lf 3288473609) (lf 3506545) (lf 3288473609) (lf 3288473609)) (lf 97318390276241) (lf 7449731087) (lf 1657386792527724592)) (node (node (lf 1261021641035644936) (lf 100066027552796) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 101717107875993) (lf 16711868617) (lf 1711436586065690684)) (node (node (lf 29140078338053) (lf 11275165736) (lf 29140078338053) (lf 29140078338053)) (lf 69823350956087) (lf 6510338141) (lf 3482023))) (node (node (node (lf 10134560903) (lf 3342667) (lf 10134560903) (lf 10134560903)) (node (lf 7315365933) (lf 139652339056726) (lf 7315365933) (lf 7315365933)) (lf 1477220814650114056) (lf 62129722466349)) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282405043) (lf 53331750395977) (lf 1007667)) (node (node (lf 4093878299) (lf 1335326) (lf 4093878299) (lf 4093878299)) (lf 4228358203) (lf 104576584825608357357961242) (lf 1720444884832075870)) (node (node (lf 8412526037914533249156) (lf 15772057652) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200686117039) (lf 130307766132901) (lf 3293467))) (node (node (node (lf 22541666230281) (lf 3318163) (lf 22541666230281) (lf 22541666230281)) (node (lf 7449485359) (lf 15772467302) (lf 7449485359) (lf 7449485359)) (lf 1695949) (lf 9298240007368015970476)) (node (node (lf 99516071190661) (lf 13087408144) (lf 99516071190661) (lf 99516071190661)) (lf 103916265447573) (lf 8265082710607389065360) (lf 17114800375)) (node (node (lf 86441664369572064459407374) (lf 16912449566) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 68723570860061) (lf 16980353243) (lf 141304359002337)) (node (node (lf 127005875314855) (lf 138550679928886) (lf 127005875314855) (lf 127005875314855)) (lf 141300197728433) (lf 135805324288167) (lf 3457321)))) (node (node (node (node (lf 1597575) (lf 3408183) (lf 1597575) (lf 1597575)) (node (lf 101716705222821) (lf 15301640259) (lf 101716705222821) (lf 101716705222821)) (lf 11953832472922519257092) (lf 132506789388489)) (node (node (lf 112711552868493) (lf 3506535) (lf 112711552868493) (lf 112711552868493)) (lf 62126769446957) (lf 15906480325) (lf 131407143362735)) (node (node (lf 84022336846697872777953286) (lf 125354526933016) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 9076653869361651925158) (lf 1540282755446358038) (lf 8255135803)) (node (node (lf 319523) (lf 16912769148) (lf 319523) (lf 319523)) (lf 139101174472861) (lf 52232909938719) (lf 9482770504547611443392))) (node (node (node (lf 11074117765) (lf 3342661) (lf 11074117765) (lf 11074117765)) (node (lf 1433763) (lf 15772221512) (lf 1433763) (lf 1433763)) (lf 127007083520135) (lf 876643)) (node (node (lf 936845489248256140) (lf 3506547) (lf 936845489248256140) (lf 936845489248256140)) (lf 106114751733905) (lf 16040730831) (lf 132507192074417)) (node (node (lf 1269787) (lf 109961632350236) (lf 1269787) (lf 1269787)) (lf 106115288703129) (lf 1843353) (lf 141304224768237)) (node (node (lf 99517413531813) (lf 138549740404776) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705591) (lf 1153045214564942032) (lf 3358995))) (node (node (node (lf 11208351879) (lf 3424599) (lf 11208351879) (lf 11208351879)) (node (lf 11879686285) (lf 15772418144) (lf 11879686285) (lf 11879686285)) (lf 110514274869385) (lf 110016824868412175078228012)) (node (node (lf 29139004497941) (lf 3441023) (lf 29139004497941) (lf 29139004497941)) (lf 12282388627) (lf 53331750363153) (lf 1666398938913718322)) (node (node (lf 86322065875085) (lf 12885426206) (lf 86322065875085) (lf 86322065875085)) (lf 12685107379) (lf 14967070875) (lf 14093884496544365527102)) (node (node (lf 56628003282983) (lf 139650057355316) (lf 56628003282983) (lf 56628003282983)) (lf 1144019871287689390) (lf 1062977070778040484) (lf 3277089))) (node (node (node (lf 84122371432583) (lf 3473761) (lf 84122371432583) (lf 84122371432583)) (node (lf 7449468943) (lf 139653412798566) (lf 7449468943) (lf 7449468943)) (lf 1695939) (lf 62129856897103)) (node (node (lf 12147990677) (lf 15771762704) (lf 12147990677) (lf 12147990677)) (lf 828761849185206420) (lf 5839151123) (lf 17114783975)) (node (node (lf 4362330137) (lf 12215148598) (lf 4362330137) (lf 4362330137)) (lf 33538661785629) (lf 15101304989) (lf 141304358969537)) (node (node (lf 127005338427527) (lf 109964048269376) (lf 127005338427527) (lf 127005338427527)) (lf 1153027620231151800) (lf 9076870068535266394310) (lf 3195179)))) (node (node (node (node (lf 1089541) (lf 3522871) (lf 1089541) (lf 1089541)) (node (lf 6789194545579406164104) (lf 1925315) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125907571875973) (lf 136905372803273)) (node (node (lf 774704907479523460) (lf 3244399) (lf 774704907479523460) (lf 774704907479523460)) (lf 91880723694654925561987088) (lf 8707854109071898083468) (lf 1974385)) (node (node (lf 118209782145171) (lf 131951596797976) (lf 118209782145171) (lf 118209782145171)) (lf 9076653868811560468630) (lf 14967038103) (lf 17114816731)) (node (node (lf 1466531) (lf 105564391079976) (lf 1466531) (lf 1466531)) (lf 139100905906333) (lf 105785658228184424664121374) (lf 3219847))) (node (node (node (lf 7231862348606289805445) (lf 3457353) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1925307) (lf 139651399532616) (lf 1925307) (lf 1925307)) (lf 7896134315035445444742) (lf 1925347)) (node (node (lf 1543675923) (lf 3187075) (lf 1543675923) (lf 1543675923)) (lf 8855234388183685070992) (lf 13893165199) (lf 9445818464107210014928)) (node (node (lf 10404369013426366930962) (lf 126454307012636) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 106115288604825) (lf 16711950537) (lf 141304224653501)) (node (node (lf 125906229469349) (lf 12080144436) (lf 125906229469349) (lf 125906229469349)) (lf 69823216672799) (lf 15504023779) (lf 3211543))) (node (node (node (lf 13356032135) (lf 3359067) (lf 13356032135) (lf 13356032135)) (node (lf 15906218149) (lf 139653010145376) (lf 15906218149) (lf 15906218149)) (lf 14027399365) (lf 139104396091597)) (node (node (lf 86321931657363) (lf 83572547584016) (lf 86321931657363) (lf 86321931657363)) (lf 33538661720085) (lf 132506252353743) (lf 2023603)) (node (node (lf 990878240020267148) (lf 14362001438) (lf 990878240020267148) (lf 990878240020267148)) (lf 16845889723) (lf 68725987057755) (lf 9445881521099734106334)) (node (node (lf 56628540203047) (lf 109963377180726) (lf 56628540203047) (lf 56628540203047)) (lf 1441187619047702576) (lf 1892455) (lf 3227941))) (node (node (node (lf 92918464454789) (lf 3228003) (lf 92918464454789) (lf 92918464454789)) (node (lf 16040468655) (lf 2031851) (lf 16040468655) (lf 16040468655)) (lf 1925339) (lf 69826438291535)) (node (node (lf 30238247673875) (lf 10200793112) (lf 30238247673875) (lf 30238247673875)) (lf 34638307680295) (lf 1728659) (lf 16712130793)) (node (node (lf 1946361873) (lf 13423108168) (lf 1946361873) (lf 1946361873)) (lf 95509714830349899919622172) (lf 14832738461) (lf 141304224751857)) (node (node (lf 8486322024707295297670) (lf 126456722931776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 565315) (lf 9076870068535266164902) (lf 3326251))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375413) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10920688686960707141640) (lf 138551351017536) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1630403) (lf 136905372803303)) (node (node (lf 7379454317793297612932) (lf 3457381) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040583343) (lf 138554572243056) (lf 16040583343) (lf 16040583343)) (lf 7315529805) (lf 132507192058063)) (node (node (lf 47830433718279) (lf 100065759117336) (lf 47830433718279) (lf 47830433718279)) (lf 1396149973036613654) (lf 1810629) (lf 1153058410315186360)) (node (node (lf 4362280977) (lf 15302156388) (lf 4362280977) (lf 4362280977)) (lf 139100906021045) (lf 53332690034775) (lf 141304224555201))) (node (node (node (lf 4630683653) (lf 3350935) (lf 4630683653) (lf 4630683653)) (node (lf 8560118009301034107016) (lf 16912449603) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1630279) (lf 8855486620552901755048)) (node (node (lf 113811198713999) (lf 3441009) (lf 113811198713999) (lf 113811198713999)) (lf 106114751783057) (lf 7449731143) (lf 13577312605488510795824)) (node (node (lf 1677910037) (lf 10940022812) (lf 1677910037) (lf 1677910037)) (lf 106115288719529) (lf 2040023) (lf 68727731888189)) (node (node (lf 29139809902597) (lf 123156577386536) (lf 29139809902597) (lf 29139809902597)) (lf 35738356244535) (lf 1008928926708973774) (lf 3350935))) (node (node (node (lf 4764917767) (lf 3244363) (lf 4764917767) (lf 4764917767)) (node (lf 7315267629) (lf 131955757547606) (lf 7315267629) (lf 7315267629)) (lf 44535120437257) (lf 62129722662957)) (node (node (lf 10403111059) (lf 3441021) (lf 10403111059) (lf 10403111059)) (lf 3557187603) (lf 53331750412361) (lf 9445818463007429755056)) (node (node (lf 119859250946194) (lf 138548935098396) (lf 119859250946194) (lf 119859250946194)) (lf 9150418326558640242840) (lf 6241869907) (lf 1153060608667254972)) (node (node (lf 6641602578041397330052) (lf 125356405981236) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200686117051) (lf 1603340847750594596) (lf 3522841))) (node (node (node (lf 22541666164741) (lf 3244381) (lf 22541666164741) (lf 22541666164741)) (node (lf 1433647) (lf 16644866148) (lf 1433647) (lf 1433647)) (lf 745551) (lf 130307497500845)) (node (node (lf 86321931657349) (lf 100065222246416) (lf 86321931657349) (lf 86321931657349)) (lf 103916265447603) (lf 132505178579089) (lf 1859763)) (node (node (lf 6375596059) (lf 1925150) (lf 6375596059) (lf 6375596059)) (lf 35738222026805) (lf 12839366271999406604316) (lf 9408965512754617893054)) (node (node (lf 96218610196615) (lf 15772074038) (lf 96218610196615) (lf 96218610196615)) (lf 141300197744817) (lf 1612345298024710182) (lf 3375401)))) (node (node (node (node (lf 1597573) (lf 3506485) (lf 1597573) (lf 1597573)) (node (lf 101716168335525) (lf 14362894422) (lf 101716168335525) (lf 101716168335525)) (lf 55530505183301) (lf 136904835915945)) (node (node (lf 112709673787525) (lf 3408231) (lf 112709673787525) (lf 112709673787525)) (node (lf 62125695688745) (lf 139654889193596) (lf 62125695688745) (lf 62125695688745)) (lf 14027432133) (lf 132507191861423)) (node (node (lf 47830836371463) (lf 109961363914776) (lf 47830836371463) (lf 47830836371463)) (lf 105015642841255) (lf 1761367) (lf 8389615675)) (node (node (lf 10625612833327407104016) (lf 16107462768) (lf 10625612833327407104016) (lf 10625612833327407104016)) (lf 139101174472885) (lf 69825498701903) (lf 9482770506747171700960))) (node (node (node (lf 11074084997) (lf 3178821) (lf 11074084997) (lf 11074084997)) (node (lf 1417379) (lf 125357748158536) (lf 1417379) (lf 1417379)) (lf 56630687948871) (lf 1925227)) (node (node (lf 792713258540826760) (lf 3539313) (lf 792713258540826760) (lf 792713258540826760)) (lf 132503030833321) (lf 100949364644900102929432590) (lf 132507192107241)) (node (node (lf 10268893321) (lf 105563585773596) (lf 10268893321) (lf 10268893321)) (lf 136901614297257) (lf 16711868569) (lf 1711436586065559612)) (node (node (lf 55528894341157) (lf 15771959336) (lf 55528894341157) (lf 55528894341157)) (lf 69823350956079) (lf 1585320401457348688) (lf 3514795))) (node (node (node (lf 11208302727) (lf 3359055) (lf 11208302727) (lf 11208302727)) (node (lf 90673421238059478307602444) (lf 125359358771296) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1477224663142154248) (lf 68726792429645)) (node (node (lf 1220629) (lf 3359103) (lf 1220629) (lf 1220629)) (lf 12550840499) (lf 62127843418185) (lf 811091)) (node (node (lf 4093878293) (lf 11274616862) (lf 4093878293) (lf 4093878293)) (lf 4228341787) (lf 14967087323) (lf 1720444884832075838)) (node (node (lf 8412526040113556504708) (lf 131953475846196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200551866551) (lf 128108474179749) (lf 3490079))) (node (node (node (lf 40133852274697) (lf 3375457) (lf 40133852274697) (lf 40133852274697)) (node (lf 4228243495) (lf 131956831289446) (lf 4228243495) (lf 4228243495)) (lf 1679555) (lf 9298226494919463764140)) (node (node (lf 12147957909) (lf 109960827043856) (lf 12147957909) (lf 12147957909)) (lf 101716973625493) (lf 8855378520966094717072) (lf 16712130791)) (node (node (lf 2080612377) (lf 17046683678) (lf 2080612377) (lf 2080612377)) (lf 35738221977645) (lf 14832853149) (lf 141304359002305)) (node (node (lf 127004935774343) (lf 139650191573046) (lf 127004935774343) (lf 127004935774343)) (lf 141300197695665) (lf 128108608413863) (lf 3506473)))) (node (node (node (node (lf 1335443) (lf 3424567) (lf 1335443) (lf 1335443)) (node (lf 128104984289445) (lf 15302418532) (lf 128104984289445) (lf 128104984289445)) (lf 11953940561512599404548) (lf 132506789388457)) (node (node (lf 95118293049477) (lf 3539303) (lf 95118293049477) (lf 95118293049477)) (lf 62125695672337) (lf 13758931085) (lf 140203773255855)) (node (node (lf 100615582834835) (lf 126454038577176) (lf 100615582834835) (lf 100615582834835)) (lf 9076653869361651925142) (lf 1540278906820018198) (lf 17114833147)) (node (node (lf 811043) (lf 17046986878) (lf 811043) (lf 811043)) (lf 103915996946589) (lf 69825364418639) (lf 3162371))) (node (node (node (lf 13221601413) (lf 3375433) (lf 13221601413) (lf 13221601413)) (node (lf 1532079) (lf 131954818023496) (lf 1532079) (lf 1532079)) (lf 127008023109831) (lf 1007723)) (node (node (lf 936845489248256136) (lf 3539315) (lf 936845489248256136) (lf 936845489248256136)) (lf 132504104607913) (lf 14027448463) (lf 141303419363505)) (node (node (lf 50029859659795) (lf 117658213859356) (lf 50029859659795) (lf 50029859659795)) (lf 136902151184565) (lf 2040009) (lf 139105067180253)) (node (node (lf 95119098552453) (lf 139649252048936) (lf 95119098552453) (lf 95119098552453)) (lf 69823216705567) (lf 1859683) (lf 3490067))) (node (node (node (lf 13355835527) (lf 3473751) (lf 13355835527) (lf 13355835527)) (node (lf 15906250925) (lf 131956428636256) (lf 15906250925) (lf 15906250925)) (lf 14027399367) (lf 139104396091621)) (node (node (lf 29138736029701) (lf 3473791) (lf 29138736029701) (lf 29138736029701)) (lf 12550824083) (lf 62127843385361) (lf 2056439)) (node (node (lf 103914386137229) (lf 548894) (lf 103914386137229) (lf 103914386137229)) (lf 12685107355) (lf 16846119067) (lf 141304358887615)) (node (node (lf 30239321546759) (lf 105565330604086) (lf 30239321546759) (lf 30239321546759)) (lf 1144019321196298414) (lf 1044961022799544484) (lf 3293473))) (node (node (node (lf 92918464454791) (lf 3490145) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879702695) (lf 16107044971) (lf 11879702695) (lf 11879702695)) (lf 1794255) (lf 62129856897071)) (node (node (lf 12147925125) (lf 131951059927056) (lf 12147925125) (lf 12147925125)) (lf 846776247694688404) (lf 6107586579) (lf 17114783927)) (node (node (lf 6509813785) (lf 12886237248) (lf 6509813785) (lf 6509813785)) (lf 68723570810925) (lf 123709890863261) (lf 141304358904033)) (node (node (lf 127005875298439) (lf 117660629778496) (lf 127005875298439) (lf 127005875298439)) (lf 1153027620231151792) (lf 9076870068535266394278) (lf 3244331)))) (node (node (node (node (lf 1409359877) (lf 3440955) (lf 1409359877) (lf 1409359877)) (node (lf 8560118009301034123428) (lf 16107044931) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15369609413) (lf 136905372803241)) (node (node (lf 918828891648401540) (lf 3285391) (lf 918828891648401540) (lf 918828891648401540)) (lf 91882494649641645491191824) (lf 1695823) (lf 62129856946257)) (node (node (lf 118209782145159) (lf 16644243480) (lf 118209782145159) (lf 118209782145159)) (lf 106115288719541) (lf 14430036119) (lf 17114816699)) (node (node (lf 1859747) (lf 11274838056) (lf 1859747) (lf 1859747)) (lf 7084401006900703232156) (lf 140202833862875) (lf 3227907))) (node (node (node (lf 1105927) (lf 3490121) (lf 1105927) (lf 1105927)) (node (lf 1053944579064430754) (lf 123159664394326) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 1646665) (lf 2056427)) (node (node (lf 5570224147) (lf 3219847) (lf 5570224147) (lf 5570224147)) (lf 8855301943827497320592) (lf 16040845519) (lf 9445818464107210014896)) (node (node (lf 102814874558611) (lf 10469859356) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184553) (lf 16711950489) (lf 1153060609606910172)) (node (node (lf 125905424130181) (lf 13087703092) (lf 125905424130181) (lf 125905424130181)) (lf 69823216607263) (lf 8634112179769926238370) (lf 3375385))) (node (node (node (lf 1122313) (lf 3391835) (lf 1122313) (lf 1122313)) (node (lf 12684992653) (lf 126459138850916) (lf 12684992653) (lf 12684992653)) (lf 15638012101) (lf 139104396091565)) (node (node (lf 99516071190675) (lf 85771570872336) (lf 99516071190675) (lf 99516071190675)) (lf 1387141674136125476) (lf 123709085573265) (lf 2056419)) (node (node (lf 990895282651873428) (lf 15033171998) (lf 990895282651873428) (lf 990895282651873428)) (lf 12550824091) (lf 68725718605853) (lf 9445881521099734106302)) (node (node (lf 56628540137479) (lf 117659958689846) (lf 56628540137479) (lf 56628540137479)) (lf 106115691421881) (lf 61029808365607) (lf 3309861))) (node (node (node (lf 92919001325701) (lf 3309923) (lf 92919001325701) (lf 92919001325701)) (node (lf 12819226791) (lf 16912449643) (lf 12819226791) (lf 12819226791)) (lf 1053962173398220994) (lf 69826438291503)) (node (node (lf 47830433718291) (lf 10200834072) (lf 47830433718291) (lf 47830433718291)) (lf 34638307581975) (lf 1810643) (lf 16712130745)) (node (node (lf 4362313753) (lf 14362001443) (lf 4362313753) (lf 4362313753)) (lf 106115557187765) (lf 16980353181) (lf 141304224751841)) (node (node (lf 1384489) (lf 12885778496) (lf 1384489) (lf 1384489)) (lf 581699) (lf 9076870067985174806694) (lf 3457325))))) (node (node (node (node (node (lf 1106053) (lf 3391797) (lf 1106053) (lf 1106053)) (node (lf 1333088032240467976) (lf 139650862661696) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 1728707) (lf 132506789404873)) (node (node (lf 24740152582149) (lf 3506533) (lf 24740152582149) (lf 24740152582149)) (node (lf 16040452239) (lf 139654083887216) (lf 16040452239) (lf 16040452239)) (lf 6241755205) (lf 132507192058031)) (node (node (lf 47832447000599) (lf 105563317338136) (lf 47832447000599) (lf 47832447000599)) (lf 11437260579116744491030) (lf 1810581) (lf 2056315)) (node (node (lf 6509764625) (lf 15436374118) (lf 6509764625) (lf 6509764625)) (lf 139100906021021) (lf 53332690001999) (lf 141303956250817))) (node (node (node (lf 4630814725) (lf 3375425) (lf 4630814725) (lf 4630814725)) (node (lf 483375) (lf 17046683715) (lf 483375) (lf 483375)) (lf 47834058006599) (lf 9150634525732254580904)) (node (node (lf 113261375774854) (lf 3457393) (lf 113261375774854) (lf 113261375774854)) (lf 132504104607919) (lf 5302181903) (lf 13577312605488510795824)) (node (node (lf 1677910025) (lf 92369446043676) (lf 1677910025) (lf 1677910025)) (lf 106115288719513) (lf 1761433) (lf 68726792364093)) (node (node (lf 55528894308389) (lf 125355600674856) (lf 55528894308389) (lf 55528894308389)) (lf 69823350956091) (lf 1144036915530088654) (lf 3416479))) (node (node (node (lf 4765048839) (lf 3260747) (lf 4765048839) (lf 4765048839)) (node (lf 4094009381) (lf 16644751446) (lf 4094009381) (lf 4094009381)) (lf 1477224663142154308) (lf 68727060930637)) (node (node (lf 14161207443) (lf 3473789) (lf 14161207443) (lf 14161207443)) (lf 3959873587) (lf 62127843434569) (lf 1007715)) (node (node (lf 1286173) (lf 139648446742556) (lf 1286173) (lf 1286173)) (lf 9150449853405433495704) (lf 8255152219) (lf 2089087)) (node (node (lf 8412526040113757855906) (lf 126455917625396) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 106115691372719) (lf 1603336999258325028) (lf 3195163))) (node (node (node (lf 40133852209157) (lf 3342685) (lf 40133852209157) (lf 40133852209157)) (node (lf 3288719399) (lf 139653278580836) (lf 3288719399) (lf 3288719399)) (lf 876635) (lf 9298240007368016167116)) (node (node (lf 99516339658901) (lf 105562780467216) (lf 99516339658901) (lf 99516339658901)) (lf 103915996995749) (lf 132506252353681) (lf 1728691)) (node (node (lf 6375858207) (lf 16107044894) (lf 6375858207) (lf 6375858207)) (lf 33539064504349) (lf 15101305051) (lf 141304359002361)) (node (node (lf 127005338443943) (lf 131953610063926) (lf 127005338443943) (lf 127005338443943)) (lf 106115557171377) (lf 1612349146650951718) (lf 3408169)))) (node (node (node (node (lf 1204359) (lf 3522869) (lf 1204359) (lf 1204359)) (node (lf 101716705222823) (lf 15033172035) (lf 101716705222823) (lf 101716705222823)) (lf 42336097181701) (lf 128108608430249)) (node (node (lf 95118293082253) (lf 3424615) (lf 95118293082253) (lf 95118293082253)) (lf 62125695688721) (lf 15906513101) (lf 140203773452495)) (node (node (lf 47832447049751) (lf 117657945423896) (lf 47832447049751) (lf 47832447049751)) (lf 105015642742935) (lf 52232641470535) (lf 8523833435)) (node (node (lf 10625756967207314882576) (lf 2031651) (lf 10625756967207314882576) (lf 10625756967207314882576)) (lf 106115557073053) (lf 69825498701855) (lf 9482770506747171700928))) (node (node (node (lf 13221568645) (lf 3227973) (lf 13221568645) (lf 13221568645)) (node (lf 1532077) (lf 126457259802696) (lf 1532077) (lf 1532077)) (lf 56630687883271) (lf 893035)) (node (node (lf 936828446616682632) (lf 3359091) (lf 936828446616682632) (lf 936828446616682632)) (lf 106114751766673) (lf 14027448519) (lf 141303419363565)) (node (node (lf 12416393353) (lf 10469531676) (lf 12416393353) (lf 12416393353)) (lf 136901614297241) (lf 1843401) (lf 14020088513050138345532)) (node (node (lf 55528894275589) (lf 131952670539816) (lf 55528894275589) (lf 55528894275589)) (lf 69823350956063) (lf 15101321425) (lf 3547567))) (node (node (node (lf 13355786375) (lf 3359063) (lf 13355786375) (lf 13355786375)) (node (lf 11879686309) (lf 126458870415456) (lf 11879686309) (lf 11879686309)) (lf 1477224663142137864) (lf 68726792429613)) (node (node (lf 29138736029715) (lf 3383707) (lf 29138736029715) (lf 29138736029715)) (lf 12148170899) (lf 62128917192781) (lf 811059)) (node (node (lf 6241361941) (lf 12080021534) (lf 6241361941) (lf 6241361941)) (lf 94905178124558541550665754) (lf 16846135515) (lf 1720444884831944766)) (node (node (lf 1368103) (lf 16644472884) (lf 1368103) (lf 1368103)) (lf 140200551833775) (lf 130307497435301) (lf 3211553))) (node (node (node (lf 40134926016521) (lf 3408225) (lf 40134926016521) (lf 40134926016521)) (node (lf 7449468967) (lf 16644882534) (lf 7449468967) (lf 7449468967)) (lf 1794253) (lf 1957999)) (node (node (lf 99516339626117) (lf 117657408552976) (lf 99516339626117) (lf 99516339626117)) (lf 846777897163571364) (lf 1728595) (lf 16712130775)) (node (node (lf 6509813789) (lf 11275624488) (lf 6509813789) (lf 6509813789)) (lf 68723839311925) (lf 15101305037) (lf 141304358969585)) (node (node (lf 100617059360903) (lf 12885450816) (lf 100617059360903) (lf 100617059360903)) (lf 869299194305118384) (lf 127008828350631) (lf 3522857)))) (node (node (node (node (lf 1597587) (lf 3473719) (lf 1597587) (lf 1597587)) (node (lf 128105521160357) (lf 15435874371) (lf 128105521160357) (lf 128105521160357)) (lf 125907840344261) (lf 136904835899593)) (node (node (lf 112710479093893) (lf 3309933) (lf 112710479093893) (lf 112710479093893)) (lf 62126769446953) (lf 15906611405) (lf 8855513644349823500462)) (node (node (lf 100615582834823) (lf 10201423896) (lf 100615582834823) (lf 100615582834823)) (lf 9076626847213796245654) (lf 1540282755446259734) (lf 16980599003)) (node (node (lf 1351843) (lf 98967321215016) (lf 1351843) (lf 1351843)) (lf 139100905971885) (lf 52232641437727) (lf 3187075))) (node (node (node (lf 11074183301) (lf 3408201) (lf 11074183301) (lf 11074183301)) (node (lf 1925295) (lf 16644636744) (lf 1925295) (lf 1925295)) (lf 127007486173319) (lf 1941739)) (node (node (lf 936845489248239752) (lf 3252619) (lf 936845489248239752) (lf 936845489248239752)) (lf 132503030800529) (lf 14966972615) (lf 141303419347177)) (node (node (lf 10404224882845128286226) (lf 123155772080156) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614280873) (lf 1646745) (lf 139105067180221)) (node (node (lf 125905692598437) (lf 100067638165556) (lf 125905692598437) (lf 125905692598437)) (lf 34638307647519) (lf 6913040483) (lf 3522835))) (node (node (node (lf 11208417415) (lf 3490135) (lf 11208417415) (lf 11208417415)) (node (lf 12684992677) (lf 16644833376) (lf 12684992677) (lf 12684992677)) (lf 13490512009) (lf 132507057823949)) (node (node (lf 29139004465157) (lf 3506559) (lf 29139004465157) (lf 29139004465157)) (lf 6863008549520194945170) (lf 62128917192721) (lf 2023651)) (node (node (lf 121508719730829) (lf 1597470) (lf 121508719730829) (lf 121508719730829)) (lf 16845873339) (lf 9224371956933029675162) (lf 140204578824415)) (node (node (lf 56628540153895) (lf 12214362166) (lf 56628540153895) (lf 56628540153895)) (lf 1581121) (lf 1062975421309026468) (lf 3326241))) (node (node (node (lf 92919001325703) (lf 3514795) (lf 92919001325703) (lf 92919001325703)) (node (lf 12819243183) (lf 16108052592) (lf 12819243183) (lf 12819243183)) (lf 1925327) (lf 69826572574799)) (node (node (lf 6641530511650192507012) (lf 16644177936) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 846777897163456660) (lf 1761491) (lf 16577781943)) (node (node (lf 6509813777) (lf 1335363) (lf 6509813777) (lf 6509813777)) (lf 68723570810909) (lf 139103322218653) (lf 141304358904001)) (node (node (lf 6715398561535624495238) (lf 123158187999296) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1153027620231119024) (lf 8781695141208057757862) (lf 3260715)))) (node (node (node (node (lf 2483101701) (lf 3277117) (lf 2483101701) (lf 2483101701)) (node (lf 8560081976655523119240) (lf 16107724912) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13758931077) (lf 132506789159081)) (node (node (lf 918828892453707908) (lf 3342703) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751783081) (lf 6376005711) (lf 62129722499121)) (node (node (lf 963853893275631750) (lf 138548666662936) (lf 963853893275631750) (lf 963853893275631750)) (lf 101717107974313) (lf 122609976533143) (lf 16846119099)) (node (node (lf 1351717) (lf 13087604776) (lf 1351717) (lf 1351717)) (lf 9298023808194401632412) (lf 140202833862871) (lf 3252619))) (node (node (node (lf 1543577607) (lf 3539273) (lf 1543577607) (lf 1543577607)) (node (lf 1417261) (lf 125358687682646) (lf 1417261) (lf 1417261)) (lf 44535120453701) (lf 1941613)) (node (node (lf 82814444134824463330082835) (lf 3375485) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1466419) (lf 14966972559) (lf 8892402629997261095088)) (node (node (lf 120409073885339) (lf 15771861020) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184537) (lf 16711753881) (lf 1153060609606910140)) (node (node (lf 125906229502117) (lf 109963242962996) (lf 125906229502117) (lf 125906229502117)) (lf 96111964126363120197550110) (lf 1876069) (lf 3408153))) (node (node (node (lf 22541666164743) (lf 3440987) (lf 22541666164743) (lf 22541666164743)) (node (lf 15906349229) (lf 15301697636) (lf 15906349229) (lf 15906349229)) (lf 13490495625) (lf 132507057627309)) (node (node (lf 99516339626131) (lf 9663922192) (lf 99516339626131) (lf 99516339626131)) (lf 1387141674136125460) (lf 132505178595473) (lf 2056403)) (node (node (lf 990895282651873420) (lf 15301640222) (lf 990895282651873420) (lf 990895282651873420)) (lf 16845856923) (lf 68725987057741) (lf 9445881521099733975230)) (node (node (lf 88859811084653856798556166) (lf 123157516910646) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691421873) (lf 61029808136231) (lf 3211559))) (node (node (node (lf 92919001391241) (lf 3375461) (lf 92919001391241) (lf 92919001391241)) (node (lf 11745419407) (lf 16913358972) (lf 11745419407) (lf 11745419407)) (lf 1679437) (lf 110620845065368920025317422)) (node (node (lf 30238650343447) (lf 10939990040) (lf 30238650343447) (lf 30238650343447)) (lf 1396149973036711974) (lf 1728709) (lf 17249018089)) (node (node (lf 6509797401) (lf 14362632278) (lf 6509797401) (lf 6509797401)) (lf 106115557187741) (lf 139103053652125) (lf 141304224751809)) (node (node (lf 26940786663461) (lf 15772155968) (lf 26940786663461) (lf 26940786663461)) (lf 680003) (lf 132506789404901) (lf 3178801))))) (node (node (node (node (node (lf 1204357) (lf 3424565) (lf 1204357) (lf 1204357)) (node (lf 1333091880732508168) (lf 13422362691) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 1859779) (lf 132506789404841)) (node (node (lf 86321394720901) (lf 3539301) (lf 86321394720901) (lf 86321394720901)) (node (lf 8781505959783715618958) (lf 16913465468) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 7315497029) (lf 140203907735759)) (node (node (lf 47830836371475) (lf 10201096216) (lf 47830836371475) (lf 47830836371475)) (lf 105015777091751) (lf 1613973) (lf 8523849851)) (node (node (lf 6510092313) (lf 1335403) (lf 6510092313) (lf 6510092313)) (lf 106115557138605) (lf 69825498701911) (lf 141303956119745))) (node (node (node (lf 9463472261) (lf 3522881) (lf 9463472261) (lf 9463472261)) (node (lf 10994736881380318609442) (lf 117661166649416) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 56630687899719) (lf 9150666052579047833768)) (node (node (lf 1187857) (lf 3482023) (lf 1187857) (lf 1187857)) (lf 106114751766697) (lf 7449862223) (lf 1657386792661942320)) (node (node (lf 1677893641) (lf 98966515908636) (lf 1677893641) (lf 1677893641)) (lf 136902151184567) (lf 16711950551) (lf 1711436586065690716)) (node (node (lf 55528088969221) (lf 126455112319016) (lf 55528088969221) (lf 55528088969221)) (lf 35738356211743) (lf 1843297) (lf 3449251))) (node (node (node (lf 9597689991) (lf 3293515) (lf 9597689991) (lf 9597689991)) (node (lf 7315234853) (lf 138552827412566) (lf 7315234853) (lf 7315234853)) (lf 12101424440460528091144) (lf 68727060930605)) (node (node (lf 12013756563) (lf 3506557) (lf 12013756563) (lf 12013756563)) (lf 3691405331) (lf 62128917192783) (lf 1007699)) (node (node (lf 1946378261) (lf 286750) (lf 1946378261) (lf 1946378261)) (lf 1531963) (lf 6376087579) (lf 69826438225983)) (node (node (lf 8412490009117514285188) (lf 12080472116) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200686117047) (lf 1603340847750348836) (lf 3244315))) (node (node (node (lf 40134925950981) (lf 3211615) (lf 40134925950981) (lf 40134925950981)) (node (lf 4228259887) (lf 15435915366) (lf 4228259887) (lf 4228259887)) (lf 12175328519692063703106) (lf 8855504637150434525356)) (node (node (lf 10537345173) (lf 9664225296) (lf 10537345173) (lf 10537345173)) (lf 103916265447589) (lf 8855446076609906966728) (lf 1126035161941164210)) (node (node (lf 52231030431771) (lf 2031646) (lf 52231030431771) (lf 52231030431771)) (lf 68723570860085) (lf 139103322218715) (lf 141304359002353)) (node (node (lf 100616656707719) (lf 16644489270) (lf 100616656707719) (lf 100616656707719)) (lf 141300197728441) (lf 131407277777063) (lf 3424553)))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 1335431) (lf 1335431)) (node (lf 128104984289447) (lf 15033983072) (lf 128104984289447) (lf 128104984289447)) (lf 55530236715013) (lf 136905372803301)) (node (node (lf 112710479126669) (lf 3457383) (lf 112710479126669) (lf 112710479126669)) (lf 62125695672361) (lf 14027432077) (lf 140203773452463)) (node (node (lf 47832446984199) (lf 123155503644696) (lf 47832446984199) (lf 47832446984199)) (lf 7010591510958326464662) (lf 1540282755446358086) (lf 8523833403)) (node (node (lf 303139) (lf 2031779) (lf 303139) (lf 303139)) (lf 139101174472877) (lf 69825364451415) (lf 9482770506746634698944))) (node (node (node (lf 10000375941) (lf 3293509) (lf 10000375941) (lf 10000375941)) (node (lf 1925293) (lf 13422649416) (lf 1925293) (lf 1925293)) (lf 127007486189767) (lf 909419)) (node (node (lf 7674638247921714299016) (lf 3391859) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607917) (lf 14966989007) (lf 132507192107185)) (node (node (lf 828746454143238280) (lf 13087506460) (lf 828746454143238280) (lf 828746454143238280)) (lf 106115288703145) (lf 2040033) (lf 1711436585126035516)) (node (node (lf 88255274378863047984037892) (lf 16644374568) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 34638576148511) (lf 17248821457) (lf 3383707))) (node (node (node (lf 10134610055) (lf 3408215) (lf 10134610055) (lf 10134610055)) (node (lf 12685025453) (lf 15033262176) (lf 12685025453) (lf 12685025453)) (lf 13490512069) (lf 110016382146554406048989228)) (node (node (lf 29139004465171) (lf 3408255) (lf 29139004465171) (lf 29139004465171)) (lf 12550856883) (lf 62128917192777) (lf 679987)) (node (node (lf 6241624093) (lf 12214255646) (lf 6241624093) (lf 6241624093)) (lf 12819341499) (lf 14832853147) (lf 1720444884026638398)) (node (node (lf 30239724216359) (lf 138550545711156) (lf 30239724216359) (lf 30239724216359)) (lf 864796144299327662) (lf 1062977070778040516) (lf 3244321))) (node (node (node (lf 40134926082057) (lf 3440993) (lf 40134926082057) (lf 40134926082057)) (node (lf 7449600047) (lf 138553901154406) (lf 7449600047) (lf 7449600047)) (lf 1925325) (lf 69826572574823)) (node (node (lf 10537312389) (lf 123154966773776) (lf 10537312389) (lf 10537312389)) (lf 846777897163571348) (lf 6107619411) (lf 16712130743)) (node (node (lf 2080579601) (lf 12080930868) (lf 2080579601) (lf 2080579601)) (lf 68723839311901) (lf 16980386013) (lf 141304358969569)) (node (node (lf 127005875364007) (lf 13087801408) (lf 127005875364007) (lf 127005875364007)) (lf 9445602264933595545776) (lf 131407143297191) (lf 3162411)))) (node (node (node (node (lf 873787397950718084) (lf 3506487) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128104447385737) (lf 15436636262) (lf 128104447385737) (lf 128104447385737)) (lf 15369576645) (lf 136904835899561)) (node (node (lf 112711552966797) (lf 3211631) (lf 112711552966797) (lf 112711552966797)) (lf 62125695639569) (lf 15906480269) (lf 9372026984762365821102)) (node (node (lf 118209782161559) (lf 15771828248) (lf 118209782161559) (lf 118209782161559)) (lf 9076653869361651826838) (lf 14967038151) (lf 16980598971)) (node (node (lf 1368227) (lf 100066832859176) (lf 1368227) (lf 1368227)) (lf 139100905971869) (lf 69825364418591) (lf 3195139))) (node (node (node (lf 13221798021) (lf 3424585) (lf 13221798021) (lf 13221798021)) (node (lf 1532067) (lf 138551887888456) (lf 1532067) (lf 1532067)) (lf 127008023044231) (lf 1958123)) (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (lf 132504104607889) (lf 16040714439) (lf 141303419314385)) (node (node (lf 10404369013426501156891) (lf 125354795368476) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 136901614280857) (lf 2039961) (lf 141304224653533)) (node (node (lf 99517145063557) (lf 105565196386356) (lf 99517145063557) (lf 99517145063557)) (lf 69823216672815) (lf 106993846205060452603936802) (lf 3178773))) (node (node (node (lf 13355901063) (lf 3539287) (lf 13355901063) (lf 13355901063)) (node (lf 11611185293) (lf 138553498501216) (lf 11611185293) (lf 11611185293)) (lf 128106595147913) (lf 132507057823917)) (node (node (lf 10182728842672787832836) (lf 3539327) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1482805) (lf 132505178595529) (lf 2023635)) (node (node (lf 846763051944411276) (lf 13422362654) (lf 846763051944411276) (lf 846763051944411276)) (lf 12819325083) (lf 1810525) (lf 140204578824383)) (node (node (lf 56627600613383) (lf 13087719478) (lf 56627600613383) (lf 56627600613383)) (lf 35738356260913) (lf 1062977070777794724) (lf 3178789))) (node (node (node (lf 84122371432581) (lf 3539297) (lf 84122371432581) (lf 84122371432581)) (node (lf 11879702671) (lf 2031723) (lf 11879702671) (lf 11879702671)) (lf 1794243) (lf 69826572574767)) (node (node (lf 1237015) (lf 85772107743256) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 1794259) (lf 16577650871)) (node (node (lf 6510092319) (lf 1597603) (lf 6510092319) (lf 6510092319)) (lf 68723570745373) (lf 16980353229) (lf 141304358772929)) (node (node (lf 8486285992611741450374) (lf 125357211287616) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1153027620096901296) (lf 9076843046387410583718) (lf 3309867)))) (node (node (node (node (lf 4630585349) (lf 3211583) (lf 4630585349) (lf 4630585349)) (node (lf 8560118005452542083208) (lf 2031683) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15369543813) (lf 136904835670185)) (node (node (lf 96216999387271) (lf 3375473) (lf 96216999387271) (lf 96216999387271)) (lf 97318524493969) (lf 7449747535) (lf 1657386792662171728)) (node (node (lf 963870385950048390) (lf 139648178307096) (lf 963870385950048390) (lf 963870385950048390)) (lf 101717107974297) (lf 9076798001593970114710) (lf 9372081034554964132026)) (node (node (lf 29140078370853) (lf 109962437656616) (lf 29140078370853) (lf 29140078370853)) (lf 9298010295745849426076) (lf 140202833862863) (lf 3293443))) (node (node (node (lf 4764803079) (lf 3162443) (lf 4764803079) (lf 4764803079)) (node (lf 3288703013) (lf 14362173526) (lf 3288703013) (lf 3288703013)) (lf 40136939708425) (lf 68727060930661)) (node (node (lf 10134659219) (lf 3391869) (lf 10134659219) (lf 10134659219)) (lf 3691421747) (lf 16040714383) (lf 9445818464107209818288)) (node (node (lf 119857237680274) (lf 131951865233436) (lf 119857237680274) (lf 119857237680274)) (lf 136901614182553) (lf 1117015867253129368) (lf 1153060609606779068)) (node (node (lf 125905692565637) (lf 117659824472116) (lf 125905692565637) (lf 125905692565637)) (lf 96114251527134608856825886) (lf 59930162274341) (lf 3473689))) (node (node (node (lf 40133852209159) (lf 3490139) (lf 40133852209159) (lf 40133852209159)) (node (lf 15906218125) (lf 15772450916) (lf 15906218125) (lf 15906218125)) (lf 647245) (lf 139104127590605)) (node (node (lf 10537312403) (lf 10939924496) (lf 10537312403) (lf 10537312403)) (lf 1387137825643986964) (lf 132506252353741) (lf 2056371)) (node (node (lf 8117414155484147122316) (lf 15435874334) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 9224227824150620029082) (lf 68725987057693) (lf 9445881521099197104318)) (node (node (lf 88859811120685952352403462) (lf 125356540198966) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 141300197744829) (lf 1612349146651181126) (lf 3227943))) (node (node (node (lf 7379382255801213173892) (lf 3391845) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040452263) (lf 17047576702) (lf 16040452263) (lf 16040452263)) (lf 5436448837) (lf 110621361574202983892762670)) (node (node (lf 47830836387863) (lf 92369177608216) (lf 47830836387863) (lf 47830836387863)) (lf 1396149973036711958) (lf 1728661) (lf 17249018041)) (node (node (lf 6509797393) (lf 15033172003) (lf 6509797393) (lf 6509797393)) (lf 139101174472891) (lf 9298167940976811278492) (lf 141304224686305)) (node (node (lf 26940786647049) (lf 131954281152576) (lf 26940786647049) (lf 26940786647049)) (lf 811075) (lf 136904835916005) (lf 3211569))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc5a546c4270a1d 0xc4a187c30f0db2 0x6dc17a43178592 0x1c1c3a64a8f81da) (w 0x55a549c3b91523 0x8ea54ac25504ae 0x1d3254bc3c30792 0x230443f4a998d8e)) (q (w 0x26a54dc8a110ff 0x162428a4a9d8926 0x2a8619882ee953f 0x23344264aa38712) (w 0x1454553c833154b 0x2aae21384491553 0x205c2f186cd0601 0x21543d487ab111e))) (q (q (w 0x109c0ea851510a6 0x2ab6466880e8f53 0x22fa557c58d1525 0x2ace4368ab19182) (w 0x73c17e4ab58e4e 0x1fcc0d78227076e 0x1e6c3ca879d0fae 0x17ca3ebc0030f26)) (q (w 0x1d2a55bc6d90dc6 0xd4c0a14ab98cde 0xbfa1a9c15902c2 0x205c55dc74d0d92) (w 0x21543d387ab11a2 0x1b3c2884abd90a2 0x2b0615f82fe957f 0x1c4c39d4ac3821a)))) (q (q (q (w 0x2b1e46688ca958b 0x1cac3a68ac9917a 0x2282565c7070b2e 0x1a7c3938acd9562) (w 0x2b4606882dc959f 0x266254fc0ff153d 0x2b12569ca01067e 0x1dec4fa4ad58eca)) (q (w 0x1e1c5014ad78efa 0x1cea56ccad714ae 0x16d42ef4adb8da6 0x273429989bc95bb) (w 0x280429989f095bf 0x14dc29a8a3495c3 0x2b96299890a95c7 0x2ba65718ae79236))) (q (q (w 0x2bae389876b0e7d 0x280a576c33d15a5 0x2812577c7710eca 0x2bbe5778a8b0efa) (w 0x26ba578c8bb1081 0x2b4e5698aed0672 0x2baa576c7130e7d 0x23344354af38716)) (q (w 0x1ebc45686d095eb 0x201e45b8806915b 0x2a1c544876b1401 0x229c4294af795de) (w 0x2ab44014af9911e 0x2bf657a884c95f7 0x246a439c87510e5 0x2b4c47f89050676))))) (q (q (q (q (w 0x2c06363874895ff 0x1c4c39e4b038a1e 0x6e452f823a960b 0x1d32583c1950362) (w 0x1da45764b098752 0x1f1645d87c49617 0x8ea088c7b90221 0x3ac49347b98362)) (q (w 0x2c3e36c82ee961b 0xfda588c2a70475 0x203c17e4b138566 0x2c5e466889e962b) (w 0x3ac4e64b199112 0x2c7632987429637 0x119c3fb8869108d 0xb341774b1f844e))) (q (q (w 0x5a591c0e11643 0x12a45814b2581c2 0xe2c39f44a5894a 0x89c3d187f88953) (w 0x2c0e37983128ff3 0x1712593ca990a1d 0xe5c39f4b298d9a 0x2cb638b823a9657)) (q (w 0x8ea586c0e71619 0x23044024b2f849a 0x263c51080169663 0x15f432c87429443) (w 0x7a437a85f88afb 0x2cd61cb82ee9667 0x244259bc3cb0475 0x1d943814b398c7e)))) (q (q (q (w 0xcd43814b3b8dd2 0x6540cb821e967b 0x2d0631e8742967f 0x21f45a1c8cd1111) (w 0x2d1e386874c968b 0x89a5a4c7150aa9 0x15bc58547f78fee 0x2c5e58b88ca9617)) (q (w 0x2c5c3a54b4b8d4e 0xa9c0d88222969b 0x2d4654c8510969f 0x25564a48955002d) (w 0x6644b886f70629 0xb2459a4b53832e 0x2d561c883f6966b 0x2d5e219842f144d))) (q (q (w 0x230a5acc8071185 0x2d643954b5b916e 0x2c960798b2496bb 0x1caa5afc55f0e55) (w 0x2b243944b618aae 0x2d9633586bc96c7 0x1cac17e8aad1179 0x240a5b3c7070752)) (q (w 0x26d25b4c9010642 0x2da65b4832d066e 0xfb25b5c3a905f9 0x1f925b6c27b04e6) (w 0x8045b7c8051182 0x2dc60d2829505b6 0x23e25b9c4170ba5 0x5dc47c4b758b12)))))) (q (q (q (q (q (w 0x119c578889696ef 0x21545934af18cfa 0x205c3d387ab11a2 0xea42c382fd1026) (w 0x2de605988d8964f 0x23445bdc8b710a1 0x2c245bfc50f16fb 0x161c59386c90d9e)) (q (w 0x2e061d688f8964f 0x21bc5c1c8b7106d 0x2e1e3898758970b 0x2e2646888b71025) (w 0x2de25c5c74d05fa 0x20cc225805b00da 0xc0408688f896f3 0x133c5bc87af101e))) (q (q (w 0x9cc15f86c11232 0xc9c0fa89011206 0x2bfc48281fb0666 0x7340cb86ff16ee) (w 0x232c55788f8971b 0x240c5bc87af171f 0x9cc0f281ef11fe 0xeec1134b91899e)) (q (w 0x1b446c43bb8766 0x2de422582ad1727 0x22d43cd4b959066 0x2e6600187f3172f) (w 0x1d3405d810b0776 0x2134465850f0a2a 0x6411e8b950f5e 0xb3c47c80170476)))) (q (q (q (w 0x108c201831305a2 0x241c48a88fb122e 0x173c59c43bb8b0e 0xa2433484090d52) (w 0x227c5bc8b95088a 0x133c34c89171066 0xe841dd4b39923a 0x232c28a874d01ee)) (q (w 0x7d459c87af109a 0x1640cb842303f6 0x247438384cf0b0e 0x19dc12082988777) (w 0x1aa434f87290152 0x1ff441584130c7e 0x1564233883f0f2a 0x11142d5801f0aba))) (q (q (w 0x21ac44f88bd0896 0x24545c787af1066 0x1c1c2678587120e 0x174c12c86689673) (w 0x2ce44814b798b9e 0x2e441dd88ff03d2 0x11a4482877d123a 0x12b45c687030936)) (q (w 0x242c20184390972 0x1642f785ed0a66 0x24342f586eb0846 0xe5411d43bb8a46) (w 0x7a459389029673 0x2e4645b87e6971f 0xe0c59c4b959146 0xeea5cdc2ef1673))))) (q (q (q (q (w 0x2e0454843bb96ee 0x20cc3d788cb1703 0x24342c38423088a 0x161c4688b80973b) (w 0xc5cb88429703 0x19c27780bb08ce 0x1124287851500c2 0x2e043d3883710a2)) (q (w 0x23ec2118b9d0992 0x24342c38907122a 0x1d241d5867c972f 0x23e25cec7071522) (w 0x241c47d80030216 0x2e8631e8728973f 0x1e6c5cf80250409 0x2ec23388430f3a))) (q (q (w 0x2144287851509de 0x110c5c087a70fce 0x241c48a81cd0992 0x2e02221c91d0b0e) (w 0x1f9e00f844b1706 0x121c3d788bd0e4d 0x2e7423388cb090a 0x1e643ce88971086)) (q (w 0x2ec5cf87970f36 0x1c1c483891509de 0x1e9c5c040bb923a 0x2ec28a479990a2) (w 0x110c3f387990a1e 0x24342c38423172e 0x126c48588ff123a 0x2e3c02c84030872)))) (q (q (q (w 0x24643c28779120a 0x1c0c0e685d90776 0x10e425c84ad171a 0x242c291890d0806) (w 0x108c02c85ef0a66 0x16aa05dc5eb0dd6 0x22fc39543bb956a 0x2acc39544438f4a)) (q (w 0x1f9e57a880e8f33 0xbc255acb771209 0x107c5bc47b98f72 0x2e0615f82da95eb) (w 0x170a5c7c8b51085 0xb241784b978d8a 0x247c3b88ab4973b 0x12b45c687030176))) (q (q (w 0x148c48684390972 0x108c20185331216 0x17bc2f580590dd6 0x2e362c3850e8177) (w 0x173a5cfc2cb0475 0xafc17e4ba38cbe 0xe141cc823a974b 0x2ea60d285c4974f)) (q (w 0x3223d0c7a30f41 0x37400b40c9859a 0x2eae16786e68f47 0x23545d6c8730b55) (w 0x21525d7caaf0b1a 0x2ece40b8bb190ea 0x80206ec0dd1641 0xb3c11d4b21834a))))))) (q (q (q (q (q (q (w 0x2ede383872a976b 0x1c1c2c683b91715 0x2eee0ce82de9773 0xfca5dec3c107e1) (w 0x18fc4f24bbf86c2 0x197423d4bc193be 0x100c36086bb095a 0x270c1b689f68cbb)) (q (w 0x1cac31e863f0b9e 0x2a7c5214bc38e4e 0x94c35c4bc592ca 0xcec1e74bc78d82) (w 0x1c6c13d830703ea 0x10e425a87590ec2 0x65c20187030a66 0x145c3b04bc980b2))) (q (q (w 0x2f262918bc88a2f 0x2f225e5cbb30a29 0x2f262f785eb0dd6 0x2f36139820d03e9) (w 0x27ca5e7c71b0475 0x2f4e1938bd1830e 0x65c0fa833b17a1 0x6944df4bd397a6)) (q (w 0x27cc2e88333147a 0x81c1028295033a 0x112c41d87ab0fd6 0x290c334806f099e) (w 0x9cc0f286c11342 0x11a42568bd30452 0x29042998439144e 0x1640e684230806)))) (q (q (q (w 0x17ac39085ed0bde 0x1454082894e97a7 0x20cc3d7884d153e 0x108c267806f0896) (w 0x2f5e5d9830097ab 0x2f6608282bf0a2a 0x2f545edc53313b1 0x161c5ec8bdd932e)) (q (w 0x1eb441e4bdf8846 0x133c03788190896 0x41415f8a390602 0x2f7c4d989eb0a66) (w 0x161c5ea4bdf8846 0x2b7c4ca89d117c3 0x161c5ec4adf97be 0x2a144f289cb17bf))) (q (q (w 0x14cc21c84ad0d82 0xccc0fa827315be 0x65c2118403064e 0x27fa5f1c059039a) (w 0x1b045f2c9e5164e 0x100c2998439095a 0x2f544cc4be78846 0x2c9c5ee4bd595c2)) (q (w 0x7d41398be717aa 0x1640e681970846 0x5cc4a84bd58b0e 0x2f9e299843897bb) (w 0x2f8c5f4c18717b9 0x2f8e2f585ef17a6 0x1fac5f5c8751075 0x133c103844b17db))))) (q (q (q (q (w 0x2f644db4bef852a 0x2fc62c3818713a6 0x2f645f9c58912d5 0xcec5f889eb13a2) (w 0x2f4c5f181e9066a 0x1f0a5e9c1cd0846 0x148c5e947c38f5a 0x1bac3818bc90176)) (q (w 0x1e6c0014bc98bd6 0x1ebc58a4bd38f3a 0x9ec13983ee962b 0x2fc627486b897c7) (w 0x2fd613d827307e5 0x1aec360848d0cd5 0x2fe60378bee97ef 0x11225fdc4c10d81))) (q (q (w 0x2ed41894bfd80de 0xbb25dac19703de 0xb244e44bff8592 0x1fb63d687ec9803) (w 0x5a601c7ad1031 0xbbc5478c05859a 0x30260f2823a980f 0x26943c2863f1359)) (q (w 0x133c2254c0b9332 0x2032607c06f181b 0x2e6411347ad8f5a 0x30461908b9c9733) (w 0x89a609c4cf0889 0x210c23347f38fe6 0x305e1bd823a982b 0x30664ec8bb912ad)))) (q (q (q (w 0x306e1c983810475 0x3012603c335180e 0x301617a82ef036e 0x18ec36f83550f71) (w 0x229645388a48f73 0x30763b2876d1505 0x307454587791509 0x307e36f82f2983b)) (q (w 0x308640288c10f79 0x2c82611c87f1069 0x1fb41024c25852a 0x27fc0378c0d107a) (w 0xbba613c9f11332 0xac0414c29806a 0x30ae12a82ee8107 0x30b63be833b0e05))) (q (q (w 0x1efc617c8a71071 0x31e06382d49863 0x265a619c08702c1 0x2ffa61ac9d317f2) (w 0x5cc4ab4c378642 0x30ee19083169873 0x1f5a61ec6610ba1 0x5f44954c3f8346)) (q (w 0xa621c1871883 0x30fa3c9c7950f26 0xd43d14795834a 0xc8460d8c3705de) (w 0x229c3f447a38592 0x31165eb8512987f 0x1452623c105057e 0x18ec5e74c4981ee)))))) (q (q (q (q (q (w 0x65c0f787a2979f 0x65c60381f48f47 0x312e5dc8958980f 0xc4057818511d9) (w 0xbbc17a82cd002e 0x3136139827d032e 0x1e6c00181a30409 0x19d423388430f3a)) (q (w 0x6942e989f68f37 0xe9c181479d833a 0x313e389875a9087 0x25aa5e6c1971799) (w 0x276a628ca49153e 0x27ca629c9f3064e 0x3156502852317aa 0x290a62bc40317cd))) (q (q (w 0x2d5c36089a117f2 0x316621184ad0866 0x28e262dc52318ad 0x2f544d98c5d97f2) (w 0x2f5628581cd0846 0xb7a62fc1870175 0x14cc62e4c619842 0x317c5ee4c5d9366)) (q (w 0x6946134c638176 0x26644db89f70a66 0x14cc256843898cb 0x2a12633c4030d82) (w 0x12d45ec8b870b0e 0x14cc4f289cb0872 0x142c63384230806 0x213454f894e98d3)))) (q (q (q (w 0x31a46338a4298d7 0xec4147879498d3 0x81c10280f90202 0x203c3f5830105fa) (w 0x20cc41d87af0f56 0x292415f806f181a 0x26844ed89bf144e 0x1e56504897b147e)) (q (w 0x1e524bdc2bf0601 0x148c2998c6915be 0x7d413d8c4f0846 0x30b41998327179a) (w 0x65c375870318c6 0x17bc2f58059039a 0x2fe451347958176 0x2b7e4f98a431342))) (q (q (w 0x2eaa616ca9f1295 0x174427e823b0e62 0x309c0ce879d187a 0x1df44cc89b718ca) (w 0x11d40c385330ef2 0x100c29185330872 0x7340cb86eb0846 0x1e542f685eb00b2)) (q (w 0x1cc60f781e90176 0x278c4fe8b271481 0x26dc5ef89f28f3b 0x148c631c18713a6) (w 0x2ec0e684230e62 0x2922398c7950efa 0x7342118bd90a46 0x148c5f98a4898cb))))) (q (q (q (q (w 0x1d944e889eb18ca 0x2fce05d87950e62 0x30745f981e918b9 0x734211873115de) (w 0x1e543b287210176 0xcd459c8c048e63 0x31745f9c19703ca 0x108c5778c1d14fe)) (q (w 0x2c943b28721039a 0x3076201819700b2 0x317620185230871 0x108c0f78be117c9) (w 0xb245cd4be5839a 0x27625cdc19703ea 0x7bc5f28ae1164e 0x10cc56f86ff1736))) (q (q (w 0x734211853318ba 0x16459287790efa 0x1cc460e8403032e 0x2e6e0fd80bb0f2a) (w 0x2fe45f2c5331461 0x108c5cd89fd14ea 0x1de43be80bb039a 0x61c4cc4b9b8f2a)) (q (w 0x2fcc291879c97f3 0x30745cd8bf903d2 0x1e543be8731164a 0x7340cb84230806) (w 0x5a398c0bb00b2 0x1b941668509005a 0x6c412782f10446 0x5a3cacb25180a)))) (q (q (q (w 0xbc437381b709f2 0x15fc3ca8b9f164a 0x11a42398475180e 0x1ee429185330872) (w 0x7a40f28335180a 0x2c942f685eb0dd6 0x1e56201819700b2 0x1e8c3cec17d1249)) (q (w 0x1640cb840303ea 0x2c2460547b99356 0x1e9c45e88d10e52 0x213442881c10f5e) (w 0x2e3400b87070b0e 0x1d8c27684f91366 0x2e6e21184030dce 0x1eac40b88431295))) (q (q (w 0x2664616810510aa 0xbc45cd871f0ee2 0x26c42018b250846 0x210e1b089971356) (w 0x1e9c4688aaf1295 0x26cc2c3851510a2 0x108c42186df0ec6 0x10e425a84731362)) (q (w 0x26844cb81050806 0x2bc0c288e09087 0xb3404180170062 0x7bc42182ef05ea) (w 0x1ee4119827b04e6 0x148c21c84b9095a 0x17b42f781cd0dd6 0x65c02c8b250176)))))))) (q (q (q (q (q (q (q (w 0x26c45e485330806 0x2be39885a70f2a 0x1ee628986cf0601 0x26c45e486ff015d) (w 0x2be2d387310f2a 0x1bac38f86ff0ec1 0x12d423987310bde 0x210e02c84030872)) (q (w 0x2a0a428c41f0ba5 0x2f2462a885597aa 0x19ac35e878f15be 0x1d8c27c801710a2) (w 0xb8c17388430dce 0x73437584230666 0x2ec2f685ef0bd6 0x169c3988795032e))) (q (q (w 0x9cc13d82330452 0x12d4256846903de 0x8d429984030872 0x306451c42e380b2) (w 0x2ee45f089589087 0x1ebc4268c51178a 0x108c4218bfd1066 0x2a0c5f08aee95bf)) (q (w 0x2b7c5cdca47146e 0xe242bf85090812 0x19ac35e878f07aa 0xb343b1801710a2) (w 0xbc415e86df0dca 0x11cc2348b250b4e 0x100c21c84b5095a 0xf545cd4adf8e06)))) (q (q (q (w 0x25925cdc5a70f1e 0x2f845c68abd0772 0x2e7e21181050b0e 0x2564267855f175d) (w 0x2e7e5cf8a431266 0x2e7c5d7c17d1289 0x157c1dc8aca973f 0x28e45ab893112ae)) (q (w 0x1e3c1c48b9b173e 0x5c0e0866b0d7a 0x1b9c3b184ed09f2 0x12d4256846906c2) (w 0xb9438184030872 0x7bc29982e315be 0x8a411a827b04e6 0x2ec39885a7015e))) (q (q (w 0x1642f585ef0bda 0xb963758197039a 0x1ee25abc6cf0a25 0x309a3dcc80f109a) (w 0x1c7c3b8876d030e 0x1c0c56f819d05ca 0x65c375842305c6 0x17b42f785eb039a)) (q (w 0x169c39887950176 0x9ec1198229015e 0x10e423981ef04e6 0x16411a85330806) (w 0x1dc45f089ea85c7 0xb964ed8423186a 0x1e1456fc18713a5 0x27645e482e513ca))))) (q (q (q (q (w 0x2ec0e682e313d2 0x2bc2d387310f2a 0xb8e291853303de 0x315462c8c6710a9) (w 0x1bac37f8bc90ec2 0x1cc42f785eb039a 0x1642018439096a 0x7045b242e58176)) (q (w 0xb343b180170f1e 0x1c0c17782f50dbe 0x17bc2f586eb05ca 0x1cc43ca8197164a) (w 0x9cc13d82290b4e 0x12b423482e303de 0x100c2918439096a 0xb9602c82350a66))) (q (q (w 0x5cc4b58be112c9 0x20c5cd8843189a 0xbd43b88785057a 0xb941998be305de) (w 0xb8c2918439095a 0x2ec0e681ef0a66 0x100c0cb8059164a 0x2bc2d387310f2a)) (q (w 0x8ec1bd8c428107 0x14cc21c84750f46 0x304417782550a46 0x20c0fa83210592) (w 0x169c2018b250f2a 0x1cc405d8059032e 0x2be0d282048107 0xb8e5238bdf13d1)))) (q (q (q (w 0x312a172c05918ad 0x148c17182bf17be 0x108c0e680bb0e62 0x27642048c128f2b) (w 0x108c234842f16f2 0x2f9c419869913c6 0x17b42f580590806 0x108c63547a38e62)) (q (w 0x16c059484393b6 0x112c471828910ab 0x276426781850d52 0xb9425c84ad085e) (w 0x20cc44f87a31782 0xb8c34c88430f5e 0x108c0e680bb0e62 0x318a171c5230f2a))) (q (q (w 0x1e5417189e50f0a 0x2ec0e684230a46 0x23405842e38106 0xb74364872a8f2b) (w 0x1e8e3d28805117e 0xb9213ec27d0149 0x1dc456f42e58a46 0x1e9617180bb13d6)) (q (w 0x20165ec858912d1 0x27dc0938bbb0ba1 0x102431e863f088e 0x133c2d48bc30e4e) (w 0x22f4172842f13e2 0x1ee43d788031066 0x311c5ec81050d8e 0x17b42f581cd0846)))))) (q (q (q (q (q (w 0x280c15f80830176 0x148c4f948438e62 0x28143b689ff1086 0x210e3d282e318be) (w 0x674223812705bd 0x29945bc85d10812 0x22f4393863d0c7e 0x1ee43d788031066)) (q (w 0x41426786c70b52 0x292451c8c4717b2 0xb942348433085e 0x1e145778a7f150a) (w 0xafc42183d50ee2 0x73421182e30f4a 0x1cc405d85ed0bd6 0x4942258c3885c7))) (q (q (w 0x1e9c42688370a2a 0x16ac435886f0f5e 0x40c3cd42e58b0e 0x2e3428a874909e2) (w 0x1eac42688cb0fd6 0x303c419883b0f5e 0x25844a9894700de 0xb942ae85591296)) (q (w 0x1c1c0e68423099e 0x25ac4ac858712ae 0x14cc0b9896502e6 0x2ec3b887850a46) (w 0x2ea172c2e303d2 0x25a2172c2e517ba 0x20cc3d7884d153e 0x14cc5238a37181e)))) (q (q (q (w 0x26c43c28a830a46 0x2ec21182e51406 0xb9617181e90e62 0x26ca223c06f015d) (w 0x1b9a3cdc9a10b0e 0x25323d2c4f905a2 0x20e44538853153e 0x26543c289cb181e)) (q (w 0xb944df89b7137a 0x20c05d842318be 0x2532172c42f0866 0x16244a647a782e6) (w 0x7a417187a68f57 0xb8e04180bb05ca 0x291c0e6880513d1 0x1ebe0c38a0285cb))) (q (q (w 0x1c0c4e782e5064e 0x1bac21982e31792 0x1cc405d85eb0846 0x14dc02c8c5b0106) (w 0x2ee5538c0c8107 0x139a171c0770159 0xb9605980ab091e 0x203c398c8cd0fc5)) (q (w 0x203e03e80b2900b 0x1c9a41cc7790d81 0x14f421c48438c7e 0xd741ad86e690df) (w 0x191c1b98728917f 0x238e26485aa9197 0x21ba4e7cafd0b55 0x229c462486f896a))))) (q (q (q (q (w 0x309436487e90e52 0x1fa631f836d16e2 0x203a4edc387182d 0x157c1dd480f856a) (w 0x1d2458b86a0953f 0x2d9633b828b15fb 0x100c28b886f0ec1 0x2dc629d8a5890df)) (q (w 0x1c0c196833f03e9 0x65c5b8886f04f6 0x12d462d486f80b2 0x7d413d876116e3) (w 0x292a5cdc059032e 0x1ca431e863f0ba2 0xdb43dc88cd117a 0x28ec4e089f5020a))) (q (q (w 0x108c297890f13ba 0x2e7e2978a528f73 0x1ee45dcc52f14ad 0x1c4c5e7865d173e) (w 0x73431d87050e32 0x2bec16e47b9832e 0x1ee45b8875895f7 0x79459e8059179a)) (q (w 0x20c5cd820b0676 0x1bac2f585ed0bde 0x198c2e747b98a46 0x295c52987e91496) (w 0x2f1c4d189c113ea 0x10e4229844f0a72 0x1c645e784b508f6 0x145c3ad87610c76)))) (q (q (q (w 0xc9c1838321189e 0x7343dc81e903de 0x16420186eb032e 0x20c2f785ed0bd6) (w 0x114e2f586eb0e06 0x114c28bc52f14b1 0x17ac2f7808310de 0xc8438144538dd6)) (q (w 0x1ee624885d08bdb 0x81a28bc0830a2d 0x5c44ad47e9972a 0x1dc45b8c9f510df) (w 0x1dbc0418537121e 0x21f2229c4530a2e 0xeb43a64517919a 0x1b342e14b9b8b2e))) (q (q (w 0x22045e0c2df1777 0x230c41488b7101a 0x123435d480d9192 0x1bc1034bc38d82) (w 0x2d365a686a0978b 0x2f1e009800f0239 0x2f2621385970a29 0x144c5e6c6cb0bbd)) (q (w 0xfc415189da97ab 0xab454b4bdf87ea 0xbb25f0c3f107ee 0x94c39e86df049a) (w 0x2fce269844a97cf 0x1d22602c66f0e91 0x22dc4684b4b9696 0x8a411683d0980f))))))) (q (q (q (q (q (q (w 0x17fc2dc85f6982f 0x1408e4c198dd6 0x2340b04c1d800e 0x309e347823a984b) (w 0xfc413c824f0571 0x2d6c4404c2d87ea 0x30d61a7839c96b7 0x30da623c7ed0405)) (q (w 0xbd2614c2c91852 0x23aa625c3f7049a 0x276a626c06f00d2 0x8ea628c38b14fa) (w 0x175262ac37d071a 0x71c1764c578812 0xc5262cc22d0596 0x1a5a62fc05700b2))) (q (q (w 0x308c2244c63896e 0x319e12b816098cb 0x2c92634c6cb0bc5 0x16e42f94b258806) (w 0x31b645b88a298d7 0x1a9a637c88d0d42 0x31bc2f04c71913e 0x31be2da866f0c7e)) (q (w 0xc12639c5971525 0x234440a87510d92 0x223444788b7114e 0x31de15283f498eb) (w 0xfd41fb83c518a9 0x8ec62a8bbc98f3 0x2ef663c82af054a 0xc1263dc6c50bbd)))) (q (q (q (w 0x178441486cd1032 0x165c6398c7511ae 0x220240cc3b9021a 0x22dc40d4881916e) (w 0x29d21a6c34d1026 0x1cf2409ca310c32 0x301c446481b8c7a 0x2d2e3838b4a980f)) (q (w 0x223a639c8530a1d 0x1cc4444488f914e 0x222631f87288e63 0x2a4263ac4230bf5) (w 0x179c1884c7d8742 0x220a63fc3c70eb6 0x3ac1774883914e 0x320e02b85fa9903))) (q (q (w 0x1aa441bcc6d106d 0x31b603684d3089a 0x8ea642c27307e9 0xfdc1e083c5055e) (w 0x108c2fb4c8787e2 0x7bc1884c89839a 0x32361e0823a9917 0xc42647c56f0e85)) (q (w 0x1712648c6f3078e 0x194c39e4c938812 0x290c2138a32992b 0x145e28b884c992f) (w 0x17da426c275165d 0xb2c4264b2f809a 0x32661fb82ef05ea 0x20ee43a883b0895))))) (q (q (q (q (w 0x326e3938acd0d51 0x17ec64ec6db0eb5 0x1b8c1764c9f8de2 0x328e204844c9943) (w 0xbc2652c4d30899 0x9e43ad4ca78dc6 0x1e863d080029953 0x326a655c6f10be5)) (q (w 0x94c2ea4c9b8e0e 0x32be036844c995b 0xc42658c2a513b5 0xc52642c3c5190a) (w 0xf144ed4cb383e6 0x206265ac3f707ea 0x109c2f248198cde 0xf461a783d0996f))) (q (q (w 0x2cda1d6c3ad1595 0x7041784b37879a 0x32ee13f83109973 0x1bcc38983cd0eb6) (w 0xc5c13d8314997b 0x20dc2254cbf8592 0x134c33786a71983 0x33162da85e09987)) (q (w 0xf42645c6f51915 0xbc21e8c317197e 0x1408f4c2b9856 0x20a44134cbf800e) (w 0x331e1d08310904f 0xc5a664c273061d 0xc40b04ccb966e 0x109c2da85e2999b)))) (q (q (q (w 0x2e6c5be8510999f 0xbba5bec7070b2e 0x332a1e8c2c907a2 0xa5c48c4ccb8de6) (w 0x1bcc18b4cd191b2 0x32f459c4317878e 0x2f3c3ad4cbd8592 0x12c02880aa99a7)) (q (w 0x335e02a831099ab 0x173a446c8b71119 0x2f3a45bc655082a 0xdfc11d4cd984f2) (w 0x8cc1cf4cdb871e 0x9e4627439f8452 0x1b7c3ad4cdd99b6 0xf1466483f499bf))) (q (q (w 0x3386553844a9993 0x2f3a5b1cb631521 0x338e3b0875d0d12 0x1c1417f83a10eb9) (w 0x2e3c4164ce58d92 0x32c46434b8f88ce 0xabc1fb4cb1996a 0x1b6c2ea4cb5870e)) (q (w 0x1b7c31a873c99cf 0xe2c1f882ef1932 0x1d7c36987609933 0x257c08689e08ebf) (w 0xb24166811e8ec3 0x33ae2cb8a9099d3 0x33b60188257038d 0x9f254ec0331539)))))) (q (q (q (q (q (w 0x654676405180a2 0xb560cc82d484fb 0x1a5238fc63b0e3d 0x101c2dd46958c6e) (w 0x10e620184388b77 0x7d2210c4010841 0x65c0fc41f5832e 0x7de0cb81f683f3)) (q (w 0x199234bc6370d2d 0x18d433346658c6a 0x19a631a86688ccf 0x71a335c6350cd5) (w 0x6540e141c7832a 0x7260ca81c88387 0x7120e5c1950395 0x1bbc61d41c5832a))) (q (q (w 0x31e1ad80c69877 0xc5a1adc6ef0bd9 0x65442643178636 0x213631b8c628bdb) (w 0x1942551c0e51545 0x18b432746518c5a 0x77e0c881de8c9f 0x104a0c8c19103b9)) (q (w 0xfe420841dd87f2 0x104e317867e8823 0x16da33ec62f0cf9 0x63c0d745b78c62) (w 0x19fe1978b4e835f 0x2f225a7c3211851 0xe545f34bc981fe 0x2ed637a8bb4872b)))) (q (q (q (w 0x316232ec22f0cb9 0x164c2524237846e 0x2f9e14b8c6c894b 0x31fa1f4c3e919b9) (w 0x63c3eb4c298de6 0x1e7e3cf8002831f 0x2f2001c7970005 0x1ecc05e47978f62)) (q (w 0x2f63da80bc8f63 0x89a3d9c7ef044d 0x1fd411347b58fe2 0x92e3fd824a844f) (w 0x119a3ebc83f08cd 0x211423347ef9082 0x1fd642384668fe3 0x12aa233c84908cd))) (q (q (w 0x21642a444ab9096 0x20fe42d85488ff7 0x1522420c85f0a91 0x21e42db454990ba) (w 0x16de43d85b6908b 0x1b42423c8af0da1 0x22c436848499166 0x1e5e46687968da3)) (q (w 0x1fea255c8cd0955 0x230441f47fb919a 0x211e4608846907f 0x1f02125c8a70495) (w 0x21d43e547c190ea 0x1ec643a87b08f97 0x2f2420c8751081 0x22e43d940bd9052))))) (q (q (q (q (w 0x1f5e45c87d68f67 0x1ed2001c8bb0005 0x22ec3f747b59176 0x1f6645a87d88fdf) (w 0x20b23efc8b50fbd 0x22d44224829916a 0x89e44d8226905b 0x1f223f8c89b0fe1)) (q (w 0x21a43e947c990d2 0x20be434882e8fa7 0x1fd23cfc8690f3d 0x208c3ea47f590d2) (w 0x200641188008fab 0x5a411ca19002d 0x101400b447188e2 0x10062008016880b))) (q (q (w 0x5a201c403002d 0x11ac00b4407880e 0x11de23b801688d7 0x5a422c99d002d) (w 0x27bc00b484b9426 0x216e50e801690b3 0x5a42eca0b002d 0x285c00b485f93ae)) (q (w 0x21d6484801690d3 0x5a43cca0f002d 0x23a400b487b9376 0x5e49780169137) (w 0x11ea00ac01508f5 0x2c23d48a792ee 0x46008847a8017 0x208a23dc989114d)))) (q (q (q (w 0x66c2dd48239312 0x31e0cc80c68b77 0x16da203c19b080d 0x64c41645b78326) (w 0x20b64b688448327 0x2162422c9831095 0x262c42d484b92e6 0x216e4be885c90b3)) (q (w 0x21a242ec97110bd 0x23f443a485f930a 0x21d64c0887890d3 0x226a43cc96f10f5) (w 0x248c00b487b91be 0x226e5da830e802f 0x2f021f4c3dd07d1 0x6942e348a7834a))) (q (q (w 0x69459482da915f 0xb0c1608b989163 0x22ce17082dd0346 0x22c6598887f1161) (w 0x2c00880151441 0x21fc2e148b594f2 0x45408984009173 0x4540898a209177)) (q (w 0x22045dd82da9183 0x1ca446488c30f5a 0xbfa466c1a50c7e 0x17da1d3c3a7021a) (w 0x23a60f488df8dea 0x242646b8c0305fd 0x199c497c25d0e7d 0xaee13a82ba92df))))))))) (q (q (q (q (q (q (q (q (w 0x1c6c615839d05dd 0x2cdc581439d8dbe 0x1d7414183ce92ef 0x2f4a4cec713170e) (w 0x144428a84f10852 0x16542c887f49377 0x27be0db82f093af 0x2b0a4b7c96f0e75)) (q (w 0x1aa2505c2bf15f6 0x284e1048a0f972a 0x336250bc06909aa 0xa5c50b4a19849e) (w 0x202444185c2942f 0x69446682db0d8a 0xf241fa4a1d8c7e 0xfa666d83e9172b))) (q (q (w 0xfc415182ad1919 0xf141fa4bb587ee 0x2ed466d82a31783 0x318e204850898b3) (w 0x28721f4c3e907e1 0xbb2466c8cd0d92 0x8dc1658a1d806a 0xe5413a823b046f)) (q (w 0xe5664c83f707e2 0xbd4636c27d02c1 0x170c362872698ff 0x1132646c87f1562) (w 0x9643334c99899e 0x1cfc176849519b3 0x337636986d90e7a 0x1d0c39f82531659)))) (q (q (q (w 0x7440eb8b98965b 0x33be389875c99db 0x71a1cac38b0729 0xbb4177803504b2) (w 0x33c63a1873f0dbe 0x8de165823705dd 0x33ce15682a30475 0x178207cc0f917a5)) (q (w 0x33d62da866f03aa 0x131e26384cd08cd 0x199c266c6df0e81 0x9f4046808f05e6) (w 0x7546624cf782c2 0x19b42c0875899f3 0x29e467988f499f7 0x22543284cfd931e))) (q (q (w 0xb1c17f46518fea 0x253c1e3896a99ff 0x340e18d8bfe9a03 0x341639e84950ccd) (w 0x178a683c7170e7d 0xee44b34d0983aa 0x343624a873e9a17 0x343e2da866f0bbd)) (q (w 0x2c00880151095 0x34460e983009097 0xc4a689c76b19dd 0xecc3a64d158636) (w 0x3e608080f88767 0x2aea07ec0fd05fd 0x21dc4358c03158e 0x288c31f85c08203))))) (q (q (q (q (w 0x2aee1fc83ff1422 0x29ea68bc1731241 0x29ee31686330e52 0x208268cc7071111) (w 0x346e1a483bf044e 0x108268ec17312d1 0x1424249c4930066 0x1c9a68fc0f102c2)) (q (w 0x1c2c3954d218c66 0x34960b989669a47 0x349e13382690e95 0xd12694c76b1609) (w 0x34ae17a82f30592 0x34b614d87b30ff9 0x20c2697c0230b8d 0xbba698c4110f42))) (q (q (w 0xa6a699c2c90636 0x18c42e14d358ffa 0xfbc1c38ce28c63 0x34de3ba831b078e) (w 0x34e613382650605 0x348217ec26705f9 0x10c2f14d218c5a 0x9a41328cc48087)) (q (w 0x34f61c58d329a77 0x1042021c0410085 0x1a043604d3f88fe 0x350e2da85c09a83) (w 0x3052697c1a71a5d 0x2ffa6a2c4c90986 0x1cfa6a3c31b0716 0x1d226a4c2f30dbe)))) (q (q (q (w 0x27fa6a5c6330c5e 0x2a126a6c7670ed6 0x35366a68a050f02 0x2a0c50187751515) (w 0x1a043af4d4d9a9a 0x35462da80429a9f 0x112a6a9c4f50a11 0x18b43184d5580de)) (q (w 0x193412087288c63 0x34561648d149aaf 0x10026acc4c30895 0x2e5c6ab4d5b806e) (w 0x841024d578c9a 0x5400888449abb 0x1bdc68a4d5f8016 0xe2c4c88c509a2b))) (q (q (w 0x31b66368d2a98a3 0x212a6adc1951ab5 0x226433e484b93fa 0x358e2bd89209ac3) (w 0x193a6b2c687170d 0x17ca327c7f5112a 0x338a44ac68503de 0x1bcc1e38d37055e)) (q (w 0x4442d4d378eea 0x359e52080150016 0x11326b4c17312b1 0x2a5c6694b85970a) (w 0x334e3ba82af054a 0x34ca6b5c40f0891 0x22d26b6c38901e2 0x128c2f14d6f8aee)))))) (q (q (q (q (q (w 0x35c60ea85b519f2 0x8ea6b9c66d0e91 0x1c5c2fb85f104fe 0x1d0c39f865b0db6) (w 0x35de5c48aae9aeb 0x34926bcc7170e79 0x2d3c0e34d7b8a46 0x17e26bec32117fe)) (q (w 0x10242244d7f8d0a 0x360e0088d5a9b03 0x17ca6c2c00b0841 0x1db434087590db6) (w 0x1b6c2f84d878c06 0x361c34080830eb2 0x224a6c3c76d0c06 0x2c543f14d899806))) (q (q (w 0x362e3b28b04962b 0x1d8a6c6c63f0d51 0xa9411d4d8f896e 0x1d6453f42af855e) (w 0x6541764d918c76 0x18dc6c84d938332 0x2e165c285aa9b23 0xeea6cac38905e9)) (q (w 0x1c243934d978e0e 0x17c413f81f49b33 0x18e42dd4d9b8bee 0x287650e82ee8b77) (w 0x362a6cec2830d29 0xd8440d4d0d9a1a 0x367e2a6871e9037 0x5826d0c7070e91)))) (q (q (q (w 0x1a243ad4da3811e 0x19642bb8ac49b4b 0x3c460d82ee9b4f 0x9f437282f29b53) (w 0x35ee6bd8d689b57 0xbd26d6c4b10d2d 0x192c2e04daf8a0a 0x1244210464b8816)) (q (w 0xfec1fc84449b63 0x3e40ed83009b67 0x36d63fb87f30f3e 0xfec1fc8445140d) (w 0x17c422985f29b6f 0x1ca2229c6e90e8a 0x147421c4db986da 0x50a28ec057096a))) (q (q (w 0x17342844dbb8186 0x2cc013809c9b7b 0x3dc187409d8162 0x2b3a6e0c1cd1b7f) (w 0x2bf26e1c66f0e0e 0x2d3257ec66f0e0e 0x312a5a6c63f0e0e 0x312e3bb8a97070e)) (q (w 0x1cea6e2c6f3189d 0x194c39d4dc78efe 0xf1c37983e89b93 0x336c1578bc087d3) (w 0x32ca643cc8706fe 0x155c5654cb38dea 0x1bc43408cd29b97 0x330e2138cc29b9b))))) (q (q (q (q (w 0x1442597c04b165d 0x1abc6944dcf8d8e 0x313c3448cdb07de 0x1c1c22188ce8d5f) (w 0x37462af83751522 0x313a1f4c76b07d1 0x1e046434dd38ed6 0x32d454b83f0990f)) (q (w 0x2d6e5ad872e9bab 0x375e1788c2b038d 0x1742634cc691519 0x1c0a6ecc657037a) (w 0x180c3814ddb8dd6 0x17ca6efc6eb1bbb 0x17426f0c5f10106 0x183c3814de38b72))) (q (q (w 0x17fc2dc85ce9bcb 0x32ea6f4c63d1bcf 0x7cc60c4cbb8506 0x1bbc66b8c3a9bd7) (w 0x1de46f24cd78592 0x1d9465e873e9bdb 0x109c28a4def8e26 0x1a3c66f8c909be3)) (q (w 0x1540fb4df383de 0xe442bd8aea9beb 0x37e614486a09bef 0x1bac2ff85b91bc1) (w 0x1bac2ff87029bf7 0x37fe33a87489bfb 0x26ec07d81030f41 0xfba700cc1508ce)))) (q (q (q (w 0x12942554e0384a6 0x2b1c5528675084a 0x12ae57c85de894b 0x2b6c6f64e058a2a) (w 0x33cc1fb4adb8ca6 0x382657c85e29c0f 0x301458bcb170d3d 0x1ba46774e0b8cde)) (q (w 0x1d7465d8bce9c1b 0x1d72707cb370ebe 0x1ac6614e118ee2 0x38560358ca49c27) (w 0x2f565528b4317a9 0x1d2a70bc8330895 0x16d42e14e19980e 0x387608285129c37))) (q (q (w 0x1b9a589c32f1625 0xdb44664e1f8b72 0xbbc1668d5a9c43 0xe9c4a94e2385ea) (w 0x388e71185089c4b 0x2af2713c52f1419 0x266a714c5870752 0x180c30d8a151a12)) (q (w 0xfec22284cf1436 0x223c61783ff07f2 0x241a716c7031c57 0x1df42544e2f8a6e) (w 0x144c08689529c63 0x17c2719c3fd07f6 0x1a043ac4e35885e 0x2541a94e378de2))))))) (q (q (q (q (q (q (w 0x38e62cf875e812b 0x1d0a71dc2590385 0xfec6844e3d8722 0xe4439f4e3f87fe) (w 0x6e419782f49c83 0x39162bd87409c87 0x38ba723c533140d 0x5f44834e499c3a)) (q (w 0xccc1774e4b867a 0x3f615f80fc9c9b 0x287a706c7651c19 0x220c2e24e4f8a6e) (w 0x61c4f64e519012 0xd741ab875c9ca7 0x2c263838b089cab 0x266a72bcbb10da1))) (q (q (w 0xee407e4e5997fa 0xff415f86d081fb 0x50a72dc70707fe 0x2a6c34f4e5d8aa2) (w 0x198c0e14e5f8b82 0x281c7158c729cc3 0x31ce1fe83fb0c12 0x398e2248aa71c39)) (q (w 0xcdc4cd890700de 0xfe41fe83fb066a 0x399e58489ec9ccb 0x286a729c3331ca5) (w 0x15ec1c88a11163a 0x266c4968ba9181e 0xea44f6833b1c96 0xafc72d82ff1446)))) (q (q (q (w 0x21fc6178e531372 0x214c5d887031806 0x4146398857109e 0x28344838587171a) (w 0xfec503852f0a6e 0x1bac1ff83f907fa 0x281a496c5331412 0x3962508c5391cca)) (q (w 0x281c50887030c16 0x30bc37583f90a72 0xfec1fe8e1d10a6 0x281c7298e2c9423) (w 0x214c5088a0d0a66 0x28241fe83fb1c3a 0x27b2508ce2f0dd6 0x303c4cd833b1c4a))) (q (q (w 0x214c61786811436 0xff470e88571806 0x1b6c2294ba987f6 0x38ac3818ba90eb6) (w 0x14cc2978a07141a 0x214c60182ff0742 0x241c0828e1d10ae 0x28444dc82bf0a6e)) (q (w 0xff41fd892d144a 0x2aea496c6eb1412 0xfe41fd84451846 0x28466098a1a9373) (w 0x1de43c28e671445 0x2ec461788d51422 0xfec2c38b8d10a6 0x3922508c3f907fa))))) (q (q (q (q (w 0x133c6d98833154a 0x2844512876d1436 0x2824508c3fd07f6 0x391c4ea8523125a) (w 0x36743ae492d9c4e 0x105c2e74a238eb2 0x22445d88e32944b 0xad43604abb9c7e)) (q (w 0x133c33688e71436 0x11142ef84c109a2 0x38ac1ff83f907f6 0x38cc4298c2f111e) (w 0x14cc5038abb1336 0x28544ea85231412 0x2c221fcce27125a 0x284472348e78b0e))) (q (q (w 0x266e15f82dc925b 0x2824713892d07f1 0x8821fcc9d50a46 0x16c2496c0750672) (w 0xfe450f49d58ae2 0x28261c4815a87f3 0x19a2508c6531af1 0x16e42e94a1584be)) (q (w 0x12bc258875e9437 0xafc1d482fe9577 0x31ce12e86689753 0x36da6bcc2950d4d) (w 0x281c2678a8d154e 0x30bc2224d9d87fa 0x1bec1774db390a6 0x75459346fb8db2)))) (q (q (q (w 0x389604780b4964f 0x1892713c3330e05 0x38ec2e74e2b83f6 0x7a410f4e2d8ba6) (w 0x38ce26085b09c5f 0xc6271dc77f1639 0x1d9c39d4e3f8dee 0x1c0a723c7130ca6)) (q (w 0xf1c1874e498ef2 0x15bc3b48ac49c97 0x39660f483149ca7 0x34f272dc6e30629) (w 0x380c5824e6581d6 0x399e3018e489c07 0x77a6b2c59f1ac9 0xc741774e698fbe))) (q (q (w 0xc740dc8b9c9cd7 0x39be28385d29cdb 0x2e2a738cabf0601 0xea43838b670b52) (w 0x39ce13c869696cf 0x1aea588c29d1621 0x1d0c5d386850542 0x79415082209ceb)) (q (w 0x39e637a83109cef 0x2eaa73dc6f10be1 0x1bc42fc4bab8dea 0xedc58f4e7d8d02) (w 0xdc0e14e7f8762 0x3a0e2e782551d03 0x1cec36d8e858ba2 0x3a1e3bc8653163a)))))) (q (q (q (q (q (w 0x112a744c5b911d1 0x3c41784125824a 0x2dda745c2c90642 0x1e043a14e8d830e) (w 0x544344e8f8722 0x3a4648b800b0022 0x3a4e27c80e10191 0xbfa6e2cb371b89)) (q (w 0x2a945568105157e 0x9741a7823a9d2b 0x2d7a74bc73f0e76 0x1caa5afc70706ea) (w 0x3a46154e9986e6 0x3a7633185d49d37 0x6ba744c6011d11 0x1e7c3ec810f1a22))) (q (q (w 0x1cba3ecc7f70fe6 0x2cc41b982db048e 0x1b7c6424e9f9562 0x3a8e2c38b509d43) (w 0x25fa752c63f0b85 0x21ac2d5497f8a5e 0x3aa641283d89d4f 0x109c6678af90a29)) (q (w 0x251c0b9897e9d57 0x251c29b88fa928f 0x251e07989ee91f7 0x142247dc8fb1319) (w 0x7bc635497f9926 0x27be31e85c2931b 0x1cea580cb010a21 0x1b941784c6b8ade)))) (q (q (q (w 0x1a043788c4e9d5b 0x3ac65c4874a9d5f 0x1c0a759c76d0e05 0x1d223b7c6e90ede) (w 0x389a75ac7070b0e 0x7946bf4eb78ee2 0x276c54b8c769aff 0x10e263bcdd5196a)) (q (w 0x37562f98cb5896e 0x114a75cc66d0d3d 0xb3c1884ebb8d02 0x3afe3d682da9d7b) (w 0x199a5a0c3611681 0x379a760c49704be 0x1b742844ec38a06 0x3b1e3448cda9d8b))) (q (q (w 0x374a4c6c6f51319 0x3772764c6f3078e 0x180c75d4ddd8eda 0x15f61c8857c9d77) (w 0x241a603cc071809 0xffc2db49079c9e 0x64e1ff81928b6f 0x335a1ffc4971429)) (q (w 0x1d9c7574a158642 0x393e3748eb699af 0x15f26eec6f11bb9 0x1bc46c3457d8f02) (w 0x37863758de09b0f 0x387a708c6e91c21 0x1de456d4eaf8dd6 0x39de3038e7695b7))))) (q (q (q (q (w 0xe726bfc6071afd 0x1c4c686439d8e26 0x32c618d8cb09a1b 0x37ba328c62d0ca1) (w 0x1dd463b4def8642 0x37ce37a8df298ef 0x355a62cc78318b1 0x164c2524d57847e)) (q (w 0x383e3798e0e894b 0x39d2357c76b0d5d 0x1b542fc4e758c0e 0x1d9468645f58bea) (w 0x34361e68df28bf3 0x12926f9c60f1d0d 0x6c46a344a5898a 0xd9c1b98d2c9d0f))) (q (q (w 0x1b746de4eb791f6 0x15ec39f87431a92 0x360a6dec0f1072e 0x1164360868b002a) (w 0x199c21082150422 0x8ec01b8491038e 0x65412c850905de 0x1b7436f87170e2a)) (q (w 0x2cac6a487430c76 0x8462bd80f1072e 0x2cae6268b931215 0x1d0c5c9cec102c1) (w 0x2e40218b989a93 0xb7c16d82670692 0x1eb45d283010402 0x75415f8c030fda)))) (q (q (q (w 0x90416d4b9991f6 0x1fb43d68b990402 0x8025ccc1d5057e 0x75469d826f162a) (w 0x2e43cf4b1599f2 0x171418080230086 0x2cc443f8aad05be 0xfe415f87e50fc6)) (q (w 0x7540d285b505ee 0x6c16f404391f6 0xfe415f87ad1732 0x121c2084b9985ee) (w 0x17142e1801f087e 0x10c1028b99110e 0x7542f187f7105e 0x69415f8b150b6a))) (q (q (w 0x34ee47d8cf90c5e 0x13ce38884f31091 0x121c60a88290821 0x10442798d308823) (w 0x10fc24382431a76 0x2e6444385c50b86 0x18bc6b882f707f2 0x81401f820119f2)) (q (w 0x23ec2da81d50bc6 0x10fe0d682de8823 0x13ce377832b0e05 0x842388c61b1c91) (w 0x15ec1cb8779163a 0x2e665ee89f49093 0x14bc4fa88491885 0x2ab45528e709093)))))))) (q (q (q (q (q (q (q (w 0x2126424890499f3 0x21225fdc66d17f5 0x3ec28948498a6e 0x13ca698c42709e2) (w 0x394416f4d718c36 0x394630b821a9b07 0x16d4765c4270bbd 0x3b3e08281289d9b)) (q (w 0x14426afca5f1abd 0x79c10f4ed181f6 0x219c2cc407580ea 0x109c28945998fde) (w 0x102c32085c090cf 0x113c2844ed38d96 0x3dc755444f964a 0x251c1648cbe9dab))) (q (q (w 0x3ac03d8525025e 0x162452449478662 0x161c4b54a498b1a 0x2502524ca4912b2) (w 0x3b664b38ed782da 0x29e276dc3890a6e 0x24b45104edd8a6e 0x3ac17782cd0a6e)) (q (w 0x2882496c29d0662 0xbbc166853703c6 0x320a76fc0eb0662 0x4bc1f6811f0506) (w 0x3b7c49682170c42 0x149429a8947053a 0x1b646998e430a6e 0xbd417782cd0dc6)))) (q (q (q (w 0x47e19880eb1db6 0x364c08f8a790475 0xbd40d882ef0596 0x14dc0758edb0662) (w 0x203c35b8220823f 0x5d447a421780fa 0x85c407c9670c43 0xcc41f68b6d0502)) (q (w 0xb2c11d82b30a6e 0x6c408f8edd05de 0x3b6c6c980eb05ea 0x3b6c08f8b130662) (w 0x165c1dc8b50823f 0x2e5c4444217821a 0x14dc08f8a54925b 0x251e5ad8e1a823f))) (q (q (w 0x2c4e46e817f1241 0x2c4c0b6817511b5 0x17ec31b8c269627 0x33cc4754b5b8de2) (w 0x2e5e26784d51462 0x2d9e15f836d16cd 0x44005801510f5 0x1d945c348f191e2)) (q (w 0x320e3638dfe984f 0x19426ffc87f114d 0x194634f86a70486 0x2c7a721c2c91cd5) (w 0x17142e184870c86 0x4341814e6b91f6 0x163c3a44edb8772 0x16442884edf8e1a))))) (q (q (q (q (w 0x164c58f4ee181fe 0x1422771c8fb0b1e 0x23ec4594ee58dc2 0x33b647d8cec9167) (w 0xa3c9c8fb0f25 0x23ec3d0400391f6 0x2f4e47d8bd28f43 0x1fda3cfc8fb0f3d)) (q (w 0x23ec3fc47f791f6 0x1fce47d87f28ff3 0x1ed23d9c8fb0f65 0x23ec11347b591f6) (w 0x26ee47d89ba844f 0x34b258fc8fb163d 0x23ec68d4d2d91f6 0x3e647d80f89a37))) (q (q (w 0x38026dac8fb1b69 0x23ec73f4e0191f6 0x1f6647d87d89cff 0x291247dc54b0b45) (w 0x2432292c91b0a4a 0x1494773c5230a6e 0x2c7c20585c09dd3 0x3bb629b89189dd7)) (q (w 0x2882777c7791ae1 0xc5206cc0d901c6 0x1f840c84ef19182 0x1bbc7244ef38f3e) (w 0xc5277ac903123a 0x18042f94ef7956e 0x57a77cc5b903d2 0x1e7c3ed4efb8286)))) (q (q (q (w 0x1ba44f541af835e 0x309a3edc4f30e06 0x133c3534efd8dd2 0x1ba43758a709dff) (w 0x2c00888749e03 0x119a781ca51002a 0x31541fb4f058f42 0x152c25d8e909e0f)) (q (w 0x3c2e374891a9e13 0x1dac6e98f0919dd 0xe2c6948af3092a 0xccc6d74f099e16) (w 0x2a5c12c8af31236 0x34a448b88fd1e12 0x2b0c47c4af38716 0x34a61d083c71206))) (q (q (w 0x19ec1db8eb11749 0x69416f4daf83b2 0x374a785c2bf1e13 0xac10d4ec79d8e) (w 0x9740b04f0d8442 0x65c6044f0f84be 0x1702788c5f51813 0x21842b14c6598ca)) (q (w 0x840d74f138fae 0x2aa0d7c2db05ba 0x3c5603b8cf30112 0x4420dfc1bf0bad) (w 0xc745ff41118006 0x16142c18c149e2f 0x3a418f8cb89e33 0x3c7659b87629e37)))))) (q (q (q (q (q (w 0xd7a72cc6f51cb1 0x16aa78fc6db0dc6 0x161c5cb855f0202 0x14bc5208f03020a) (w 0x11bc11c89890a46 0x4061d0847908ea 0x182408080f11279 0x8bc3058d7d13c6)) (q (w 0x18d431d873d14fa 0x389c3018a751bfa 0xf7417a86eb07c6 0x11e429b8e9107c2) (w 0x17ea080c47508de 0x71c00281f518ba 0x18e411a8637045e 0x3c0a62ec4750dd6))) (q (q (w 0x14ac2938e911af6 0x11e423a846f0a16 0x14ac29785a28a57 0x35f462e81011b22) (w 0x389c6fe86090c16 0xf8423c8475045e 0x40637583dd07c6 0x3c8615f810505fd)) (q (w 0x3c8e2cb80ff0a21 0x18fc03781a51425 0x182c53a89ab172e 0x28c453e8d5f0c06) (w 0x37f46ed8e911e06 0x14dc29785330e7a 0x8e44c4863b0512 0x18d423c847508de)))) (q (q (q (w 0x27241ee83e307c2 0x18ec39e41018202 0x1bd477c4a138c6a 0x3c9e02684389e4b) (w 0x822794c5fd0be5 0x40453c4f2b834a 0x17cc02c85f08203 0x3642796c6390c6e)) (q (w 0x364623c84750b46 0x208e08981151045 0x2fc2797c1d51749 0x11d42378637056e) (w 0x1c1c55c4bf18c6a 0x3cc62c689629573 0x289631c86351449 0x36425a6c66f1699))) (q (q (w 0x29fc37485230a5e 0xf8c1d08289169a 0x2d3653c810114d2 0x359a799c16f12c5) (w 0x3ccc4784f358a46 0x3a445a68a75056e 0x11bc23a84791dba 0xf8c1ee8a1314fa)) (q (w 0x19bc7588f20969b 0x272453f8a410e0e 0x278c58386e90dda 0x13cc53a85d10e06) (w 0x8e411a82b30c2e 0xf841d086390c6a 0x11d423c8edd1d22 0x29f40808a6908de))))) (q (q (q (q (w 0x297c1f183dd1426 0x1742583ca79169a 0x2f140ce8a310c2a 0x3ac631c86350402) (w 0x2ab418181051e69 0x11bc0ea8eb10fc6 0x3ac61d0847908ea 0x359c293c52714a1)) (q (w 0x2dec4528bc91dfe 0x1d2c51888d111a6 0x1c0c383866f0c2a 0xf1c3778a7f12c6) (w 0x11d42378eb113c6 0x284c53e83a108f2 0x116429784e88e97 0xadc30786b90b9e))) (q (q (w 0x2c1c4d5874b14ea 0x3a4453c8b4d14be 0xf740808a691dba 0x18dc14483e107c6) (w 0x18d423c847508de 0x14bc5f841018c72 0x183c2e786b908b2 0x18e431a86370f0a)) (q (w 0xf860ce8c5687bb 0x29e21eec3dd14f1 0x8040ce85d10dfa 0x11664d586390c6a) (w 0x105c35cc6fd0c4d 0x1bc5128a308e97 0x174401b88231d22 0x11e423a846f0e96)))) (q (q (q (w 0xc3c2ec86390c6a 0x7344d581d513c6 0x1ae430a8a78806f 0x18e431a80370b9e) (w 0x3cc45a540378bb2 0x3c0c53f8b970cde 0x1df43c3877114fa 0x8e44c482890c4e)) (q (w 0x176423c847508de 0x17442ea841714ea 0x116401b8209033a 0x40431c86350512) (w 0xfac4d58a5f07ba 0x359c2948b96806f 0x29fc33786a71d6a 0x1e1c3b88a7d1e06))) (q (q (w 0x2b1c4558a790efa 0xa2401b87e30fda 0x11d423782391312 0x297c1ee8a7508f2) (w 0x116630a8a24806f 0x29042c38b4b172e 0x8e44c482890a46 0x1ae63238b1e8a53)) (q (w 0x29d4337852914f1 0x2942294ca5f07ba 0x29e4294874b8a5e 0x208e3668eca8a53) (w 0x262631d863518d5 0x3bfc2678bad1151 0x289422c8a30944b 0x11d42378f030b0e))))))) (q (q (q (q (q (q (w 0x19bc4c4855708f2 0x3cd431d86350e76 0x11bc144852914fa 0xf7453a847908ea) (w 0xf7652f8a79006e 0x29fc22cc6e90eb5 0x18ec01b8a7907ba 0x116201bc1010c6e)) (q (w 0x7dc18843dd8ee2 0x4041ee8a7888b3 0x1fda294c63b0c6e 0x10c58a824906ce) (w 0x21fc5a182db0b86 0x8043f287e31662 0x75415f8a7d034a 0xccc4f18a131392))) (q (q (w 0xa241f5832707ca 0x26ac01b85b50c56 0xec41248d3a8087 0x2cc415f8f2f05b6) (w 0x170c3f18b43155a 0x16d40d287e510fe 0x26263be8a128c57 0x28961888df50625)) (q (w 0x11bc23a84791e69 0x29f258aca79160f 0x1e143be8a7518de 0x28541648458969b) (w 0x314450944598dde 0x33125cbc23514fa 0x2d0c67c83030e8e 0x1a410387e3155a)))) (q (q (q (w 0x245a5d6c1d5020a 0x23c45d68bf18a6e 0x2e5c6378a75056e 0x11644f181d5169a) (w 0x11d423782350512 0x26ac2ec810108f2 0x2c542948a7f006e 0x5cc3a5445994f2)) (q (w 0x11bc08a8e9112c6 0x4725d6c47908ea 0x2eb62858bad0a6e 0x23c4449806d188d) (w 0x29d440982b7199e 0x11e423a846f0512 0x311e58a89ab006e 0x311c34c85330c45))) (q (q (w 0xc3c0e68b4d0e06 0x1bbc51282d1175a 0x40411a828914f2 0x14a453f85bd0bb2) (w 0x11644e481a5162a 0x80258ac0371356 0x278c0ea862b8c56 0x11644e481a5162a)) (q (w 0x29fc4d580370512 0x10c53c40378a52 0x15bc5284037806e 0x148c6618a408087) (w 0x3a442998a3100d6 0x23c41448a791dba 0x11bc23c84750562 0xacc53a852914fe))))) (q (q (q (q (w 0x109c2224037806e 0x6946008e7888b3 0x14a61038209039a 0x1c1c444836107e1) (w 0x23c63f28ab10202 0x69449e80d105c1 0x26244e483610722 0x2cc44788a7d172e)) (q (w 0x29fc14485290fca 0x18ec31b810107ba 0x11e42ff8d5f14ea 0x1bc301847508de) (w 0xdc534860b1356 0x14a637e87011462 0xafc1048b6f05b5 0x27241b088f1834a))) (q (q (w 0x262653e8b971312 0x258c5528ac7042d 0x1c1c1b08889117a 0x26242958a4107e2) (w 0x1c0437e852913c6 0x29d46af89ab00de 0xa2430185ff0c16 0x29a423c847508de)) (q (w 0x4041ee8a7f006e 0x406518863b0c6e 0x3cb46f085270871 0x11d431b81010be2) (w 0xdc53486eb0c72 0x378429c8a508203 0x18e431b81010c12 0x1d6a01bc03714d2)))) (q (q (q (w 0x41467c41018de2 0x14a608285148a4f 0x3122295c06f1945 0x1a8229cc3190846) (w 0xdc53c49898c7e 0x11e423a846f1d22 0x3a042e740379dba 0x18d4117846f8ba2)) (q (w 0x13c442344758c72 0x2c560c9884688f3 0x17525a6c4231819 0x4242884bad883e) (w 0x311e3788dd29803 0x1452624c17712c5 0x27f2628c5871c52 0xde01b8c499892))) (q (q (w 0x170a62bc18714a1 0x245a635c2450492 0x27f429b8c6f830e 0x29e401b874a9947) (w 0x2b1c54c8a8c806f 0x6943154d5f954a 0x109c634462b83aa 0x374e0b8896298d3)) (q (w 0x235a6fac10d0f51 0x45c1874e819d7e 0x3afe36c82ec9d63 0x36fa76ec06f0411) (w 0x2d0c6344dbf8742 0x1fe444e4f31954a 0x3cd63398b1e9e67 0x245c1938dd313f9)))))) (q (q (q (q (q (w 0xf6c1e74f37865a 0x8e411a86e90eb6 0x18ec5098f370c6e 0x17cc79681f49e73) (w 0x33d45348f2d8dd6 0x69417088031686 0x245c49e8a5f01a2 0xe444e484751356)) (q (w 0x8d45cb833b067a 0xdc35d8a750c72 0x3cdc4f186350c6e 0x3ce453f8a1306c2) (w 0x3784528433d94fa 0xe6c797857514d2 0xcfc19b89ab1392 0x18e411c8637045e))) (q (q (w 0x2ab414a8ea8845f 0xd8419f822f1356 0x15d449e422f93fa 0x245c0c3817b14a2) (w 0xcf44fe83a9045e 0x284c39d8f3914fe 0x1aec53a863b14fa 0x278c31a8637006e)) (q (w 0x2d1469d422f9e6e 0x3cb211cc1a51c36 0x8d631c82350c6e 0x23341b983670471) (w 0x8e623a8a5f0c7e 0x27244d5823514d2 0xcf64f183330676 0xcf44fe833f18dd)))) (q (q (q (w 0x1aec53a8f37045e 0x1d2c31a8637006e 0x26ac11c89c888eb 0xcdc6e989168473) (w 0x11d411a8a690472 0x29d4117833d13fa 0x18d431b80370d76 0x10a117cf3713c6)) (q (w 0x1cec1c8893d02fa 0x18d431d8a7d1426 0x14542138be48087 0x41475a88d116f6) (w 0x29fc520866f0b0e 0x29a438186e90dda 0x1aec53a86391bc2 0x8bc31a8637006e))) (q (q (w 0x1d2c29b89170086 0x1c0a021c74b1946 0x8bc02189e30dde 0x109c09285148087) (w 0x2dec5c18be5099e 0x29f43378eb511a2 0x1dc453f85870efa 0x18dc6f08a6917e2)) (q (w 0x29443c28a750c72 0x10e58380430f0e 0x38a455f89090e9d 0x4962c381050752) (w 0x1f82117caa510cd 0x14bc62b42358f3e 0x14dc48b804313fa 0x2afc2ee8b8a8087))))) (q (q (q (q (w 0x4942c38e2918a2 0x1d2a092c1050752 0x24f429b891702fa 0x8e63be8a130722) (w 0xbd219bc19d05c1 0x35b41c480f118ba 0x161c1dd855f127a 0x35ec2858d910e0e)) (q (w 0x18fc30585a70b7a 0x29d4267823914fa 0x10c3048a310c06 0xd841fb433d922e) (w 0xcf44e488cd08eb 0x182c4d580370a6e 0x29f4021860314ea 0xcf602186fd0472))) (q (q (w 0x20cc5638c7d07e9 0x109c4d584c11aaa 0x29d4409861b0d7e 0x10c01b86350c6e) (w 0x7f44d540378b0e 0x28c470d85e10c3e 0x2344267887f111a 0x30147058afd119e)) (q (w 0x161c01b863f0cde 0x10c2858d910e0e 0x245c58385b50b4e 0x29a411c8a7d0a6e) (w 0x7f42f04037867a 0x7f643f888d1c36 0x1d2c02186fd006d 0xcf641d8890806f)))) (q (q (q (w 0xda304c81912c5 0x245a01bc0430df2 0x23445c18537181e 0x109c6c8866f1d6a) (w 0x29a430b89ab0a16 0x169c30a8a310bfe 0xdc52f860f14ea 0x2c1c11c8a7d0086)) (q (w 0x754304461f8e96 0x1bb453f89e31482 0x29f430f86e90dde 0x29d430b89ab0472) (w 0x297c2ff8a690c1e 0x3b2a01bc043006e 0x223411cca8d0d96 0x161c75a88d116f6))) (q (q (w 0x10c37e80368c13 0x187e2c385aa806f 0x308c2224635899e 0xdc62446378b82) (w 0x2afc48440378e96 0x2c2431dcabd0c73 0x3012376c3a9020a 0x132c35446f996fe)) (w 0x1b2c4468eca8e97 0x19bc60286f911a2 0x6f9884e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769950938648330244),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(27,16712032440),(33,16712032488),(40,13825794191),(58,70124486763719268796407943),(65,1121523314164293729),(74,66498963782544987180384389),(78,62871669684270893469147278),(87,10920927384338228887560),(93,12654975394653858742280),(94,130869245464505973024653331),(99,100067639189659),(100,7748447747163028619411),(108,1116979029519540358),(110,846777897163399315),(124,14647012062339038109700),(126,11437553313092724842521),(128,9445881521099197178046),(136,163424406791147737239764647940),(143,1008912431551160473),(146,314473646016451012195346997273),(199,28318010464902690997973752619012672195767316824068),(200,10847144907794660253702),(201,218259904036963),(215,51177306242105847302383458256748167174),(223,8707908163811694452869),(225,810742502202318980),(226,1026919682631073957),(227,1026915284316102788),(228,1026919682362613892),(229,1026919682631049348),(238,1459221259950268420),(239,10847144912193109417990),(250,819750800968704134),(251,1035923583082487942),(252,1035927981531652230),(254,8539926918379562255679575762018345),(264,1153060608130064541),(267,14094852773211485429791),(275,1806001728584532012),(279,15237474523479968129046),(282,1328598175166021636),(283,8412562077158187901096),(284,108211478923908318638039113),(293,128452353101016640017170444),(318,125355601207437),(343,8892384591956164354210),(349,8855301951524280041616),(362,837769598330101906),(369,7674534665130284777605),(370,594278926303840326245927731336),(382,11437229051170506792998),(391,855785096552431766),(395,1148524020133961878),(411,1387199398966370324),(414,1616836251590639624),(422,93998483759847569669636122),(425,8117549263472565567628),(429,1153058409375260853),(458,5192923326925279062998908862267554),(462,77078282130749907755303060),(463,1135011022027219100),(467,11437373174605322534943),(470,38388006873161902521286687),(473,14093884496543291498527),(477,37783433354953239219109968),(488,628947895979257966596365402260),(494,9408965514403885097150),(496,1062975421307985957),(500,77078356106882334946943138),(508,1491011),(511,138554573168781),(512,887298196832829572),(513,896305396087570564),(514,950348591616016516),(515,124804368744580),(520,59488956659663841706005026728650768388),(521,13503584176538181550126),(528,1026932878649892996),(540,963883583378350214),(543,11363649242107861958661),(545,1878069772278267964),(547,89464237222577360865640473),(551,66498668616648501276983430),(553,9408961004756541432034),(556,12101528030949210136644),(563,15053020595190753755202),(565,923326993851793540),(567,71335183677961894102401192),(568,932334193106534532),(570,1153027619828400189),(571,986377388634980484),(572,15385134050510213890067),(573,119860593524899),(585,125357748953229),(594,15237582624165011775561),(596,9445872513898734166197),(597,1544795152240623686),(611,123314603042287727034376258),(614,1139540462862303411),(633,1153058409375260841),(651,2924887),(654,122608969900183),(658,16643702808),(659,15237433991081509568537),(660,12617996332615760011289),(661,12101951365465422241817),(668,6937193211099269804917620864696407),(676,126941712488478997090025498),(702,1139543210634780829),(716,2555846082366163931527589801771038),(731,222108194734179),(733,15436906723),(758,1053947328648847525),(762,1071984270166769830),(764,1148557009912176828),(772,38388006954235494054682697),(783,12987079838376689066064),(784,136349106315295),(789,38387195256937462955900969),(792,195720251220004),(794,106390158108042179981795401),(795,32644723813294625893433412),(796,115767265224433358701256726),(797,115759333124481663594061846),(805,13134644785966536564809),(807,2271899778577775274351287710793772),(808,61147003104704680988997221355635703874),(814,633898146676441616215547707565),(818,1135039063399366860),(819,1080994217999302828),(820,1135039063399170220),(821,1135037413527748780),(830,13503521126143398363182),(831,8560158544446727987336),(842,1080995317645164718),(843,1144046262788145326),(855,5172640920948884651417298712068258),(860,20771479616327491572077834781940203566),(872,1927607717301207090),(886,38388006882169101775986713),(892,38387896287281850478157897),(893,1121532109519233172),(904,9335174032860353331369),(911,1144052860663316666),(920,2941225),(933,13577312604386918735920),(943,1153061708313116862),(944,1035927976699158551),(951,1148554809748234424),(969,1751936540138848260),(970,7674638263315883761806),(971,124824616366432827151122451),(972,1589839396126556220),(973,9371909852130196578344),(974,756690505815097369),(975,1823994134176776196),(976,1842008532686258180),(977,15385147558008749203476),(978,1126035161940942995),(979,98962556485657),(980,31133308234815862091358230),(981,810701265616691252),(982,3547445),(983,1135012667535925273),(984,129660319644891343849947155),(985,1751958533056086060),(986,1769972931565568044),(988,8560320698774472663204),(992,3514649),(993,3547417),(994,3219739),(996,3318043),(997,3514655),(1001,3318049),(1002,3350817),(1003,14352044320389790793794),(1004,28317776298909169624835092882556359134184931999748),(1005,77380439978821254500040758),(1007,3252519),(1011,2892087),(1012,1661854653530554376),(1014,3547433),(1015,14499618272979467206722),(1016,14794766178158820032578),(1017,1783483730447679532),(1018,14942340130748496445506),(1019,1819512527466643500),(1020,1842030525603495980),(1021,124826092304153396034289690),(1024,3350833),(1026,2548009),(1027,3449141),(1030,14056905428455328612372),(1031,16644178017),(1037,1153060609605869629),(1041,13208364209365737611315),(1043,3547457),(1044,3252549),(1046,756685010740740136),(1047,3318085),(1051,3023177),(1052,76473745654672370307825840),(1055,126035018123768025208995866),(1056,129661795582611912733114394),(1057,14020088513050473963612),(1058,1026900988382969956),(1059,1878068121400131634),(1060,9335174030108285902912),(1061,981897982156210240),(1062,1144046262788087982),(1064,1044961022799282309),(1066,936845489248256009),(1068,1080944183911415920),(1069,963850593599782998),(1070,819735405523927094),(1071,1035908187637710950),(1075,12618036865013211799574),(1076,684627416702812184),(1079,123151745294361),(1081,3514721),(1082,1008886589873487968),(1084,810728206269186100),(1085,657604719426961424),(1087,3416421),(1088,3449189),(1089,3481957),(1092,14020088513050473963580),(1094,3449191),(1095,3481959),(1098,74357830281905344559374511),(1101,70730683699002957085638806),(1106,3481969),(1107,107605761626495690282967060),(1110,1860053722890649650),(1111,13134568224770857803817),(1112,15385039458423552778281),(1113,51177427936563469212387987541813526534),(1114,136354073264332),(1115,8892375604550803497161),(1116,1878060425020194852),(1117,7268841412844082880644),(1119,1108009767241474203),(1120,1116993323170717828),(1125,14020088513050473570349),(1126,4612194980714644938793),(1135,8560329705973257527462),(1137,12986944728738600427593),(1139,115457101809195093984813111),(1140,8560329705973257527465),(1144,30527590802285351592599560),(1149,1008928926910300366),(1155,548888),(1174,940942028867029695485570416676),(1175,9445872513899875238061),(1187,37782916823603376103587876),(1194,80273342496798),(1207,77380587633869427754893516),(1211,631420148985217471730276384918),(1213,1396146124611698710),(1215,107602515458931721138618404),(1220,13577366650333441073200),(1222,8781695141208258961583),(1229,1387141674270367764),(1230,633902378470275642222282490038),(1244,9298185895992430764099),(1245,983027757818548728225922727940),(1255,1544788004811014224),(1258,1153045214564843677),(1259,122407650373614628820762655),(1261,8633945525140149616802),(1271,1603411766250586148),(1284,8117436686676624883860),(1285,26296424243129542303277076),(1287,1337631218984419376),(1288,9445872508951535780027),(1290,1121500773102297223),(1291,34156139337704901708029969),(1292,9408970012502665863330),(1293,1044962122512498852),(1294,846777897163571333),(1296,136349240836228),(1297,633902378359595187678180262094),(1298,609136019573626447386241253544),(1316,139652338819167),(1341,208924121587772),(1350,12618036868861838114889),(1351,6936804533563372576901),(1352,1720444885033271358),(1353,14093884498192558907423),(1354,779213455781740692),(1355,9408893426020367302818),(1356,1720444882952806462),(1357,3023205),(1358,108313439240333),(1359,37783433354953239219011613),(1360,7121289988699581522068),(1361,869294245831483545),(1362,3383639),(1363,2810185),(1364,1481735960290443286),(1365,31133308234815862963617800),(1366,3383607),(1367,14093884498192760234015),(1368,3416445),(1369,3121505),(1370,105563317608472),(1371,1071984270166614182),(1372,14093884498193834369086),(1373,1153061706366836926),(1374,12655038443398636167190),(1375,1540282755446104086),(1376,1396149973036736534),(1377,11437373172956055117855),(1378,1153061709319864540),(1379,3383679),(1380,3137917),(1381,38388006873161902319960095),(1382,3121521),(1383,37783433377478385121067088),(1384,11363464594523139842073),(1385,101715093749800),(1386,1148557009912430812),(1387,1157564209166024768),(1388,1157562001754161216),(1389,9335174030110769250488),(1390,1612349146651205702),(1391,864791190523265049),(1392,12885491776),(1393,1253448),(1394,136899398795288),(1395,10201137176),(1396,589848),(1397,1148557007965921468),(1398,1153061709319733436),(1399,1157562001888608320),(1400,2271904730338006202848682145497134),(1401,9408978994412616089624),(1402,623994323983129723818510745733),(1403,141295700901952),(1404,2941271),(1405,1400652473018236948),(1406,38388006967749042118574128),(1407,101709120864280),(1408,115465033918161135642271766),(1409,9408695262688423854230),(1410,1153061709319864508),(1412,14093884498192558989367),(1413,140204712927420),(1414,84122639171612),(1415,1112492474403037332),(1416,8633945523490613698722),(1417,10470162529),(1418,126045163959114853190877234),(1419,1724940787072729168),(1420,3023207),(1421,136349710721076),(1422,9445872508951536042172),(1423,262470492037476332793191841836),(1424,10920927384338698674214),(1425,103366442524819),(1426,896315842521899142),(1427,314467903397401868480129982505),(1428,1603336997244919844),(1429,900803498021822473),(1430,633901773306272447823716139170),(1431,9076843046387410083975),(1432,3416373),(1433,8781695141206178586793),(1434,9334881264245931221140),(1435,9408893424920318804130),(1436,9335106447525834768546),(1437,1148557009912398008),(1438,9445854497302006636713),(1439,1044936279962443912),(1440,1153060607592603709),(1441,3383655),(1442,2941285),(1443,1720444882952871998),(1444,9335052421375286984858),(1445,38388006967750141026107440),(1446,12101960390808229715976),(1447,1121499673590669445),(1448,115465033918152339079282710),(1449,968375085894385718),(1450,9445872482560236716189),(1451,1540278906014556182),(1452,3121461),(1453,631419243840446821342454792354),(1454,1391681012522254396),(1455,14020097521897922011165),(1456,1711489362825265212),(1457,38388007008281438160666684),(1458,38387896287284599256899625),(1459,38388006895667805359087654),(1460,1121498015665127448),(1461,11437553318590417354790),(1462,869298094524981415),(1463,2531625),(1464,123158187999257),(1465,1044961022799585444),(1466,684600476050317336),(1467,83569393803288),(1468,623994323983129723818510745796),(1469,3449175),(1470,38388006850641155605127190),(1472,1387141674270367780),(1473,3449161),(1474,29319919527915765965029384),(1475,9445881522749001547998),(1476,3137847),(1478,12618144956902162448454),(1479,11990861078954968186946),(1480,3449129),(1481,72544293960510362747117716),(1482,9445881489759491457199),(1484,123158187737113),(1485,14093884496542821785631),(1486,828762948898160788),(1487,136905304703072),(1488,1711498158918287420),(1489,9335097462319832735940),(1490,1396149973036736550),(1491,9335106447525364908189),(1492,11437553318590417379350),(1493,9224412492627606724791),(1494,1062975421308764293),(1495,1144000075715584025),(1496,3514711),(1497,2810167),(1498,633896029395852146904256495761),(1499,1711437685778513980),(1500,138555176222816),(1501,1603340847750209572),(1502,633898146528692004547632316573),(1503,1153027620231053373),(1504,9445602261634725052591),(1505,9445818464106941358256),(1506,10920801280799883444249),(1507,117658684162199),(1508,103367843513964111937658905),(1509,1400671166997774358),(1510,1612349146651058246),(1511,1148555905367113890),(1512,963875879883816985),(1513,1787965337157812228),(1514,15237506057473788264470),(1515,1544764912113598486),(1516,28412966809694825110355993),(1517,136901412061238),(1518,105559626350617),(1519,633896029395861154103377019025),(1520,633902377769060657948834152593),(1521,9445602263833815408807),(1523,4169450589554852831249),(1524,12885696537),(1525,3514697),(1526,2695465),(1527,279803768023161519357078847496),(1529,12101573059248230899720),(1530,1153027620096827559),(1531,5192920853161189796119410466226348),(1532,864783493941755929),(1533,9445818460804647608401),(1534,12101392913613734617113),(1535,846777897297813668),(1536,12617996332616565317651),(1537,3547447),(1538,14093884496544566927454),(1539,13245334269153927553118),(1540,8634116660276118233255),(1541,636376444237428443040021217320),(1542,12101573072442572193800),(1543,99136086609449551411879961),(1544,1121496924677243028),(1545,12101573072442572193860),(1546,14610298737421724516418),(1547,139650863194285),(1548,1121523316177813670),(1549,8633927506343123763357),(1550,117657945956485),(1551,1130506872711053460),(1552,2531609),(1553,2924873),(1554,8117414164280441471121),(1555,9408979025203304448222),(1556,5192928283521324121560996096958642),(1557,828761849185280148),(1558,633897844481704544926036197520),(1559,3481929),(1560,2695449),(1561,8117414155483744444549),(1562,9298023809294114586780),(1563,1121499673590669476),(1564,109957672927257),(1565,1121500773102297238),(1566,9335097462319832473764),(1567,3481897),(1568,864776896872185881),(1569,105563586043929),(1570,26297162157928486757777430),(1571,9408979019154983493822),(1573,5172593872878760172899240877768852),(1574,900799093062967305),(1575,9445881522749001547966),(1577,9187442420738211446838),(1578,8633945525139679756445),(1580,626468390340754003970409906321),(1581,136903023714438),(1583,9076694401758298259591),(1584,1265540635704983572),(1585,120960373129285),(1586,32644723813290777401393160),(1587,8117414164280978415764),(1588,108211478892378172974243878),(1589,1603336999258267693),(1590,41210692803473677302574517614843986068),(1592,1855545176266244144),(1593,1135039063399170237),(1594,9076870067985174544455),(1595,77077913385024565917687970),(1596,633896029395834131955521437853),(1597,1612356293946564678),(1599,564567155771016743521914953876),(1600,846777897163571353),(1601,14093884491595489370191),(1602,77380329122716427715231919),(1603,76473450475217251330351266),(1604,9076843046387409543207),(1605,8523251547150365376687),(1606,15385147566807594008612),(1607,1153060608667295932),(1608,9408708773487305965734),(1609,1603389776018030628),(1610,9445872513900143747260),(1611,8855401035659521876039),(1612,12101573072442572177416),(1613,38388006967749041380261936),(1614,9445881518900173889726),(1615,77380661366797577248817318),(1616,1022420481855627428),(1618,12101573059248096681992),(1619,1022418282630906004),(1620,77380661420849018577494191),(1621,9408911461862038323366),(1622,8449626707038779580580),(1623,12101424440460393652241),(1624,77380144839928223144255650),(1625,8523224525002509566087),(1626,1076477972109123718),(1627,13208364209365737611302),(1628,8449437547608159715461),(1629,9076874545743393079471),(1630,5192928284428055190603983178080418),(1631,117659959222405),(1632,1661872247864344584),(1633,314470925933311835585707646984),(1634,1612349146651205670),(1635,9076626847213796245567),(1636,9445602261634725044374),(1637,631420148985217473379543826582),(1638,8117414159882394960005),(1639,13208332683068834390054),(1640,8855121781692070961176),(1641,631423777865852868787929751714),(1642,792725353370058887),(1643,1148557009375518910),(1644,1080994217999302821),(1645,9335106449725394895010),(1646,633901773785977887723682726069),(1647,9445881518900173586611),(1648,1544778657552711688),(1649,633902378211998707192077582498),(1650,767600205018338591858888204310),(1651,1130533264211607716),(1652,963869838073323654),(1653,14093884498192089202719),(1654,2150190453584585897409895756611588),(1655,9445881522749001416894),(1656,633901773084911518939671339176),(1657,8633945523490613641361),(1659,42041703709569996652487871197143531665),(1660,15237433991081509568534),(1661,9445881521099733065823),(1662,1116998822943662096),(1663,1396149973036482579),(1664,869299739899117598),(1665,869298094457921700),(1666,633901773896658352168154661036),(1667,1153060607593251003),(1668,13208332681418425950249),(1669,136347965186103),(1670,77380661335251488196714671),(1671,13208440776058035019846),(1672,11437229051169969717255),(1673,9408979023552426025150),(1674,7932969250889076744342),(1675,85768416755737),(1676,14020097521898996146236),(1677,311992928795602618697247981598),(1678,138546787393561),(1679,68916889231292180689494173),(1680,208915598762076),(1681,1711436584052031547),(1682,16643792921),(1683,1720444884831576111),(1684,767599900499239686596781842456),(1685,614076294861681134167680811156),(1686,277330607695589446404865884176),(1687,13134568224769045602309),(1688,12618036865012607426579),(1689,869298094457921684),(1690,117269936861548858160021520),(1691,77077913330981370322133154),(1692,1396146124343336982),(1694,1139516820879220884),(1695,1459210814321369092),(1696,77380661380308928101482672),(1697,1603340847884836932),(1698,119687567288490562035458114),(1699,1139516820879220900),(1700,633901773527669423098173825172),(1701,210015244607582),(1702,1157494381789184064),(1703,9445881516150925017278),(1704,1612345298225651719),(1705,120960709066900),(1706,12101424440460527869977),(1707,14021128846212858257453),(1708,12101501004952929615880),(1709,108312969494662),(1710,10920657160112907026437),(1711,124826276812127629019258942),(1712,14610325770565971460142),(1713,139103052218396),(1714,77380661434359820882550991),(1715,981902380337037398),(1716,117654254436377),(1717,12101519016052702380037),(1718,106115154485405),(1719,1139547059999424718),(1720,1153058409979240617),(1721,1720506457818873950),(1722,348491185552477204878943435650418651660450),(1723,11474446839726003904543),(1724,13577312605486631624745),(1725,6510264345),(1726,75264044833085625088704680),(1727,9076883578782177681577),(1728,1477288984572379144),(1729,30528992813381748808515604),(1730,70730573144651400432124101),(1731,9408961006405741690977),(1732,2941239),(1733,1148557009912430780),(1734,13577366650332836921392),(1735,77078245480477032680317118),(1737,103366442524835),(1738,7121271974300132548756),(1739,38388006945224996063772752),(1740,1711436585126035547),(1741,609136625549358428175966994566),(1742,60450460408816211336028227),(1743,1144052860663341242),(1744,1720444885033402462),(1745,8117490733720443977873),(1746,77380661420849022000152751),(1747,1153061709319905485),(1748,70728949664524332602507421),(1749,68916557090809215412502669),(1750,1144046262788169902),(1751,4686022490505305563183),(1752,1067478469435760772),(1753,1544778657552711748),(1754,3456759802610970293228846808983953707041439748),(1755,180333329383491),(1756,14020088513050138124341),(1757,119859250946199),(1758,1153060608197173405),(1759,828762947890700311),(1760,855785096551391255),(1761,38388006967749042118557776),(1762,633902378470239620021729198242),(1763,9335178533710866424028),(1764,9445872513900143747292),(1765,66797837569700770466988063),(1766,77077913385045457242562722),(1767,1540298698834763798),(1768,38388006895683748747452445),(1770,4990047236500344315685013342699654),(1771,68915560935102388437680260),(1772,8892375604550803300525),(1773,1153058409375654072),(1774,1148554810352263352),(1775,1153058409979633848),(1776,9187550532977523703905),(1777,1062977070912282788),(1778,9445854497302611009720),(1779,1121526065091354820),(1780,1121523316177797229),(1781,9187519006128649724039),(1782,9335174032860353700024),(1783,631425893781167077472576381090),(1784,12618036868861838041110),(1785,76473745654667421699965096),(1786,31133308234815862091358239),(1787,140204712665245),(1788,1657421977235603564),(1789,1121527164602982497),(1790,1153058409308528824),(1791,126041880375618785197236244),(1792,465523892125557326400555437718122614956036),(1793,633902378470036933849577357485),(1794,33249260510085932839911446),(1795,633896029395852148003835232401),(1796,1544791303614152742),(1797,38387896287284599861264464),(1798,1148557009912316094),(1799,5192928278685214803058177340702882),(1800,9408965514402811355326),(1801,314470925933311835585707712529),(1802,12101573059248096747537),(1803,1855527031841275912),(1804,1616862093402554430),(1805,1603340847884836900),(1806,12617964804669589348377),(1807,9224480049372071608498),(1808,4612194980714980483113),(1809,66498668558093459783843974),(1810,7674768869354344947848),(1811,9445854497302006735029),(1812,103670074941846170930438166),(1813,9150634525732254580777),(1814,70126147164355531113824388),(1815,70126220762173494038659208),(1816,9335178538107838931125),(1817,1153045214564941905),(1818,74357719601440902302261449),(1819,9445881521099398504670),(1820,9445881514501254799550),(1821,9335137994716412084412),(1822,9445872506202152771741),(1823,7932955736241568268438),(1824,9445872513898734166173),(1825,846777347407683732),(1826,1139548160517439645),(1827,1148557009375502556),(1828,9335174032860353724600),(1829,9408708773487305867414),(1830,9187347846801680384148),(1831,1148554809747972277),(1832,75264081708555524902273188),(1833,140204713017569),(1834,9445881518899099820187),(1835,1544801748974714930),(1836,8523224525002509721750),(1837,9076820502547864535190),(1838,122608030015634),(1839,34156213174253781957345348),(1840,71637304344289428509073540),(1841,215426352508498191853126098952),(1842,1139516820879220889),(1843,9335174032860353716408),(1844,14647174191377277050886),(1845,484580867991042345405566264820243863289892),(1846,1031424932129874068),(1847,1044961022799282325),(1848,103374594981762691779313686),(1849,1144046262788145329),(1850,42540427911505465998566319173846450333),(1851,8892371076208741654664),(1852,8523251547150365376678),(1853,9408911461862038323398),(1854,9408924972660920205478),(1855,2576128490155799620174094440783916),(1856,1724911646188912676),(1857,584377824689863841435209760933),(1858,71335183677961894706446504),(1859,9334921796642577686697),(1860,1040457421293019305),(1861,1121496924677243037),(1862,10201342017),(1863,9335137998564367016093),(1864,981897982155882520),(1865,99516138307731),(1866,15237433991081979469849),(1867,633901773896631326170330546338),(1868,14020088513049064284205),(1869,6789217068525815013509),(1870,8449626711987856973988),(1871,15385147558008279416877),(1872,77380513828852892930859183),(1873,115465033918153988346724374),(1874,13134644792563807830052),(1875,1855536379099578448),(1877,31133566520765789206003734),(1878,950360688592978068),(1879,9224493560170953719986),(1880,7932955736791659626649),(1881,9408961009155191931064),(1882,14093884498193632993367),(1883,2535578531064154405952809383346192),(1884,1657456062096048208),(1885,1148554810352263394),(1886,9076653871010986516646),(1887,1112492474403037348),(1888,131957302001805),(1889,1121526065091354845),(1890,138003474841748),(1891,5172640920948884651417298712109218),(1892,1148557009173881015),(1893,13208364209366475923529),(1894,13208364209366677250121),(1895,10330568524683177787400),(1896,12617996332616565071891),(1897,13134590742770001485897),(1898,45640750174646680762785830),(1899,136349911621663),(1900,16644276321),(1901,11437553330685045162015),(1902,10920801280799883427865),(1903,1720444884026613847),(1904,12617982821817683009561),(1905,2576128491667288936085707345477676),(1906,124809335308436),(1907,16710811672),(1908,704536),(1909,3969679664935280474793129573946818688950059052),(1910,136905304703000),(1911,1139547611097129129),(1912,614092615212680991768810037380),(1913,252559716987521837668862312452),(1914,616566985904869154411413684248),(1915,609138438975003848568770707606),(1916,9076870067985376010409),(1917,544759510679549845812714553484),(1918,1148557009912447198),(1919,13577312605487772540976),(1920,136905774579814),(1921,1008926177124515936),(1922,262470492037476332790507159556),(1923,633896029395834128107096522909),(1924,11363649242107862130708),(1925,11363649243207575085076),(1926,8560118009301034123397),(1927,1067474069576982676),(1928,589330189420618157237992784041),(1929,262472305979671133941301526556),(1930,4746561748331088951186789997068421),(1931,846777347407683748),(1932,119687567288493311217205314),(1933,8449433044008532385925),(1934,5172633493308538258687149508755618),(1935,1022421581635739802),(1936,11437373172956055117849),(1937,12618144951404268347417),(1938,1071983720276615337),(1939,963883583378350217),(1940,74357830308926942525276326),(1941,10920927384338698674184),(1943,11437445230550093045801),(1944,15237474527328594370598),(1945,1652879341253935148),(1946,18777597050402363529304283675741339692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743073,get4 s2743073 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743073 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xde0218701006d 0x3a92021c1a505b5 0x70a409c5b5034a 0x161c2944035806a) (w 0x206616082da8a53 0x143a41dceb71a5a 0x242621384ef0b1e 0x2f4a48bc06f0899)) (q (w 0x2f4a49ec7f303a6 0x40c3d0496389e2 0xd9c39449ab81f6 0x278e58f89c98e16) (w 0x30124fec6770fe5 0x122434f4a138e0e 0x290620584449463 0x1fda528c7770ebd))) (q (q (w 0x29e21d2c3ab074a 0x15d471e4037806e 0x11442eb43ab8f06 0xcc0b0445188ae) (w 0x297e27286be88af 0x19bc60286c50bc1 0x29a6036844a8bc3 0x1a9a53ac1d51e61)) (q (w 0x43c5e94a7984de 0x1e4c3db80d694fb 0x92612486a881af 0x4a23dbc4cf0b55) (w 0x1a9a02ec05d0206 0x1e8224ec4a7093a 0x9940ef44a7821e 0x8220efc2050412)))) (q (q (q (w 0x114102406980d2 0xefe40f83be94ff 0x2c1e1c5878319e1 0x29ca5bfc1cd0bed) (w 0x1bcc5384b8b8d3e 0x20725cbc3150dea 0x119a1bcc379044e 0x65c665481d884a)) (q (w 0xdc18f82c9172e 0x7cc06d887497cb 0x2f945cb8e9b1856 0x293452c831f0592) (w 0x3941c48c7e972f 0xc7c59a4be58662 0xc9472540e581ca 0x2fc673487f2966b))) (q (q (w 0x240448e8af3123d 0xc941e3831295e7 0x31460f985f69893 0xf041e281970475) (w 0x315e01b8313062a 0x82262ec01b1ab9 0x77a637c01b0042 0x1c3c1d94c7d8fba)) (q (w 0x31fe38684668767 0x328e3a7874d0946 0x69415f819f031d 0x1c3c1a4874c831f) (w 0x81c13686a29997 0x16e473d426d8516 0x3122351c5fd0d02 0x1bcc18c4c498de6))))) (q (q (q (q (w 0x24a41c889d299eb 0xf1c4b98b369a77 0xa2c3f94d5d806e 0x357467a4d91851e) (w 0x20661b388189ba7 0xbd2364c6c90e4d 0xfc53f4e4b8662 0x10401e8204807f)) (q (w 0x344a01ec03f0a26 0xc4201fc6f3078e 0x1ec253fc199032e 0x1a0408047b18212) (w 0x16e43408f289a27 0xf1c3ae4e698de2 0x1842244e7b8de6 0x17f42e74ea58852))) (q (q (w 0x33fe0848cfe9d53 0xdc1988c4b07e1 0x3ade33081c29897 0x2a5a754c5b91d51) (w 0xdc11d4a97806e 0x2bd601b8af48477 0x2fda44dc0371135 0xdc5d34bf7806e)) (q (w 0x306e01b8c1a974f 0x276a5bcc03716f1 0xdc62a49db806e 0x31e601b8c7898ab) (w 0x17b2658c0371961 0xdc59b45ed806e 0x336e01b8cda966f 0x32f259cc0371671)))) (q (q (q (w 0xdc5ef4cbd806e 0x25de01b897697bf 0xe52005c0370015 0xdc5da4395806e) (w 0x2f8601b8be0976b 0x33ca596c0371659 0xdc0084cf3806e 0x5601b80148023)) (q (w 0x334a6bac0371ae9 0xdc6c24cd3806e 0x36a601b8da89b0b 0xaba357c0370d5d) (w 0xdc6f742af806e 0x31de01b8c769bdf 0x321a6e6c0371b99 0xdc1f44c87806e))) (q (q (w 0x2ef601b8bbc87d3 0x3162707c0371c1d 0xdc7034c59806e 0x3a5e01b8e969c0f) (w 0x2c426e2c0371b89 0xdc73a4b11806e 0x3c1e01b8f069ceb 0x3c4278ec0371e39)) (q (w 0xdc78a4f11806e 0x302601b8c089e2b 0x22b201bc0371d8d 0x2e408842c5858a) (w 0xa2c3544ec7920e 0xb12794c69f0826 0x321451242c58e16 0x3cb616486f3078e)))))) (q (q (q (q (q (w 0x1aa279bc7891961 0xebc2cc4f39852a 0x199a79dce7f163e 0x3cf63a084971e1e) (w 0x3cfe005801510b9 0x1d6279ecf3d02c1 0xe1c54b4f418db6 0x3d161fa83f71e87)) (q (w 0xa9c4ed8a9707e1 0x2a5a7a2cf45053a 0x3d1e1f883f7054e 0x184c0da86570ba1) (w 0x2c00a882c9e93 0x2a5c58883f49e97 0x3d3e243869e9e9b 0xfdc1f883c11621))) (q (q (w 0x336c5888bc09ea3 0xe25e0cf5106fe 0xdb43974039810e 0x286e3008a1a9ea7) (w 0xb6c0d7823f07b1 0x6640ca82f09eab 0x23404786669eaf 0x1d7a7acc1610e82)) (q (w 0x18fc2e34f5b8cda 0x3d760dc8a1a8b8f 0x2f1e0cb8bc70629 0x3d327afc0c302b5) (w 0x1ddc7a3837d071a 0x1da45d38aec9e8f 0xa84155823a95db 0x3c5e0dc8f169e9b)))) (q (q (q (w 0x3d4619183911ea1 0x168a579caf31209 0x3d866778c4f0976 0x2c00a8011002d) (w 0x3d8e12a8742802f 0xb6a41fc709107d 0x39621b5c36b0356 0x447a54f6585a2)) (q (w 0x3cfe0088f3e9e97 0x1a9a7b3c3c10475 0x1b8c4744f698ce6 0x6427b5c60d1cb2) (w 0x7a473c4f6d84d6 0x277469e8a569edf 0x3d367a682209ee3 0x3d9a7a8c7831ea1))) (q (q (w 0x18f46324f67878a 0x3a244268ef898cb 0xb3c7a64ef98dea 0x7a47b58e5908aa) (w 0x91c16d461d8c3a 0x3dae26c85b09e9b 0x1e245de4f738efe 0x3dde33b86a09eeb)) (q (w 0x26127bcccdb07e1 0x11127bdc1991cb2 0xabc1f94f7d8902 0x37566ea85f69eff) (w 0x21342f94f818c16 0x2be657c88669f07 0x32627c2c58912cd 0x259a7c3c01b0046))))) (q (q (q (q (w 0x315c1e84f8982da 0x2df27c5c2c91856 0x23542f04b7d81fe 0x3e364298bb1111e) (w 0x18747c7cf270441 0x213425b823b0556 0x182c55b88e90506 0xc5416786e3061e)) (q (w 0x182c6ed42ab8dde 0x3e460da8c3c8c3b 0x22d27c9c6850be5 0x38727cac4db09c2) (w 0x78c1104e099c12 0x12c5104f978542 0x12942128e169f33 0x3e76330823a9f37))) (q (q (w 0x3e7e2e884910cd1 0x18de267863f0c6d 0x386a7bbcd271eed 0x6c411d4fa190fa) (w 0x3e8e17782f50596 0x1dc45384fa59836 0x1b4c3814fa793f2 0x1ae2718c77d1c62)) (q (w 0x2cbc7c046b98c8a 0x39ae3628e6a9f53 0x127e354849f0d41 0x22d27d5c05f19c1) (w 0xbfa7d6c59b0b3e 0x214c601888f1046 0x19b4411c86710ae 0x1ba47068c270742)))) (q (q (q (w 0x3ebe33685f4984f 0x38127d8c4271a1d 0x119a7d9c5930856 0x60c47a4fb59356) (w 0x3ee62148f049f6f 0x3d5641387ad1ea9 0x174a7ddc1e91f01 0x1d4c55b4fbd8daa)) (q (w 0x3efe0f48e59061e 0x386a70cce191989 0x317c2014fc1833a 0x3f163058fbe9f87) (w 0x38ba139c27303f1 0x9ac68d4fc78c02 0x3f2679083011a37 0x273e26789cf1519))) (q (q (w 0x37a634f84091bd1 0x109c54686c50955 0xf8c75e44ab8df2 0x5cc4b543e39622) (w 0x3f360b788f49f97 0x13ca7ddc6ef1f75 0x44c18a4fcf8c2e 0x3f4e30b87029fa3)) (q (w 0x86a68dc3731a35 0x3e027eac195032e 0x11541104f818dd6 0x3eba22ac1e911d2) (w 0x742244faf8846 0x1d0432f88b49faf 0x3f6e41b869e9fb3 0x3f7633685b30be5))))))) (q (q (q (q (q (q (w 0x2bdc3c1858714a9 0x279a7efc7211402 0x2bb27f0c967021a 0xfc54445758aea) (w 0x2efa576c5810b2e 0x9141bc4bbf8742 0x4e40b442458692 0x5a64268dfa8273)) (q (w 0x1a7a3f3c7e70b55 0x35d27f1c4a5113e 0x12aa7f2cd7f174e 0x2e9c39f44ab8cde) (w 0x35ce6b98de09fcf 0x63a7f4cb430821 0x2f5c288418f8346 0x3fae13a8b2c97af))) (q (q (w 0x10a46224fed87e2 0x14c21c4fef83a6 0x3fb67f68c789fe3 0x1c0c6ed86ef13c1) (w 0x32960368ca49fe7 0x3fd64ec861513bd 0x221c43e87ed1fd1 0xafc2da81a50b86)) (q (w 0x3fde1c88aea9fd3 0x33ba358c6b119a5 0x33be389875b0976 0x2cb265accb51b35) (w 0xa8c15687171a0a 0x3642682c3f319e6 0x3fe60ef82090fbe 0x1bc626897918b1)))) (q (q (q (w 0x3de653f8f78989b 0x28925facbf51f25 0x188a512c31117c6 0x19b46f04ffb8d5e) (w 0xb845a088a69ffb 0x1a5613f8694914f 0x2a5a5a0c18f05bd 0x30840944fff8cb6)) (q (w 0x400642489b69843 0x2c1666b8fff1609 0x400e08781d317ad 0x1d3433b86751cd5) (w 0x174a735c3b30e9e 0x259a75bc5cf1d6e 0x3ffc35d5005821a 0x3ffe6e6868119ae))) (q (q (w 0x401e20c81c10ba5 0x39e2804c0550bed 0x2c44110500b859e 0x1a3c6234b3f967e) (w 0x403634785f2988f 0x106620c81bb1435 0x259a50dcf830bed 0x2a5c6234f8381fe)) (q (w 0x1d02623ccdb071e 0x3a1c7b3500f8cce 0x40463428cda9d0f 0x4032508ca11055d) (w 0x4036378823b1812 0x35d220ac4151745 0x1c5439988b5085e 0x8ea217c6d3131e))))) (q (q (q (q (w 0x3784342868308f6 0x196c36d87150e2e 0x10bc39f4ba38cb2 0x404e32d823a885f) (w 0x38d277bc6f51ded 0x1aac6e24e358d06 0x1b547428c948d57 0x183c3bc86530da6)) (q (w 0x3a160bd8934992b 0x1d2280ac0050385 0x7347d75017958e 0x1aae32d86aaa033) (w 0x2c9a80bc66d202d 0x225411d501b884e 0x378a80ec6db0e2e 0x1c146b94de38bfa))) (q (q (w 0x1a3c6e24d738db6 0x1fb45bd803ca03f 0x3e7201ec8d711a2 0x37ec4894f9d8e2e) (w 0x11ba810c66d0cde 0x1d0a811c73b0db6 0x3e765d3873f1f3a 0x3d8e3308f631879)) (q (w 0x31c209bc547026d 0x151e26284a50cea 0x3262638c4091d6d 0x6c6378bed97da) (w 0x3ade347898c98df 0xb6a79ac6711e69 0x38c6195025833e 0x3fbe0878fee9867)))) (q (q (q (w 0x1d278dc2c91e35 0x1da46b240758652 0x38c61998e309acb 0x38d244ac6f51129) (w 0x13bc7704e358c0a 0x3c763798f1c9dc3 0x1ec2088c9070221 0x6645e342c7858e)) (q (w 0x2f1e1978f448f63 0x3e927a2c32b1f89 0x1dc42794fa59eae 0x2f061918bc09f8b) (w 0x3e8a7ffc7751ffd 0x180c5d14fa39b26 0x1aae35a86aa9747 0x312a35ac0091e29))) (q (q (w 0xc6c7964c4b8eee 0xf8e1f583e29e2b 0x1ae222ac60d08a9 0x18bc79a46b98c5a) (w 0x3cd62628f9a9e5b 0x328a208c1a50821 0x181c7f24ca387f6 0x3f961cb80dc9f37)) (q (w 0x117422d8f970ccd 0xb2c11d84910842 0x1412c81c71b26 0x1b9428485cd1c46) (w 0x15ec17786df0e82 0x116e1cb80f105ea 0xb1a108cdbd0421 0x352c65142c789e2)))))) (q (q (q (q (q (w 0x17363758e6688bb 0x8ea651c06f1d9d 0x1c5c8094dbd84f2 0x2e9c711c73f0e86) (w 0x135c34586c0974f 0x178e6c485e289af 0xb7a345cf330825 0xc946434e678346)) (q (w 0x6040c388f69d9f 0x38243668c449e67 0xe5c67b4e09820a 0x2fb65f6820899ef) (w 0x16e42ff868d08a5 0x404e59c8fa29f2f 0x378e2dc8e831bc5 0x19b418c83a10e9d))) (q (q (w 0x3dc2fb85f50dc6 0x2b1c5c685110846 0x3a0e2c386f5154a 0x341e59c8d070475) (w 0x66c4c986811955 0x3c9c7884cab832e 0x39de11986851cee 0x4400a800b080d)) (q (w 0x409e36d873e9e23 0x39e437182cf2019 0x3be2806c1e9166e 0x5c44b34ef98506) (w 0x40ae2978a88a053 0x28d4816c52f1451 0x40c62978966a05f 0x40ce0c3817112b6)))) (q (q (q (w 0x694598887f114d 0x14bc746890e914f 0x35ca819d0331236 0x40d6453873f119e) (w 0x29526ffcb311bfd 0x2e7c54050378a5a 0x40ee2978a4aa073 0x14bc4d1503d94c6)) (q (w 0x256a820c9af207f 0x14bc48750438a5e 0x18f46b98740a08b 0x1f943f18dff158e) (w 0x194c7618df2a08f 0x36062118d809d87 0x17f43298de31c75 0x412e0c389c0a093))) (q (q (w 0x15ec5d3902717e9 0x27944b889291a76 0x2f743be8ddb064e 0x8d25fac6eb02fa) (w 0x32640ef80fb081e 0x1f9441a805d0252 0x35ca11ac06f0f7a 0x161c8238ff9007a)) (q (w 0xd8436782c11c8a 0xb8416f863d15de 0x8d45988dff114e 0x310c03781a50af6) (w 0x27b44f889fb13ee 0x8d201ec5d90e42 0x24a40d2857b114e 0xc9c1fc89df13b2))))) (q (q (q (q (w 0x5f401e877d1bb6 0x1c0a01ec5d917ea 0x26d44db83270efa 0x259201ec6eb007a) (w 0xf1c67749b582e6 0x8d437e88a697eb 0x27dc62181a50af6 0x8d2823c9ed13e2)) (q (w 0x358c45388351b6e 0x25740d28957099e 0x5cc0be90470efa 0xf430187a7136a) (w 0xf681985d90a66 0x14bc4ee832713e9 0x1c8456c86eb0e06 0x358e29789f4846b))) (q (q (w 0x3fb2823c16b12b5 0x411c49a857b0722 0x3fb6193852f1302 0x3fb4826c52f13b9) (w 0xf43908ad91ac6 0x5cc4a5403da066 0x413e29789a31fdb 0x41462ff8bdd0469)) (q (w 0x1a4438a865f1e7d 0x15ec7ce873f0e86 0x25c40be89291a76 0x41443be8703064e) (w 0xf42ff82351bf6 0xf63759033209e 0x23644b8c3911769 0x23e40b6817511ee)))) (q (q (q (w 0x15ec71e4f3f91fa 0x41466238aea9c7b 0x14bc829cf3f121d 0x240c48283270efa) (w 0x1b0201ed033007a 0x349448d50558d0a 0x298a82cc03d20af 0xa8c596505b914e)) (q (w 0x3e0c094505d87e6 0x28d403788a70f7a 0x2734824852d14c6 0x3e0e3c1856f135e) (w 0x220c226869d115d 0xb7c0018809081e 0x77c07d82c10fba 0x17409482091ff2))) (q (q (w 0x6943de87e5106a 0x287c53b8a6320b6 0xf1482e405d80de 0x23d44a083911f3a) (w 0x1744b3816f02d6 0x15bc4f3898f0bb2 0x28d45008a550f06 0x29547c18a81206e)) (q (w 0x246c4d78a0120b2 0xf6819803d139a 0x176389892f1589 0x24be0cc81970629) (w 0x3e0e1fd83fd1719 0x3a42824c1ef0475 0x2fd482cc5690aee 0x1dfc3b38a58a0b7)))))))) (q (q (q (q (q (q (q (w 0x41860d181dea0bf 0x418e04380ef02c1 0x1752832c4af0165 0x1aa2833c65f0836) (w 0xfda123c247047e 0x373a7f5c3f11fd6 0x13ca834cb9b0b2e 0x3dec155506b8c16)) (q (w 0x7a42ec832b1e8a 0x3dee0c38a008557 0x182c7dd805711d1 0x41b67468bdc9f77) (w 0x35ba751cea31511 0x40a45004d6f8ad2 0x9d613a823aa0df 0x1b8c0cd8e79069e))) (q (q (w 0x14cc10d8fbb049e 0x7a4305832b0556 0x41b68368b70a0e3 0x1cfa4dbd04b136d) (w 0x2b7c4ee4ba39746 0x41ce3bd906aa097 0x41ba83ac4cb0d3d 0x10e42fa5077a0e6)) (q (w 0x41dc29789e6a0f3 0x41aa836c03d20da 0x349452a506b8efa 0x259a83dd06b20ef) (w 0x41fe4a0907d82d6 0x41ac4c7907b1ea2 0xcec3be861c9ea3 0x41b47a889e720f7)))) (q (q (q (w 0x6ec4284f51807a 0x2adc29c506d8b72 0x1d241d0866d0bea 0x161c74186c71532) (w 0x14e65638aa50dea 0x101e203840311d1 0x407a741cef91e49 0x15bc3b4857500ba)) (q (w 0x13bc38685488aeb 0x190483a45498b1e 0x1fda386cedf08ce 0x2ca21b2c36506e2) (w 0xdc60d6843f081e 0x26ec2778ed31829 0x161c2528b298a22 0xb0416e4ef9954a))) (q (q (w 0x17ec3718e788583 0x2a64211866d0742 0x2b1c28885151602 0x143a83ac6f5154a) (w 0x1d3c54c866d18ea 0x420655a890e98eb 0x240c48d907320d6 0x3bca01ec03d1ea2)) (q (w 0x40645804f5189e2 0x41ae2948cf92033 0x2802818c1712061 0x40c681890738a5e) (w 0x3d42841c18710dd 0x3a5467c8511076e 0x41417b83f9154a 0x40c48418b989ea3))))) (q (q (q (q (w 0x42160c38a54a063 0x421e15f83a712cd 0x4145528ac720d5 0x235c3a6506b8b0e) (w 0x3c842cb90899806 0x1cfc1d0870512ce 0x15bc4c7878320ba 0x42361c8907ea117)) (q (w 0x1872845c8f52116 0x1ac845508f8676 0x1e0c84781050252 0x2b1c10b8966a117) (w 0x422c3dd9091954a 0x28d2845c783211e 0x1e0c847908b206e 0x227c75c508b8b4e))) (q (q (w 0x422e8459076a127 0x25042b7817d14a9 0x422c5448df720a2 0xf4818907b131e) (w 0x26de29789b6a063 0x40c681889cd20f6 0x1f04651852d1469 0x421c845c9af102e)) (q (w 0x256a842ca01210a 0x1eec1d3caad074e 0x14cc5145087857e 0x268c8438ca3212b) (w 0xf4842852f030e 0x3c244fb5087a062 0x303c0e684231832 0x2cc45568c2f0602)))) (q (q (q (w 0x328c3de87bb0f7e 0x27fc57082bf020a 0x14bc843899913ea 0xbdc1a090850b9a) (w 0x3c82842d031007a 0x4144544908b1a16 0x2d02843c98f0ade 0x161c1d8851109e2)) (q (w 0xc040e982f707f2 0x421c83b4b41857e 0x421e842803d2062 0x15bc828508b8a5e) (w 0xe848448f20a12f 0x15ec39f905d0e0a 0x5f447089250722 0x25b4082812900d6))) (q (q (w 0xdc47a848e18b0e 0x14a42ff8045134a 0x21fc552906b19f2 0x23843de87bb1662) (w 0x1df408285d90b0e 0x1e766fb879c86e3 0xdc64d183711366 0x10e4224800518e1)) (q (w 0x30642f98423096e 0x1bac52585b90bfe 0x352c5a048e18876 0x2d3454249a58b0e) (w 0x2d365328ec31832 0x68c52e89bb0fe5 0xb7c60c8349033e 0x160428a842305ba)))))) (q (q (q (q (q (w 0x23844d28b4d1c1a 0xc041d081cd04d6 0x2b1c6178f091e42 0x1efc5988aad154a) (w 0x328c03787bd0f76 0xbdc1fc850b06e2 0xf415f9031020a 0xd268459087210a)) (q (w 0x42540b9853312ad 0xd2684590870692 0xdc61a489b71399 0x272c64c840f1df1) (w 0xbdc1fc906b0c06 0x249a4d2c9c7020a 0x26944e88df702fa 0x7342118c191386))) (q (q (w 0x27043d58cf90a2a 0x21fc5528c2f0a5e 0x1bc3de87bb0f7e 0xdc429989bd1946) (w 0x40c41a489cd132a 0x41621a4c03d020a 0xdc6694905119de 0x246a3d5c0450a29)) (q (w 0x60447b49278692 0x249c2979080934b 0x1e8422e49b78692 0x2a94205840f0a1e) (w 0xb7c48888031b06 0x400c336818f1bf6 0x1d3c67f86c50e1e 0xbdc1fc874d1532)))) (q (q (q (w 0x270e2c382bf122a 0x67439f85030ba5 0x35cc16e82df06c2 0x3c2448885b90bfe) (w 0x1b2c2078d82938f 0x2a942c385111df2 0x272e40488831006 0x2bc6c8806717a5)) (q (w 0x43c08482fb1642 0xafc17b83f91396 0x6941d88809187e 0x170c2d98de085f7) (w 0x336c31e86851397 0x6943be90350e76 0xadc36049d18c06 0x5fc260868311b2))) (q (q (w 0x15dc2d588f71d22 0x27442ab857b0ad2 0xbec48c86031ae6 0x14cc485891511fa) (w 0x202c43988091106 0x1df483d88ff138e 0x194217dc2bf0b0e 0x133c25286351462)) (q (w 0x3b0c33689191dbe 0xfe439089111bf6 0x200c299890b05ee 0x202c4398809114a) (w 0x1df483d88ff138e 0x14bc4878587136e 0xd2448082bf124e 0xbec4e14651807a))))) (q (q (q (q (w 0x271c4018651155a 0x14bc4878587057e 0x240401e907b11fe 0x26dc3be85331216) (w 0x408a17dc349124e 0x155c31e86519ec6 0x246426786350d3e 0x17fc6fd8ec30cda)) (q (w 0x21cc78489110b72 0x234c46a87ad114a 0x14cc48582fb11ae 0x26dc83d877d11fe) (w 0x14bc4878901057e 0xf61a4803d124e 0x21b217dc57b1fcd 0x3e5c2d589111bfe))) (q (q (w 0x2464748863d099e 0x155c2b485770e7a 0x41446238b0511fe 0x242c5ba89b720f6) (w 0x247c38987650a66 0x249c297890f007a 0xf61a4890111fa 0x10e21a4c59712cd)) (q (w 0x17dc2f984b70022 0x1c542848c090836 0x16e436986dd0e2e 0x249e2b7852d0c02) (w 0x14224dbc0d11281 0x270e36e87151b0a 0x11ec00880150801 0x14224e3c41f0836)))) (q (q (q (w 0x2c6c28015080a 0x2e9a4e8c47b0022 0x7a429c4a3183de 0x28c60cb8a30969b) (w 0x1134225840b1f71 0x35ce2108ec498e3 0xff61fd83fd0a1d 0x2c044dd84a31ac1)) (q (w 0x15c1874d618a2a 0x36160d281de9b07 0x249a7dcc50b0a7d 0xeac39f8d490cc2) (w 0x1424265852a8757 0x26ec27684ef182a 0x38cc638452b8a22 0x249e2c0858f0b26))) (q (q (w 0x417263ec00318f9 0x5847878a9d1ece 0x1cfc36e85090722 0x25041c8857b1c7a) (w 0x34406589e7131e 0x253a719d06f007a 0x20ac0ee4fe782e6 0x38cc3c19076a007)) (q (w 0x9bc54c4e33a0de 0x408e6b08b010a22 0x259a719ce331399 0x235c40b8bb120d2) (w 0x28040828ba91806 0x1f62818ce33139a 0x24943ecc1a5033e 0xd841c882db1276))))))) (q (q (q (q (q (q (w 0x40d615f82f707f2 0x15ec1c887830755 0x300c46b8ea28757 0x4143a28f21157a) (w 0x342e52a8d0b0b0e 0x3faa751c50b0756 0x342c82cc3910f06 0x3a8c1a1898f0af6)) (q (w 0x40c417b80cb1282 0x342e01e80d11c66 0x38d422bc4571b61 0x1b7438a8509116a) (w 0x2c74813873f0da6 0xe442bd857d1c7a 0x34468587811282 0x342e818803d0196))) (q (q (w 0x41467c87ab1ea1 0x342c4e647ab954a 0x38ce834895a9a17 0x2a94305852f046a) (w 0x2d3456f4e35958e 0x2b7e83d860b1c6a 0xaae30582ab09e5 0x2b7c07b80ff129e)) (q (w 0x41c47224adf8a16 0x17042e2863d033a 0x16e4772903d0812 0x14cc7dd86db0b66) (w 0x277449a84f30556 0x2fa25a6c60b0a5e 0x2d346858e35a0f6 0x32c2858adf10fa)))) (q (q (q (w 0x2b7e685803d01a2 0x2d362bd8c431269 0x12b4210800518b5 0x196432988391dca) (w 0x2b7a41cc2a11f26 0xf4068852f169a 0x38ca56fcd0b20f6 0x2d365638aa50a5e)) (q (w 0x8240e681a511c1 0x40ba470c9a3178a 0x23864708c5b8a66 0x2382719c1230079) (w 0x2d343f18833024e 0x27d44d182951c66 0xf4285852f14a6 0x3192470cadf1a16))) (q (q (w 0x3b9439d84230812 0x225480e85f50b66 0x40f451882290d0a 0x3b0c037857b174e) (w 0x425482089351302 0x1de4301852f0682 0x1bac06588e10b9a 0x2b7c01e80d11a16)) (q (w 0x14ac6118b2891c3 0x27fc4f889f70af6 0x32c5fc81871256 0xfec6a580d301a2) (w 0x14545638b010946 0x37ec2998aa50b0e 0x2a942c38b010cda 0x36140ee43fb958e))))) (q (q (q (q (w 0x1e4c001882b0fba 0x326431a8429090a 0x20cc3f1806f181e 0x2fa44704b4d90d6) (w 0xe442bd8fea91c3 0x24d44c08c65864e 0x3616297877d13ba 0xc9c83a81ef1ef1)) (q (w 0x2a641d0877d0dd6 0x2b1c2c38aa50a22 0x14ac6118ef89c67 0x24a44cb89df0af6) (w 0x128c6a58f831c66 0x2c043368dfb0a2a 0x36145638aa50b0e 0xfbc0f78b2c93bf))) (q (q (w 0xc9c1c8857b20ea 0x14cc4ec89791262 0x144454c83a10efa 0x3582596cac7154a) (w 0x2a641378b2d13be 0x161c2ec85111602 0x36145528f83158e 0x32c06880d30246)) (q (w 0x36dc5a6892493bf 0xc9c3d88feb0722 0x1df437585d90a16 0x18d42ab84cf1066) (w 0x2d344cb4b2d90d6 0x265e2ec8b2d07f2 0x24fc479832712e1 0x6144cb89e51316)))) (q (q (q (w 0x319449848f38efa 0x277c47989d912f2 0x33406980d11b0a 0x3a3a479c77d0a66) (w 0x34ec2bd89719746 0x180c19382351252 0xf543be88f30b9a 0xf40688d0b11c2)) (q (w 0x85c4ad423595be 0x205c6018bb111ae 0x41483d89f51752 0x2af4419852a91c3) (w 0x256c2cb83b91d2a 0x34c065806f1e6a 0x293c17b83f9020a 0x268c06889350af6))) (q (q (w 0xf4685823511c2 0x342c2978a53212a 0x38a45c48b5091c3 0x23ce2c383a91752) (w 0xec40c78d910411 0x2f4c42b8abd1806 0x3cd40c7c4290a56 0x1f8c419806f181e)) (q (w 0x27fc1fd89990af6 0x34406589fb1256 0xbdc1fc80cd01a6 0x38d408288f30b0e) (w 0x34143d6903487f7 0xe841db83b1107a 0x41ac74a852b0bfe 0xfe40828aad154a)))))) (q (q (q (q (q (w 0x248c3be858705ee 0x24940378f351276 0x303a295c18511b6 0x4143f18833031e) (w 0x3cd42c382f707f2 0x249449d852b00de 0x3be42ff8936831f 0x21b4435887f20d6)) (q (w 0x24ec0c785570c6a 0x63e17b83f9020a 0x1df483585ff1a91 0x49c64c452b8722) (w 0x1424204852b1066 0x15ec1c8873f0dba 0x34c06880cb031e 0xfec3be8e35019a))) (q (q (w 0x2a945639022831f 0x63e0c789b487f7 0x35241e982831bf5 0x1c5c0c288eb20ba) (w 0x24c42bd83910e7e 0x2b843be853312f2 0x32c47088f3031e 0xf40688d0b0e8a)) (q (w 0x63e11a810505ee 0x39d47cd81e51071 0x1a1429986030dd6 0x14ae3bc857b174e) (w 0x35d436084ad1385 0x15f41c882a50e7e 0x1a1429583411d86 0x24d44c0857b174e)))) (q (q (q (w 0x180c3bc85cd0dd6 0x24aa41cc5330a5e 0x238683d89730a56 0x74c12087931a69) (w 0x2bc16d8209039e 0xafc4928937034a 0x25c24cbc2f707f2 0x25c63bc857b0722)) (q (w 0x3b0c0938185132e 0x1f8c40188e10682 0x180c41c88f320d6 0x32c0c786990b9a) (w 0x33406980d11a16 0x8d408282f7007a 0x8d63d389c0831f 0x63c68587a78a5e))) (q (q (w 0x263c2ba8a88831f 0x3d640478d728aeb 0x20e62bd816120c6 0x63c4a0857514a9) (w 0x15d64f3803d01a2 0x251449190971269 0xfe415f87d891c3 0xd0c82c47d985ee)) (q (w 0x15ec52c89930756 0xbdc83788e11bee 0x63c065850b0aea 0x2a221d5c03d01a2) (w 0x407c17d4575831e 0x2386389857b00ba 0x359432c859b002d 0x1c4c3788e531c6e))))) (q (q (q (q (w 0x265e82f8945126a 0x391c32c859b13a1 0x1bc47298e371aca 0x417c06585750e26) (w 0x3441d589970af6 0x270e21d818f007a 0x27424efc52d1471 0x391c32c859b0a5a)) (q (w 0x1bc47298e371aca 0x29544e189df0e26 0x34406589970af6 0x63c1d5905f007a) (w 0x26dc6fb8f7a8757 0xeae1d5803d0aea 0x15d62978fcb14b1 0xd0232cc18f0756))) (q (q (w 0x14ae2e689710a56 0x37dc470818712e5 0x24d44c088e0932f 0x3444cb8d16936f) (w 0x1d9429780d1136e 0x26de68b8934932f 0x270e234846d0b45 0xbec604800f1f01)) (q (w 0x37ec6ed868f0682 0x37dc29985b90bfe 0x15ec39f838500ba 0x14aa4e8c7130eca) (w 0x27444b786031956 0xe144ce8b711386 0x26dc2bd8df70e7e 0x19643898765132e)))) (q (q (q (w 0x63c065850b0a5e 0xeac375803d01a2 0x63c3d389cd031f 0xeae2778510870b) (w 0x241c06b46598b1e 0x1a9c32489fc81af 0x30546c884cb0d52 0x2f4c08589ba8c93)) (q (w 0x265e2788c008f4f 0x2ad24dbc3851235 0x277e297890f20f6 0x18428a804117dd) (w 0x13c428849fd8852 0x31ba56fc0d71d8e 0x60456f4b2d8046 0x5dc2c38aa513fa))) (q (q (w 0x1e7a4fec295165a 0xb6c1d280610586 0x69432183d90412 0x408441c891106c2) (w 0x35e479c88d911ee 0x200c44f81890302 0x2cb44fe88250fc6 0x245448380cb052a)) (q (w 0xe9648c84cf0876 0x24143be83271e7d 0x243c4ef88ff074a 0x247c48082f70a5e) (w 0xe961c2803d136e 0x1d3c0e68faf1719 0x2a945638b6b1532 0x190e1d48587155a))))))))) (q (q (q (q (q (q (q (q (w 0x35c011801b0899 0x2e432188330302 0x41ec48288f3021e 0x243c267891f0c16) (w 0x240c15f89190a5e 0x2e40c080d68037 0xa544798b2d021e 0x2b1c10b88f88047)) (q (w 0x408434f40b9954a 0xe4471e8d490c7a 0x18d42ab814d11ee 0x1df405c886b113e) (w 0x6c47f8023120a 0x14bc48784cf123e 0xe9448189190196 0x26dc1c28901007a))) (q (q (w 0x324a00dc38515d2 0x14e42d98ee510fa 0x15ec5d38a31112a 0x241448881a5134a) (w 0x3bbc19388ff1d86 0x14bc48788fd1202 0x1de448f803d0196 0x6c2e683850c06)) (q (w 0x35142d54023936e 0x202c40388730a92 0x5340a3814b0086 0xfec0878bd30b0e) (w 0x33c06a82bf0b0e 0x200c0a580428173 0x41ec76189110172 0x23dc0c0890515fe)))) (q (q (q (w 0x8c481852b057e 0x6c34c85cd15d2 0x23f448089070bb2 0x26dc297890f122a) (w 0xe1448f803d0196 0x1dac82d90508037 0xdc2011c6f111fa 0x2e637888fd0ed6)) (q (w 0x23840a3c9a51209 0x8e3b288fd0046 0x8cc4b789c31339 0x1c4c2bd82fb13a2) (w 0xf544d287650de2 0x243c01188fd0a16 0xe144db801b0a5e 0x2e42ab87e68297))) (q (q (w 0x133c0a5890520a2 0x2dd447e89011232 0x14cc485852f121e 0x2e61c289b70036) (w 0x180c2958fff028d 0x243c01188fd0172 0x26dc01e80cb0a5e 0x295200dc3850036)) (q (w 0x44c7b240238a62 0x305c15d403d8652 0x52e0878d108173 0x318a0a6cbbb0085) (w 0x85e45388b10196 0x1e7a15dcf671135 0x33e1b280cf01aa 0x1bcc19283c70d5d))))) (q (q (q (q (w 0xdc63798bf486cb 0x270c7b0856912dd 0x1c4c379803f078e 0xe166fb8ed8807f) (w 0x223c78480d50821 0x204440a8b31187e 0x311c58240d5857e 0x3a442b48aea874b)) (q (w 0x23f4344868719b6 0x181425a843887f7 0x65c0cd8cab0bf6 0xce41f74411801e) (w 0x5ac48d452b8566 0x15266e085148a73 0x338428a45cd9e62 0x1a1e2fe8de28c87))) (q (q (w 0x2b8c7678df513cd 0x5cc48d474f931e 0x161c4d7874f0fcf 0x4345e58ac28e9f) (w 0x132452048078772 0xce45aa8ed6904b 0x259c82b874f0566 0x20e61c88ed68e9f)) (q (w 0x39c58e84570a11 0x5b44a0857b1d1e 0x205c5d8851109da 0x161c1dc810d1586) (w 0x115c76789e688af 0x259c41c8535131e 0x10bc74744579512 0x18142bd83910afa)))) (q (q (q (w 0x14e629c8940885f 0x29b422b853f085e 0x169c28589670e9e 0x1b2c4bf442f9512) (w 0x5dc4b3445789da 0xd7a3a7ca010c0b 0xcbc1f7413f827e 0x84476c435f8566)) (q (w 0x23d40358a349073 0x8a411683d29163 0xe3c54b803691c3 0x25fe27b86e6806f) (w 0x26760cc819b08f6 0x15a454b85a319c5 0xdc6c58aeb0cb6 0x369c3748713133a))) (q (q (w 0x2a5c32d8d8a936f 0x10a4e8c6e9006e 0xd4437349df9006 0x391c02e85bb0736) (w 0x335c7b0856909ee 0x1c6d8439b8e26 0x1cfc17d839a93fb 0x3d8462785690d12)) (q (w 0x5f447f42fb8e26 0x5f447c439b924a 0x5f44894a319242 0x5f44854a419272) (w 0x29043d48aeb9262 0x2c161cd8a31021a 0x2c144a7816d1251 0xfa619383e8960b)))))) (q (q (q (q (q (w 0x2c14596c33b1fa5 0x41444b7853307d2 0x16044e18569133a 0x142c7068f6119de) (w 0x14dc6fb87130b4e 0x5ac47e43e98dd2 0x2c4a4cec9491246 0x362c12f82530162)) (q (w 0x267454b83c919b6 0x12bc5a6cdf70a6e 0x15a428585a3097a 0x37dc29b899d1d2e) (w 0x169c1f483c90e26 0x5c0b58e9096d7 0x12fc2588b4c802f 0x4400b8954969b))) (q (q (w 0x3bf200bc0150016 0x15a400b8b6b169a 0x336c2fc87131d2e 0x14dc1f483c9133a) (w 0x41447c40179bee 0x8b41e743e9821a 0x33e44ef43cf8452 0x5f40ea8105126e)) (q (w 0x14224cec2bf0736 0x2c008840501ea 0x197c4e3847b002a 0x2d36213880693bf) (w 0x2dae4d9894b133e 0x2e8e4af816d1271 0x29944ae8b4d1455 0x260c315898494cb)))) (q (q (q (w 0xa24157899312da 0x244406a8eda8c57 0x26740ea891f11ee 0xe44520839b1462) (w 0x3562858a4906c2 0x1fb43d68c5d1e11 0x6947f48e1b110e 0x29944cec1d5057e)) (q (w 0x18f45d1853316d6 0x35439f873d0af6 0x1bac369850b1492 0x253c0b9890294cb) (w 0x29963778a65169b 0x108c2fa89932021 0x2b0c28a81cd0772 0x4345568aa519f2))) (q (q (w 0x10c0b689369747 0x28c43018ba31006 0xd841c880d50736 0x35615f850b1492) (w 0x23da1cdc17d1a2d 0x28c61cd88f902da 0x2e9c5b5861909ad 0x135e4b689a71e96)) (q (w 0x26744ae81731221 0x257c0b989128c33 0x1c5431584d70c32 0x3a3c39f863d0e2e) (w 0x28c42bd89710afa 0x3562858a4901aa 0x10c26bc6cf1719 0x221c43e87ad154a))))) (q (q (q (q (w 0xc4c0e68ed48afb 0xc9c64346198622 0x2dae47e89030c57 0x2daa5c6c17312b9) (w 0x28925b5c0d50736 0x23f44818f67064e 0x1ec47b38a249747 0x1b7c5d18fe7064e)) (q (w 0xe44747873f0cb6 0x3545b5857b12e2 0x2c1206ac50b14ca 0x15ec29983271d86) (w 0x3546f98c951bda 0x35629b850b1492 0x3a524b8c17d1271 0x2cc45568aa51682))) (q (q (w 0x10a532c7bd0f76 0x206e15f899d1036 0x2c166678731015d 0x173a5a0c57b1c81) (w 0x2b6e3298adb0a06 0x140c4e387151b91 0x194c6fd8de70d06 0xc0436585e28ca7)) (q (w 0x299465145e3988a 0x309a532c1050b0e 0x1ea42f185810d9e 0x26125b5c42703aa) (w 0x178a5d1c19b1d76 0x1cf25e5ce090d9e 0x364c1ca4bef99b2 0x2b6a5fac38b0666)))) (q (q (q (w 0x30066f68adb8daa 0x21241998bf50c1e 0xbd436f8bee9093 0x15dc2828e4d17df) (w 0x2fd61c5833319e2 0x18f42848409115d 0x27bc6e34c238dba 0x85c02186dd0d9a)) (q (w 0x85e0d2887f0ade 0xd846478c230e7d 0x15bc45380cb042e 0x2fec6aa421790fe) (w 0x12ec35f49ef9d9a 0x14225fdc4d91ee6 0xbea01ac5d5006a 0xbee4c086f3166e))) (q (q (w 0xafc16d83a71005 0x142c02e82fb13ba 0xbee4e081a513ea 0x85a1d3c59b1c6d) (w 0x75466742179662 0x2a860758aa09847 0x69e0d3840f0b89 0xbb2613ccdb1c45)) (q (w 0x6540cc838b065e 0x201e2cb8806988b 0x2f2a11cc66d0471 0x311e0ea8bcb820a) (w 0x318e0ea84271795 0x1a440f884350bf5 0x10d62778f0483e3 0x28d2632c0bf01e9))))))) (q (q (q (q (q (q (w 0x2bec7904c6f98c6 0x2c1e18d8b0695f7 0xbea315c9810c55 0x37bc389873f06c2) (w 0xbee6b889a31302 0x341c34789c31df9 0x2dac52688f11382 0x14dc487806f020a)) (q (w 0x17452589810a16 0x268c14a85f906c2 0x21fc0a648f194a6 0x69410487e51662) (w 0x37bc48789c100de 0xa5447889dd0a6e 0x294c52589811346 0x17e41b08ac50c7a))) (q (q (w 0x2dae6308ca291e3 0x26f2630c5371209 0x1012647c99f133a 0x1eb440d447b88f6) (w 0x21fc7e0481b9126 0x325636788669927 0x2482655c5810a29 0x165c4ad4cd78302)) (q (w 0x33867f688fe99b3 0x2b141b0863d0299 0x53638981a50e7e 0x229c39d80cb1d89) (w 0x2af431c8b5099c7 0x254231cc3b9021a 0x335a5a8c92b02da 0x265c06b4cd782ee)))) (q (q (q (w 0x341e19283f49a0b 0x12ae37c86c70955 0x142237cc1f31cf1 0x2fbc5504d0b81d6) (w 0x18e25f7c0eb0662 0x34d64ad8d118b2e 0x1b7428485350925 0x39c5c981611c8a)) (q (w 0x3912249c3910af6 0x5845c9827d183e 0x41c3d34b9381e2 0x36ac0b047a79376) (w 0x103c64c4c1f9a3e 0x15ec79e4d3b80ce 0xff44cb84a69a8b 0x19c42158adc894f))) (q (q (w 0x15ec0788cf69a93 0xe442bd8b9299ef 0x3c41cb8c6c9727 0x9bc33e43978af6) (w 0x16e43134c6d8e92 0x18f40ce85d50bae 0x32bc35482090812 0x32be21d829700da)) (q (w 0x8626a5c7931055 0x19bc76f4d618562 0x279401f8a849acb 0x2ca62128b28807f) (w 0xfa6b8cf8701ad 0x29f201fc7211a9a 0x3b345334a7d8212 0x18bc5c54a678c5e))))) (q (q (q (q (w 0x7c0ee4b8b8c5a 0x1e8200fc44b088a 0x177a6a6c0d3019a 0xd7a286c6cb0a1a) (w 0xd7e1c58e870f02 0x177e246848b0b9d 0xf0659f83c12015 0x2a325fec42717f9)) (q (w 0x2a945cd85970d8e 0x13c40884d73958e 0x361666c84aa8223 0x14526b5c0651ad5) (w 0x3b426c9c103085a 0x36145294dab89e2 0x1a614b80689b63 0x2eb2594cb290a29))) (q (q (w 0x9e410e4bad8382 0x29b44ce89cc9b6f 0x26ba4cec53714c6 0x14dc51a4dc18a6e) (w 0x1de43c08a009b8f 0x26764ce8dc09bc7 0x33a6e0c4ab13fd 0x2c84784804304ce)) (q (w 0x1fb43d680611e5e 0x224c58289411806 0x308c0ea82bf1c7a 0x26bc53689cd1402) (w 0x206c611406194c6 0x371c29b806084cf 0x12aa030c121120e 0x28d45368a811fbe)))) (q (q (q (w 0x206e6f1872115ee 0x161c4fc8dc113e1 0x206c56b877d160b 0x206e6f1872115ee) (w 0x2674316863d00c1 0x196c01f40619036 0xe847b38d711abe 0x3c24021830f019e)) (q (w 0x74436784f101ee 0x2a3428a81cd03ae 0x1eb45528f3117d6 0x3e14443887d110a) (w 0x6942138e1b064a 0x29b44e68a0113ce 0x29dc4c78a63135e 0x484483850b14aa))) (q (q (w 0xd94217403f8c7a 0xdc46b740cf931e 0x2a042558a89158a 0x279c01f8f85019e) (w 0x295453689cd1402 0x206c6e380610a6e 0x28b46478a2a807f 0x26b425589b280c3)) (q (w 0x142c4d189a70f36 0x14546a88110819f 0x222c4678b9b151a 0x1cec6718705109e) (w 0x6044a04365884e 0x354403381108cb7 0xf5c1048a8d0a2a 0x2a945a18d731abe)))))) (q (q (q (q (q (w 0x221c43e857d0fda 0x4462c38427034a 0x14dc1ebc60514a9 0x1e744cc403f807e) (w 0x15f406a80ce8afb 0x26bc4cf88ff1332 0x15f640d803f1346 0x99e63182671221)) (q (w 0x27e44898df712e1 0x99e3898267149a 0x161c25580d51231 0x246c4878905123e) (w 0x18e44af479b98c6 0x1e6c5268a710b0e 0x38f4498426784ce 0x184485863d02fa))) (q (q (w 0x15f41338a2913e2 0x2652030c81b007e 0x271448089bd18c6 0x1aba030c03f00c2) (w 0x1c0c31180d513a2 0x313a133c3270dde 0x1ba447e83fb13a2 0x33bc4db43fb9b4e)) (q (w 0x142c1fd81731a02 0x24121fdc6e90e8a 0xfee1fd857d97ba 0x3ee41fd80170af9) (w 0x5e030881b007e 0xf1c1938ffb0e05 0x29544fa89dd0dd2 0x18440d80171302)))) (q (q (q (w 0xfee06a857c802f 0x27ac357c5870955 0x1abc4ff479b93ca 0x1bbc3818327140a) (w 0x415c1fd86230f36 0x5c030881b007e 0x1c0c315862287f7 0x27d44ee83270dde)) (q (w 0x18440d83fb14aa 0xc9c3118ff287f7 0x29344fc89e101aa 0x206c00b83fb14da) (w 0x99c4ec401780c2 0x28d4514897913e2 0x5e030881b002e 0x5c030c2351201))) (q (q (w 0x318c5144017807e 0x3a3452689a3121e 0x23fa06ac017007e 0x15ec4d24235830e) (w 0xfee0c3891284cf 0x18ae01f8e8d002d 0x15ec17d88f112dd 0x2774487817b126a)) (q (w 0x1c4c3158a4b14aa 0x35400b83d5007e 0x18ae3d987fc85f7 0x18f4204826706c9) (w 0x44470d85c5034e 0x247c2da81a50b0e 0x8d41fd81871222 0x247c35789188223))))) (q (q (q (q (w 0x3ec43988208846b 0xd9681c829504cf 0x444398c86f121d 0x35401f801705f6) (w 0x1d943bc823481ab 0x5c0c381119236 0x5c1fd80d5007e 0xd9452c4235807e)) (q (w 0x69403787650ef2 0x292c4d18a55121e 0x5c06a8235149a 0x61c48540d5807e) (w 0x5c06a8a29046b 0x5e01f8061007e 0x246a01fc52f135d 0x35629880618a5e))) (q (q (w 0xa944f742fb802e 0x85c61388351116 0x263c53186251402 0x40a43bf84270ade) (w 0xbec00b803f0a5e 0xd9629c8966842f 0x33449345399bee 0x21fc4538beb034e)) (q (w 0x3ec4255888b1122 0x4842b785391512 0x16d453b8a1f00de 0x5346878a888a73) (w 0x1f8c598887f1686 0x280414a82090fca 0x298c54081a50a72 0x14bc03784270ade)))) (q (q (q (w 0x1bc133403f807e 0x2a045448295034a 0x1da440d8a63135e 0xbec10b803f0ef6) (w 0x14bc536403f802e 0x28d201fc017007e 0xfe00b803f0a5e 0xfc0a6c52f1399)) (q (w 0x20e452a4017802e 0x2694487403f802e 0x84401f85371092 0x5f44a0403f802e) (w 0x844133ca55042f 0xfa17dc03f002e 0x5c17d88492106 0x2fbc2bb8cf0807f))) (q (q (w 0x280217dc38b0662 0x8444a082fb0302 0x14e60be891a85f7 0x84452a894105f6) (w 0x8440a3890e85f7 0x51e00b8bf50a6e 0x1b3c2868d8905fd 0x189662189a28a1b)) (q (w 0x51c3128c472095 0x188c17d8bf506b6 0x109c00b8211007e 0x415c072865a807f) (w 0x2a2459389e701cb 0x1de43b38a55135e 0xfc40d8427002e 0x11142df8f38828f)))))))) (q (q (q (q (q (q (q (w 0x1fb45f5889f0402 0x308c44988911686 0x279c14a842703aa 0x26bc54084cf01ca) (w 0x206c00b8a5514c6 0x243a072c147007e 0x116c74241118222 0x311c0c389dd0642)) (q (w 0x1d9406785370222 0xfc40d814701ca 0x290201fc017084e 0x29b400b82110a6e) (w 0xfea067c03f149a 0x2934067881b0a6e 0x373a01fc03f14da 0x161c08281251c52))) (q (q (w 0x3960be8930819f 0x28d429b890b0422 0x44601f80171452 0x44440d85370469) (w 0xfe01f8a351452 0x41ba088c5311235 0x246c63789e7160e 0x15bc4d78a6d0a62)) (q (w 0xfc2978017007e 0x27341c2842e802f 0x49631c8966807f 0xfe41c803f0e9d) (w 0x3b6410884930035 0x5c01f86051402 0xf5c57b403f94aa 0x4944f341478e42)))) (q (q (q (w 0x250429c85871cca 0x51c3a287911726 0x124c76c412594aa 0x6c52a87450f22) (w 0x8d622b8510828f 0x4940a3860515ed 0xfc52a80170e42 0x4943028de2824b)) (q (w 0x3cca01fca55007e 0x5c29b801b0422 0x243a0a3c779024b 0x8440a382fb9d0a) (w 0x1de400b85370036 0x14dc00d4147807e 0xfa217c21107f7 0x10bc17d4125824a))) (q (q (w 0x5c01f81250a6e 0x11165a38e6a824b 0x24d2249c537007d 0x60c0bd88ef19ee) (w 0x5c249801b121e 0x1bfc22d4147828e 0x6c2dfcf330a73 0x4940a38537002e)) (q (w 0x14e46214125807e 0x1df4249801b120a 0x51e092803f002e 0x124e495817d1209) (w 0x10bc092801b17ea 0x14dc00b803f028e 0x21241fd4147807e 0x2fd41fd442f8ef2))))) (q (q (q (q (w 0x10bc0a38ad713ea 0xfe00b803f024a 0x41f448d41258a5e 0x6c1088364828f) (w 0xfc2988125002e 0xfee837891a86cb 0x116c217c17b1281 0x5ec1cb89408a73)) (q (w 0x280400b801b1236 0x49401f83650f06 0x1d3201fc03f0a62 0xb6a1b2c70f0762) (w 0x1f740d687b506c6 0x43c1b581911de6 0x1eb45d28cff05fe 0x8ea0c8c2bf1806))) (q (q (w 0x1c6c44a85f10cba 0x373408086db0e32 0xd8e1e387750d02 0xdae53984cf1715) (w 0x182c1958f450fb5 0x18962918a3e872f 0x29da31cc0f31971 0x1aac33346258c4a)) (q (w 0x362c2fc85c904b2 0x196e1ad8cbd186e 0x194a32ec17312c1 0x73c49e46538ef2) (w 0x1aae558872e8ccf 0x1a0c28d8c5f0871 0x1c3e2f985f7062a 0x34c33380f90601)))) (q (q (q (w 0x386207cc2bf019a 0x7d23b3c3b703b2 0x1da62f985f100b2 0x29123bdc59b1cf5) (w 0x1e6e290877f8a5e 0x23d454082891985 0x3d9c62c8c8707ea 0x28d45368a89189a)) (q (w 0x1e0c297852d131e 0x12ac57689668f3b 0x28d46e48a810fb7 0x29b4544852d002e) (w 0xe3c3bd879d064e 0x12a4090801b0e7e 0x1e6c3c187150ace 0x2f044d744a983f6))) (q (q (w 0x12a43c1852f131e 0xc6c1ca44a981aa 0x14b400b43959782 0x2f0400bc3950036) (w 0x3d9c1f843958f06 0x351c18d838b037a 0x2a043ed8a888acf 0x14b42978a3514da)) (q (w 0x372439d89df06e2 0x159c00d856f1682 0xe563c184a9072a 0xf944e38bfb0c4d) (w 0x321401a8651064e 0x12a41c78cdb0e6a 0x1b7c36d86d31782 0x15bc29687830ace)))))) (q (q (q (q (q (w 0xa2470940358dba 0x3d9c82e83f311ea 0x29b45448a351502 0x14bc71d86611236) (w 0x15bc29680350e86 0x1e0c2b3801b0e26 0x1e0c5e08017072a 0x5c297898e802f)) (q (w 0x2bc1328208802f 0x1e6a01ac1a500de 0x1fc1104017802e 0x2f8c18843959e1a) (w 0x17ec0cb90488953 0x48408845678b72 0x6ba00bc0170a76 0x2f2a088c6470c7e))) (q (q (w 0x1e420d7c1db085a 0x10b63a187410e26 0x2bf446781fd11a1 0x18fc2da8a130cde) (w 0x1a8c02c8e6883fb 0x14ee1b9902480b3 0x2142328cd0515bd 0x119a39ac1c1194e)) (q (w 0x134c657473b8ab2 0x1e6e2ff85d28f07 0x1b7c18585e70eb5 0x2f3c1a88c288617) (w 0xfd41f8824f0476 0x2cba2f3c3c71a1a 0xa0c77b479d9cb6 0x1f6e11481ef1136)))) (q (q (q (w 0x145240dc2cf055d 0x20e65528bd519f6 0x472424cc5507e1 0x182c7174885817e) (w 0xafc57d48a78656 0x1d403d840691e3 0xf419481e9043e 0xcbc4ed8fa280eb)) (q (w 0x249e33586bc8653 0x17da49ec5371d19 0x38b24b7c1970336 0xcb45a949958c1e) (w 0x3c004801310ba 0x24009885d022e 0x5a460c4117801e 0x263a0b4c231032e))) (q (q (w 0x160463442318a6e 0x2d0c2f2866d0ebe 0x23f22f2c427154a 0x14dc47e42318462) (w 0x65c0078dd49333 0x12147be499d8336 0x269e2448f12934b 0x26ce0cd81950ba1)) (q (w 0x66c0ca861116e5 0xcf6269833c8c23 0x19bc55c8dbf17a9 0x2451049b7958e) (w 0x25224dec00f0026 0x61c11849498b12 0x216e291885a938b 0x1bdc53f83271441))))) (q (q (q (q (w 0x25cc00780090026 0x1abc4c949d1938a 0x4c73c8c9110be 0x65c00780090332) (w 0x27444be89c512e6 0x66419389bc8333 0x21a20ccc9c512e6 0x263c4aa811702e6)) (q (w 0x45e009800f0012 0x2ca24e8c4250a29 0x69422288d116f6 0x5b44918be510f2) (w 0x21f469d86350aae 0x20b4422883310d6 0x26147dd816920ea 0x45c4be87b10956))) (q (q (w 0xc9c377892f01ee 0x264c4aa858d131e 0x21740cc83a11aba 0x24009822b0d32) (w 0x25d40cd8197001e 0x27144b9843b130e 0x1bac75c85fa822f 0x666267819b032e)) (q (w 0x30544c286411442 0x108c21384251142 0x14544dd887f09de 0x240098b290a22) (w 0x8ae4c38975001e 0x12b460684b910a9 0x66443d84230872 0x18fc3548289052e)))) (q (q (q (w 0x3e0441681251322 0x65c00780090026 0x142c267843b0336 0x214c4528c2f0b7a) (w 0xcec6b04125931e 0x112c4b6887b00b6 0x8c42138c23030a 0x24009812510be)) (q (w 0x133c0cb8195001e 0x223c61789c512e6 0x49608b898f10a6 0x3c01f8f81131d) (w 0x66e285819b032e 0x263c43f88a10331 0x66c4c8863f0b82 0x108c213840f130a))) (q (q (w 0x144428a822b0d96 0x49621d85bd024a 0x5a460c8f970871 0x39420b4c197001e) (w 0x21ec4b682b10676 0x8c42138185188e 0x4c34c816910be 0x65c0ca800f0012)) (q (w 0x45c4e289730876 0x288409289830a16 0x49600780090026 0x26620b4c3751199) (w 0x288408b8125020a 0x45e00780090026 0x216a092c62b0531 0x3c0098009022e))))))) (q (q (q (q (q (q (w 0x25244be4117931e 0xa6208bc1170a46 0x45c51041999002 0x45e00780090026) (w 0x36620cdc5231441 0x2eec21f422b8ab2 0x6b60d68b3110fe 0x26f408b853312f1)) (q (w 0x45c2978980822f 0x3c00980091442 0x8c6098815a822f 0x255221ec43d0b81) (w 0x9fc34b443f82e6 0x3932222c5f70be2 0x17822c6c2c913b6 0x2054601888f11ae))) (q (q (w 0xfc42f683f68b83 0xfd450c83f08bc3 0x10fc434462b8ebe 0x14bc7818537087f) (w 0x45c23b846b08e2 0x175412a8c6688ef 0x93465642559e1e 0x1ec63378eca8c83)) (q (w 0xfca400cf77163d 0x11dc51046418c82 0x17c40f4862888ef 0x1b1c289482d8bf6) (w 0x1b9c2a98014908b 0x31ca42ac5b90866 0xc6c69585d30bfa 0x32e420f81c1175a)))) (q (q (q (w 0x216e2dc8e6d0592 0x142436e84f71fb1 0x6c17582e71ade 0x3a4c27c88be90bb) (w 0x1a444e3885c90bf 0x1c5c38a823b0ace 0x1e4243cc6f5131e 0x1d0439e868d0ade)) (q (w 0x17f42e585c910ba 0x28840f985fb0bee 0x7042dc88790f4a 0xd1437a82e7037a) (w 0x1c644bf42e78372 0x17266888a88868b 0xc6c18b80551921 0x3ddc3fc45cb8592))) (q (q (w 0xa1b4c36906ee 0x3c642884377819a 0x1cf606b8bd3020a 0x15d629b8575123d) (w 0x318c51c47419512 0x7544bd479194e2 0x21e615f8b6a90bb 0x21ee05a84b30155)) (q (w 0x1bbc19387851bc9 0x252632a85ce9247 0x178a4aac2a318a9 0x1c9a4b6c1d5084e) (w 0x1eb45c04975908a 0x315c167823a92f3 0x25fe8048d9a92f7 0x15e42b5887b0015))))) (q (q (q (q (w 0x3441ba82e09303 0x50e2a781429307 0xd9c333454f82c2 0x11fe23f81dc930b) (w 0x10d23cdc5b90f35 0x11cc2bf443589e2 0x524395457f88d2 0x149c64485148293)) (q (w 0x2524c3c105154a 0x29204ac46d0ae6 0x30b43ad4285850a 0x26467a085fa8ae7) (w 0x39c24c9c533007d 0x17060ea8f8d0b82 0x146c3ed884d1ded 0x3d600280f48fb7))) (q (q (w 0x2d0c440843d15b9 0x10f62da88bd1186 0x5360a681731381 0x27340a685371201) (w 0x1e663cc85aa829b 0x37820a6c14d1299 0xfca480c6e9193a 0x206c1f7494d98aa)) (q (w 0x26665ca8f069037 0x2a424dec7851bbd 0xa3c354463b8c76 0x271621285289383) (w 0x27362c381050c75 0x255663c89551769 0x277e1528cdb1421 0x3aa24f7c1451619)))) (q (q (q (w 0xa12508c9c70caa 0x16421c4285897e 0x1e044ef40598d46 0x1d36636874c93bf) (w 0x130e2c584c30b55 0x162e15b878914bd 0x19e454689631829 0xadc05a49638b0e)) (q (w 0x3d600680f49433 0x353a51fc41f1aa5 0xa0c5c34a5f8eea 0x29c6389875d1d2e) (w 0x3e4253fc2830d2d 0x2472562c5b90c02 0xdda4d8c9b1067e 0x1b7c188437781a6))) (q (q (w 0xd3c127827495af 0x2434068893284eb 0x12b449349bf937e 0xa846bf8e7708d2) (w 0x148c6f086e31b52 0x1bac19a85330c36 0x13bc6a88962924f 0x17145468515081e)) (q (w 0x21fc5bd888d0c96 0x16d42c388cf11a2 0x3f5a2e2c609084e 0x1042778963081e) (w 0x2a3476685150c96 0x161c21385c5199e 0x2e0c5bd88cf10fe 0x299c2da88d1111a)))))) (w 0x223448385d915d2 0x5c591a2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,139103321989303),(13,1139537711398584407),(15,99143871148963304418385990),(17,16644251744),(26,89464237222577361268318233),(27,77078356160951919358484642),(28,59243416400319521383055493),(30,1040432130579177619),(31,1139536063473451095),(33,11363649245956354228265),(40,13825794191),(44,77077913371533560258347208),(46,1153061709319733421),(48,15100739608),(52,10920981420936351916049),(58,70126220757662197494333593),(65,1121523314164293729),(74,8301958157414505267333),(78,62871669684270893469147278),(87,10920927384338228887560),(92,9372026958920956649616),(93,12654975394653858742280),(94,130869245464505973024653331),(99,100067639189659),(100,7748447747163028619411),(103,38387195238940657437827097),(106,1843224),(107,1033125766064871882756),(108,1116979029519540358),(110,846777897163399315),(114,900805693891215385),(122,810733705035423879),(124,540419908405385789073630399235132445892629),(126,11437553313092724842521),(128,9445881521099197178046),(136,419248647526212502388084480795719975976966),(139,1335409),(143,1008912431551160473),(146,262462633281657466569179332624),(155,10404391531424638009371),(156,389329884951174371177438964367626783047694),(159,619035913110468662295442718866),(161,121508518387858),(163,16644243485),(164,14020088513049064087579),(165,11437373169107428777991),(166,1474612),(180,4612194980714175078429),(199,76473081297118850762317849),(200,4828255632155160073100154185134072239816556584),(201,218259904036963),(204,123615026459538941398024208),(205,118207298977924),(211,13134536697924534214661),(214,15385071001762416197637),(215,463918594066161671),(223,8707908163811694452869),(225,810742502202318980),(226,1026919682631073957),(227,1026915284316102788),(228,1026919682362613892),(229,1026919682631049348),(238,1459221259950268420),(239,732949363068065805943653335046),(248,9076838540037728886919),(250,819750800968704134),(251,1035923583082487942),(252,1035927981531652230),(254,38388006967746293205286953),(264,140754468380829),(267,136349911621657),(275,1806001728584532012),(277,1711436585126076507),(279,15237474523479968129046),(280,990895282651824155),(282,7221384636383246640998920344600598),(283,8412562077158187901096),(284,108211479504872670568833097),(285,102266259734690),(290,307041168638461097597651427356),(291,1657386790648389669),(292,13577312588992682000429),(293,128452353101016640017170444),(298,69219342092158518741409940),(307,136354475507737),(310,911213333594141958286417928200),(313,1035927981732978822),(314,105016045478050),(318,125355601207437),(322,16040190086),(341,9187518997881305768086),(343,1085473625552068770),(349,69822587354720235020370070),(352,1387141674538803220),(354,15237573608719084118071),(355,15827698258648691277843),(362,837769598330101906),(369,7674534665130284777605),(370,594278926303840326245927731336),(371,344406966077662712247436146751433522479191),(381,1008892088639291457),(382,11437229051170506792998),(389,633902378211962683342391238823),(391,855785096552431766),(395,1148524020133961878),(404,7121258459653295325332),(411,1387199398966370324),(414,13245271191818223099912),(418,1148553160078090418),(420,136347965448279),(422,93998483759847569669636122),(425,8117549263472565567628),(429,1153058409375260853),(431,76473450290564168848580770),(433,631423777865825845540898136226),(434,1720444882952609847),(436,556765430383695264656238594625199506169885),(437,1657456611449118793),(440,9445881522746383933623),(443,14499438108649850052614),(444,307041168638452088749129302044),(450,1148557009844969569),(458,4706014259679983407852216439144582),(459,631424684191034964569100369974),(461,10469777433),(462,77078282130749907755303060),(463,1135011022027219100),(466,77380661434357071432130722),(467,77380661420846272550281435),(469,1540282755714834454),(470,38388006873161902521286687),(473,1720444882952609823),(477,37783433354953239219109968),(479,118479379190005248588890142),(480,574474000815771167788012716168),(487,105565935550637),(488,628947895979257966596365402260),(491,16644833345),(494,9408965514403885097150),(496,1062975421307985957),(497,636375536251859229494211821730),(500,83568722632727),(508,1491011),(509,16644571288),(510,188022797295683),(511,138554573168781),(512,887298196832829572),(513,896305396087570564),(514,950348591616016516),(515,574474000446768720772995268740),(520,609139345890729509867723448446),(521,13503584176538181550126),(522,9335097462319832735945),(524,1040457421494231173),(528,1026932878649892996),(534,626472622134718654160500687036),(535,136349911359513),(538,262469585527588075255755751428),(540,963883583378350214),(542,115154243088435036375621705),(543,684627416702812257),(545,1878069772278267964),(546,628947897750361596845895565510),(547,89464237222577360865640473),(551,66498668616648501276983430),(552,8707894637619850805385),(553,9408961004756541432034),(554,69823804916390844010201257),(555,13135072653769861390372),(556,12101528030949210136644),(557,139100570427549),(558,123324527485173324740878398),(563,15053020595190753755202),(565,923326993851793540),(567,71335183677961894102401192),(568,932334193106534532),(570,1153027619828400189),(571,80273342496881),(572,15385134050510213890067),(573,65894242622850078675615876),(575,1459221260285812740),(585,864776900563443776),(590,1657386791655301168),(591,1657386792527716400),(594,15237582624165011775561),(595,123625283051928447866822660),(596,5192905983371837441557511305314479),(597,4685981958111276752969),(609,12987079838376689000521),(611,123314603042287727034376258),(614,1139540462862303411),(619,12618144956902162350131),(633,1153058409375260841),(646,272377941987911969985345806358),(651,2924887),(654,122608969900183),(658,16643702808),(659,15237433991081509568537),(660,103367843486942513972305945),(661,77380144655278989490069657),(668,9335169495171837992985),(669,11363757328498919055401),(675,4685981949314176983088),(676,846808417636857832456608858151),(679,56826376417833354746019980),(691,609138438938101360918879723692),(697,42540468498610616544782824196476829840),(698,17047691390),(702,105563317608512),(703,1135030266232430748),(709,8892402629996791210129),(710,75262753538481367301767316),(716,2555846082366163931527589801771038),(731,222108194734179),(733,15436906723),(735,77682819084237044726898753),(736,314470925933343368480150593558),(738,948300458099523999769880616984),(739,13134644792563807584292),(740,1144050650632871967),(741,1148524020133961863),(742,68628332336953563078063060272816922694),(751,1044961022799651021),(752,9445602263833949700261),(753,31133049903827740552118294),(754,1022615853110874661485617422374),(755,633902377732338309336034369698),(758,105015844151461),(762,1071984270166769830),(764,1148557009912176828),(770,16643792961),(772,38388006954235494054682697),(776,132506520723619),(780,40877614983828106289944744062851145801),(782,1153058409308160169),(783,12987079838376689066064),(784,136349106315295),(786,876630),(789,633902378396380563593334554786),(792,195720251220004),(794,106390158108042179981795401),(795,309519165702432890982991708228),(796,1031425481885761669),(797,38388006882169101574660118),(800,633894519456098771227909783725),(801,28412966854740718129430536),(804,539068416266718458408634578121970246172713),(805,13134644785966536564809),(807,2271899778577775274351287710793772),(808,6936816843471500443858233213370372),(809,9335174030110903541857),(812,1540300897656692758),(813,633902378470289132129839653026),(814,7181443097),(818,1135039063399366860),(819,2150098843603716459575852614696964),(820,1135039063399170220),(821,1135037413527748780),(830,13503521126143398363182),(831,8560158544446727987336),(835,72846488535441619373424808),(837,311994441502579288907440308268),(842,1080995317645164711),(843,1144046262788145326),(849,1148550411634647238),(853,1878069771338743868),(855,4685981958111478079561),(856,77078097884012491241300130),(858,58337533764408135539343493),(860,309519165997544756919495245870),(868,1711436585126035507),(872,1927607717301207090),(886,38388006882169101775986713),(892,8523251547150365376647),(893,1121532109519233172),(902,4549872033103966266778950729439387015143039042),(903,40878649505574645177692573188757012646),(904,9335174032860353331369),(911,1144052860663316666),(920,123155503644737),(922,8560320675683117465733),(925,1010196854899879905402200621122),(926,31240779569487587382754323810999820660896341999620),(928,2080894),(933,13577312604386918735920),(934,945896811412547764048678862926),(935,16644571233),(943,1153061708313116862),(944,1035927976699158551),(947,38387896273771052065546287),(948,609138438975003871658447847592),(951,1148554809748234424),(957,77380661420837475651690679),(959,15101247574),(961,500950148459655933253255014664144809173009),(968,628943060570866151695617171481),(969,1751936540138848260),(970,7674638263315883761806),(971,124824616366432827151122451),(972,37783433305411993916276796),(973,1121523316177797284),(974,4990047236498794649552538305634439),(975,1823994134176776196),(976,1842008532686258180),(977,15385147558008749203476),(978,1126035161940942995),(979,983027757818548728225922801668),(980,31133308234815862091358230),(981,8376949633909195151582347344945156),(982,3547445),(983,1135012667535925273),(984,108203546837467422681391177),(985,1751958533056086060),(986,1769972931565568044),(987,12987016787982040137801),(988,8560320698774472663204),(992,3514649),(993,3547417),(994,3219739),(996,3318043),(997,3514655),(1001,3318049),(1002,3350817),(1003,14352044320389790793794),(1004,421967749017621098016838501415330152333316),(1005,5152326320672602172008432993231014),(1007,3252519),(1011,136349643186207),(1012,1661854653530554376),(1014,3547433),(1015,14499618272979467206722),(1016,14794766178158820032578),(1017,1783483730447679532),(1018,14942340130748496445506),(1019,1819512527466643500),(1020,1842030525603495980),(1021,124826092304153396034289690),(1024,34897455101275552221723189660698893114725278105644),(1026,2548009),(1027,4685864846376405737503),(1030,14056905428455328612372),(1031,16644178017),(1033,107599010140683813456879657),(1036,1387177408666705956),(1037,5192893603971444587754762314080418),(1038,1010191111911895880212456988738),(1041,272377941692741541310297989142),(1042,12101519029247312207942),(1043,3547457),(1044,3252549),(1046,41211057936378048837614619307072340151),(1047,3318085),(1051,3023177),(1052,8377269068686499480202566817071126),(1053,419248647505922664539475915849179544715280),(1055,126035128804232467466305562),(1056,129661795582611912733114394),(1057,14020088513050473963612),(1058,1540298698364862486),(1059,1878068121400131634),(1060,77378373754333815016538269),(1061,981897982156210240),(1062,1144046262788087982),(1064,1044961022799282309),(1066,40878446674046132131719805835955888275),(1068,1080944183911415920),(1069,41875712476804072290849526162107039877),(1070,11437445226701668032534),(1071,9076816000597370257555),(1075,12618036865013211799574),(1076,684627416702812184),(1079,123151745294361),(1081,3514721),(1082,1008886589873487968),(1084,215423631761244696245591810068),(1085,932341889620869256),(1087,3416421),(1088,3449189),(1089,3481957),(1090,963853893275656326),(1092,14020088513050473963580),(1094,3449191),(1095,3481959),(1098,8892375605650314944687),(1101,8523251547150365327510),(1106,3481969),(1107,9187518980837935972488),(1110,1860053722890649650),(1111,13134568224770857803817),(1112,1117002668414541833),(1113,51177427936563469212387987541813526534),(1114,136354073264332),(1115,8892375604550803497161),(1116,1878060425020194852),(1117,7268841412844082880644),(1119,1108009767241474203),(1120,1116993323170717828),(1125,14020088513050473570349),(1126,4612194980714644938793),(1135,8560329705973257527462),(1136,139650796011693),(1137,12986944728738600427593),(1139,115457101809195093984813111),(1140,8560329705973257527465),(1144,26296424243129542303227924),(1145,38386973832963681350492182),(1149,1008928926910300366),(1152,633902378322665666335762530401),(1155,548888),(1156,12618144960200965808201),(1163,12101424440460393652249),(1169,1121528813735911607),(1171,2810232856300132929046583392310570332368117857),(1174,940942028867029695485570416676),(1175,1107986675685154966),(1182,16710901825),(1187,37782916823603376103587876),(1188,8892375604550803497156),(1190,77378373754329416970027165),(1194,77378373727311666691154065),(1206,31133049917338539434254358),(1207,1108013067185733795),(1208,1035913683048079385),(1210,940937797626638517488289628182),(1211,77075810226508334890238102),(1212,1950091627691679780),(1213,609124836788429574634028155030),(1215,609136625549358428175966994583),(1216,66799645494767073151221893),(1217,11363757328497979400217),(1218,170158797070203461017491916287379673071620),(1219,8377244302933689243461209767206937),(1220,13577366650333441073200),(1222,8781695141208258961583),(1224,633902378211985201343145492646),(1225,1139547610224590935),(1226,616566985794377865346520776836),(1227,1540282755446136851),(1228,77380661164109754017267869),(1229,1387141674270367764),(1230,9076843046386605293731),(1234,1477231810236194886),(1235,269902968640626434001976442908),(1237,15089828501747556081668),(1240,9298280511169976664088),(1241,129757943210147),(1242,131948912320537),(1243,68625127698899583332016240310006505542),(1244,9298185895992430764099),(1245,983027757818548728225922727940),(1246,1121528813870129336),(1247,7896017197252722999317),(1248,13577312604387119833129),(1249,123160269340877),(1250,846789373845033079410140831769),(1251,125908712800453),(1252,1711436585125765173),(1253,7221154384979205387013652677926948),(1254,38388006895679900456771609),(1255,279805582297442758076450619465),(1256,12617996332616364138518),(1258,1153045214564843677),(1259,122407650373614628820762655),(1261,869298644079460514),(1263,9335137994714264248482),(1265,517249969098023311461261407400700556984364),(1271,86321931657268),(1278,1067478469435760787),(1284,8117436686676624883860),(1285,26296424243129542303277076),(1287,1337631218984419376),(1288,8892371100950639263949),(1289,14093884498193834369118),(1290,1121500773102297223),(1291,34156139337704901708029969),(1292,8892267498363100954760),(1293,628947897750361596845895303334),(1294,846777897163571333),(1296,136349240836228),(1297,633902378359595187678180262094),(1298,42540285907390561996526975170991505576),(1304,10470228065),(1311,1031445275376517253),(1312,1035913686403563617),(1316,139652338819167),(1320,9408911458013143376062),(1327,9408924972110560370878),(1330,21103644608690191010825628886476464148),(1332,12101424440460527869969),(1336,77380661434359819607441570),(1338,124825391327875845084078121),(1340,13577312588992816218159),(1341,208924121587772),(1342,14647106643980540108804),(1343,1144046262788145343),(1350,12618036868861838114889),(1351,6936804533563372576901),(1352,1720444885033271358),(1353,14093884498192558907423),(1354,779213455781740692),(1355,1148524020670759074),(1356,1720444882952806462),(1357,3023205),(1358,108313439240333),(1359,37783433354953239219011613),(1360,869298094323679385),(1361,869294245831483545),(1362,3383639),(1363,2810185),(1364,1481735960290443286),(1365,31133308234815862963617800),(1366,3383607),(1367,14093884498192760234015),(1368,3416445),(1369,3121505),(1370,105563317608472),(1371,1071984270166614182),(1372,14093884498193834369086),(1373,1153061706366836926),(1374,12655038443398636167190),(1375,1540282755446104086),(1376,1396149973036736534),(1377,11437373172956055117855),(1378,1139537714687090857),(1379,3383679),(1380,3137917),(1381,38388006873161902319960095),(1382,3121521),(1383,37783433377478385121067088),(1384,11363464594523139842073),(1385,101715093749800),(1386,1148557009912430812),(1387,9261373514976482222246),(1388,1157562001754161216),(1389,76473745681695617339662520),(1392,12885491776),(1393,1253448),(1394,136899398795288),(1395,10201137176),(1396,589848),(1397,900805697582407752),(1399,1157562001888608320),(1400,2271904730338006202848682145497134),(1401,5608377720134768689176),(1402,76171182117838041390874757),(1404,13245226163519336554518),(1406,38388006967749042118574128),(1407,101709120864280),(1408,115465033918161135642271766),(1409,9408695262688423854230),(1410,594280739471172763566899650624),(1412,14093884498192558989367),(1413,140204712927420),(1415,1112492474403037332),(1416,869296994543542434),(1417,10470162529),(1418,126045163959114853190877234),(1419,1724940787072729168),(1420,3023207),(1421,136349710721076),(1422,9445872508951536042172),(1423,262470492037476332793191841836),(1425,103366442524819),(1426,896315842521899142),(1428,484618917284410936155224662267531169546244),(1429,900803498021822473),(1430,9445854497301805408425),(1431,9076843046387410083975),(1432,3416373),(1433,8781695141206178586793),(1434,9408708772936409096342),(1435,1148522920622260386),(1436,1139514621721690274),(1437,1148557009912398008),(1438,9445854497302006636713),(1439,70124818818631641123307656),(1440,1153060609606557853),(1441,3383655),(1442,2941285),(1444,9335052421375286984858),(1445,38388006967750141026107440),(1446,100065759469622),(1447,1121499673590669445),(1448,105563586043968),(1450,9445872482560236716189),(1451,1540278906014556182),(1452,3121461),(1453,631419243840446821342454792354),(1454,1391681012522254396),(1455,14020097521897922011165),(1456,1711489362825265212),(1457,38388007008281438160666684),(1458,38387896287284599256899625),(1459,38388006895667805359087654),(1460,1121498015665127448),(1462,869298094524981415),(1463,2531625),(1464,123158187999257),(1466,684600476050317336),(1467,83569393803288),(1468,76171182117838041390874820),(1469,3449175),(1470,38388006850641155605127193),(1471,9076843046387410583591),(1473,3449161),(1474,29319919527915765965029384),(1476,3137847),(1477,202326246514768),(1478,125351037247513),(1479,11990861078954968186946),(1480,3449129),(1483,554652452634508220337224466528),(1484,123158187737113),(1486,828762948898160788),(1487,136905304703072),(1488,1711498158918287420),(1489,1148554810351706214),(1491,77380587593326032367927453),(1492,11437553318590417379350),(1493,9224412492627606724791),(1494,1062975421308903557),(1495,1144000075715584025),(1496,3514711),(1497,2810167),(1498,77378373745326616365777041),(1499,1711437685778513980),(1500,138555176222816),(1502,77380144655275690619584669),(1503,1153027619290603581),(1505,9445818464106941358256),(1506,10920801280799883444249),(1507,9445881489759290073250),(1508,103367843513964111937658905),(1509,3800421130838347137049),(1510,1612349146651058246),(1511,1148555905367113890),(1512,963875879883816985),(1513,1787965337157812228),(1514,15237506057473788264470),(1515,28412966863738020437475350),(1516,28412966809694825110355993),(1517,136901412061238),(1518,105559626350617),(1519,77378373754333815486300305),(1520,77380661164111953577394321),(1521,9445602263833815408807),(1522,68916889154720540321357977),(1523,4169450589554852831249),(1524,12885696537),(1525,3514697),(1526,279803768023152502811975254024),(1528,262474118076966323544475885574),(1529,12101573059248230899720),(1531,633901471333153050184327233708),(1532,864783493941755929),(1534,99135717629532080812924953),(1535,846777897297813668),(1536,9335174030110970650808),(1537,3547447),(1538,14093884496544566927454),(1539,13245334269153927553118),(1540,1040433780048076967),(1541,636376444237428443040021217320),(1543,99136086609449551411879961),(1544,1121496924677243028),(1545,12101573072442572193860),(1546,14610298737421724516418),(1547,139650863194285),(1548,1121523316177813670),(1549,851279847053607069),(1550,117657945956485),(1551,564567156213756615689453674644),(1552,1391626030229389320),(1553,108202661339699891323461673),(1554,8117414164280441471121),(1557,828761849185280148),(1559,3481929),(1560,2695449),(1561,8117414155484079988869),(1562,9298023809294114586780),(1563,1121499673590669476),(1564,109957672927257),(1565,1121500773102297238),(1566,9335097462319832473764),(1567,3481897),(1568,864776896872185881),(1569,105563586043929),(1570,1139516820744904867),(1572,9408708772937214402710),(1573,631417429234187251788138356884),(1576,74357498236005667501957255),(1577,9187442420738211446838),(1578,869298643609600157),(1579,74356059178275094828253334),(1581,16710893640),(1582,1333088032240345093),(1583,9076694401758298259591),(1584,136902083084312),(1585,3800421132487614603289),(1586,6641530511650326749316),(1589,1603336999258267693),(1591,74960779977655086718722073),(1592,3657466509065925752195006043365936717879115780),(1593,1135039063399170237),(1594,63477573991950504935607605853692813374),(1595,9408924951217289207970),(1596,77378373727311667630719133),(1597,1612356293946564678),(1598,49183504813245866964854251157456994308),(1599,123315119627687931564097602),(1600,846777897163571353),(1601,14093884491595489370191),(1602,77380329122716427715231919),(1603,9335137974922451017890),(1605,8523251547150365376687),(1606,15385147566807594008612),(1608,9408708773487305965734),(1609,1878091761571389541),(1610,12618036865012607639574),(1611,8855401035659521876039),(1612,12101573072442572177416),(1613,38388006967749041380261936),(1615,77380661366797577248817318),(1616,1022420481855627428),(1617,84628017435285879810891796),(1618,12101573059248096878609),(1619,1022418282630906004),(1620,77380661420849018577494191),(1621,1540353673946251286),(1624,9445818439364641202338),(1625,8523224525002509566087),(1626,40878608940755437874414784485063458950),(1627,13208364209365737611302),(1629,9076874545743393079471),(1631,117659959222405),(1632,1661872247864344584),(1634,1612349146651205670),(1635,9076626847213796245567),(1636,9445602261634725044374),(1637,1720444882952626235),(1638,8117414159882394960005),(1639,13208332683068834390054),(1640,8855121781692070961176),(1641,77078097884015240020369570),(1642,792725353370058887),(1643,10469777473),(1644,1008876141962584151),(1646,633901773785977887723682726069),(1647,9445881518900173586611),(1648,92369178075176),(1650,767600205018338591858888204310),(1651,1130533264211607716),(1652,963869838073323654),(1653,14093884498192089202719),(1654,2150190453584585897409895756611588),(1656,633901773084911518939671339176),(1657,869296994543485073),(1658,9408695262138332397718),(1660,15237433991081509568534),(1662,1116998822943662096),(1665,869298094457921700),(1667,9445602264933259935897),(1668,13208332681418425950249),(1669,990907379897245849),(1670,77380661335251488196714671),(1671,13208440776058035019846),(1672,69824827285535),(1673,9445881521099398504638),(1674,7932969250889076744342),(1675,85768416755737),(1676,14020097521898996146236),(1677,2555893127108827505275501581492254),(1678,138546787393561),(1679,68916889231292180689494173),(1680,208915598762076),(1681,1711436584052031547),(1682,16643792921),(1683,1720444884831576111),(1684,767599900499239686596781842456),(1686,277330607695589446404865884176),(1687,13134568224769045602309),(1688,12618036865012607426579),(1689,869298094457921684),(1690,1008876141962518583),(1691,77077913330981370322133154),(1692,1396146124343336982),(1694,1139516820879220884),(1695,1459210814321369092),(1696,77380661380308928101482672),(1697,1603340847884836932),(1698,76473782543651417588211860),(1700,13208377720165559361615),(1701,1463706163987136516),(1702,15089733919008555704326),(1706,12101424440460527869977),(1707,14021128846212858257453),(1708,12101501004952929615880),(1709,108312969494662),(1711,124826276812127629019258942),(1713,136902083346496),(1714,14093884491596093415511),(1715,981902380337037398),(1716,117654254436377),(1717,12101519016052702519301),(1718,106115154485405),(1722,42540427923886377474907663916414238882),(1723,11474446839726003904543),(1724,13577312605486631624745),(1725,6510264345),(1726,75264044833085625088704680),(1728,1477290092405530632),(1729,7342659926432953974919),(1730,67704531880377345194516553),(1731,9408961006405741690977),(1734,13577366650332836921392),(1735,77078245480477032680317118),(1736,14610330271413866733609),(1737,12618036868861837647879),(1738,7121271974300132548756),(1739,38388006945224996063772752),(1741,609136625549358428175966994566),(1742,60450460408816211336028227),(1743,1144052860663341242),(1744,1720444885033402462),(1745,8117490733720443977873),(1746,77380661420849022000152751),(1748,6789217068525882196125),(1749,1540282755445891091),(1750,1144046262788169902),(1751,4686022490505305563183),(1752,72543813890236556329541705),(1753,1544778657552711748),(1754,3456759802610970293228846808983953707041439748),(1755,72241877799447149084442760),(1756,14020088513050138124341),(1757,119859250946199),(1758,1076462577402609826),(1761,38388006967749042118557776),(1762,77380661434355418943291554),(1765,66797837569700770466988063),(1766,9408924972108614082722),(1767,1540298698834763798),(1768,38388006895683748747452445),(1769,77075773310498890396647488),(1771,68915560935102388437680260),(1772,8892375604550803300525),(1773,1153058409375654072),(1774,1148554810352263352),(1775,1153058409979633848),(1776,9187550532977523703905),(1777,141304224686144),(1778,9445854497302611009720),(1779,1121526065091354820),(1780,911199133069738041490151178309),(1781,9187519006128649724039),(1784,12618036868861838041110),(1787,140204712665245),(1788,1657421977235603564),(1789,1121527164602982497),(1790,1153058409308528824),(1791,15385071001762416369684),(1792,465523892125557326400555437718122614956036),(1793,633902378470036933849577357485),(1794,33249260510085932839911446),(1795,77378373745327715944513681),(1797,38387896287284599861264464),(1799,633902377326298265033976938658),(1800,9408965514402811355326),(1802,12101573059248096747537),(1803,1855527031841275912),(1805,1603340847884836900),(1806,12617964804669589348377),(1807,9224480049372071608498),(1808,4612194980714980483113),(1810,7674768869354344947848),(1811,9445854497302006735029),(1813,9150634525732254580777),(1816,9335174025162362724533),(1819,9445881521099398504670),(1820,9445881514501254799550),(1822,1153060608667033757),(1823,7932955736241568268438),(1825,846777347407683732),(1828,9335174032860353724600),(1829,7121289988698641997972),(1830,9187347846801680384148),(1831,1148554809747972277),(1834,9445881518899099820187),(1835,1544801748974714930),(1836,8523224525002509721750),(1838,122608030015634),(1839,34156213174253781957345348),(1840,71637304344289428509073540),(1841,215426352508498191853126098952),(1843,11363433067675876753413),(1847,1044961022799282325),(1849,1144046262788145329),(1852,8523251547150365376678),(1853,9445881521098123124919),(1854,9408924972660920205478),(1855,2576128490155799620174094440783916),(1856,1724911646188912676),(1857,76775645023141754001875113),(1858,1008892084880941081),(1860,1040457421293019305),(1861,1121496924677243037),(1862,10201342017),(1865,99516138307731),(1866,15237433991081979469849),(1868,14020088513049064284205),(1869,6789217068525815013509),(1870,8449626711987856973988),(1871,15385147558008279416877),(1872,77380513828852892930859183),(1874,12101455965657785245703),(1875,1855536379099578448),(1877,31133566520765789206003734),(1878,950360688592978068),(1879,9224493560170953719986),(1880,7932955736791659626649),(1881,9408961009155191931064),(1882,14093884498193632993367),(1883,9408884439714383716527),(1885,1148554810352263394),(1886,9076653871010986516646),(1887,1112492474403037348),(1888,131957302001805),(1890,138003474841748),(1892,1148557009173881015),(1893,13208364209366475923529),(1894,13208364209366677250121),(1895,9335137974922383736985),(1897,13134590742770001485897),(1899,136349911621663),(1900,16644276321),(1902,10920801280799883427865),(1904,1540281106178498585),(1905,2576128491667288936085707345477676),(1906,124809335308436),(1907,16710811672),(1908,704536),(1909,3969679664935280474793129573946818688950059052),(1910,136905304703000),(1912,614092615212680991768810037380),(1913,252559716987521837668862312452),(1914,616566985904869154411413684248),(1915,71939646596753318401589398),(1917,544759510679549845812714553484),(1919,13577312605487772540976),(1920,136905774579814),(1923,77378373727307819205804189),(1924,11363649242107862130708),(1925,11363649243207575085076),(1926,8560118009301034123397),(1927,1067474069576982676),(1928,124809201172684),(1929,262472305979671133941301526556),(1930,77380661330747888502218920),(1931,1031427681043259561),(1933,1031424932129742981),(1934,77078245444448234050519202),(1935,1022421581635739802),(1936,11437373172956055117849),(1937,12618144951404268347417),(1938,1071983720276615337),(1939,963883583378350217),(1940,7464832944337904382840132212473897),(1941,10920927384338698674184),(1942,279808000370424893023302664236),(1944,15237474527328594370598),(1945,85772108308545),(1946,4685981949314176983048),(1947,8892344059559316725922),(1948,13577312604387119996969),(1949,144295676237479092629783422816950273032236),(1953,9408708777335999340706),(1955,77077322904561673680732317),(1956,1085493419445690537),(1958,11363685274753373192237),(1959,13577312605486631723077),(1961,14020088505352482988085),(1962,589385676195812714953657517110199597547526),(1963,101167217795220),(1965,1153061707239112815),(1966,1040457421158785193),(1967,8117414155483945795731),(1969,77380587552798587014054061),(1971,869299743725289634),(1972,13577312601638340788271),(1973,9445818456959444811983),(1974,10847144917140509089798),(1975,8523251547150365376681),(1976,67706967156864590407270454),(1978,72846082535910472508784797),(1979,115465993148859566883962927),(1981,136352327540761),(1983,77380144655278989490208930),(1984,616563963369094323334083297414),(1986,136345952182359),(1988,16643792925),(1989,76775866172376166591283348),(1991,4706048928651060985213798170566822),(1993,74357830281905344559308966),(1994,1117016417277452433),(1995,1148554809681158351),(1996,1116984526607818884),(1998,77380587539282836839481501),(1999,623994323909329235073576566948),(2000,1855542427017584676),(2001,6936804533563708219540),(2002,6789217066326523355284),(2003,9482747976646218530880),(2004,41377211416042006888446679762555158665),(2005,12654826762671814287367),(2006,1148554259522642124),(2008,108203546837467422882717769),(2009,38387453520385335926317078),(2010,2150158273491163044391430960373764),(2011,136349106053145),(2013,616563963369094323335022846103),(2014,1112516666678870180),(2015,636378257774015576790543966358),(2017,609126650177158998776142250116),(2018,9408961001455388909737),(2019,69823915520293541906776200),(2020,28317999314527931696611639795903146108757618139158),(2022,136349105774617),(2023,1153058409173934249),(2024,74355727132375418844422291),(2026,1044936280432255139),(2029,1481746407194722384),(2030,9076843046383383339107),(2032,136351656370199),(2033,314470926191660835908545536073),(2034,1139511872942481555),(2035,100062068129817),(2037,77380587498735597725876386),(2038,92365486620697),(2039,26297162171439285639913479),(2040,963883583378350223),(2042,9187527987482803634230),(2043,1148557007965921437),(2044,49183728018801218013165088064927760390),(2046,9187523510829667180641),(2048,9335174030108284944436),(2049,1747451636101980164),(2050,136345280765975),(2051,8560320698774204096645),(2054,631419546256306113692793381026),(2055,626473226597592430477972045996),(2057,76471347307691621823561876),(2058,810742502202318983),(2059,1860118046267359326),(2060,63477573957288180182837350397078986774),(2061,314467903397401870129397424169),(2067,1153060608063275196),(2068,16643530777),(2069,17047494782),(2070,136902620217416),(2073,1245249),(2075,16644644960),(2077,136904499298400),(2079,136900472733736),(2081,16710893598),(2082,136899398991896),(2083,123151744999449),(2086,136901412257846),(2087,136900472274969),(2088,9408979015305954599074),(2089,633901772937215966960965320728),(2090,77380144830941916288123055),(2091,16644243553),(2096,6004321182253595136336352428212229),(2097,990895282651799685),(2098,8228180198764080906376),(2099,1139536614974398628),(2101,1022608598670229528097451335705),(2102,1044962122512277637),(2103,16644571161),(2105,15101067328),(2106,8377207150223629689048501349703702),(2107,16644833305),(2108,589329584920738304981307015302),(2109,1139547610426122409),(2110,16643235865),(2111,16644276249),(2113,15032918041),(2116,1400689311288639550),(2118,1139547058120138777),(2119,1153058409308233897),(2120,1860122994069397559),(2121,1855614445700350032),(2122,136904230830152)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743073 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x258e21c84b51b1d 0x22e20e808b0931 0x107637a843118a1 0xb2417783090191) (w 0xc2614183188193 0x10c637a81ef131a 0x46400a88b70871 0x17cc18c84b7109a)) (q (w 0xd6438e800d11be 0xb2427c86e7179e 0x8cc00986f50b72 0x384064471d845a) (w 0x1b9c45f83550e3a 0xb242dc86f509f2 0x97407082f28193 0x7bc11d81bd0ba2))) (q (q (w 0x32400982c90b72 0x174432b8a7e8e3b 0x1b9c11d82eb0eae 0x3042188319062a) (w 0x32400982c9017e 0x1c742f988df096e 0xbca060c6f50b72 0x22de0de85d104ba)) (q (w 0x105620a87150029 0x1b9c20a8d9f089d 0x10c408c80c50872 0x30445b823b1d6e) (w 0x1c7446f85f3096e 0x1bd400680130192 0x2672060c2c90b72 0x31608b898b0c22)))) (q (q (q (w 0x13dc4e389490021 0x15c18c83590dce 0x8ec16485ef0872 0x3142dc88951bb2) (w 0x2882064c6830dea 0x10021acc1f30382 0xd6220ac5d310a2 0x7cc20a86ad06b6)) (q (w 0x16e406080c90bee 0x356c2e786f5018a 0x3242fb81f3082a 0x1bd406280c10b72) (w 0x100c0e084148193 0x16e42f985f103e6 0xd6637a80c50182 0x704227c47710b1))) (q (q (w 0x14042e945ef882a 0x2cdc37381bd116e 0x10c418c884d0eae 0x17bc0f988df00ae) (w 0x31406082c90b72 0x2882062c3590dea 0x173c218c6ad06b6 0x32420e9007082e)) (q (w 0x3042dc8359018a 0x173c21885f0818b 0x17bc0e08d5b0806 0x1bd42dc80c1082a) (w 0x1ab41ad898e8183 0x45c4c589b30be6 0x1bd42dc80c1032e 0x1bd421b8c508183))))) (q (q (q (q (w 0x3062dc80c50182 0xc52062c1171315 0x1bd418d8c5f023a 0x3f447e140c98592) (w 0x45e1648f1b063e 0x276a0cbc5ff07f5 0x3245918e79078a 0x246a064c2c90636)) (q (w 0x3240cb4359a052 0x17ac2fe80c5022e 0x2a064c6f50182 0x28fc5d6854d092a) (w 0x14242bc8140822f 0x21542a9835b8836 0x100c08c8e9310be 0x13d459286e7022e))) (q (q (w 0x1bd406484370866 0x17f406282c90b72 0x13d41ad40c98182 0x15ec21641178aa6) (w 0x5041cc86611a7a 0x12ec2d085670e3e 0x154c2908117002a 0x464749885f0a3e)) (q (w 0x32406085ff0bfa 0x16e416484f50dce 0x125463941178dea 0x7045d682f30e66) (w 0x1d5453f435b947e 0x147c2fd8e3f0976 0xe6637a811b03e6 0x45a1adc0f306b5)))) (q (q (q (w 0xe641ad819b01c2 0x16e437a84f50dce 0x32406085fd0592 0x159c0f78308822f) (w 0x31416486f50476 0x66e06480c10bfa 0x6f417983930281 0x3a4c42f85530336)) (q (w 0x1bd43d280e10592 0x32ec2b341418b72 0x30ac1bd89db0337 0xb2437a831b1a66) (w 0x32406085fd018a 0xd540cd823a8613 0x38418483fa8337 0x3042ff81410226))) (q (q (w 0x1c7c23986968283 0x3042ff835886ab 0xd6e2ff831f1402 0x66c17743938182) (w 0x1bd437383931856 0x17f406282c90b72 0x32ea0cdc0c90182 0x1bd42b3823b06b6)) (q (w 0x3042fe80c50592 0x65c060435b8192 0xe4e0de8e9c832f 0x2cdc67a8115032d) (w 0x1bd40f985fb0d2e 0x3042fe80c50592 0xd6c11984690192 0xc242dc841b0726)))))) (q (q (q (q (q (w 0x101478d81968733 0x314184819b0732 0x65e0a080c10bfa 0x2cdc18882e9027d) (w 0x1bd411986970e36 0x4fe0f980c50592 0x259c5448b7d150d 0x13b4522891b1402)) (q (w 0xbac833871f0dce 0x2d6c11d8cbb0636 0x11ac0f985fb027e 0x65c07980eb01e2) (w 0x3142ff82c90dea 0x45c06480c10bfa 0xe4c23684690282 0x340a09fc5b90836))) (q (q (w 0x65e7b389db037a 0x66e008834514fd 0x2ce417980f1085d 0x324164853905ce) (w 0x45c52280c5032e 0x45e06085ff0bfa 0x5ec52a89d51281 0x12c408b878d030e)) (q (w 0x28040cd84bb0d1a 0x3141648283032e 0x7cc2fd813f0bfa 0x17fc06485b90dea) (w 0x17fc81440c98182 0x3042ff8a010182 0xb2406483110636 0x42064c6f503e6)))) (q (q (q (w 0x246a08bc68d068a 0x32606085ff0192 0xc7c0cbc1151965 0xd6a064c2c90192) (w 0xc2417986610706 0x3c6c0e08bad10b6 0x4fc064844f01e6 0x17fc2fe82c90b72)) (q (w 0xf42060c1410182 0x3261648c2b12ee 0x4fe19283c707d9 0x173a0a0cab116c1) (w 0x39843cd419b938e 0x17fc2dc89c70336 0xbbc166847685cf 0x16c2175c2f50382))) (q (q (w 0x3db4180430989ca 0x9bc6d0434585fe 0x15b445a426f9522 0x2e8c062435b8aca) (w 0xdc63b583708707 0x1ad21c9c60120d9 0x31141af4399845a 0xf46079873486bf)) (q (w 0xe9220ac7190ef5 0x104406243a58ed6 0x105e3b2865a8823 0xc2a1b1c6f306c5) (w 0x1bd42b3430b8bd2 0x2560038094885b 0x322217c6791f65 0xff44dd40c99eae))))) (q (q (q (q (w 0x10ce1fe87a68863 0x35d221bc6f51059 0x3c460f446b92de 0x12c637a870e892b) (w 0x1e0a1fec3fd1651 0x9dc05244f583f6 0x113a13bc0b5015a 0x3dba20cc2d10832)) (q (w 0xe9a280cf670646 0x3af21d3c7730e32 0x1ddc2d8451f966e 0x1536005844e8a73) (w 0x2274233858f0e99 0x1e14713456598fe 0x1c242a0872a8acf 0x1aa411f85c28b43))) (q (q (w 0x231445288c31102 0x1c1c421423f8d96 0x80617e82008bd3 0x57217ec37515a1) (w 0xc9c5de45eb811a 0x12841358f3a8c23 0x387479083010a22 0x41415f8aad154a)) (q (w 0x196e77285d28943 0x1b8c1678f490475 0x112c23f84488d6b 0x1c3e618812888ff) (w 0x14361d4850d1045 0x179c64281f71921 0x2014181471d822a 0x352c23f4303978a)))) (q (q (q (w 0x1cd621c84448e67 0x30223a6c5dd1601 0x19fe19782210cfe 0x12c60f484550961) (w 0x12dc22a87db1e4d 0x2adc4748b11167e 0x3f1419586e3059e 0x10e46cd445583d2)) (q (w 0x4142c385c08eab 0x15cc75082b88b83 0xf1c1fa83f1049e 0x1db434089008ae7) (w 0x1dee3ba8d408eaf 0x251a3c1c537150d 0xbbc1788361033a 0x83c38e478d8c7e))) (q (q (w 0xf1c379870307ea 0x1c766248c910ee2 0xf023d3c38f1c05 0x125c33543c183d2) (w 0x8ac263425f84be 0x1b2c0d344c78c7e 0x20162128d588cd7 0xbfa376c5870dd9)) (q (w 0x208e5568aa516ae 0x67460c8d810f35 0x2e441038edd039a 0x3422416c06f1706) (w 0x25b436686cf15f2 0x21b4363844290ab 0x21667cb80588887 0x19b46bc882d1145))))))) (q (q (q (q (q (q (w 0x20b614a84cf1bf6 0xbdc1cb851b1d11 0x6d403a43978e8a 0xb40df485b8c02) (w 0xaa4129845100fe 0x6d442d821b1f8e 0x3a243008057201a 0x1ddc20a41bf83d2)) (q (w 0x8ec5e78baa84a7 0x11462688a68882b 0x15742d584830e4d 0x216e07f85148907) (w 0x1ddc7a389550ae5 0x217e32389c08ae7 0x4920fcc04b03f1 0x227634f86a70486))) (q (q (w 0xe2c4ef8237055d 0x14dc52248b78566 0x251e58e8cf091bf 0x73c60187ed0401) (w 0x5341988c768403 0x167e2cf8f6a9293 0x5324b7c9db0299 0x14cc51b49778716)) (q (w 0x16e42fe8dd89317 0x1bc438c875c931b 0x21fc55283fc933b 0x26ee68e891c9367) (w 0x2a1c2978a570f06 0x328473782f4938f 0x2a646418e7e93bf 0x299e508884a947f)))) (q (q (q (w 0x39e472c81bf1d05 0xe740a641bf83d2 0x29a62e28a90873b 0x36e6eb80db089d) (w 0x28a254cc17d127d 0x2b464ab852f02e6 0x22dc1fb4add9216 0x14cc56e48b78716)) (q (w 0x17762ee852895bb 0x2d8a56ec53715b9 0x14ec41d4adf8e0e 0x1fb43d681850412) (w 0x203640687269077 0x2d02576c523144d 0x35dc07e4af78da6 0x2bb62998aec95f3))) (q (q (w 0x2a4a57dc3671335 0x2a02583c0fd1712 0x843284b0d95ba 0x194618d814c8043) (w 0x289223cc2c308f1 0x32c40a6481b9036 0x12c024830e944b 0x2c7669b814c9623)) (q (w 0x153e1c6854f02ad 0x5321b1c5e706c5 0xe2c4a34b219ada 0xc6e3c0831b06be) (w 0xd7428489fd1df5 0x57e0af86dd0aa6 0x7b60f6809f050d 0xef21aec7831239))))) (q (q (q (q (w 0x1a5a1afc7b5103e 0x1e6a1c5c7850ee2 0x70c2ff85b91f3e 0x1a5c25f87948aa7) (w 0x389a3cac2291b5a 0x3f9c82649478efa 0x2c9629b890313fb 0x1eb45bd84d705b5)) (q (w 0x135e75a88d711a2 0x19b42678de91931 0x2c9e2ff85b91bc2 0x1acc7ea86b50961) (w 0x17fc44a832b1f9e 0x360c6f544b18b72 0x14dc5bb46b383e6 0x2ca629b891c8d6b))) (q (q (w 0x52155cfbb0555 0xd5438c8f9705ce 0x8a42dc86eb0f4a 0xd560608553045a) (w 0x1f6a237c66908dd 0x7a474482ab072e 0xe5e2ff85b90656 0x56c04688bf0475)) (q (w 0x418c4ca850702c2 0xd845d086868fb7 0x6142b588e50fb6 0x233c0be8ab11256) (w 0x1bac29189f31d6a 0x299c27b89730cda 0x1c1c2ff8de10d06 0x3aec50286531406)))) (q (q (q (w 0x225429b89050b72 0x16e46f084b10182 0x2c94491893d0bfe 0x1f6e5ee8c608d0f) (w 0xd542384895927a 0x21342348deb15ea 0x3142ff85b90716 0xc9c6fe87710efa)) (q (w 0x3064359843886ab 0xd540f786910506 0xd5619385230a66 0x3142ff8455037d) (w 0x1439a438b864e 0x2de412c81c308d2 0x16e43758de70f36 0xe2c1aa44558bfe))) (q (q (w 0x16e46f08687112a 0x1e921c5cb250bfe 0x113c239822d0e3e 0x107c0f9843908de) (w 0x11542f985f10836 0x16e4375853306aa 0x1df449180c10bfe 0x148c1938dfd0ee2)) (q (w 0x28ec00d878e8183 0x30439889f486ab 0x107e2cd899c8183 0x2c941c5852f0181) (w 0xe2e2978a3a8183 0x22ec22782d11605 0x14dc0604455818a 0x11be5ac8db88183)))))) (q (q (q (q (q (w 0xe5c0df841d0831 0xcac79284b1018a 0x16e42ff8b250182 0x23a428d82aa8183) (w 0x1d4c18881bf8dc6 0x7a419586eb1f7e 0xc3a155c60b09e6 0xcac3758311037e)) (q (w 0x24320dfc60b03d2 0xd5400d89f3030e 0x93480743978f1e 0xe5c80982ed0a0a) (w 0x9d429780c50f1e 0xcac06286eb07c6 0x29fc23484f303d2 0x213447486e30db6))) (q (q (w 0x14cc15581bf0506 0xe5e291860b0182 0x3e8a20cc2570161 0x106411d81cb069e) (w 0x12403f8407017e 0xe5c786821b0442 0x12fc6d681e9018a 0x23a43718e5914fe)) (q (w 0xaac0df8283109a 0xcac30580c10a66 0x2e401882e2869f 0x4541e08221080e) (w 0xd3c03a803d0256 0x12fc47486e31cb2 0xa0c53f884d1b5a 0x7a419580c50556)))) (q (q (q (w 0xa0e29981bf0c16 0x88401880ad0171 0xf40958fc30782 0x2e60f480c500ea) (w 0xf8c2978e8d06a9 0x7a430584f3018a 0x14bc3c742ab8dd6 0xaac4f9801b05c7)) (q (w 0xf8c08e80bf1c86 0x1bac0f4860b09e6 0x14cc0df80c504ea 0x10e425684b90172) (w 0x14cc0df80570a36 0xaae375860b0656 0xcac04e8fe505c5 0x100c20c85010396))) (q (q (w 0xaac786821b072a 0xcac06286eb0172 0x11a40df84f303d2 0x146c21c84b9095a) (w 0x27602b85330c16 0x229c10d82a900fd 0x2a540f4832b0c16 0x108401e85090afe)) (q (w 0x10e423480c50806 0x6cc03a403d8a66 0x2fc01e4075983a 0xf2c6dd80750806) (w 0x27478e8b3b0ede 0x1b6c370843908e6 0x2adc28e80570a36 0xa0c59985f31dee))))) (q (q (q (q (w 0xcac0f48533037e 0x182c06280c10dd6 0x277429b8b4c807b 0x1dc4847403d807a) (w 0x6b441a8c9880eb 0x276032840f01a6 0xf205cc5371205 0x283c034403d8a5e)) (q (w 0x11460740bf852e 0x1f9441a80af1ff2 0x2c7a0d6c1a500de 0x3cd42c381bf96ca) (w 0xaa658b8eb48507 0xaae19683271209 0x1b3c363846f05b9 0x30d46be42e386da))) (q (q (w 0x16321a7ca15182e 0x1dc42e58d0d110a 0x322a1aac321062e 0xf146454395879a) (w 0x1dc42f38dda872f 0xf2e4da8a528783 0x100e77683e38a5e 0xc1c3ac84b50be9)) (q (w 0x1a3422989010db6 0x368c42543078dd6 0x142450284f7060e 0x157439184090506) (w 0x1c0437f80cb0aae 0x37fc64685c70456 0x6b4472887f1562 0xd9c1b980bf1256)))) (q (q (q (w 0x233431f817d06c2 0x133c037818f1406 0x27b44f88c53034a 0x17640c389f713f6) (w 0x534193832d0806 0xa0e0608b250642 0x2434710801b1239 0x30414189110556)) (q (w 0xc840a6832d0806 0x20146384283964a 0xa0c5fc88fe860f 0x2c94193832d007a) (w 0x3ba2141c5230a66 0xf1c3d344078a16 0xc3c1858dda8833 0xc2e3b883c71606))) (q (q (w 0xb245a7839713b5 0x10860608b8c883b 0x2fac318822b060d 0x1f943f5887f1562) (w 0x40c3cf87e103be 0x272a07dc06f01f6 0x255443f87950dfa 0x6b415d830b055a)) (q (w 0x18944f988ed1266 0x3142ec80f701f6 0x26e42918283164a 0x27426780c10e42) (w 0xd9c0d2863f142e 0x3ee20188cd06ea 0xff2185c5231ad1 0x8ac0668307154e)))))))) (q (q (q (q (q (q (q (w 0x2ac46468dff0b52 0x133c0d281ad10fe 0xd9c31f809d00de 0x2a6c318409d919a) (w 0x3ec185809d1716 0x3042ec87211372 0x27620184cf034a 0x48416b818f1a39)) (q (w 0x38f4760815e81f7 0x1df41c8857b1682 0x32c4f98a47137e 0x27407d8d6882bf) (w 0x27629181870842 0x23423b80c30575 0x30e0b0815b20c6 0x230c69f88810b8d))) (q (q (w 0x30c2ab88430776 0x34c0668bd30076 0x3ee414863f0196 0x233c0b983bd1521) (w 0x2d9411388211bfe 0xd9c2c3863f0e0e 0x1fcc07d88cd06e6 0x28e42c3870716ca)) (q (w 0x23ac49889550ee2 0xd841b9836706ea 0x28dc31f88cd142e 0x28bc5038a27031e) (w 0x10840d2809d13e2 0x2c940628121030e 0xb5c29182830806 0x3ee29b890a813b)))) (q (q (q (w 0x2ca20d6c03f1dcd 0xf40d68c611c42 0x6b604e84030182 0x6b4185c5371221) (w 0x3f8a0d6c0c1013a 0x15742ac87f50cea 0x1c1c5b283bb0fee 0x179c3814421899e)) (q (w 0x2454210891f0ee2 0x23341b983670a6e 0x3b9c2c489070c7e 0x114e59486eb018a) (w 0x114c237c53711f1 0x27407d8ee7007e 0x30401e8b250506 0x27418581ad0806))) (q (q (w 0x338204ec5330182 0xf404e81ad8a6e 0x13c0558b12813b 0x9f41268cb30092) (w 0x3846be8c3708ee 0xe5c6b68dd713b6 0x11da055c2c9083a 0x375c07880e1069e)) (q (w 0x474064434f8592 0xd3c003800501e6 0x1bac01f85370156 0x3ba2055c533018a) (w 0x2ae0a680ab1af6 0xd3e164871d06a9 0x36a429b8f330925 0x3141a782c9072a))))) (q (q (q (q (w 0x148c04e814d0156 0x2c9401e80c10506 0x2ac4496409d8806 0x1d8a055c63f10fe) (w 0x3ce433684411956 0x213c45082031312 0x6740e680ab0fca 0x2cdc5e78c110622)) (q (w 0x2d3c74d80e906c2 0x65c5cb80db01ee 0x18fc06286eb0bb2 0xb241ca87451496) (w 0x24d206dc9a3052a 0x1f94055836f1b52 0x3a614a82c91dba 0x6745ff8c1b1d09))) (q (q (w 0x31406d890f01d2 0x268c16483951496 0x3141a789f5212a 0x14dc48740db9476) (w 0x11da141c86f01d3 0x103c1fe434f81c2 0x234443f8b7b0b8e 0x256c6758597119e)) (q (w 0x285465983a101ee 0x10745278a4b069e 0x276c61b819d0b1a 0x425406282c9072e) (w 0x36c52c828313ea 0x264c52b40db9476 0x36e2918a3b01b6 0x14540c6840b13ad)))) (q (q (q (w 0x1140208ea50fa6 0x1a47fc82050fee 0x1f9441a884f006a 0x23ba1a7c06f034a) (w 0x1e7c01d816f0186 0x29642cb8b650fee 0x27d45278a0d0782 0xd9c1b983611c42)) (q (w 0x18fc4668375126a 0x148c51d80c512b6 0x34c06680cb1346 0x32346ff85570e46) (w 0xdd42918a3b069e 0x1764466837306ce 0x28a40d28a4f141a 0x388429b890f0a66))) (q (q (w 0x2c9406d814d1346 0x292c201863f007a 0x30e29780c1013a 0x6c1a7c5231475) (w 0x14dc061835594ae 0x3042018b2501b6 0x30e01e852f013a 0x27d40a68e2106a9)) (q (w 0x30c1968321064e 0x100c04e8a4b1346 0x30401e8b250a5e 0x27d419389bc807b) (w 0x2764ee803d0506 0x3aec34086db0201 0x276297809c8183 0x249a061c0b91fce)))))) (q (q (q (q (q (w 0x3c47d282290d0a 0x2741968b7681b7 0xf40618ddf0556 0x2740c389508203) (w 0x30c01e8ddf064e 0x27408081730202 0x1e145ee809c8187 0x1e14630803d0186)) (q (w 0x27201ec03d0186 0x159a01ec03d127a 0xeaa04ec6eb0c06 0xccc6ca40c38b06) (w 0x79414e821a8203 0xafc100883a8507 0x115c264873c865b 0x215c4438ea5089a))) (q (q (w 0x334069832d107a 0xfe40d2817d10f2 0x4021aac06f05ee 0xe560a6810181e2) (w 0x115c2058fef0e79 0x5f417b83f906aa 0x34c06680cb057e 0xcb4443885710f2)) (q (w 0x277a196c06f034a 0x17443cd841b18e6 0x261c84943558b72 0xeae01e86eb1bc2) (w 0xf0645089b3113d 0x2fda201c9d11c01 0x346c16e43cf879e 0x205c4058f210602)))) (q (q (q (w 0xd5220ec2bf020a 0x1d45f443558372 0xcfc74644418aea 0x7ec7768ddd15fe) (w 0x43c214851488a7 0x1564384879888af 0x12c603a8ab488ef 0x4243d6811115bd)) (q (w 0x235c15f836d021e 0xea4473814d0c76 0x1bac3c78905167a 0x169c01e82f707f2) (w 0x182c0fd87210d32 0x1d2225ac5750b0e 0x1744336819d1d02 0x18fc48885b91bf6))) (q (q (w 0xf415f87070c7a 0xa4c12544b98b0e 0x1e840c581a9010a 0x265c2338e7f0faa) (w 0x157455284a508ae 0xee445e88c50abe 0x12e456f87290776 0xf417b83f908ee)) (q (w 0x133c3838587122a 0x92e1dc88f8810b 0x133c2ba86750d3d 0x62c08683048527) (w 0x19dc352828d04ca 0xa4c2338b1f0faa 0x235c4698c03114a 0x15642ae824b1522))))) (q (q (q (q (w 0xf417b83f90776 0x15d43838587122a 0x21aa146c3d5099e 0x24442d58dfb202e) (w 0xdd4146863f0e4a 0xafc042837306ce 0x15d43838587007a 0x2ba2042c3d5099e)) (q (w 0x1d2446a88730c6a 0x1c944888dfb0cda 0xa4e38385870c7e 0x2cfa25cc1b913bd) (w 0x79443486e3165e 0x3e9454782ef0466 0xeec2af88f701e2 0xcec042814d1646))) (q (q (w 0xa4c57284cf096a 0x161c30586eb06c2 0x2b7a149c5750e0e 0x24642c3863f0496) (w 0x41ec3c2857506ba 0x148c486861d00ea 0x92e297890f007a 0x148c48684b10969)) (q (w 0x13ce297890f096b 0x187427985bf06b9 0x92c482852f121e 0x60406d88f68a03) (w 0x241428089191c92 0x23f437585bd0496 0x36e297890f0c16 0x1744356873918e5)))) (q (q (q (w 0x3d740dc84b90836 0x36c48885b91bf6 0x14bc487861d0c16 0x13cc258808481b7) (w 0x242c3058523121a 0x216297890f0a66 0x3d541ec82650321 0x235c0208109104e)) (q (w 0xea44738b6711e6 0x114c3c28575120a 0xafc48e80851232 0x243c06d814d0036) (w 0x148c30e890d0a5e 0xf417b83f90bb2 0x82020c91503f6 0x2ea416d82dd021e))) (q (q (w 0x234460187ad16f6 0x239c0bb8dd111ae 0x114c2ba85870752 0x5341b6803d057e) (w 0x3b9c0fd8aff066a 0x6c77440218d32 0xcd40fd80211362 0x21600d8ee68043)) (q (w 0x246404284b51361 0xcd40fd833b0042 0x8619f9045067e 0x841b685370081) (w 0x7943718f92810b 0x23dc0788fa505de 0x13cc1b0836f1232 0x2140a685370082))))))) (q (q (q (q (q (q (w 0xf54010860b0dd6 0x6c2df890e810b 0x187448e890d0a5e 0x21401085370a46) (w 0x36e46589e2810b 0x2b1c456823f147d 0x37842d980db117a 0xaa433686770cea)) (q (w 0x133c1dd85590aba 0xf415f82f707f2 0x36e31f85870e0e 0x243c48c82931239) (w 0x1e1c3b8878520f6 0x18740208905121a 0x8404285370a46 0x1c5c1698eae8043))) (q (q (w 0x8ec6db85f28083 0x14bc07440859812 0x6063468e3881d3 0x26420c8cc6b1dd5) (w 0x261211fc68d095a 0x92e17b83f906e6 0x3d0c5ef426585b6 0x161c6cb429397c2)) (q (w 0x18fc2c3842085a7 0xcfe68888f885b7 0xcfc01e436f8aea 0x11b4173433f8a6e) (w 0x154c11682d5022e 0xcfc2ba8f971c9e 0x3429b89050e42 0x3a46fd8cb5000a)))) (q (q (q (w 0x10ec2dc850b0042 0x1bac01e82f70bfe 0x389c00d42e78d32 0xdba1d4c6eb0efa) (w 0x2474173891910b2 0x241401e85ff0752 0xb9e285843b0a6e 0x16cc31e88b91021)) (q (w 0x3aec34086bb1a52 0xcfc2ba8dcd0eae 0x241447e80e90f0a 0xb9c488814d034a) (w 0xcfe010853711fe 0x170c34f85b31ff9 0x204440a887f114a 0x1fd42c2899686df))) (q (q (w 0x8ac2ae8d2f17a6 0x37fc55287f30fee 0x80443f8ab1191a 0x1a7c45588a1113e) (w 0x52c69489010cda 0xd9c1b9877106de 0x18fc06d88cd0aea 0xfe419f8919099e)) (q (w 0x3a4482891505ee 0xafc21d803f123a 0x24440a681a5007a 0x8429b88ff05ce) (w 0xcfe0ba88d88403 0xfc41e18e0711f2 0xdd41b38373051a 0x246431f88cd06c2))))) (q (q (q (q (w 0x80430187010dfa 0x23f401e814d057e 0x247447f80e9120a 0x2444010843b007e) (w 0x265a100c53705ce 0x2e0c115830716ea 0x227c4518ab1154a 0x2f9c354840f1142)) (q (w 0xa4c46c8cd11656 0x23f448a82f707f2 0x18fc26783330876 0xe2424a422b9232) (w 0xa362ab855f11ee 0x15d2115c7710455 0x18fc146822b05a6 0x80404e8919099e))) (q (q (w 0xb9c488803f123a 0x241401088ff007a 0x3b9c074843b0a6e 0x409c0418f928043) (w 0x1bac1c8846b174e 0x2b9201fc7850c06 0x3a45bb85370042 0x20e3dc879a8043)) (q (w 0x532010c5370041 0x1d9453840eb81d6 0x8ae005847a8403 0x26b449284cf153d) (w 0xf02146cc0b133e 0x6844e08bed081e 0x24dc31f82db051e 0x161c267817d1276)))) (q (q (q (w 0x18ec1d88a9900de 0x6862c3828d01ca 0x1532146cd350ae9 0x35ec51d42d38022) (w 0xbdc1fc81a085b7 0xf401081050e0e 0xb4e00a82d28343 0x20e2ff85b90105)) (q (w 0xb9e2978b710041 0x1da2183c52f16e1 0xa321b7c5f316da 0x534173803d1c9e) (w 0x23bc26980be851b 0x268c5258e070c7e 0xa3430585ff0dfa 0x27452980c50042))) (q (q (w 0x116c5dc85331452 0xbbc1658101033a 0xb9c19980f10712 0x411c49a40bf829a) (w 0x2fe01080bf051b 0x53404e833306a9 0x3840f5844e85cf 0x3141948a1b01e6)) (q (w 0x31414189db1942 0x2fe05f834e8507 0x2fa1a7c423193d 0x35ec01040bf8a5e) (w 0x2cbc33f4355817e 0x113c119829d0dc6 0x3c406e83291c9a 0xa0c0db80c50712)))))) (q (q (q (q (q (w 0xccc04e860b00ea 0x5f449940dd8dd6 0x170c835887c8653 0xaa43368de10b66) (w 0xf401084cf0c7e 0x110406e8a99017e 0x182c03a8283033a 0x27405f802106aa)) (q (w 0xa0e375814d0666 0x24da1ecc17d1285 0xf64141842182fa 0x182c83d82e701ba) (w 0x37605f8021029a 0x1b8c1658dbd06dd 0x4041f68e4d049a 0xf417b86eb0712))) (q (q (w 0x93604e80c50666 0x93449f8b270341 0x252c0378ca30196 0x20cc44f83a102fa) (w 0x3444835863b0f76 0xea42ba89c70b0e 0xf543758e271c9e 0xd54082814d013a)) (q (w 0x37421d80bf0242 0x8204ec03d0042 0x840be80bf1a2e 0x8dc2f041a1817e) (w 0x1bf40d083890202 0xccc06e809d0bfe 0x1c241dd409d829a 0x201206ec5830ab2)))) (q (q (q (w 0x4062c284251552 0x68622d86ff0421 0x2740108be9017d 0x2fe0d0814c813b) (w 0x5320d0c82d0041 0x4411540f181e2 0x27604e8adc8457 0xb4a11bc6750d71)) (q (w 0x1d942fc873f0a96 0x3f44ac424d8e26 0xb5c0c78aec8507 0xb9e0108121013a) (w 0xb5c0c782830079 0xd560108121013a 0x27416b818f0715 0x2f421b7c0210242))) (q (q (w 0x48404e82d7031e 0x15ec01f438b8042 0x268478489bf02be 0xdbc1c583d520f6) (w 0xafc1aa88111662 0xb9c21d8721007a 0xb5c0c78a3d12fa 0xfe0108121013a)) (q (w 0x15bc2bd83291475 0xb5c0c7897d20a2 0x15d40108121013a 0x61c51d403f807e) (w 0x63c01f89f30a5e 0x84090809d05ae 0x82c80a81f4807f 0x1a446fe815f9832))))) (q (q (q (q (w 0x359c3308737096e 0x15a42bb8de70f36 0x37ec01e82f70a06 0xb5c0c7852f1476) (w 0xfc0108121013a 0x12dc348815e8653 0x27416b803d05ee 0x141c9875482bf)) (q (w 0xd4408b43558b72 0x2b54538824d0cbe 0x3d8c375823b0d2e 0x387a1b7c5ff0b72) (w 0x359a1c5c4f70e2a 0xb541c5819b0cbe 0x3e04006836f0466 0x57c1aa81c30416))) (q (q (w 0xbdc3758dfd1ec6 0xb5c0c7897d007a 0x16e40108121013a 0x9fc7c7415f8bfe) (w 0x82e34b8e73088a 0x7ac23884f90081 0x12dc3488c190476 0x268456281bb0416)) (q (w 0x1df43b289f3105a 0x10ec375815f0dfe 0x17fc2dc897d05ce 0x28ec3298a431bf6) (w 0xb5c0c7803f0a5e 0xca40108121013a 0x30bc48b89a082bf 0xa0c200881503d6)))) (q (q (q (w 0x15d460c823b0082 0xf47cb84b70d22 0x290c2678dfb12fa 0x14bc51d82e70ca6) (w 0x48404e82d7031e 0x17fc61e88510042 0x1e6c27e84090b72 0x1cfa020c03f02be)) (q (w 0x27cc16a877d06fe 0x26843aa81a1001a 0x63c01e82f70dd6 0x84090809d05ae) (w 0x362ff85b90876 0x8cc1a8824d0d2d 0x30247d480848343 0x31c5a4800d0342))) (q (q (w 0x1046b387150716 0x20c3cd8c3d09fa 0x194c521832902be 0x17fc2978a3b1bf6) (w 0x1bac4be803f0b72 0xb5c0c7803d05ee 0x10ec0108121013a 0xc02006c52305ce)) (q (w 0x2cc45568f090246 0xafc05787e50fc6 0x3084784403f80de 0x256c2cb8b068083) (w 0x102042ca3b0107 0xc02031c0d300c6 0xafc60187ad04ca 0x57e0be80208247))))))))) (q (q (q (q (q (q (q (q (w 0x266a0d0c06f0081 0xb6a105c72916b2 0x148c010824d8a5e 0x26a4154844084cb) (w 0x9fe13280210c5e 0x4da141c7090941 0x10c4278879702ce 0x1f2443c81a30fb2)) (q (w 0xfe43f987f701f2 0x73c7908aa505ee 0xafc0828aad0602 0x59e2978a4e826f) (w 0x13bc64c84251e25 0x20ac16281dd08fe 0x3343cf87930b6e 0x266c0d1872b0c8a))) (q (q (w 0xd9c40c870b1392 0x30bc29d814b026e 0x1efc5988ab1155a 0xbdc1fc87bd0f76) (w 0x772154c06f057e 0x229465286a9090e 0xb5614b84d3185e 0x272439586450ac5)) (q (w 0xd9c0c682d5118a 0x191456742d58e16 0x4042098c150aba 0xb1427782d5099e) (w 0x225c43185b71056 0x2f4c3cf87930f9a 0xec41d183af06ee 0xfe45568f210296)))) (q (q (q (w 0x41403782bf05ee 0xaa465180d3019a 0x400a0a5c70b044a 0x4042ac8c990fae) (w 0x14442db8e56858b 0x10a427785a10f3e 0x20ac430847f0ac6 0x1a7410342d58e56)) (q (w 0x1e4c21481d31aaa 0x1cac32282c505aa 0x22f43f188331392 0xfe41b3870b0296) (w 0x41403782bf05ee 0xaa465180d3019a 0xb16214847e8297 0x81c6c8882917a6))) (q (q (w 0x4dc33387e31066 0x81e03782f707f2 0x67c29d8b6f1db9 0x308417e419f851e) (w 0x334103428f81a2 0xaa40a58ca301a6 0x414037828f033e 0x16a4567414b857e)) (q (w 0x99401084cf0756 0x29742dc85ff02ce 0x52c31686330c5e 0x994010803d0bb2) (w 0x1974527414b813a 0x27120b3c0210a5e 0x232c2ac8b1f16f6 0x16ac24183b111a2))))) (q (q (q (q (w 0xedc75a88bd10d6 0x1c1c8358587139a 0x81e26782f707f2 0x19b410384411295) (w 0x52c0b385ff1bf6 0x5cc132803d013a 0x840b9895d0042 0x256a103d03b02cf)) (q (w 0x40fc3758b2d0f0e 0xaa6132803d1a22 0xaa42ba8075207d 0x52c0b38207060e) (w 0xa0c401414b8042 0xfe4171899b0416 0x36c220416785ee 0x27401084cf04fe))) (q (q (w 0x8206dc63f04ca 0x82a103d03f1fda 0x20c2ba427f86ea 0x99404e803d00ea) (w 0x81c06d852f0042 0x36c2978b710296 0x20e0a58021040e 0x413a06dc0d104fd)) (q (w 0x20e01080830c16 0x23141b585631a41 0x18c443f88831142 0x199c431846108ca) (w 0xd9c0e980cd17a6 0x67c03181a1051e 0x1bc0d288cd007e 0xbdc1fc814b0106)))) (q (q (q (w 0x841328105057e 0x20e04e8699007a 0x20c2998ad10041 0x1cb4125803e8107) (w 0x2f4c2128c150a82 0x1b143658fef0a26 0xff445785c30816 0x48c42b88871192)) (q (w 0x68403181a5019a 0xafc17b83f90c7e 0x34745dc403f820a 0x84006808300c7) (w 0x3403180208107 0x3e45d984308247 0x41417b83f90fe6 0x182c4d6414b81a6))) (q (q (w 0xd120cfc0830c06 0x19402f84311766 0x126c83c405f820a 0x3ad42b281cd0cda) (w 0xec21488d517b2 0x1fcc2188bd31762 0xbdc1fc85d90ff2 0xedc1d881050a16)) (q (w 0x1c1c45e8483139a 0x334835886b0b0e 0x3d3439441d381a6 0x17c094420786e6) (w 0x161c08285d903a6 0x1ed43ee87f30f76 0x41ac45e8803040e 0xec41db82bf0e0e)))))) (q (q (q (q (q (w 0x14ec09b405f939a 0x1fca09bc2bf05fa 0xfe429d899b01f2 0x299207cc2bf05ee) (w 0x200c02f82070296 0x25841d883b7117a 0x161c57c89cd20d6 0x2740428707057e)) (q (w 0x99428585330042 0x48c2ba8083007a 0x8d202fcadd0a5e 0x32c43f8bb10ae2) (w 0x294c4088817127e 0x165c0b581a50082 0x29840378af901fa 0x17fc0cf8a3312ca))) (q (q (w 0xafc2ba805f0c06 0x9940828533013a 0x48c041803d0042 0x20c30183e28083) (w 0x26d4010405f8042 0xcb449b40858106 0x15440ae89251276 0x12bc788825f11f6)) (q (w 0xf543608bc30d76 0x1db41a08cd307b6 0x37743408d870eae 0x110404288591d76) (w 0xbdc37585a702be 0xf404e82d70242 0x20c2858533001a 0x1041c187450246)))) (q (q (q (w 0x17c01082650bb2 0x1d410683ce810b 0x142c42c800d05ee 0x39f43408ddd0a66) (w 0x205c5d885150846 0x27406083a11e42 0x3aec36d8e370b02 0x99401e81050eda)) (q (w 0x1d6020805f0042 0x12bc274825f19a9 0x1b045e186bb0b5a 0x1d41a081f51b9a) (w 0x14542118e7d04f6 0x160479088171762 0x1b6c0608e370742 0x3aec6ee86810eda))) (q (q (w 0xb5c09082f710b2 0x142c299800d013a 0x1041c1803d020a 0x17c01082650bb2) (w 0x2b740418085173e 0x8619a814c801b 0xf65098ac91a31 0x532020c3890299)) (q (w 0x191400f405f8666 0x19cc14c401f8c7e 0x268a03ac69f0d52 0xbb2041c52f035a) (w 0x2f82042c1bd070e 0x20c4d7409d8ee2 0x30615b8e248107 0x532091cd3914f1))))) (q (q (q (q (w 0x13e4284414b943a 0x34c094415f86a6 0x1e340a6406580ca 0x6b661d814c833f) (w 0x1a9a0e9c2cd0299 0x25b20fac6771a4e 0xcc40a6420d821a 0x6c60d8814c846b)) (q (w 0x532125caa30299 0xbbc0a6425f85e2 0x9fe190814c84cb 0x532141c37b0299) (w 0xbd40a642a985e6 0x3b6076814c859b 0x532070c0e10299 0x3cc0a642d585d2))) (q (q (w 0xb8e197814c81e7 0x5320dbc1b70299 0xc7c0a642e7863a 0xb26164814c85d3) (w 0x532165c2cb0299 0x6e40a642ed8702 0x6f60de814c8373 0xd0a0e0c1c10299)) (q (w 0xb5c0e142ef85ae 0x72616b81c88387 0x7120e5c2d70395 0x2ffc0a641c585ae) (w 0xbce61b814c85e3 0x31a17acc1b0299 0xc5c0a640c785ae 0xc5e615814c860f)))) (q (q (q (w 0x53218ecb390299 0x329c0a6431f9942 0xca616b839e8643 0x532196ccdd0299) (w 0x34540a6432f99d2 0xcce681814c8663 0x53219acd1f0299 0x36a40a643419a66)) (q (w 0xd1650a814c8687 0x5321aace4d0299 0x389c0a6436f9412 0xdfe5ce814c86f7) (w 0x5321c0c6fb0299 0x47c0a643839d16 0x846108814c823f 0x5321c3ce4f0299))) (q (q (w 0x312c0a643899d7e 0xe4e5f2814c8717 0x5321cfcf8b0299 0x3c540a643a39ee2) (w 0xeae78b814c8753 0x5321ddcbc70299 0x2c3c0a643cf9e6e 0xf8e718814c87b3)) (q (w 0x532200c45b0299 0xb5c0c744139542 0xf461e8814c831f 0x6a20bc4170299) (w 0xb5c632401b85ae 0x1106725814c8863 0x532222cc810299 0x2c8c0a644539a16))))))) (q (q (q (q (q (q (w 0x11862e5814c88b7 0x532064c0c90299 0xb5c07a44658bde 0xb5e175814c81eb) (w 0x532175c6390299 0x22dc0a6446b9d5a 0x11ee2b3814c88e3 0x53223fc9df0299)) (q (w 0x26340a6431b8636 0xa4e149814c890f 0x53224ac9470299 0x33244244085810a) (w 0x15ac2bc82d2829b 0x12c60698e668943 0x174a25ac0d111e1 0x406428a44b78642))) (q (q (w 0x12e65638aa519f2 0x13a608685891d55 0x1062116c22d0a9d 0xa8c1f644198ed6) (w 0x14060908ee889e7 0x11cc23684e704ed 0x14071808706a6 0x14ac40d40e3800e)) (q (w 0x93452244e7864a 0x259a126c8df121a 0x3da21d6c36d075a 0x13dc11545138516) (w 0x1d343d5422b89f2 0x161c08285270a52 0x369228dcac7154a 0x1814570452b8eea)))) (q (q (q (w 0x14b42998a550876 0x15360c288f48a97 0x2ba22a7cf851489 0x14b452a85539a4a) (w 0x159e21d85658a66 0x14b452a843b0aa5 0x15a668889668aa7 0x15a4544456f93ce)) (q (w 0x15de54b875a8aeb 0x15fe5528ac71601 0x163648d8d25206d 0x31ea2dbcf8514a9) (w 0x16fe397872b0d36 0x2a945a18bcd0a1d 0x171e2c286710856 0x2b1c55285871601))) (q (q (w 0x161c337857e8b97 0x105e13f84168aff 0x8022f3c5791b45 0x131434f42018dd2) (w 0x17c62ba8a448bdf 0x17d651a8df11489 0x17c219cc3390105 0x42322fccb0b0a5e)) (q (w 0x14bc48d85f90a5e 0x2a022fcc5310a42 0x14c41ac45ff8a5e 0x12aa301d0730a5e) (w 0x1436082866f0a1a 0x2b0a305cc071a1d 0x1cc510461d875e 0x246a312c08300f2))))) (q (q (q (q (w 0x5c82946318efa 0x18cc193891a8c67 0x171467546318c62 0x14bc489890d121e) (w 0xe8448d800d0a46 0x247447c83c7123e 0x246a318c9110c62 0x1abc7744633801a)) (q (w 0x2464487891315d2 0x248c48d4639923e 0x18c431980610c72 0xeac0414061878e) (w 0xd1444281ac8757 0x88e1118082835b 0x9921a2c0410599 0x1b8c132463192ee))) (q (q (w 0x6e60dc80828c67 0x18e64f780410881 0x11c2198cf670661 0xb2c2f644718f02) (w 0x92c2f6c3f707e2 0x1282329c2350c72 0x29d42848a6d03e2 0x16ac5c2886b0812)) (q (w 0x58454e84528943 0x2b8c03684a10aae 0x1e2c26a87630b02 0xa9467e82791502) (w 0x140452a83ed09e6 0x9e64f7898f0476 0x8ec13c83c90ae9 0x1b7c37282cb037a)))) (q (q (q (w 0x18e432983d90c66 0x263c20080410496 0x140458d89e7046a 0x13cc0bf88f48497) (w 0x5fe4c78575152e 0xfba13cc6df04c9 0xa9654b823b1952 0xa940de81b10c45)) (q (w 0x341c387710a7a 0x114e1658195046a 0xe4a250c16d14a9 0x12844a081570286) (w 0x47c4b3844104fa 0x92c0bf89408287 0x50c0de82d70476 0x29544f3811f0106))) (q (q (w 0xb2c16481d308a6 0x8d413c83d90a02 0x1a6422081950716 0x2a020a1c235088a) (w 0x50c22081951292 0x3b6452a41438a6e 0x2a020bfc53702af 0x14dc3c5424b8a6e)) (q (w 0x10040bf86530286 0x5fe298823502fe 0x27644ab810d0c75 0x109c31d89e084fb) (w 0x34244f342d78a2a 0x1d842138a8d0d96 0x2dec446827d05ae 0x142c5248a9111a2)))))) (q (q (q (q (q (w 0x256c68889dc84fb 0x9f42fe8f9285af 0xf4c0e38b6d05ae 0xabc1f683a111c2) (w 0xe7c3a080830596 0xf64095811f0826 0x11c43c181430c66 0xac0bf8195046a)) (q (w 0x17b21c5c5010882 0x25fa1c9c3550f0a 0x238413e81c70bfa 0xabc02b83ed0742) (w 0xb2c1978cbf05ae 0x104c3a083410106 0xe4c1c5812f023e 0x140428584710f06))) (q (q (w 0x65411a863307b2 0x14d40bf81430882 0x17841658412823f 0x11040bf811f0f12) (w 0x1040ab411f846a 0x47e29b8531023e 0x50e3bb83bb0751 0x384208fc0eb023d)) (q (w 0x2920abc7710c56 0xab41cc80b50966 0x2962052c0770452 0x257a0bfc7870ee2) (w 0x87c04141959a22 0x373425686c0843f 0x1dd4351868100b2 0x3452a40598bfa)))) (q (q (q (w 0x9f60868cf8846b 0x2b0216bc3251d61 0x160430c432fa112 0xe2e74687308683) (w 0x295217dcf3305f5 0x14c40bb83938a6e 0x5dc29b896682ef 0x23640c388ee82ef)) (q (w 0x60c0c4890e8733 0xea60bb838a8313 0x5821ddc1772065 0x16cc1f043d381e2) (w 0xf862978a2087b3 0x1c42209c5371441 0x3e9a220c0830676 0x4840c74445801a))) (q (q (w 0x6260c48398831f 0x28421ccc7730b3d 0x138c060445388d2 0x12861e4852a8183) (w 0x25ea256c7850c21 0x12bc11f44b3925e 0x138e317868a847f 0x1d9a052c0050149)) (q (w 0x3421b45018cf6 0x11960628464886f 0x193a295c62f15e1 0x21c4c0453d8c5a) (w 0x8de33b82368aeb 0x20a08bc6f1022d 0xa9c041459f8c36 0x6ce0d98082854f))))) (q (q (q (q (w 0x20a0d8c1b10105 0xac4041429d853a 0xace15980828563 0x20a2f0c6170105) (w 0x180404145ed8c26 0x181e30380828c03 0x20a306c60d0105 0xcec041432b8656)) (q (w 0xc8e19180828677 0x20a171c2e30105 0xa8404142b5856a 0xa7e14f80828543) (w 0x20a109c2130105 0x1f4041420f841e 0x1ee03d808280fb 0x20a03cc0790105))) (q (q (w 0x6dc041407380e6 0xb9e1738082836f 0x20a10ac2150105 0x78c04141e183c2) (w 0x7960f2808283c7 0x20a0f5c1eb0105 0x6d404141e983d2 0x6ee0dd8082836b)) (q (w 0x20a0f3c1e70105 0x86c04140218042 0x86610c80828437 0x20a110c2210105) (w 0x7ec0fb4083843a 0x71e0fd81c683ef 0x7220e1c1fb0385 0x7ec0e241c983f6)))) (q (q (q (w 0x8760fd82b8838b 0x189a15cc1fb0c51 0x7ec311461183f6 0x2060fd80808c27) (w 0x13d20fdc1fb05dd 0x6e42e942ef8d32 0x174c12c81c289eb 0xacc11045cf8b9e)) (q (w 0x186e0f485f68c2f 0xc42273c3c709cd 0x2662311c6f319be 0x1bd430d46278672) (w 0x167c19d87028c37 0x104c21f46298f0a 0x3aca1f0c3e110ea 0x96410d44138dd2))) (q (q (w 0x19b40e686bb17ee 0xddc3e6818c84b3 0x194779437781a2 0xb7a022c045084e) (w 0x760698129003a 0x244a21fc3230c2d 0x18ae00686178a6e 0x28d4522842710b5)) (q (w 0x7a41918c908c5b 0x4400583e08c5f 0xac405a400b802a 0x1f04094805b1162) (w 0xafc08282df1016 0x10e402b889a8023 0x5630d8f670646 0xacc3c485ed0d85)))))))) (q (q (q (q (q (q (w 0x2a2433685768c67 0x15de4c787b11d96 0xafc1fb832313cd 0x32c17082df06c2) (w 0x29142bb88930f5a 0x18e62d986db0daa 0x2a24327c3490955 0x197653687770ca7)) (q (w 0x199e47a88b117e5 0x18e444882b117d6 0x3b940da865d0aee 0x175c36a86db0b66) (w 0x246c23684690336 0x291453684270a62 0x28d42b6841b0a42 0x123c3198a810a5a))) (q (q (w 0xcf2339c52f092e 0xac42bb88f51162 0x1b5451a8427054e 0x23d219ec5b30db6) (w 0x1a1e4a0867f82f2 0x18e4345c0970122 0x14c448d8ee5067a 0x15b420d8521148a)) (q (w 0x18cc540852d146a 0xcf62978497091e 0x169231ccfcd12cd 0x6d42d883f5152e) (w 0xcf42ea82150426 0x29b44c7846d08d2 0x123c2b6841b0a42 0x84e339852f092e)))) (q (q (q (w 0x123c319864f1501 0x14b451a8a6d092e 0x1ddc5448521148a 0x246a109c52f0426) (w 0x199c51a42158d16 0x16043168966867b 0x15dc4488bb10b62 0x1b542d982150cba)) (q (w 0x84c0ce85d519ce 0x125c24786331502 0x291453685311236 0x28d42b6841b0a42) (w 0x41fa109c52f0a5a 0xf8427c850901be 0x138405a807900e6 0x246c2b6841b0562))) (q (q (w 0x294210ac52f0a62 0x2a242c0866d152e 0x3fc5e4885b17aa 0x15de5528427131e) (w 0x197653685a592ce 0x16cc51187b11511 0x339c2d785ad0daa 0x198c0da84990baa)) (q (w 0xcf44198b430cba 0x29b421384690d32 0x195431941b5946a 0x1cc05945b389be) (w 0xa7404c83e1013e 0xbac4b7804101c2 0x1b8c18f8321010a 0x84c0dc82e30baa))))) (q (q (q (q (w 0x263c20d856d0932 0x123c0da409f8a5e 0x246c236809f1f2a 0x106c2908a450a62) (w 0x16cc540852d0ada 0x1694419409f8a5e 0x29b421381b5867a 0xffc3318215146a)) (q (w 0x16cc540809f0cbe 0x246c2908a450a5a 0x194a04fc52f0a62 0x318c4f3898f0286) (w 0x14b451a85311236 0x4a20a1c52f14da 0x259c07f85770f76 0x29142e78ee50196))) (q (q (w 0x246c51a806f0a42 0xac014865a8427 0x50c109800504ee 0x2914536852d0a62) (w 0x18440da852f0a42 0x12341ff86631502 0x5c21384690caa 0x246c04f8c6313ce)) (q (w 0x29b42968a350a62 0x15b420d8521148a 0x67403440058a5e 0x184441e85d70fda) (w 0xa647a8699067a 0xc40e18b210131 0x54478f8f7e80d3 0x3b94017809902a6)))) (q (q (q (w 0x1e247b380690baa 0x25c0bc8940805f 0x2a0426f8499005e 0x109c4c788f50052) (w 0x246c04f8c6313ce 0x29b42968a350a62 0x15b420d8521148a 0x7da014c0050a5e)) (q (w 0xfcc07a83190652 0x1e2415b83cf0862 0x184436a86e31dca 0x14b429885d70baa) (w 0x2a02017c0170a5e 0xbc0e183cf0286 0x126404780911ece 0x1401484e10116))) (q (q (w 0x263c04f8c6313ce 0x15b420d8521148a 0x14b451a85311236 0x1cca002c52f14da) (w 0x2f1410481d7004a 0x109c5bd8b911a62 0xa65c18bfd00de 0x14bc298800507f5)) (q (w 0xbe33885ee800b 0x11e05a80470161 0x1a3c62a86410475 0x16e473d875f0e36) (w 0x7747314069878e 0x1e842fb88310846 0x13e4202803b03d6 0x33428486d709da)))))) (q (q (q (q (q (w 0x22e065812701a6 0x1c247a9849f1e25 0x82c45288c90522 0x1eb40bd836d02ce) (w 0x4416f8a011012 0x263c53b82bf0116 0x2a0451a8a1f148a 0x28040568fb68023)) (q (w 0x5421c804d00a6 0x2a1c00889e70c36 0xffc331819d0376 0x13d42e9863d0cbe) (w 0x11a4300819b0bbe 0x263c20d85bd08fa 0x462dc846d08a6 0x33f445f837d02b9))) (q (q (w 0x250406f83e1008e 0x246c27f896702d6 0x136053852f0a62 0x259c1a9816b1281) (w 0x1bd476287a500a7 0x22c02686388117 0x14c448d846d0b72 0x1bd4297856d0836)) (q (w 0x70a026c603000a 0x13424b85d504ae 0x246c00280110b72 0x1484296852f0a62) (w 0x1362d3856d0836 0x41f44a080ef0129 0x14bc298891b009a 0x117441083bc809b)))) (q (q (q (w 0x7d477187f9044e 0x1c1c40c88cb067a 0x2ac45638beb1156 0x1fac3f68a891662) (w 0x82403487e50fc6 0x5bc0bc819d1282 0x123447a85d5052e 0x13042d785ad1f2a)) (q (w 0xbdc30183d5009a 0x287c4c78a7708fa 0x11b42298a810b72 0x28d42d3801100de) (w 0x246c0c78a870a5a 0x106c2908a450a62 0x13629780050ada 0x1f8c5988819026d))) (q (q (w 0xa5c0ce82090fca 0x3e5424688f50baa 0x1a60378a7708da 0x126412b80310385) (w 0xffc0af40318baa 0x2cc457d81368117 0x32c65187bd0f76 0x250403480310116)) (q (w 0x279c15f8105051e 0x29dc0c78a87009a 0x114c54085b9148a 0x14008806f08da) (w 0x169c2b6841b0a42 0x14c448d852d146a 0x3c483f40118a5e 0x13e4029404d9236))))) (q (q (w 0x197c1ff804d0a12 0x14c448d846d08a6 0x106c29780050022 0x23c31c404d8ada) (w 0x126429785311236 0x41fc20d856d009a 0x13629785311236 0x28044a0804107a5)) (w 0x123c47a818302f2 0x246c008804d1f2a 0x14bc298856d08da 0x23))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1769950938648330244),(2,126459206967501),(5,14631420108),(6,2040039),(8,15369773261),(10,315820422545363654568992668773513369501736),(11,139103321989303),(13,1139537709519003701),(14,93097618525725993520513029),(15,812186593374793230411010482246),(16,136901613223976),(17,16644251744),(20,8539149489011801589452036743962649),(23,13577312604388663615561),(24,4787215711312213236697871264686121),(26,89464237222577361268318233),(27,77078356160951919358484642),(28,59243416400319521383055493),(30,38388006967746293205286972),(31,20771479608898340068388040859938267161),(32,106115556941876),(33,11363649245956354228265),(34,3122222758188621402443607571442206877851762706),(35,936845489248239751),(40,13825794191),(44,631422266339602925635977617570),(46,1153061709319733421),(47,136902151184436),(48,869299743725125656),(49,138555176222745),(50,10330505473188882989061),(57,79723788034088),(58,61150653938432733937399144193888419856),(60,79723788017704),(61,84121834528808),(62,84122371432488),(64,7379346223155702169641),(65,8560081975006121230376),(66,8449478081654073696308),(78,77078208348279411769098385),(82,7121222419309793476741),(85,15385147569556372815908),(87,10920927384338228887560),(92,136901411913752),(93,12654975394653858742280),(94,130869245464505973024653331),(95,139104932306996),(96,8892253987565024190600),(97,1540284404982276118),(98,1966243),(99,100067571884085),(100,74356022284786945529905204),(103,38387195238940657437827097),(106,1843224),(107,1033125766064871882756),(108,1116979029519540358),(109,37783433354930146722947097),(110,4612172460519565484112),(112,10000425012),(113,4868332968512300235693847414374533),(114,900805693891215385),(116,16710893592),(117,10268876852),(118,86321663090740),(120,10537312308),(121,10000310324),(124,422001312795365075836505977658005979996185),(125,136902620020760),(126,11437553313092724842521),(128,3579060206902842671112),(136,419248647526212502388084480795719975976966),(139,77077839584555615481380999),(143,12953264180),(145,911217564834384499353651109910),(146,262462633281657466569179332624),(155,562197647966791730944219014152751562432537),(156,389329884951174371177438964367626783047694),(159,9408708775686329204889),(160,1878122549037973564),(163,16644243485),(164,14020088513049064087579),(165,846777896961876020),(166,633883637795502617563283824790),(171,77078208478886550144745634),(180,4612194980714175078429),(187,1253441),(191,1157562006384918624),(192,9445881510652964102334),(196,123155504037953),(200,3969679664935280474793129573946818689151483950),(201,218259904036963),(202,1035897740129394743),(203,8523224525002509590663),(204,123615026459538941398024208),(207,3732404118460760474107254697328692),(208,250085952787434856848308748308),(211,13134536697924534214661),(214,75263528333258758529654836),(215,463918594066161671),(216,95118829191208),(217,95118829854760),(219,90718635196456),(220,125905154768936),(221,125905155432488),(222,125905692565556),(223,11602029745596728857628841806401344117648094756905),(224,125905155432500),(225,774709854475821097),(226,1026915284113858601),(227,1026915284114505769),(228,1026911433608568873),(229,1026915284114505781),(233,12013690932),(238,1459221259950268420),(239,732949363068065805943653335046),(240,100617059360808),(241,96218475716648),(242,127005338427432),(243,100616522227752),(244,127005875298344),(245,127004801294376),(246,71938096854073946101915783),(248,9076838540037728886919),(251,1035923583015108649),(252,1035927981531652233),(253,9150418326556760252457),(254,38388006967746293205286953),(256,9408979025201693687970),(259,114859316620756203868667949),(262,31133049917338539434254367),(263,128104984272936),(264,140754468184116),(267,136349911621657),(268,6789194543930004275240),(269,8560118009300832780328),(270,8855234388183684874281),(271,8560118003803140194344),(272,8560118009300832550952),(273,8560118009300698333224),(277,14161658060),(278,7121222421509018108044),(279,15237474523479968129046),(280,990895282651824155),(282,15503982688),(283,314474553079813667132507963450),(284,108211479504872670568833097),(285,102266259734690),(287,77380661402826375006118054),(290,307041168638461097597651427356),(291,1657386790648389669),(292,13577312588992682000429),(293,16107380848),(294,1753174),(297,1148541614736023735),(298,69219342092158518741409940),(300,42540407629094653199503658337270300711),(303,828760198978109492),(306,846777896961998900),(307,136354475507737),(310,911213333594141958286417928200),(311,1720444885033271343),(313,1035927981732978822),(314,105016045478050),(316,1130506872912248884),(318,15237433991081509568543),(319,136901614297140),(321,106115557187636),(322,16040190086),(326,123155772080153),(327,37780887443024900887068680),(329,77380661164109753077604404),(334,106114751782952),(335,97318524297256),(336,132503030849576),(338,42540468498610614810766361070618902690),(339,106114751766568),(340,846774597487591476),(341,1121498024322269208),(343,1085473625552068770),(344,106114751537192),(345,132504104607784),(346,132503030603816),(348,9150666052578913615913),(349,69822587354720235020370070),(352,1387141674538803220),(354,812186592452338913339179589636),(355,15827698258648691277843),(356,12282388532),(357,12550823988),(358,846777896022474804),(361,131956026753228),(362,103916265185332),(363,7932969250889076621465),(365,123159664312345),(369,106115287646248),(370,594278926303840326245927731336),(371,101717106917416),(372,101717107744820),(373,1031425481684066356),(374,103916399468596),(375,7464738912279247193402483138699281),(376,846777897297674292),(377,1121499673590530100),(378,851275997957562420),(381,123155772538945),(382,11363757328498918924313),(385,180757986115227590320183255062),(387,1148524020133707828),(388,9445818456959444811921),(389,136904499298328),(391,855785096552431766),(395,828760199582089268),(397,9335137989766461972532),(398,1139514621251829812),(400,1022418281489924148),(401,106115288719400),(405,136901614297128),(406,633901773785977887723682725940),(407,38387896201690914952224790),(408,64986884071752070709035060),(409,869298094457782324),(410,68916889231292180689297460),(411,1387199398966370324),(412,106115288473640),(413,136902151184424),(414,99141067694259250158682137),(415,684626314707329048),(416,40878284318200609682753413087356444745),(417,6789203555527171481652),(418,7121271964953813876788),(420,136347965448279),(422,93998483759847569669636122),(423,77380661366797576711749703),(425,8117549263472565567628),(426,9187347846801478811700),(428,16644243521),(429,136354543149262),(430,16912449560),(431,262462633466165444101101944862),(433,633902378027486214515387195554),(434,1720444882952609847),(436,556765430383695264656238594625199506169885),(437,1657456611449118793),(439,8117436673482283974708),(440,1148557007093506231),(443,1947274749380514634722836941504518),(444,307041168638452088749129302044),(445,9445854497302006734900),(447,828762947757178932),(448,1121532109518962740),(449,1121496923536334900),(450,1148557009844969569),(451,1148554809747972148),(452,1112492474402897972),(453,15033630785),(457,15033639008),(458,1121502421094473780),(459,8523265057949247488175),(460,1148550411231920335),(461,10469777433),(462,77078282130749906077515828),(463,76775866172376164510892084),(465,67706967008232606685118516),(466,9408979020804250935458),(467,1148550411634614491),(468,1835073),(469,1031427681042202664),(470,74958086852102267853086773),(473,1720444882952609823),(477,65),(479,118479379190005248588890142),(480,7484488950236605767855424013516804),(485,131956428636185),(487,8892344059559316570164),(488,1044961019980455988),(491,16644833345),(492,1062975412785160229),(494,9408965514403885097150),(496,9798992004),(497,9335174025162362724404),(500,83568722632727),(508,1491011),(510,59157582676319694354885823030704128004),(512,139100570230836),(513,465523892125557326400481637227177852452868),(514,950348591616016516),(515,1761304),(520,74357719596932903822712958),(521,1148554810352271544),(522,631419243840500862888850063522),(523,9408979025199075967028),(524,9408978994412817670317),(526,582584350045143931915580874082809567977492),(527,9445881510652964200638),(528,1026906483659120665),(534,71939609694265668510605484),(535,4685936919365754150934),(537,119998505593084561550729220),(538,262469585527588075255755751428),(539,594283158466672309414565298359),(542,115154243088435036375621705),(543,72846340790326953545629736),(544,9335174032860353404968),(545,1589839394113216572),(546,1157562001888428096),(547,89464237222577360865640473),(551,131951194325124),(552,12101501001654193168401),(554,5172608719696640148169944160321668),(555,12617996332615961337863),(556,12101528030949210136644),(557,103366442246196),(560,1148524020133584948),(562,72544109497576520995094580),(563,15053020595190753755202),(565,950360687451996212),(567,16710352920),(568,9335137974922450845748),(570,1153027619828400189),(571,4612122919274396909628),(572,15385134050510213914643),(573,9187586566722411831348),(575,8560320677882342178868),(577,114860939934234693262360653),(579,1085494519158644788),(585,864776900563443776),(586,9335174032859749425204),(590,1657386791655301168),(591,1657386792527716400),(592,9408965512754818982063),(594,15237582624165011775561),(595,123625283051928447866822660),(596,5192905983371837441557511305314479),(597,4685981958111276752969),(598,9187564022332707324061),(600,11363433067675876794373),(601,74356059178275094559817878),(602,26296424243129542303260697),(603,70126147029240944149037108),(604,1022608598670229526448183894038),(609,12987079838376689000521),(611,8276163990502839726534314276036674),(614,1139540462862303411),(619,2576175537922622588514282166984740),(625,38085258954455229361668140),(627,42540468488705584704290381137045635225),(628,255046177048793809618980880415),(633,7121298999747529793681),(634,8560320698773867495464),(640,4686022490508392587311),(646,314470925933311835586848808985),(649,13577312601638340780073),(651,2924887),(653,1022576859423557065249462099972),(654,122608969900183),(655,631423775873361286408464285858),(658,16643702808),(659,15237433991081509568537),(660,103367843486942513972305945),(661,277332120254960645426268094510),(668,9408852909568586023105),(669,11363757328498919055401),(670,277331515718263861816842534956),(675,4685981949314176983088),(676,846808417636857832456608858151),(677,1646784),(678,136349106315289),(679,136353803935839),(681,2031817),(690,1646664),(691,201),(692,136347965382711),(695,136351656697943),(697,5172623587974355446208614662160541),(698,8154253600435433701509),(702,105563317608512),(703,124826276857168573766492182),(709,8892402629996791210129),(710,16644645016),(716,2555846082366163931527589801771038),(719,136905372803112),(720,1711436584253612092),(731,136354475008087),(733,15436906723),(735,7708202052238864384415947920293948),(736,314470925933356879279032705049),(738,948300458099523999769880616984),(739,15237519568273341603919),(740,1144050650632871967),(741,15237582622516415488022),(742,68628332336953563078063060272816922694),(750,6936898554770341732061924385153049),(752,136904835899432),(753,31133049903827740552118294),(754,1022615853110874661485617422374),(755,923341288241266833),(756,14020097521898996146268),(757,8117414164280441520273),(758,132506789388328),(760,139654621478967),(762,103372308125991632708026390),(764,139103321989175),(767,16107970672),(768,128108608659496),(770,16643792961),(771,132506789404712),(772,38388006954235494054682697),(773,38387896287281850947977286),(774,128108608430120),(777,8855486620552901754921),(779,136904633532440),(780,40877614983828106289944744062851145801),(782,11437373171306787676191),(783,12987079838376689066064),(784,136349106315295),(785,77380661366775036320866470),(786,1116972981668618280),(787,633902376256351068415522447400),(788,1121531563320287272),(789,16710942744),(790,846825948168123455144152260633),(791,9408879915220948369448),(792,9334921797192131969076),(794,106390158108042179981795401),(795,309519165702432890982991708228),(796,16644177945),(797,38388006882169101574660118),(801,28412966854740718129430536),(804,539068416266718458408634578121970246172713),(805,13134644785966536564809),(807,9150157079841933549641),(808,106115288719412),(812,1540300897656692758),(818,1135039063399366860),(820,1135039063399170220),(821,13134536689678197006341),(830,13503521126143398363182),(831,136349105758233),(835,136349912006681),(842,1080995317645164711),(853,1878069771338743868),(855,4685981958111478079561),(856,77078097884012491241300130),(858,136895707750424),(860,309519165997544756919495245870),(868,1711436585126035507),(872,1927607717301207090),(886,38388006895679900658098201),(892,8523251547150365376647),(902,4549872033103966266778950729439387015143039042),(903,1481698022776799240),(925,1010196854899879905402200621122),(928,2080894),(933,13577312604386918735920),(935,16644571233),(943,1153061708313116862),(957,77077913376038258994585776),(959,15101247574),(968,628943060570866151695617171481),(974,4990047236498794649552538305634439),(975,1823994134176776196),(976,1842008532686258180),(977,15385147558008749203476),(978,1126035161940942995),(980,31133308234815862091358230),(982,3547445),(983,1135012667535925273),(984,108203546837467422681391177),(985,1751958533056086060),(986,1769972931565568044),(987,12987016787982040137801),(992,3514649),(993,3547417),(994,3219739),(997,3514655),(1003,14352044320389790793794),(1005,136902083354688),(1007,3252519),(1011,136349643186207),(1012,1661854653530554376),(1014,3547433),(1015,14499618272979467206722),(1016,14794766178158820032578),(1017,1783483730447679532),(1019,1819512527466643500),(1020,1842030525603495980),(1021,124826092304153396034289690),(1024,34897455101275552221723189660698893114725278105644),(1027,4685864846376405737503),(1030,309521886043794948979329105940),(1031,16644178017),(1033,107599010140683813456879657),(1036,1387177408666705956),(1038,1010191111911895880212456988738),(1041,15237402456538739040278),(1042,12101519029247312207942),(1044,3252549),(1047,3318085),(1051,3023177),(1052,8377269068686499480202566817071126),(1055,126035128804232467466305562),(1056,129661795582611912733114394),(1057,14020088513050473963612),(1058,1540298698364862486),(1059,1878068121400131634),(1060,77378373754333815016538269),(1064,1044961022799282309),(1066,31133049917346786107006998),(1069,12617996332615759814681),(1070,11437445226701668032534),(1071,13577366650331427348521),(1075,12618036865013211799574),(1079,123151745294361),(1081,3514721),(1085,932341889620869256),(1087,3416421),(1088,3449189),(1092,14020088513050473963580),(1095,3481959),(1102,61146779990770190921103793021832724496),(1106,3481969),(1111,13134568224770857803817),(1112,1117002668414541833),(1113,51177427936563469212387987541813526534),(1114,136354073264332),(1119,1108009767241474203),(1120,1116993323170717828),(1125,14020088513050473570349),(1126,4612194980714644938793),(1135,14362550358),(1137,12986944728738600427593),(1144,26296424243129542303227924),(1155,548888),(1156,12618144960200965808201),(1163,12101424440460393652249),(1169,1121528813735911607),(1190,77378373754329416970027165),(1194,77378373727311666691154065),(1201,631424986976031819071848169606),(1206,31133049917338539434254358),(1207,869298643609600052),(1208,1035913683048079385),(1210,940937797626638517488289628182),(1211,139101174472756),(1212,1950091627691679780),(1217,11363757328497979400217),(1221,138555176222792),(1227,1540282755446136851),(1228,77380661164109754017267869),(1229,1387141674270367764),(1234,1477231810236194886),(1235,269902968640626434001976442908),(1237,15089828501747556081668),(1242,131948912320537),(1243,68625127698899583332016240310006505542),(1245,138548666663009),(1249,123160269340877),(1251,2064508),(1252,1711436585125765173),(1254,38388006895679900456771609),(1255,279805582297442758076450619465),(1258,1153045214564843677),(1259,122407650373614628820762655),(1278,136901411913753),(1285,26296424243129542303277076),(1292,8892267498363100954760),(1293,628947897750361596845895303334),(1296,136349240836228),(1298,9445818439364641046580),(1304,10470228065),(1312,1035913686403563617),(1316,139652338819167),(1327,9408924972110560370878),(1332,2576175535807150023190463012913176),(1338,124825391327875845084078121),(1341,208924121587772),(1342,14647106643980540108804),(1350,12618036868861838114889),(1352,1720444885033271358),(1353,14093884498192558907423),(1355,1148524020670759074),(1356,1080949679992872985),(1362,3383639),(1363,2810185),(1365,31133308234815862963617800),(1366,3383607),(1367,14093884498192760234015),(1368,3416445),(1369,3121505),(1371,1071984270166614182),(1372,14093884498193834369086),(1373,1153061706366836926),(1374,12655038443398636167190),(1375,1540282755446104086),(1377,11437373172956055117855),(1379,3383679),(1381,38388006873161902319960095),(1382,3121521),(1383,37783433377478385121067088),(1385,101715093749800),(1387,9261373514976482222246),(1388,1157562001754161216),(1389,76473745681695617339662520),(1390,2039880),(1391,4686036004055584063548),(1394,136899398795288),(1395,10201137176),(1396,589848),(1397,900805697582407752),(1399,1157562001888608320),(1401,5608377720134768689176),(1403,1153060609405231261),(1404,38388006895662307666550809),(1406,38388006967749042118574128),(1407,101709120864280),(1409,9408695262688423854230),(1410,594280739471172763566899650624),(1412,14093884498192558989367),(1414,16107044936),(1416,855785096552194183),(1418,126045163959114853190877234),(1420,3023207),(1422,77077913330981370321977396),(1423,262470492037476332793191841836),(1424,106115154288692),(1428,138555176222744),(1431,9076843046387410083975),(1432,3416373),(1434,9408708772936409096342),(1435,1148522920622260386),(1437,1148557009912398008),(1440,1153060609606557853),(1441,3383655),(1442,2941285),(1445,38388006967750141026107440),(1448,105563586043968),(1450,9445872482560236716189),(1453,631419243840446821342454792354),(1454,1391681012522254396),(1455,14020097521897922011165),(1458,38387896287284599256899625),(1460,1121498015665127448),(1463,2531625),(1466,684600476050317336),(1467,83569393803288),(1469,3449175),(1471,9076843046387410583591),(1473,3449161),(1479,11990861078954968186946),(1484,123158187737113),(1495,1144000075715584025),(1496,3514711),(1498,77378373745326616365777041),(1499,1711437685778513980),(1500,138555176222816),(1502,77380144655275690619584669),(1503,1153027619290603581),(1505,9445818464106941358256),(1506,10920801280799883444249),(1508,103367843513964111937658905),(1509,3800421130838347137049),(1511,1148555905367113890),(1513,1787965337157812228),(1514,15237506057473788264470),(1515,28412966863738020437475350),(1516,28412966809694825110355993),(1517,136901412061238),(1518,105559626350617),(1520,77380661164111953577394321),(1521,9445602263833815408807),(1525,3514697),(1528,262474118076966323544475885574),(1531,633901471333153050184327233708),(1534,99135717629532080812924953),(1536,9335174030110970650808),(1537,3547447),(1538,14093884496544566927454),(1543,99136086609449551411879961),(1545,12101573072442572193860),(1546,14610298737421724516418),(1550,117657945956485),(1552,1391626030229389320),(1553,108202661339699891323461673),(1554,8117414164280441471121),(1559,3481929),(1561,8117414155484079988869),(1564,109957672927257),(1567,3481897),(1568,864776896872185881),(1569,105563586043929),(1572,9408708772937214402710),(1578,869298643609600157),(1579,74356059178275094828253334),(1581,16710893640),(1582,1333088032240345093),(1584,136902083084312),(1585,3800421132487614603289),(1591,74960779977655086718722073),(1593,1135039063399170237),(1594,63477573991950504935607605853692813374),(1596,77378373727311667630719133),(1598,49183504813245866964854251157456994308),(1603,9335137974922451017890),(1606,15385147566807594008612),(1608,9408708773487305965734),(1609,1878091761571389541),(1610,12618036865012607639574),(1611,8855401035659521876039),(1612,12101573072442572177416),(1613,38388006967749041380261936),(1617,84628017435285879810891796),(1627,13208364209365737611302),(1629,9076874545743393079471),(1631,117659959222405),(1632,1661872247864344584),(1634,1612349146651205670),(1635,9076626847213796245567),(1637,1720444882952626235),(1638,8117414159882394960005),(1639,13208332683068834390054),(1643,10469777473),(1644,1008876141962584151),(1650,767600205018338591858888204310),(1653,14093884498192089202719),(1654,2150190453584585897409895756611588),(1657,869296994543485073),(1660,15237433991081509568534),(1662,1116998822943662096),(1667,9445602264933259935897),(1670,77380661335251488196714671),(1672,69824827285535),(1673,9445881521099398504638),(1675,85768416755737),(1676,14020097521898996146236),(1681,1711436584052031547),(1682,16643792921),(1686,277330607695589446404865884176),(1688,12618036865012607426579),(1690,1008876141962518583),(1697,1603340847884836932),(1698,76473782543651417588211860),(1700,13208377720165559361615),(1702,15089733919008555704326),(1706,12101424440460527869977),(1707,14021128846212858257453),(1711,124826276812127629019258942),(1713,136902083346496),(1714,14093884491596093415511),(1717,12101519016052702519301),(1724,13577312605486631624745),(1725,6510264345),(1730,67704531880377345194516553),(1734,13577366650332836921392),(1737,12618036868861837647879),(1742,60450460408816211336028227),(1744,1720444885033402462),(1745,8117490733720443977873),(1749,1540282755445891091),(1751,4686022490505305563183),(1752,72543813890236556329541705),(1753,1544778657552711748),(1754,3456759802610970293228846808983953707041439748),(1756,14020088513050138124341),(1757,119859250946199),(1761,38388006967749042118557776),(1762,77380661434355418943291554),(1765,66797837569700770466988063),(1766,9408924972108614082722),(1767,1540298698834763798),(1769,77075773310498890396647488),(1777,141304224686144),(1778,9445854497302611009720),(1787,140204712665245),(1788,1657421977235603564),(1792,465523892125557326400555437718122614956036),(1794,33249260510085932839911446),(1795,77378373745327715944513681),(1797,38387896287284599861264464),(1799,633902377326298265033976938658),(1802,12101573059248096747537),(1803,1855527031841275912),(1805,1603340847884836900),(1807,9224480049372071608498),(1808,4612194980714980483113),(1813,9150634525732254580777),(1834,9445881518899099820187),(1838,122608030015634),(1839,34156213174253781957345348),(1853,9445881521098123124919),(1855,2576128490155799620174094440783916),(1862,10201342017),(1866,15237433991081979469849),(1868,14020088513049064284205),(1871,15385147558008279416877),(1874,12101455965657785245703),(1875,1855536379099578448),(1877,31133566520765789206003734),(1890,138003474841748),(1892,1148557009173881015),(1893,13208364209366475923529),(1894,13208364209366677250121),(1895,9335137974922383736985),(1897,13134590742770001485897),(1899,136349911621663),(1900,16644276321),(1902,10920801280799883427865),(1904,1540281106178498585),(1906,124809335308436),(1907,16710811672),(1908,704536),(1910,136905304703000),(1912,614092615212680991768810037380),(1913,252559716987521837668862312452),(1914,616566985904869154411413684248),(1919,13577312605487772540976),(1920,136905774579814),(1923,77378373727307819205804189),(1925,11363649243207575085076),(1927,1067474069576982676),(1929,262472305979671133941301526556),(1936,11437373172956055117849),(1937,12618144951404268347417),(1940,7464832944337904382840132212473897),(1941,10920927384338698674184),(1942,279808000370424893023302664236),(1944,15237474527328594370598),(1946,4685981949314176983048),(1948,13577312604387119996969),(1959,13577312605486631723077),(1965,1153061707239112815),(1967,8117414155483945795731),(1971,869299743725289634),(1978,72846082535910472508784797),(1979,115465993148859566883962927),(1981,136352327540761),(1986,136345952182359),(1988,16643792925),(1994,1117016417277452433),(1996,1116984526607818884),(1998,77380587539282836839481501),(2000,1855542427017584676),(2005,12654826762671814287367),(2006,1148554259522642124),(2008,108203546837467422882717769),(2010,2150158273491163044391430960373764),(2014,1112516666678870180),(2020,28317999314527931696611639795903146108757618139158),(2022,136349105774617),(2029,1481746407194722384),(2030,9076843046383383339107),(2032,136351656370199),(2035,100062068129817),(2037,77380587498735597725876386),(2040,963883583378350223),(2042,9187527987482803634230),(2043,1148557007965921437),(2048,9335174030108284944436),(2050,136345280765975),(2061,314467903397401870129397424169),(2068,16643530777),(2069,17047494782),(2070,136902620217416),(2081,16710893598),(2086,136901412257846),(2090,77380144830941916288123055),(2091,16644243553),(2096,6004321182253595136336352428212229),(2097,990895282651799685),(2098,8228180198764080906376),(2103,16644571161),(2106,8377207150223629689048501349703702),(2107,16644833305),(2110,16643235865),(2111,16644276249),(2113,15032918041),(2120,1860122994069397559),(2122,136904230830152)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743073 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1422026c0f10689 0x1954018405388d6 0x19143a5403189be 0x21943fe85630532) (w 0x31d2034c7f90f66 0xc3c18a83a10dc6 0x1bd40f4907501ee 0x4182045cac7154a)) (q (w 0x1f7c219800100ce 0x2460d982188003 0x25608a811307c1 0x2cd204bc3251779) (w 0x214204cc11503ce 0x27e30085b90376 0x2b61118273043d 0xdfa07acdb11499))) (q (q (w 0x181c11041158372 0x2920a8c1e90287 0xb4462440898112 0xa9c03d8090814b) (w 0x1b94168841507c2 0x18bc04c81e90dc6 0x1ed41df407b8672 0x54e1b382c08123)) (q (w 0x57642f84e30d3d 0x2d6c2f9860d12c5 0x8cc34786df0dc6 0x18bc04c81e90452) (w 0x1ee1e386f100f6 0x147a04cc1130149 0x167c20940a58de6 0xc4413a821a82bf)))) (q (q (q (w 0x5ee61082e082cf 0x60e32681ab0b85 0x63e159833916a9 0x12c11d81b10445) (w 0xa9c11d419b83c6 0x1d7c1f9871b0d1e 0x11428a41ab8eba 0x107c16940459b56)) (q (w 0xa9c1fa41b38302 0x18bc68682cf0476 0x6d61e380c50646 0x2a0cdc19b0435) (w 0xacc3bd8bc309b2 0x6ee34083a70c0e 0xfd41f981fb05a9 0x14c435f84910a12))) (q (q (w 0x1044157856d09be 0x167436e871b0016 0x1d1452f8d130302 0x6ec3788681074e) (w 0x15b420d803083af 0xc65e18e2b0db6 0x1b3c27784b11c01 0x90412441f5951a)) (q (w 0x23c05082d28417 0xb4a050c0470166 0x2ce05084e109b6 0x15ca109c1cd196d) (w 0x9d410c42158646 0x28c1694227861a 0x28e0628719179e 0x2122062c2b107d9))))) (q (q (q (q (w 0x243a119c3f5053a 0x79411042498726 0x1ea139c6070542 0x1ee1e381e905ae) (w 0xed422b89971de5 0x9de2488c7284eb 0xa4676486951669 0x3b60768ccd0551)) (q (w 0x341a160c1f3089d 0x47c48142d3878e 0x47c48842d593a6 0xb861b38d2285af) (w 0x113a16bc2d713ed 0x20a186c07300f2 0xf8218cc1b90bda 0x260098009001e))) (q (q (w 0xb92007c1330179 0x368a009c04f0092 0x335c5a8404f81ce 0x4ce3c0818e817b) (w 0x3bfa0c7c33907d9 0xb7a18fc6770516 0x1742122c2dd048a 0x178438143298c02)) (q (w 0x136c270800a8673 0xdfe2908a54868b 0x21ec059808707c1 0x23c00540b3861a) (w 0xc347ca80b3016a 0xe9e09084068167 0xf1439f8be315ad 0xefe1c88f9d064e)))) (q (q (q (w 0xf1619383c50951 0xefe004877d077d 0x1c5c33083c50475 0x1df439f87430dbe) (w 0x1eb412243c58012 0xf4e035889c848b 0xfee4f58ff71251 0xc3c36f86950eb5)) (q (w 0x41dc48d43ff9606 0x772209c5230823 0x2be44b341dd804a 0x78435b843e882b) (w 0x21c03c8c55016a 0xc8c159895520c6 0xe342f540798012 0xdf472e8158816b))) (q (q (w 0x3bc0039063010e 0x3be25e9064800f 0x30602d80c11161 0x5e2fc801713cd) (w 0x8520acc5210825 0xc8c7ba42158012 0xa9c7b3437d8012 0x562209c00918f2)) (q (w 0x2d744cd4159874e 0x15e42b5800a8863 0xd9c1b987f28873 0x114e2908410887f) (w 0x8ea22ec009152d 0x245e7423b8012 0xbd600482f488d7 0x3152236c00912dd)))))) (q (q (q (q (q (w 0x2463c448d8012 0x12660048a24892f 0xc72254c009166d 0x245da431d8012) (w 0x13660048be0897b 0x101226dc00919e5 0x2458e44058012 0xd0e004834289bf)) (q (w 0x3732157c009055d 0x2464344ff8012 0x15ae0048e0e8a3f 0x37122b6c0091c0d) (w 0x245ad45738012 0x15e60048f068aef 0xf3a2d2c0091ecd 0x2476743cf8012))) (q (q (w 0xe9600483a48b5b 0x3faa01bc009006d 0x2415d45af8012 0x105e00484168577) (w 0x25522d9c0091331 0x2435845cf8012 0x12b600484ac8baf 0xd8a238c00908e1)) (q (w 0x2404e43638012 0xa4e0048292813b 0x532100c0090401 0x24198414d8012) (w 0x16600480588663 0xa920abc00902ad 0x2427342a58012 0x56004801489cf)))) (q (q (q (w 0x6aa119c0090465 0x244a641ab8012 0x17ae00486268bbf 0x89a04bc009012d) (w 0x240cd42278012 0x59e00481668337 0x1ea052c0090149 0xa142c540098012)) (q (w 0x974023c0470162 0x12f41fa85a504b6 0x11a03dc78909ca 0xadc2728655011e) (w 0x23e1d38452808f 0x8ea12dc7750bd5 0x7443f4425d8d1e 0xce20e8c5130516))) (q (q (w 0x370a1d3c33b0ee2 0x19bc31f85e9087a 0x69431f880c887b 0x27e42208a6e88a7) (w 0x7e411144bd801a 0x173c2a641f98436 0x250420a89e70646 0x6c543878b0abe)) (q (w 0x2a042d386af14da 0x56451a8a451512 0x129473f44159236 0x36c47888030c8e) (w 0x3442ad856105fa 0x144e1ba82bf0e0e 0x29122a6c1590be1 0x26da2c5c1590ad2))))) (q (q (q (q (w 0x109c3378b430426 0x8a434880148427 0x1bd40f48a1b0be6 0x29b200ac5b90c02) (w 0x291400a85ef8c9e 0x2a045448159146a 0x27247bb81908be3 0x21f444f88d31112)) (q (w 0x15042c9888f117a 0x12ac7d885b50426 0x10da0c8c63f0e0e 0x1b8c168811d00ae) (w 0xe843368311061e 0x2ec446a8a911b42 0x1eec43e806507fa 0x259c07f85970116))) (q (q (w 0x56451a8a4514ee 0x2a2400b8a871236 0x1bd453183231502 0x298c0c88a6d03d2) (w 0x15344f383230be2 0x105452a8017150e 0x2a245408a77143e 0x56451a8a01148a)) (q (w 0x29b43578a5480af 0x564522801b002e 0x12047ed89a4823b 0x17bc52241918912) (w 0x4da109ca3502b2 0x20cc3d68ab11392 0x120448b883d106a 0x10fa20ac489090a)))) (q (q (q (w 0x1eb442380f90326 0x213c1db83b11806 0x150c32c863b10ae 0x144c20a8f130b1e) (w 0x3cd438382bf020a 0x30bc75240f980de 0x1efc0d181dd17a6 0xa3c094817b0586)) (q (w 0x20a41ba80d100de 0x260c5b781de82f7 0x5ec08189ab0346 0x158460a84670fbe) (w 0x20c9c06f0ab6 0x27243f989670b2e 0x2a94454826d1196 0x20cc5f587ed1562))) (q (q (w 0x1204226883d106a 0x291453b8489090a 0x776544870702b2 0x1fdc41782c50f3d) (w 0x232c1d9826f019a 0x30bc46a812900ca 0x214c5d887c31562 0x3fc7918857109e)) (q (w 0x3c4c2c7854312ce 0x3cd4383819303ba 0x16f42ec80f900de 0x287c53b8159148a) (w 0x84c82b8a811512 0x2a24500811d150e 0x246c51a80571502 0x3ec45a2881281f3))))))) (q (q (q (q (q (q (w 0x15642ae81be8327 0x3f720dfc7070b0e 0x111c2e1870d039a 0x1fb443f88a511aa) (w 0x215c42788531762 0x2d943fc89671e46 0x774789858f0a86 0x64c53686f5037e)) (q (w 0x5a44f3836706e6 0x69401f863f119a 0x3cd407c8a630572 0x1bc08e8a870e0e) (w 0x29dc50f8a3500ae 0x29145448a811236 0x41da02bca0102b2 0x120472f40f9802e))) (q (q (w 0x164c305411d890a 0x15a0b4c7070856 0x122408e40578aa6 0x64e00888b4823b) (w 0x116202bc35900ad 0x2d0c5f5889f1e9e 0x228a0dfc4cb1122 0x77614a8d790052)) (q (w 0x6c536864f1469 0x29145408a89150e 0x26aa00dc55302b2 0x6344c1817b0346) (w 0x54c07f83bc82f7 0x380406980651336 0x1fc4410826f1522 0x23243d687c30692)))) (q (q (q (w 0x29dc50f8ac7154a 0x15c39588bd094a 0x291448d8a890e0e 0x6c5408a3502b2) (w 0x10a41bb88b282a7 0x541778d5510be 0x1a7c3a38f2113ce 0x1c1c53b8a1f1eee)) (q (w 0x2a0426586451402 0x29145448597146a 0x41425c418d82b2 0x2914300801513ce) (w 0x10b44f341df9512 0x15c412a834706ca 0x3443cf89410fee 0x22cc204840d0196))) (q (q (w 0x217c48b84230852 0x19b46d581df1aaa 0x287c7bb869f031a 0x1fb46018a0114ee) (w 0x2b1c55288c90f5a 0x22944618b83117a 0x21cc31a8a55118a 0x2a24383872b118e)) (q (w 0x132c3228159148a 0x298c2dc8a351502 0x3b4c7918966831b 0x246c5368153031a) (w 0x230c44088bd154a 0x2a2400d87070e56 0x291451a8a8100ae 0x73c181415382b2))))) (q (q (q (q (w 0x6361458105076e 0x56454483491489 0x13141e98f348427 0x1c9c73f83b7046e) (w 0x22f444f8105065e 0x287c00a81df13ce 0x1c1c5408a4514ee 0x56451a8a011512)) (q (w 0x133c000817a846f 0x1fb43d68b7b09a6 0x1f4446b88d11696 0x19dc137828b031a) (w 0x2c7c60a87f108ce 0x84c11b806f1e6a 0x2a245228a77143e 0x56451a8a6d1502))) (q (q (w 0x246c1b9836714c6 0x60a9801b00ae 0x2b1c25288a51001 0x18fc42188bd118a) (w 0x291453b8a1f0002 0x2a243838a8100ae 0xdcc1b38159146a 0x77a000c01b02a6)) (q (w 0x2a240ac8a450692 0x2dc160417b94da 0x1bd45e990630bf6 0x10a420688f50cda) (w 0xbbc56789e70846 0x4dc3248d55122e 0xd8453b8a1f02f6 0x22f4265845f06ce)))) (q (q (q (w 0x2e0c46487ad0fda 0x15c446288a51186 0x231c439863514aa 0x2a2438386450e4e) (w 0x5645228a351502 0x29b42dc83751282 0x5ee00d80571236 0x3ddc70a88af0249)) (q (w 0x5ec531840b1936 0x2b1c5c18881114a 0x1c9c45e88c3118a 0x29dc00086450996) (w 0x2a243838a8100ae 0xd9c48d8a351402 0x154c00d815306e6 0x4d40d489828003))) (q (q (w 0xd7c40f87c50006 0xd2c0828103077a 0x3b846d58a9104de 0x2a9456387fb0cb2) (w 0x287c46488bd0f5a 0x13bc2c7870714ee 0x10fa001c159148a 0x19641db884f162a)) (q (w 0x1c1c15f8105065e 0xd7a092c4ef0b1e 0x2b1c7708a9104de 0x20fa09ac58f154a) (w 0x4a442780cb0462 0x15c44b380ff1dc2 0x18d452a806f09de 0x5409a87bb10d6)))))) (q (q (q (q (q (w 0xdd44a0812513ce 0x1cac74c8a6306c2 0x28d400185e905c2 0x2a0402b891b14ee) (w 0x29b4500801b0e0e 0x29140008a890b1e 0x2912000c55302b2 0x154c51a81590c9e)) (q (w 0xeb45408a890002 0x291454480570036 0x5c133400182b2 0x28040008a871bee) (w 0x1a3c24640039236 0x1bc43bb81ab0ebe 0x233406d89410037 0x33940c98a630c7e))) (q (q (w 0x29543bb8181083e 0x2a0479083a10b52 0x279c0828a6d0de2 0x15e2c08159148a) (w 0x36e789859512cd 0xbf42d48a77143e 0xafc02b88111662 0x15e0ac8a4513ce)) (q (w 0x584092c08d1f99 0x23c44b3838d0196 0x6c09ac3a108ba 0x158420a8a551282) (w 0x29dc2c080570aba 0x279c2ab8a6d146a 0x11202bc159148a 0x149c45287c10246)))) (q (q (q (w 0x20244058aad154a 0x4144cd88f11006 0x115c5538c12808b 0x169c29f41238852) (w 0x35320bdc15902a7 0x219428a80451f56 0x3c4c2b18425098a 0x41453b8a1f20fa)) (q (w 0x1160ac8a4513ce 0x246c51a8a8102f6 0x10942628642831b 0x1bc14781531e26) (w 0x2a0453b8a1f031a 0x41415f8003146a 0x564522891b13ce 0x1ca45d88dce82a7))) (q (q (w 0x3a5479088bd102e 0x29543bb81b30742 0x54c23e84890aba 0xc500800100ae) (w 0x246c4f3810514da 0x3f2202bc159148a 0x1a20a9c105057e 0x5bc34f86a904d2)) (q (w 0x259c40a88a500d3 0x29dc0d583a11e42 0x56452286f11502 0x29543bb89d50982) (w 0x6362c089411402 0x16a40c6841501b5 0x45228a77143e 0x279c536891b146a))))) (q (q (q (q (w 0xdcc1b3836102b2 0xc02b83750e4a 0x2ec400e840281b7 0x204440b8b310f82) (w 0x6340b98152831b 0xdcc08282bf0aba 0x54c1da87b28327 0x158c0c688611e42)) (q (w 0x1a20c6c105057e 0xe8474a8967113e 0x11f424084150366 0x64c52a8777031a) (w 0xd9c1b9872501b6 0x287c4f3805706ea 0x1d145408a4514ee 0x56451a8a010002))) (q (q (w 0x15e53680031236 0x298a06dc1590a9d 0x6d4466818d8022 0x29540c9c7770366) (w 0xc540817b0353 0x6ae5008001078e 0x127c21284c51981 0x11f403782891e26)) (q (w 0x1ddc0d9821507e6 0x1c944a0817b14aa 0xf1c0d5836106ea 0x291453b8a1f00ae) (w 0x56451a8a011502 0x29b437880031236 0x22240c640578002 0xfcc2718df8836b)))) (q (q (q (w 0x6d41b083670e4a 0x232c1d0826b0366 0x300c55888a51e42 0x144442b884f10a6) (w 0x279c15f810517ae 0x1d145408159148a 0x3b720dac77714da 0x1f0c3f6812905b2)) (q (w 0x1c6c67e41df80de 0x1aa433684d30eb6 0x3fc0ef88ab0d42 0x1c941f9828912ce) (w 0xf1c0d5821506c2 0x29544a08777036a 0x156c38485410a86 0x291402b84630ab2))) (q (q (w 0x56451a8a011502 0x29b437880031236 0x107c1a240578002 0x23c445883a10b62) (w 0x41415f80d1051e 0x29120d5c159148a 0x298a09ac159026a 0x6cc00d8011007e)) (q (w 0x29dc0d58941026a 0x28d45408159148a 0x14e42458ec4807f 0x9ac04841ab9cf6) (w 0x3a7c74a852705c2 0x21b443581731562 0x295426780db0b56 0x43a28a8114ee)))))))) (q (q (q (q (q (q (q (w 0xafc02b8003146a 0x564522891b13ce 0x25041d084b48123 0x29141ad85710302) (w 0x213c6e7418182b2 0x6d608287a30862 0x230c552888107f9 0x18fc3978213917a)) (q (w 0x6d4069801114c6 0x60401f85811f5a 0x2a0453b80910eee 0xc51a8a010002) (w 0x279c082805714da 0xfe0ac8a451236 0x2460ac85b71489 0x31c1308e1f0cc9))) (q (q (w 0x2d40ce871909ee 0xb7c1a284e1011a 0x20440b78b3111ea 0x11747908967054e) (w 0xafc378801b0742 0x14e40ac8a4513ce 0x2cc409b401b8ae2 0x6c65187bd0f76)) (q (w 0x1c840ac8a4514ee 0x4944b3401b93ce 0x58424781b308ba 0x6e29c801b0196) (w 0x160404887770ae2 0x246c51a8a010002 0xdd44a0836706c2 0x4dc13a41258006)))) (q (q (q (w 0x3a54293815300ca 0x300c3e187ad154a 0xd9c082887710d6 0xac4059413786e6) (w 0x13642f380df03f6 0x246c2cd8fad0c72 0x15c400d80010eee 0x4dc3db8a550eee)) (q (w 0x2a0453b8a1f024a 0x28d450080010e8a 0x246c4f3805714da 0xd9c1b08159148a) (w 0xc01f83751282 0x2a040c980908037 0xfe00083c714da 0x1c14065845314c5))) (q (q (w 0x15c473d81ab0022 0x2443bb81b3042a 0x160401f83751282 0xf1c53686f11502) (w 0x415c0d4403f8002 0x24600083c71502 0x632059c1590a7d 0x3f3206fca350342)) (q (w 0x2afc06f80cb0bce 0x259c07f81df10ae 0x6cc10a83f30512 0xdd44a080b30eee) (w 0x291401f809106c2 0x1bc448d8159146a 0x6c00083c714da 0x6e02b80031402))))) (q (q (q (q (w 0x10c420e8bb11089 0x1aac41a403f820a 0x49c233844b0c8a 0x29dc50f803f1a9a) (w 0x56452281af084e 0x25d201fca35099e 0x205c55880579762 0xdcc0a986b91022)) (q (w 0x16242d4803f06ce 0x29dc50f85830b0a 0x109c5e581d9020a 0xfe51a8159148a) (w 0x3c4c09a8f5b0321 0x29dc50f816b1282 0x155c52a8777146a 0x269441b80688123))) (q (q (w 0xdcc3928f130902 0x1654048837506ce 0x29dc50f854112ce 0x28d463184271402) (w 0xfc2c08159148a 0x1d14001801b13ce 0x1a648d8a810002 0x22f417086b90e5d)) (q (w 0x4d43af866d17aa 0x16540b589410ae2 0x41450f89670b22 0x29142138bcb03b2) (w 0x1ddc2c08a3502b2 0x6c4f3803f14aa 0x246c54087450006 0x2460348a010002)))) (q (q (q (w 0x2aec1f982b109d5 0x205c45e80568167 0x2cc1d08f211046 0x16544eb86b908fa) (w 0x1fdc4ea89670b22 0xdd41b383731282 0x1ddc034809106c2 0x287c2c0803f14aa)) (q (w 0x2804000874514ee 0x76463181050006 0x56452284271796 0x6c51a8a811236) (w 0x49c20e403f93ce 0x109c267844b02e6 0x26942a2804480af 0x334088872f0e52))) (q (q (w 0x1ddc1f983611336 0xe84158805714aa 0x2ac46178f21067a 0x214c5d88c030f5a) (w 0xfc2fa8857109e 0x43a28a77143e 0xafc21380031402 0x29140d78c63020a)) (q (w 0x6c48d89e702b2 0x298a01fca351502 0xa5c00287ed1e56 0x112c47a84eb107a) (w 0x1bc2608f951576 0x246c83f821513aa 0x56452284270bb2 0x1bcc1e38a351502)))))) (q (q (q (q (q (w 0x6c20882530eee 0x11601f8a010002 0x19b40e683230c45 0x298c7668ccf1026) (w 0x214c43f888f000a 0x3eb44b3862d109e 0x10443bb80450b02 0x29142ec80031236)) (q (w 0x28d4540801b02b2 0x2804000803f078e 0x246c6928a550a5a 0xe15882208003) (w 0x2002c5b90651 0x1b3c117400186b2 0x11e46da401b8f76 0xd94103801d0bb6))) (q (q (w 0x2ac438382bf0602 0x2efc4cd403f9b42 0x1ef43dd8b311046 0x6c09440458252) (w 0x1ec191806f051e 0x2914068867f056e 0x246c0ac8a350002 0x205c5d88d928037)) (q (w 0x81c3fb8db50f3e 0x33428d88bd1006 0x161c38382bf01a6 0x1a64e683b1076e) (w 0x1a140f78ab7072d 0x177a048c3e7091a 0x36d2059c78920aa 0x34c06681830c3a)))) (q (q (q (w 0x1142da8c0310fe 0x298c42b884f03b2 0x443168bd90182 0x287c4ea85811f5a) (w 0x2a2415f878914ee 0x250451a8427100e 0x56452280ff02d6 0x13945008017150e)) (q (w 0x259c48d816f11ea 0x116000905714aa 0xc8c1be807b0d0d 0x246c536804513ce) (w 0x2804159905714aa 0x9c409c40458002 0x1f1c44c867d044a 0x3b846d587510866))) (q (q (w 0x1f2c5d888d700ca 0x3a5440b8c030f76 0x5ac1dc80fd084a 0x165c38380ff100e) (w 0x1fc024879c8183 0x54403d821b0056 0x279c19186f503d2 0x6ec3038a890182)) (q (w 0x291415980450bb2 0x259c34c891b02b2 0x5c54380010f12 0x28d4500905714aa) (w 0x13fc1e485788057 0x29b44a08a8903ae 0x7ec631816b0182 0x29144b3869913ce))))) (q (q (q (q (w 0x43c4891b02b2 0x415c52a8017150e 0x1160158a351402 0x101425d81ed0bbd) (w 0x95427c822b0b4a 0xc2400380470a12 0x11e2b88ee50f12 0x3aac0c1881919d9)) (q (w 0x11c53185b5034a 0x19409480cb019a 0x1f0c3d6887f11ea 0x215c427840902de) (w 0x287c2cb8bc91556 0x28d4037800114ee 0x2a1c022801b1282 0xac82b8a55002e))) (q (q (w 0x564522896701fe 0x1282023ca011236 0x177c45a86890062 0xf1c37982530732) (w 0x43c480471512 0x29b400d89410ae2 0xac00b8a87008a 0x564522896701fe)) (q (w 0x415c52a8a011236 0xc615b8fcc8037 0x259c50080010036 0x195c2d2401b9236) (w 0x1e242fe80b30d86 0x10a429d8bf0808f 0x145455f80af006a 0x2cc45528c3f1032)))) (q (q (q (w 0x1bc3de87bb0f7e 0x1b2c325407b834a 0x2a9477085111c02 0x31f43f287e310fe) (w 0x1bc07f84250852 0x14ec366818280ff 0xd479588191a5a 0x213c3f687ad10fe)) (q (w 0x33403f885b10ae 0x69403d80650252 0x23d4272804714c6 0x287c544859702de) (w 0x3fc000869914ee 0x2a1c0ac8a4512ce 0x280482b8a55002e 0x246c51a802b00de))) (q (q (w 0x6c2ec804505ee 0x15da015c1471282 0xe340f78dd30a3a 0x177c36d86df0e36) (w 0xf1c3ad8a5f07e6 0x43c4802b0d02 0x2504022801b0dea 0x415c52a8a01028e)) (q (w 0x246c4b380010062 0x61ac858d1402 0x2cc45528c9505b9 0x6e09487bd0f76) (w 0x1c1c5db89a70e51 0xc6460812e8057 0x279c19288c10575 0x1abc0468a6d1a22))))))) (q (q (q (q (q (q (w 0x15ec6198a8902c2 0x23d40738df70722 0x259c0b681751282 0x29145008001146a) (w 0xd65408159150e 0xd4022c5350001 0x40998ed8806b 0x16b44f340479402)) (q (w 0x178a032c0010b16 0x139a03dc2bf03aa 0x17d201bc6f3006e 0x205c5d8856701b6) (w 0x29b401b89e710ba 0x11c0328a89074a 0x56454380351bc6 0x346201aca010002))) (q (q (w 0x6404f8a630426 0x2acc3db403794ee 0xa032c55f16be 0x298c47a81cd0c02) (w 0x300c31f8175060a 0x2a4c1dc88d715be 0x28d43578a6d12ce 0x56452282bf0b0e)) (q (w 0x1fe03e86208007 0x532001c0010006 0xc4f388c10826 0xdc032894112ce) (w 0x161c357878b14da 0x291439080010e8a 0x2a0451a85a702b2 0x7c3388b8e8007)))) (q (q (q (w 0x4a00fc6a90d4e 0x13e420287630d26 0x3b1428480138dae 0x8ac25780a0806f) (w 0x28627b84f9080a 0x123401b89c30a12 0x39c0978159031e 0x309422e40378002)) (q (w 0x38c01b40af87be 0x2a42f588f5015e 0x2504073801f0512 0x16c2ab855d0abe) (w 0x116422585ab0812 0x2a9461788a510d6 0x29b421385f510a6 0x2a240008a77143e))) (q (q (w 0x133c2d384770006 0x5645228a81146a 0x2a946e7872a803f 0x1edc436886b1562) (w 0x88430081ca806f 0x12341c681e50432 0x250431082b1018a 0x291454080370abe)) (q (w 0x23431040a982b2 0x117424680b382c2 0x4bc65f80a90792 0x157c4a080e70aae) (w 0x29145408009006e 0x1fc4b3800102b2 0x28d4000801f12ce 0x280406d80031512))))) (q (q (q (q (w 0x1140008ad3006a 0x128c471852a8007 0x17d428a865904de 0x2a9456385cb10e6) (w 0x157c5af88bd118e 0x2a242c38a35143e 0x2302004c159148a 0x2abc47a89e700f2)) (q (w 0x7e5d888d502ea 0x12340f58f5f1441 0x5441398221197e 0x7c2fa8a6d0c0e) (w 0x4bc4b385890566 0x21ea00fca4501ce 0xe8447a818f02aa 0x155c21c8acb02ea))) (q (q (w 0x259c52282b3003e 0x1e6159825a803f 0x5d447a807d003d 0x3e244a080791512) (w 0x14d4000815912ce 0x456980030002 0x217a001c0351402 0x135a00fc8cb159a)) (q (w 0x109479a854703fe 0x157400f8e7f0cea 0x1c1c31d803708ee 0xd32054c4cf0b0e) (w 0x4c458f861d075e 0x11ac0ad801f04c6 0x1d8c04683e70e0a 0x126c346887b0ebe)))) (q (q (q (w 0x45a069c6f1057e 0x12346d1815b018e 0x3fc42fd868f050a 0xc9406982e500a2) (w 0x56a069c0e70de2 0x136c1f283eb1caa 0x34e07386f101a6 0x2d40ad83510aed)) (q (w 0x15440288ff11c3e 0x3bc2d182e50e32 0x270c37885b90142 0x45c5104051800e) (w 0x56c3ad80c70276 0x136c1f283eb08d6 0x1c02882a3055a 0x29dc50f80d31386))) (q (q (w 0xc944f38159148a 0x298c4b386f10b72 0x40738a81119a 0x11741ed8c248143) (w 0x34c09680a081a7 0x2504073817511ea 0x11dc2ab855d0abe 0x2a244b38589006e)) (q (w 0xafc4b68a6d0152 0x29dc50f832513ce 0x169c0ac8a450002 0x2865408a35099e) (w 0x29dc50f80a913cd 0x5645228a89146a 0x37e2e7880e8153 0x161c03289410152)))))) (q (q (q (q (q (w 0x29143908a890f16 0x2a0451a85a702b2 0x2ec2fa40a98142 0x2ee5228a35084e) (w 0x23d44f380e31181 0x4213817500f6 0x5645228a350b4e 0x2f4c3f18c5c81df)) (q (w 0xebc05b8cf91416 0xa1c58f844f039a 0x1234051826303e2 0x10241f680b50246) (w 0x3b1400f8cfd1b76 0x30543b187050e36 0x11a4239849b0d1a 0x133c23b8a77143e))) (q (q (w 0x2504073855d0aae 0x32fc00080370abe 0x16e40ba88f505ee 0x1bc42c488cd14c6) (w 0x2a040ac8a4512ce 0x155406386e6803f 0x28e45a822b0e32 0x142476282a30025)) (q (w 0x28c027841b091a 0x23d417b8cbf003e 0x233453185b902ea 0x3bc53680a90de2) (w 0x250400080e7025e 0x162401b85570abe 0x28d42d380a112ce 0x4e5408159148a)))) (q (q (q (w 0xf0c057848d0ad9 0x5d447a80130792 0x157c4a0800101ce 0x28d42c480370aae) (w 0x259c0ac8a451502 0x1882009c0a90142 0x4c4f388c101c6 0x250400080e7025e)) (q (w 0x162401b85570abe 0x29145408a350b4e 0x4e050896702b2 0x56c2ea84fd117d) (w 0x136c24681c30cd2 0x23d402882a3055a 0x233453185b902ea 0x2a0439082f7197e))) (q (q (w 0x1bc400080e712ce 0x7e2d381591386 0x279c46080070c41 0x3bc5368013003e) (w 0x155c05480a1025e 0xdc2af894101ce 0x2a0451a89670b12 0x1e0008159148a)) (q (w 0x2f4c41e81a312f1 0x142420481231932 0x1dc22780b709f2 0x287c0ba88f500e2) (w 0x29142c48a810002 0xaea009c05b02b2 0x113c013822d0256 0x279c04c83c71622))))) (q (q (q (q (w 0x2ec60a8a6d0026 0x39c003805b0202 0x155c2ae855f1282 0x259c2c48477006e) (w 0x28d426780a10152 0x28040008a77143e 0x29145408003006a 0xd3a003c55302b2)) (q (w 0x2b0c28a81cd0742 0x200c5568aa519f2 0x1643408a630086 0xafc4b68a6d0eea) (w 0x4e51a8159148a 0x279c4b385890b92 0x5645228001064a 0x17d42048db2803f))) (q (q (w 0x2445368509084e 0x58426086b709ee 0x21c2ba8a1906a6 0xadc09788c10226) (w 0x279c47a80e7012e 0x2468881751282 0x28d434c80011512 0x29144b38589003e)) (q (w 0xadc169402782b2 0x279c0ba88f5006f 0x28d4000842700f6 0x1463ba8159148a) (w 0x29b427f85b31dad 0x7c013877500a2 0x114447a402792ce 0x214c4f38c2f006e)))) (q (q (q (w 0x421385f500f6 0x1ee0ac8a45146a 0x21e2138f311c2d 0x213c20481410a11) (w 0x291453685f51556 0x372c0b04091946a 0xe3404683a10143 0x24437a82bb0626)) (q (w 0x230451084f905a2 0x23d4073807100ee 0x34440ba894113ce 0x454480090e0e) (w 0x564522858900b6 0x29b41b189e68013 0x243ba80510026 0x291434c89670b12))) (q (q (w 0x114013801f02b2 0x280401a8003000e 0x1e8028a448007 0x110c4e7400982b2) (w 0x4ba009c4cf0b56 0x5b44a080e700fe 0xc4b3800101ee 0x3f8200fc00115a6)) (q (w 0xc0008a01064a 0x143a013c159148a 0x1b1c32287a1103a 0x109c53a8e16806b) (w 0xa028c4d100da 0x3092003c159000e 0x23d40b6894101ce 0x41c7896702ea))))))))) (q (q (q (q (q (q (q (q (w 0x2a243578a6d0576 0x28d45408159148a 0x15ec76c407181ee 0xaec148407180e2) (w 0x279c038841906e2 0x28040008a87000e 0x1c6013800301ee 0x259c1d082510141)) (q (w 0x39c0a6838d092e 0x19453689410576 0x2a243c585870d5e 0x56452285a70002) (w 0x1963908a351502 0x1424588802d08a9 0x157c4a080e7025e 0x312437283c70aae))) (q (q (w 0x1cbc00c8034805b 0x2ac4552844f0e56 0x29b4436886b03e6 0x42c23b80130f6e) (w 0x29dc50f8589020e 0x259c51a8a81099e 0x19404c8b35005a 0x2914038800713ce)) (q (w 0x3dc500800102b2 0x2a1a003c0270006 0x21a009ca010a3e 0x90c14d402d89a2) (w 0x22f43f187290406 0x7340408f31014e 0xd602d830f1622 0x2b7c11e85c50a79)))) (q (q (q (w 0xd41d085a51522 0x2f4c3fe80190346 0x19e433d8c150fae 0x6638385870c12) (w 0x29b415d838d0165 0x259c083810b0032 0x157c4a080e7025e 0x287c2ab85590aba)) (q (w 0x2a2434c812114ee 0x280400489e70026 0x7c0138a35000e 0x2914000800301ee) (w 0xd2c3da401982b2 0x13bc4208897047a 0x29b4295867d0576 0x132418781cd1e62))) (q (q (w 0x9bc30f84c30742 0x2b1c4398a911b42 0x6439588bd118e 0x2a242c380130e0e) (w 0x28d407b8a77143e 0x279c34c8159148a 0xc01380070012 0x1b401640199402)) (q (w 0x344c47a858114da 0xdc36f81cd0eba 0x312459a86f3078e 0x244f380190eea) (w 0x5645228a35000e 0xc07b8a010002 0x15ba001c045003e 0x2a245008001064a))))) (q (q (q (q (w 0x3512003c159148a 0x58404f80331d8a 0xa0423982e48013 0x4bc1ab823b1b76) (w 0x1f415880c5011a 0x56c4b380198c42 0x53c4a080e702c2 0xd8450080010aae)) (q (w 0x7e00385a70006 0x7c31a909110d5 0x2a240ac8a451502 0x1f40a1401f946a) (w 0x17d447a81cd14da 0x259c0868175060a 0x235c4688c0316f6 0x2a1c1f683a11522))) (q (q (w 0xafc00f82b3008e 0xc1b08a010002 0x5645228a890b0e 0x1b7c778401f800e) (w 0x7a40738d450012 0x104c1f840098dea 0x53c4a080090f16 0x22c43586350aae)) (q (w 0x2a043578a6d002a 0x161c2d38a3506c2 0x2a1a004ca451512 0xc200aca010b5a) (w 0x39c47a807d0112 0x63c2d2896702ea 0xacc00a83751282 0x400f89e70012)))) (q (q (q (w 0x56400183611402 0x13340cb4009800e 0x3c3c049808d0102 0x560b082bb025e) (w 0xfb437283970439 0x24c01985a50a12 0x58400a88c11866 0x155c0a7894101ce)) (q (w 0xc1b08a010002 0x15344f38009000e 0x2a2454086af14da 0x5645228a87146a) (w 0x82c7c48378802b 0x2b1c4528ccb063e 0x5431a886b10e2 0x133c2c3800314ee))) (q (q (w 0x5645228a810012 0x259a00aca351512 0x37c4a0401f82ea 0x5439083750f16) (w 0x1c2d380031402 0xfb200ac54d13ce 0x9e15b808d0b4a 0x39c0b089670c42)) (q (w 0x2502018c557005b 0x540098375005a 0xd84003854d13ce 0xb60008a010006) (w 0x17f429e890914d9 0x98435e81c90b7a 0x21cc24187270c7a 0x234446a8ab116f6)))))) (q (q (q (q (q (w 0x1dc25f8a91119e 0x21ec05883a10b4a 0xadc01384dd07da 0x10e424d817511ea) (w 0x2504018802d12ce 0x4c383837506e6 0x15344f380150d32 0x2a242c380070012)) (q (w 0xd845008001143e 0x5645228a350006 0x28041c28a86800f 0x640b04009800e) (w 0x169c2ab80e702b6 0x2dfc182401392ce 0x298c1da86010b72 0x1bc439388430d72))) (q (q (w 0x29b43638423084a 0x17d406185110a2a 0x21ac6018ab1154a 0x4c3db887710da) (w 0x287c4f382bf021a 0x1c51a83611402 0x241ba894106ce 0x16240008ad30006)) (q (w 0x5645228a8112ce 0xf1c06286208027 0x456989670026 0xc00383611402) (w 0x1d8c131846a8027 0x1bc424d868d163e 0x4f412e8762802b 0x287c00a88b50e32)))) (q (q (q (w 0x227a00ac6f114ee 0x225c0e78f2904fa 0x22d424d87ef163e 0x58404680150aa2) (w 0x39c02780d302b6 0x155c2ac855d0e4a 0x1d141b08a77143e 0x29b42c4832513ce)) (q (w 0x109435c815c8033 0x22940618515039e 0x21ac4388aa504fa 0x23d400c80278f6e) (w 0x162408687a9003e 0x287c19289e712ce 0x1c3a28a010002 0xdd44a0837306ce))) (q (q (w 0x56452280030012 0x2a0451a8013099e 0x2c7c0e7827c8033 0x168c354849b113e) (w 0xfb400a82890aa2 0x56c0b080af011a 0x157439280e7009e 0x29dc50f85570ab2)) (q (w 0x13644b38a450b4e 0x5d447a802706c2 0x259c08687a914da 0x1d145008001143e) (w 0x25041b98367000e 0x2914001800906ea 0x28d400984cf02b2 0x5606d80191502))))) (q (q (q (q (w 0x140c70f81c50071 0x7dc619807709f6 0x12cc02a88c101b2 0xab438d80a5059e) (w 0x7c47a8cfd09e6 0x279c37983c7027e 0xd840098019002a 0x241ba8941000e)) (q (w 0x4e0008a010006 0x115c288866b01ad 0x21fc5d88f0b132e 0xbfc40888171662) (w 0x1641f98a630742 0x43403d8a6d09fe 0x279c15f8f8512ce 0x4c3ba8079012e))) (q (q (w 0x1c00483751282 0x4840ac8a45146a 0xc1b08a010002 0x40118605008a) (w 0xe153845c8003 0x1e54380171401 0x262c53786af1515 0x260068a471506)) (q (w 0x88c2e882a70cd1 0x251435789308027 0x200ac93f1272 0x2c1450240198a6e) (w 0x6600c8a30803f 0x6600c828d0491 0xffa011c16d08dd 0x19b425d8e0501ee)))) (q (q (q (w 0x186436f8e7b07ba 0x109c374800d0b6a 0x9e19383c70ee2 0x247a016c5371229) (w 0x14bc00040318a6e 0x243200cc0190067 0x3594015403591be 0xcec2d7402b8a8e)) (q (w 0xe442bd877d006f 0xe60068a6f13f2 0x1161c8857b0b5d 0x9343578bb915b2) (w 0x15ec3be85ae808f 0x11e0238a370722 0x11c5458aef0089 0x27d201cc0390676))) (q (q (w 0x9340068039003e 0x37dc4dd8bb88073 0x1f6c4fa40458a6e 0x400c8039008a) (w 0xe6000853302b2 0x18ac022c17312bd 0x11e000800d149a 0x318c4ee86af07f5)) (q (w 0x28e42e089d8809f 0x1c0a027c04f1452 0xc9c1e280558c26 0x2d046fb86d3009e) (w 0x341c8857b0efa 0x93400c8063028a 0x11c000803902b2 0x1abc6fb8030809f))))))) (q (q (q (q (q (q (w 0x13c124890b1652 0x93400c8537008e 0x8e2023c1590002 0x20cc2b98aa51686) (w 0x109c6318d5513a6 0x80402e858118c2 0x7c2678aef0af6 0x27c458289f91406)) (q (w 0x64006804713ea 0xe40ac8001049a 0xda00fc0010a66 0x15201bc77d0722) (w 0x318c4f28327077e 0x1df45a086d3006e 0x3bb4541843b0af6 0x7c5358b0d13fe))) (q (q (w 0x41268019001a 0x14cc516401f82b2 0x429b838a806f 0x7e000852f003e) (w 0x3244246820f07dd 0x39ec3af86df1976 0x56416d4039878e 0x13e0228a4c808f)) (q (w 0x1660008055801a 0x28a202ec6af1871 0x11c02c805d1b0a 0x123202cc0010a66) (w 0x23740ab809d0792 0x16240c285811492 0x640ac89510676 0x17602385890002)))) (q (q (q (w 0x30bc452836b00ad 0x41428a88531762 0x1dc42e74057884e 0x6144a7896b11ba) (w 0x15402e805702e6 0x6400f804700b2 0x2f7461c80010676 0x205a02bc0010a66)) (q (w 0x35343d082ff058e 0x102c233816502c6 0x16542c880ff081e 0x594411405d857e) (w 0x6bc02e8d4310fa 0x28342c0803913ba 0x256c07f863f149e 0x3340074039884e))) (q (q (w 0x60c6da8f2d09e2 0x21fc30e801d0c96 0xafc60187c30f5a 0x27740ec8857109e) (w 0x9c755885b1c0a 0x16d407f84270072 0x14cc525895b1452 0xcec37483a70e06)) (q (w 0x293c4fa8a5902fe 0x16402a8057141a 0x400f8019008e 0x352458c802e801f) (w 0xf2c841800e803b 0xbe0068044801f 0x40c5e940398002 0x1c9c36488450962))))) (q (q (q (q (w 0x16a417087f30d72 0x7d2023c9530b06 0x11c6ce87b70aba 0x21c4698836b10be) (w 0x2ac455285c71152 0x20cc5f58c2f0f5a 0x303c0e8883d106a 0x109c267806f02e6)) (q (w 0x35ec00f80391872 0xe60008533001e 0x336452c83c702ad 0x28a463189dd064e) (w 0x11e2c0800d149a 0x166426586451e71 0x23442d0849d0056 0x5c401488c31146))) (q (q (w 0x27d41b682951c42 0x293c5068145008e 0xae514800d149a 0x1fb455285491789) (w 0xa5c6aa883d1066 0xf1c2e788ef09a6 0x2774213832702fe 0x29640068a4d18c6)) (q (w 0x1eb455281f4808f 0x20f441986710c8a 0x109c6aa81dd1e72 0x388414a80291146) (w 0x2ff41ec8eca80ab 0x1fb4617888f0412 0x18f434d885710a6 0x1c242778db9151a)))) (q (q (q (w 0x2a3202bc29500de 0x16fc36388911762 0x132c02b8f130e56 0x292c4618055098a) (w 0xdb414a8e210052 0xac255804713ea 0x28340a28a29084e 0x14cc0068a4d149e)) (q (w 0x640ac80391476 0xf2c0078001003e 0xd45ba8248801f 0x3c000853702b2) (w 0x21fc5588d568053 0x5d44278d8d0532 0x14541e081d90ffe 0x102c08684e90fde))) (q (q (w 0x7406e8903081e 0x18fc013863711f2 0x24141d3830b0b6a 0x133c2138915120e) (w 0x244c357891f0dd2 0xa45748b77001a 0x7c0ac8249006a 0x7e00780010a6e)) (q (w 0xcfa013c2bf0419 0x9c48182ab0b9e 0x23e4482800d1226 0x1abc48f89050ee2) (w 0x2ba45bb800d1226 0xd400c80010a6e 0x7c0ac800f0492 0x3e000800f1dda)))))) (q (q (q (q (q (w 0xfa200cc1951e01 0x7e15f896d0a6e 0x3e000852f001d 0x112a014c6e9074d) (w 0x564126402b8e1e 0x5f45a089388073 0x29bc4fc86d30ef2 0x400684bd149a)) (q (w 0x41400d4047801e 0x1eb419b80828037 0x14a45ec8857039a 0x237415a895b0b0e) (w 0x201c00d805b00d6 0x109c000800f0b3e 0x24a200dc039008e 0x1b4c5a0805582fa))) (q (q (w 0x27a44ee89d30882 0x6e00d800f0002 0x15e377832b0e05 0x16646d81851269) (w 0x1764fa818511c9 0x18a43698b4112d1 0x4007805900ba 0xe4213880701a2)) (q (w 0x17619d83f680b3 0x25a449089510722 0x44038059056a 0x34401c8427001e) (w 0x24a457b844080b3 0x34402c89e913a6 0x3c2cf80570036 0x280a00dc0470002)))) (q (q (q (w 0x172023c7790f0a 0x11c00d83610566 0x91200dc001001e 0x76442b8abd02fa) (w 0x41402c8bd90a2a 0x274c2c38427057e 0x6c4fa89f913f6 0x11c02b8039001a)) (q (w 0x6e000800f0b3e 0x3c19d815f0e81 0x6c023cb990002 0x172c2ee8cf88037) (w 0x2b7202cc587154a 0x429780010036 0x34060895e8037 0xe400786990002))) (q (q (w 0x23c41d083f480bb 0x1a445e8a7a80c7 0x256c082872100b2 0x109c403847500c6) (w 0x15c1fc803900ba 0xcec00782b30b3e 0x3f9c4ee405d8002 0x3c2cf805700ba)) (q (w 0x235401f405d8002 0x2ec43dd88031806 0x14a402c8857109e 0x161c2138daf020a) (w 0x27d44fc89fb13a6 0xe4383800d00ba 0x3c2cf805707f2 0x6c0008add0002))))) (q (q (q (q (w 0x1e145cc401b808e 0x14bc00780010036 0x61c526401b8002 0xcc841801a807f) (w 0x257c631894e8037 0x4006803902e6 0x318c82640338036 0x1662978a4c808f)) (q (w 0x11c000800d0066 0x6c01c80010066 0xce00680588037 0x6e000801b15b9) (w 0x40be84ad1241 0x25440b9801b001e 0x12b4146403982e6 0xe400d800f0a5e))) (q (q (w 0x401c8d630002 0x5c482180008037 0xfd200dc01b030e 0x379201cc7030bae) (w 0x15c481404795b6 0x1e1463040578a6e 0x11bc213880700ae 0x6c01a862b0062)) (q (w 0x4007859f02b2 0x400d86b480af 0x173202bc05700bb 0xd840218803154a) (w 0xaf416782af07de 0x184491830b0c32 0x240c3c286ef0556 0x18ac213800f120a)))) (q (q (q (w 0x56400d80350002 0x18ac01385870a6e 0x56400d80350002 0x6c000803108de) (w 0x57a013c05d00ae 0x14dc00d8e8d15fe 0x10e000800f004e 0xd4000801f0c55)) (q (w 0xe200fc01b02b2 0x7c48182ab00c2 0x1ba4007876d120a 0x9c29b801b0002) (w 0x2ba402e80430002 0x400d80e90036 0x241449189028003 0x6e0f08310801f))) (q (q (w 0x1bdc08c82d118ad 0x9e2ae873a803f 0x47c0bb85371401 0x34c0d940358002) (w 0xc6201cc5710bce 0x415081e300e6 0x15e2918a868087 0x148c1bf8f7b080d)) (q (w 0xd407c891a80bb 0x15e291805700ba 0x14fa02ec3bb1401 0x2a1c2a9805d002e) (w 0x87a00bc057006a 0x300202dc1cd00b6 0x18e00085e10042 0x2464032c6af15d1)))))))) (q (q (q (w 0x92448f806300d3 0x842f0852f1676 0x1ae000800d1226 0x2da402f901b1209) (w 0x183c29780470492 0x344898ae70ef2 0x244a035c00100d6 0x1ac034406d80ca)) (q (w 0xd4126800d1226 0x271c00b852f0492 0x2ddc579406980ae 0x14bc01a824900d2) (w 0x59a034c001002e 0x4540d6831d04f6 0x6e437782c90756 0x1ae00085e10042))) (q (q (w 0x52037c0e51451 0x1ce3a2807182fa 0x14344fa897708fd 0x1cc5298a4d13ba) (w 0x1004299806b00de 0x6e401085e100c6 0x934034800d006a 0x271c00b852f00ae)) (w 0x638002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,1148524020670799912),(2,1062976521021718568),(3,136354542354496),(4,76776087826070365180756065),(5,14631420108),(6,2040039),(7,75264524633062075976302616),(8,15369773261),(9,343044507402265591544284910129212891922472),(10,628946083992553136999522557980),(11,2031740),(12,9187591064266000228407),(13,74355948497810652570968104),(14,34156139364759488244080713),(15,7932969247590541787283),(16,136901613223976),(17,136895707455512),(19,123315045764145496264917058),(20,1148554809546645544),(21,24181209932193064376500232),(22,16710983704),(23,136896043556889),(24,139654687866904),(25,16710942816),(26,153),(27,136904633532488),(28,348491517737756931963693797608309061222545),(30,38388006967746293205286972),(31,1035951066443161625),(32,106115556941876),(33,8892362064059671044136),(34,126450683093017),(35,77380587629366378151846072),(38,869295894159401012),(39,126458870415385),(40,255044968012293730547548889105),(41,8117450199125244149812),(42,819740900598399001),(43,1761404),(44,136904633532512),(45,8560118002695306272777),(46,2031808),(47,136902151184436),(48,869299743725125656),(49,125902605221928),(50,4685981958111478079512),(52,15368945688),(54,69518843010058866842591256),(56,628946083992553136999522557977),(57,594280739471010633980314312729),(58,61150653938432733937399144193888419856),(66,8449478081654073696308),(71,2031831),(74,100615582834820),(85,15385147569556372815908),(86,574473698252265853157117050920),(92,136901411913752),(94,12886179937),(95,139104932306996),(100,74356022284786945529905204),(103,38387195238940657437827097),(106,1843224),(110,4612172460519565484112),(112,10000425012),(114,900805693891215385),(116,16710893592),(117,10268876852),(118,8117414167029220417588),(120,10537312308),(121,10000310324),(122,72544035688027798838632521),(125,136902620020760),(142,4169459612149284053069),(143,12953264180),(164,14020088513049064087579),(165,846777896961876020),(175,1148554810351878184),(180,38388006967746293205229647),(189,136352864862305),(196,123155504037953),(202,1035897740129394743),(204,123615026459538941398024208),(205,574460400068223070638363279400),(207,3732404118460760474107254697328692),(211,13134536697924534214661),(216,95118829191208),(217,77380661375804778315612350),(219,90718635196456),(220,125905154768936),(222,125905692565556),(223,108505261770026216487231561),(224,125905155432500),(227,1026915284114505769),(233,12013690932),(241,96218475716648),(243,100616522227752),(244,127005875298344),(252,574473698252265859756737200168),(254,38388006967746293205286953),(264,140754468184116),(267,136349911621657),(268,6789194543930004275240),(269,8560118009300832780328),(271,8560118003803140194344),(272,8560118009300832550952),(273,8560118009300698333224),(275,472950223541218124266982146088),(281,9445602264933326889000),(282,15503982688),(285,12483674284),(287,77380661402826375006118054),(291,1657386790648389669),(292,15033171992),(293,16107380848),(294,1753174),(300,42540407629094653199503658337270300711),(303,828760198978109492),(306,846777896961998900),(315,1135039063399112893),(316,1130506872912248884),(319,136901614297140),(321,106115557187636),(329,9445881489759491203124),(334,106114751782952),(335,97318524297256),(336,132503030849576),(338,5192928283521803565767378060378284),(340,846774597487591476),(344,106114751537192),(345,132504104607784),(356,12282388532),(357,12550823988),(358,846777896022474804),(362,819690320177823768),(363,1026875694917255192),(369,106115287646248),(371,101717106917416),(372,101717107744820),(373,1031425481684066356),(374,103916399468596),(376,846777897297674292),(377,1121499673590530100),(378,103915527053364),(381,123155772538945),(385,180757986115227590320183255062),(387,1148524020133707828),(388,9445818456959444811921),(390,1080944184649654312),(395,828760199582089268),(397,9335137989766461972532),(400,1022418281489924148),(406,633901773785977887723682725940),(408,7932969247040047595572),(409,869298094457782324),(410,68916889231292180689297460),(412,9445854497301805334568),(416,40878284318200609682753413087356444745),(417,828760199649271860),(420,136347965448279),(426,9187347846801478811700),(430,16912449560),(436,556765430383695264656238594625199506169885),(439,8117436673482283974708),(445,9445854497302006734900),(448,1121532109518962740),(449,1121496923536334900),(451,1148554809747972148),(452,1112492474402897972),(457,15033639008),(458,1121502421094473780),(459,8523265057949247488175),(461,10469777433),(462,77078282130749906077515828),(463,76775866172376164510892084),(465,67706967008232606685118516),(468,1835073),(477,65),(487,1085491218207924276),(488,1044961019980455988),(491,16644833345),(496,9798992004),(497,9335174025162362724404),(500,83568722632727),(508,1491011),(512,139100570230836),(523,1148557009911996468),(528,1026906483659120665),(535,4685936919365754150934),(538,262469585527588075255755751428),(542,38388006967746293205270601),(546,1157562001888428096),(557,103366442246196),(560,1148524020133584948),(562,72544109497576520995094580),(563,15053020595190753755202),(566,106115557081140),(567,16710352920),(568,1139543209829400628),(573,9187586566722411831348),(575,8560320677882342178868),(577,114860939934234693262360653),(579,1085494519158644788),(585,864776900563443776),(586,9335174032859749425204),(588,1153054008711503924),(595,123625283051928447866822660),(596,140200551833772),(597,4685981958111276752969),(603,70126147029240944149037108),(611,8276163990502839726534314276036674),(623,9408924967160811806772),(628,255046177048793809618980880415),(634,8560320698773867495464),(640,4686022490508392587311),(651,2924887),(658,16643702808),(660,103367843486942513972305945),(668,9408852909568586023105),(677,1646784),(681,2031817),(690,1646664),(691,201),(692,136347965382711),(693,77380661294714143680905388),(702,105563317608512),(703,124826276857168573766492182),(709,16644038711),(719,136905372803112),(733,15436906723),(736,314470925933356879279032705049),(738,948300458099523999769880616984),(752,136904835899432),(754,1022615853110874661485617422374),(756,14020097521898996146268),(758,132506789388328),(767,16107970672),(768,128108608659496),(772,38388006954235494054682697),(777,8855486620552901754921),(779,136904633532440),(780,40877614983828106289944744062851145801),(786,1116972981668618280),(788,1121531563320287272),(789,16710942744),(792,9334921797192131969076),(795,309519165702432890982991708228),(805,13134644785966536564809),(808,106115288719412),(835,136349912006681),(855,4685981958111478079561),(872,1927607717301207090),(886,38388006895679900658098201),(892,8523251547150365376647),(928,2080894),(935,16644571233),(959,15101247574),(968,628943060570866151695617171481),(976,1842008532686258180),(978,1126035161940942995),(983,1135012667535925273),(984,108203546837467422681391177),(1011,136349643186207),(1015,14499618272979467206722),(1042,12101519029247312207942),(1052,8377269068686499480202566817071126),(1055,126035128804232467466305562),(1059,1878068121400131634),(1064,1044961022799282309),(1066,31133049917346786107006998),(1069,12617996332615759814681),(1075,12618036865013211799574),(1079,123151745294361),(1087,3416421),(1095,3481959),(1155,548888),(1156,12618144960200965808201),(1169,1121528813735911607),(1208,1035913683048079385),(1211,139101174472756),(1242,131948912320537),(1245,138548666663009),(1251,2064508),(1278,136901411913753),(1312,1035913686403563617),(1332,2576175535807150023190463012913176),(1338,124825391327875845084078121),(1342,14647106643980540108804),(1352,1720444885033271358),(1356,1080949679992872985),(1368,3416445),(1372,14093884498193834369086),(1379,3383679),(1388,1157562001754161216),(1390,2039880),(1394,136899398795288),(1396,589848),(1397,900805697582407752),(1406,38388006967749042118574128),(1410,594280739471172763566899650624),(1412,14093884498192558989367),(1414,16107044936),(1424,106115154288692),(1431,9076843046387410083975),(1437,1148557009912398008),(1441,3383655),(1460,1121498015665127448),(1469,3449175),(1495,1144000075715584025),(1496,3514711),(1509,3800421130838347137049),(1517,136901412061238),(1518,105559626350617),(1525,3514697),(1531,633901471333153050184327233708),(1538,14093884496544566927454),(1546,14610298737421724516418),(1550,117657945956485),(1553,108202661339699891323461673),(1559,3481929),(1568,864776896872185881),(1569,105563586043929),(1581,16710893640),(1584,136902083084312),(1585,3800421132487614603289),(1591,74960779977655086718722073),(1593,1135039063399170237),(1606,15385147566807594008612),(1609,1878091761571389541),(1611,8855401035659521876039),(1634,1612349146651205670),(1635,9076626847213796245567),(1644,1008876141962584151),(1653,14093884498192089202719),(1675,85768416755737),(1676,14020097521898996146236),(1682,16643792921),(1688,12618036865012607426579),(1690,1008876141962518583),(1711,124826276812127629019258942),(1717,12101519016052702519301),(1725,6510264345),(1794,33249260510085932839911446),(1797,38387896287284599861264464),(1805,1603340847884836900),(1875,1855536379099578448),(1877,31133566520765789206003734),(1897,13134590742770001485897),(1900,16644276321),(1904,1540281106178498585),(1907,16710811672),(1908,704536),(1910,136905304703000),(1914,616566985904869154411413684248),(1929,262472305979671133941301526556),(1937,12618144951404268347417),(1981,136352327540761),(1996,1116984526607818884),(2000,1855542427017584676),(2006,1148554259522642124),(2008,108203546837467422882717769),(2010,2150158273491163044391430960373764),(2014,1112516666678870180),(2035,100062068129817),(2042,9187527987482803634230),(2048,9335174030108284944436),(2061,314467903397401870129397424169),(2068,16643530777),(2069,17047494782),(2070,136902620217416),(2086,136901412257846),(2103,16644571161),(2111,16644276249),(2122,136904230830152)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743073 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x84402f82fb2001 0x14bc3bc860f008e 0x170458640478002 0x12542008c4280d7) (w 0x1ac5ed86ef04fe 0x1004038406f8002 0x1bc7fa861504fe 0x1d1400685bd00d6)) (q (w 0x425400680370002 0x12ac4da40378a5e 0x3d400680450b0e 0xd40318047006e) (w 0x15c1268069001a 0xde4e380170a5e 0x28e43b2821101c9 0x11e62d80010a66))) (q (q (w 0x17842008b3b175d 0x18e0008c630042 0x1d9420b821100a9 0x11c031817312d6) (w 0x9344e38069006e 0x156000801700ae 0x318c031c0210671 0x1ba43b2841713ba)) (q (w 0x11c297805514b2 0x9344e38069006e 0xde000801700ae 0x13a023c00100c5) (w 0x342978069006e 0x2c144fa4017802e 0x1413b85d2806f 0x6e400b87210c02)))) (q (q (q (w 0x1d3c1c9404f8002 0x156000811f0a62 0x15e000811f12a1 0x18e00081c110a1) (w 0xe2034c149107d 0x1ddc14980f10082 0x15448d40398002 0x74c070825e80ab)) (q (w 0x4171804c80df 0xf5c5008ed9009b 0x148400081b914aa 0x40374071948a) (w 0x88c7cc821a80df 0x1bc2f682b307a2 0x1de00081b905c6 0x4a03cd02900a9))) (q (q (w 0x11942488389165e 0x1804002804f09ea 0x1bc00b87210b72 0x1600081b905c6) (w 0x73415886250431 0x109c0bc8bcb11ea 0x1bc4a0800514da 0x2804171804d00ee)) (q (w 0x154c51a807100f2 0x1600080550372 0x5ea009c08f1489 0x13e2a980550242) (w 0x1b042a886830015 0x26c15b84e50612 0x1e24020836f02c2 0x17f403180791402))))) (q (q (q (q (w 0x318c53685b9090e 0x28d400280550026 0x295400885710aa6 0x2e00080f1009e) (w 0xe8414b81cd0605 0x6cc47a84eb047e 0x3eb43bb80390a72 0x28042c58a890de2)) (q (w 0x440058a812052 0x4140278a550ae2 0x1540098c6314da 0x41fc2a98a35000a) (w 0x1ddc149400580aa 0x12c1f0400b8002 0x46111821b07a2 0x7c175811b07c1))) (q (q (w 0x24ac32880850662 0x4e00082c91266 0x1bc2f682b30021 0xf3a008c0010372) (w 0x2c8483f401f8002 0x144f383bb1402 0x3b9c002c00100aa 0x12e29180048073)) (q (w 0xc8420d8c730ba1 0x400b8721096e 0x12e025824c80c7 0xa0c236829d0335) (w 0x9e416582a480e3 0xe5402081bd06aa 0x143b8805f01e2 0x10c03140778002)))) (q (q (q (w 0xbec0c480f105ea 0x6e403783e10a6e 0x1401085e107a2 0xa840cd40438002) (w 0x1e600082f505da 0x6e423f852f0085 0x400280210bc2 0x1ee63181948087)) (q (w 0x2ba4489901b0491 0x1fe213885480fb 0x14dc574891307d2 0x10c002800d0096) (w 0x318c0c38c5a8103 0x1402580430102 0x14006852f007e 0x2e4002403f8102))) (q (q (w 0xfc4fe4043807e 0x241201fc043000a 0x1429b80210022 0x9422440438002) (w 0x20cc3f18067040a 0x2424034884e804b 0x13240c5846709de 0x1e843e780270b56)) (q (w 0x22f4435802514fa 0x18240288a750cf2 0x75421387070b0e 0x960868109021e) (w 0x94018838718c1 0x183c07d804300fe 0x12c1fc80170ace 0x1401f862b005a)))))) (q (q (q (q (q (w 0x1abc01840258002 0x14cc482890b0052 0x9e002862b0a6e 0x2ba403f810d08dd) (w 0x18ac0128eed004e 0x9601f80050096 0xf8423f80791881 0x84008806f07a2)) (q (w 0x183c012803f0372 0x11ea008c001000a 0x2b7463189f90032 0x14006860f0022) (w 0x40258025007e 0x27c41ca80e48023 0x14cc0dc8025007e 0x2a1200cc001000a))) (q (q (w 0xaa013c9ff0052 0x9c2678bcb00b6 0x3400c842700e6 0x12c0128105007e) (w 0x18c07880cb0a66 0x1784010801108fe 0x6600080050372 0x11c00c80730889)) (q (w 0x18c07885071f7a 0x842f0853308fe 0xfc002800d0372 0x4008804b004a) (w 0x9e29980048033 0x1e44374807715d5 0x318c035802713e2 0x48401f8005001a)))) (q (q (q (w 0x64008804b004a 0x460028025005e 0x27d200cc0e90009 0xf4429783e100e2) (w 0x842f0806f08fe 0x9600080050372 0x1463180272059 0x44012804b0032)) (q (w 0x340088059007e 0x3f9c16a4011800a 0x4134000803f0022 0x3a008c0050022) (w 0xbdc49183bb17ba 0x3e00280110a6e 0x27cc590817d0025 0x4401c83bb0a46))) (q (q (w 0x392009c001000a 0x9c07d89f11642 0x3a9a00cc001000a 0x157c0e685e50b02) (w 0x23dc18887710ad6 0x2c8403080850062 0x3bb448286af099e 0xb2437780170c56)) (q (w 0x64002853704fe 0x2c841cd40178002 0x4c1dd801717ba 0x3e0008011001e) (w 0x27d4009c86f0491 0x660e68cc6802f 0x256c590816b1269 0xeec074852f13ea))))) (q (q (q (q (w 0x40028011001e 0x3e000825e800b 0x17a008c00104c9 0x432840258002) (w 0xa600082a8804f 0x3c2015c0010599 0x4070402f8002 0xe600080f28063)) (q (w 0xb2201fc00103a5 0x416540438002 0x12e0008976808f 0xbca028c00105e1) (w 0x45b440598002 0x17e000846c80b7 0x1262031c001060d 0x418b40678002))) (q (q (w 0x1ae000832c80d3 0xcca037c0010739 0x419a40718002 0x1e600084de80ef) (w 0x52a03fc0010685 0x41bd40818002 0x21600083808107 0x4002043c0010705)) (q (w 0x41c340898002 0x236000839e8117 0xf8a047c0010745 0x405f40918002) (w 0x25e000845a8127 0x32204cc00108c1 0x40cf409b8002 0x27e0008470813b)))) (q (q (q (w 0xc6a050c0010729 0x459040a38002 0x29e0008400814b 0xba2054c00101d5) (w 0x413f40af8002 0x2ce00084948163 0xa4a020c0010081 0x401040b58002)) (q (w 0x2de000811e8043 0x18c205cc00105c5 0x40db40bb8002 0x30600082e6817f) (w 0x14a061c0010361 0x416b40538002 0x31e00082d4818b 0x2912000c00101d9))) (q (q (w 0x10400840c998de 0x8cc00183f68023 0x162001c7770082 0x149202cc361033a) (w 0xf82065ca551ef6 0xf82040c0970102 0x3a018c0310072 0xaa066c039017e)) (q (w 0x30c0fc40d1817e 0xf8401c80d081a7 0x4601780108073 0x1f9a01cc0970071) (w 0x32c52a8967016e 0xc204bc24d0a46 0x29a2065c31503ce 0x14dc17d40d18742))))))) (q (q (q (q (q (q (w 0x3bb401080a70112 0x29ba06bc05d06ba 0x310a067ca03019e 0x35c06780d9814e) (w 0x174010800d012e 0x167c29b8ef4819f 0x1eba06bceed0042 0x33c06b802101b2)) (q (w 0x171448940cf80ba 0x161c58485371222 0x3184002800d012e 0x1b4206bc0cf00ba) (w 0x35ac54882f9086a 0x21fc61788d50c96 0x76c42788531762 0x109c755842f0a52))) (q (q (w 0x27e42da853313e2 0x41437689f713f6 0x3404b858701ae 0xfe4067870700ba) (w 0x186206bc00505ee 0x34602186ef01a2 0x2444489890315ca 0x14010800d0b0e)) (q (w 0x36e0c380d98a6e 0x35ac28a89091f69 0x20cc4358b7b0906 0x2a446af88d1117a) (w 0x186430483a10cf2 0x1bbc29989f1084e 0x27ec4e989f90086 0x36406d89f713da)))) (q (q (q (w 0x8400680970b0e 0x33c02e80050e0e 0x15a404b40cf81ae 0x36603481c681af) (w 0x2340348c1d038d 0x27fc0448a0281b7 0x1f2044c05d0776 0x1f600680970a6e)) (q (w 0x244c48180d11215 0x1f402d85371222 0x33c04b85870a96 0x14044805d001a) (w 0xbc06d808680b7 0x16e0c3805a80fb 0x69c48484a708cd 0x21f47558bb1104a))) (q (q (w 0x29d40ea88911066 0x109c2da85871846 0x1bbc058807c810f 0x5f44e9892b0086) (w 0x241429989f118c6 0x1d1402d89f90a6e 0x3406780970a16 0x246a02dc00500ba)) (q (w 0x29410b407d816e 0x22606b807d13ce 0x9404f40cf80b6 0x2fdc11480d2813f) (w 0x19e404382b30b3e 0x27c1ae86090cda 0x241c012800d05ee 0xf54062862b005a))))) (q (q (q (q (w 0x1862016c0050f0a 0x31c02186ef00c2 0x18ac77680c5005a 0x9405b83d50b0e) (w 0x212016c00515ba 0x167c02580910a0a 0x141405d40618c52 0x1b644dd80250122)) (q (w 0x21605b86290b3e 0x214541809300e5 0xb456e843b001a 0xb456e800d00f6) (w 0x21612c8e0480e7 0x16c0678073012d 0x21e002842080e7 0x109c2da80851d55))) (q (q (w 0x21c4b88085800a 0xacc2cf86d90022 0x342c387850c52 0x10d2043c721004a) (w 0x30bc423864b1ad6 0x213c42982bd10fe 0x14a421781db0022 0x325c2da8eab127e)) (q (w 0x29cc5308a6b02fa 0x41421d85870a16 0x1438382f707f2 0x24403d80868123) (w 0x41456e8025001a 0x16c0678073005a 0x19c7f34073812e 0x2a6203dc02d0f0a)))) (q (q (q (w 0xb403d89e5014a 0x25c02d80cf00e6 0xb40328096805b 0x16e02e800d0c2e) (w 0x16c0c38533006d 0x340168699012e 0x1abc515403780ba 0x140068a5b0a66)) (q (w 0x3429b806c80b7 0x196299861280bb 0x85a036c29f0441 0x2dc48d8a87014e) (w 0x22039c0370172 0x2634c850b0e8a 0x14cc4ab816d0029 0x1d1435780090126))) (q (q (w 0x290203dc00d0d32 0x2dc03d8a6f0126 0xb404b8073001a 0x22401b4073806e) (w 0x1ac03280b280f7 0x94004804b0efa 0x25c039807b001a 0x1401b802d0d32)) (q (w 0x131c12081988013 0x382c57e88bd09aa 0x24e401e85010afe 0xfe438385871276) (w 0x3e82039c63f05ee 0x2840ce80450afe 0x16c31f817d00e6 0xf5402e8105001a)))))) (q (q (q (q (q (w 0x16c2e0819480b7 0x2f6a02dc05d001a 0x3405289e10d5e 0x1cc299801480e7) (w 0x3434c874502fa 0x2403d805b00ba 0x2601b802d012e 0x141405140138026)) (q (w 0x18463189dd011e 0x294c00989f515ba 0x345268a570492 0x56004809714aa) (w 0x119c6b58d310f41 0x6fc01d8beb1762 0xe42c9858f1122 0x184c25587b1084e))) (q (q (w 0x1ac04185331452 0x27d456c804b004a 0x5434c866f0026 0x29540068a4d0b6a) (w 0x25c1248a4b14ae 0x140048a4f141a 0x2469a80968027 0x10c065808c802b)) (q (w 0x5e0048016805b 0x21201bc00914a9 0x318c159859f19b2 0x4c3908249020a) (w 0x25c5298785004a 0x24525800d149a 0x1400b803715ba 0x9403389dc804b)))) (q (q (q (w 0x294c00b80370f0a 0x6455c40178012 0x4c5a18ac7198a 0x292c0068a4d0cde) (w 0x1bbc0588043002e 0x2452a801513ba 0x16470d4019800a 0x6445e887d1a32)) (q (w 0x34526801513ba 0x4c00b863f14aa 0x2600280091496 0x148c50040138a5e) (w 0x1dfc2908008802b 0x14c400440178012 0x279a012c91b0033 0x14b400440378b16))) (q (q (w 0xee02b88f88073 0x12e47b80b71255 0x40148257038d 0x14b40b080770dca) (w 0x142b8802f0082 0x1406c800e8003 0x2400f906e801f 0x242978037004a)) (q (w 0x9603e8a00803f 0x24297801f1501 0xa60098036803f 0x1e00483bb000d) (w 0xd844678c9300a1 0x1c1c014803d180a 0x298c00f80070c7e 0xda468c4037800a))))) (q (q (q (q (w 0x227c46984671e26 0x223c08e858f1562 0x10f401b888b1686 0x19bc0b485b51f62) (w 0x29dc00b80090b4e 0x1c31f8707143e 0xde002801f14c6 0x53c2128ed31e25)) (q (w 0x17a442d8f231dc2 0x21fc5588b7b1a32 0x33ac2cb88cf11a2 0x2541d089671236) (w 0x1bd40f4802d0622 0xe451a803714da 0x242d38745019a 0x287c53b8043002e))) (q (q (w 0x30400f800714c6 0x7f2004c0050052 0x298c00380170692 0x26002801f0012) (w 0x233c646814f0155 0x67437c83a119d6 0x250402f80710102 0x280401380a5072e)) (q (w 0x298c31f804302e2 0xa400c891b003e 0x245368017000e 0x1e0098967000a) (w 0x261f0806f0f49 0x30402183cd0035 0xc400440138de6 0x89c02840098de6)))) (q (q (q (w 0xc4402484a90186 0x1fc00481e7062a 0x1bcc0608043019a 0x78c03640098026) (w 0x30c05f823b07c2 0x8ea009c047007e 0x87c11181e3049e 0x11c009802b015a)) (q (w 0x4e010800d013a 0x2a2200bc0070e81 0x30c1524019800e 0x44020804d0dbe) (w 0xc343401b8172 0x280452a80b90016 0x641dd804f004a 0x124a005c5330007))) (q (q (w 0x845018537014e 0xa00cc3bb0006 0x14dc001401f8a46 0x219c28b8e1a8053) (w 0x142402984ed033a 0x8400689f913ee 0xae00283bb0006 0x227c70d824700e9)) (q (w 0x4c37e883910fa 0xfc0c288e5061a 0xac2ab809d0dbe 0x1ffc53e8029120a) (w 0x102c20787ef182a 0x7406e86370812 0xbc00f89f3084e 0x16d437489fb13da)))))))) (q (q (q (q (q (w 0x27c4267800d13f2 0x2c00c89f70c7e 0x57c4ff89f513a6 0xeec0018021140a) (w 0x124a005c005000e 0xeec4fa800b0052 0x281400685bb0012 0x1400383bb0006)) (q (w 0x6a004c0030a5e 0x1ba40108011008e 0x2e00180090ee2 0x2c02580230005) (w 0x2c68b40118776 0x4600b801102fa 0x840bc80b511dd 0x243c00180170ee2))) (q (q (w 0x4449a8009016e 0xc29780170016 0x3c60e809a8007 0x2c402186e9005e) (w 0x2b7451a40098006 0x13a401d400b8aca 0x18ac48781d51dce 0x31c06280250a6e)) (q (w 0x1400183a90016 0x3463180448023 0x35ec6928fe70006 0x148c631824c8027) (w 0x277452a8235149a 0xc00580110026 0xf1c1a080788023 0x18ac6308ee70027)))) (q (q (q (w 0x2c06280250162 0x4437980430752 0x1e200cc005002e 0x5600a80630a32) (w 0x294004401b8a7e 0x3074018800e8013 0x48405e80630132 0x7600180430162)) (q (w 0x292c4fa80130065 0x6c0588009003a 0x640908015049a 0xea400880430de6) (w 0x14005843b002e 0xc6318d7a8013 0x2412589188023 0x29ac0068a808027))) (q (q (w 0x2c0098011002b 0x52008c00914a6 0x1a42c484a90c32 0x3ba405480af12ca) (w 0x1bcc0218a611232 0x140038a8513ca 0x245298011136a 0x4606a80098016)) (q (w 0x1e00480072055 0x14bc4f380c914d9 0x41fa009c0030876 0x34000ca010002) (w 0x2c00185210026 0x2e1dd80110012 0xc42ce8c1d001d 0x9c031809900f2))))) (q (q (w 0x10c090852f1402 0xeec00580070006 0x242ff80090022 0x260278a54800f) (w 0x15400483bb0001 0xd42be40018006 0x2004c3bb13ea 0x22a004c0090a5e)) (q (w 0x34003869900ca 0xc00280010012 0x2e 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h44 h52 h58 h59 h64 h79 h106 h108 h122 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743073 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3551,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1011 u28 28) u52 52),(R Z4076 u60 60),(R (R Z1011 u28 28) u52 52),(R (R Z1011 u28 28) u52 52)⟩,(R u101 (R u65 Z1692 65) 101),Z2677⟩,⟨⟨Z190,Z3778,Z190,Z190⟩,⟨(R u85 Z1169 85),(R Z4162 u60 60),(R u85 Z1169 85),(R u85 Z1169 85)⟩,(R u37 Z1907 37),Z2837⟩,⟨⟨Z520,Z3923,Z520,Z520⟩,(R (R Z1365 u28 28) u59 59),(R u106 Z2152 106),(R u108 Z3098 108)⟩,⟨⟨(R u16 Z793 16),Z4000,(R u16 Z793 16),(R u16 Z793 16)⟩,Z1532,Z2382,Z3305⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3610,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1040,(R Z4098 u60 60),Z1040,Z1040⟩,Z1761,Z2694⟩,⟨⟨Z333,Z3827,Z333,Z333⟩,Z1215,(R u37 Z1969 37),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z565,(R Z3940 u79 79),Z565,Z565⟩,Z1424,(R u108 (R u106 Z2250 106) 108),Z3158⟩,⟨⟨Z896,Z4024,Z896,Z896⟩,Z1553,Z2425,Z3327⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3663,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u21 Z1078 21),Z4128,(R u21 Z1078 21),(R u21 Z1078 21)⟩,Z1825,Z2765⟩,⟨⟨(R u65 Z441 65),Z3875,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1242 57),Z2011,Z2910⟩,⟨⟨(R (R Z668 u69 69) u79 79),(R Z3958 u60 60),(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,Z1441,(R u37 Z2278 37),(R Z3209 u122 122)⟩,⟨⟨Z929,Z4041,Z929,Z929⟩,Z1580,(R (R Z2562 u52 52) u58 58),Z3437⟩⟩,⟨⟨⟨Z151,Z3742,Z151,Z151⟩,⟨Z1128,Z4144,Z1128,Z1128⟩,(R u37 Z1876 37),Z2797⟩,⟨⟨(R u106 Z495 106),Z3900,(R u106 Z495 106),(R u106 Z495 106)⟩,(R (R Z1314 u28 28) u58 58),Z2052,(R u121 Z2942 121)⟩,⟨⟨(R Z723 u80 80),(R Z3975 u79 79),(R Z723 u80 80),(R Z723 u80 80)⟩,Z1500,Z2349,Z3262⟩,⟨⟨Z967,Z4058,Z967,Z967⟩,Z1637,(R (R Z2616 u52 52) u59 59),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3568,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1015 u28 28) u52 52),Z4083,(R (R Z1015 u28 28) u52 52),(R (R Z1015 u28 28) u52 52)⟩,Z1712,Z2681⟩,⟨⟨Z285,Z3784,Z285,Z285⟩,⟨Z1182,(R Z4166 u60 60),Z1182,Z1182⟩,(R u37 Z1913 37),Z2841⟩,⟨⟨Z528,Z3927,Z528,Z528⟩,Z1375,(R (R u106 Z2168 106) u122 122),(R u57 Z3111 57)⟩,⟨⟨(R u16 Z797 16),Z4008,(R u16 Z797 16),(R u16 Z797 16)⟩,Z1538,Z2389,Z3310⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 Z1060 85),Z4105,(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1774,Z2699⟩,⟨⟨(R u16 Z370 16),Z3831,(R u16 Z370 16),(R u16 Z370 16)⟩,Z1220,(R u37 Z1974 37),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z3945,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1428,(R u108 Z2257 108),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z900,Z4028,Z900,Z900⟩,Z1560,(R u16 Z2439 16),Z3335⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3670,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1085 21),Z4132,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R (R Z1842 u44 44) u52 52),Z2769⟩,⟨⟨Z455,Z3879,Z455,Z455⟩,(R u121 Z1265 121),Z2022,(R u57 Z2925 57)⟩,⟨⟨(R u16 Z674 16),(R Z3962 u79 79),(R u16 Z674 16),(R u16 Z674 16)⟩,(R u21 Z1449 21),Z2299,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z933,Z4045,Z933,Z933⟩,Z1588,Z2580,Z3447⟩⟩,⟨⟨⟨Z158,Z3756,Z158,Z158⟩,⟨(R u21 Z1133 21),Z4149,(R u21 Z1133 21),(R u21 Z1133 21)⟩,(R u101 Z1889 101),Z2803⟩,⟨⟨Z499,Z3905,Z499,Z499⟩,Z1326,Z2059,(R u121 Z3026 121)⟩,⟨⟨Z750,(R Z3979 u79 79),Z750,Z750⟩,Z1510,(R u106 Z2361 106),Z3293⟩,⟨⟨Z971,Z4063,Z971,Z971⟩,Z1647,Z2629,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3574,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1026,Z4087,Z1026,Z1026⟩,(R Z1734 u42 42),Z2685⟩,⟨⟨Z289,Z3791,Z289,Z289⟩,Z1197,(R u101 Z1937 101),Z2851⟩,⟨⟨Z533,Z3932,Z533,Z533⟩,Z1389,(R (R Z2193 u44 44) u59 59),(R u57 Z3124 57)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4014,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1542,Z2395,Z3315⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1065 85),Z4109,(R u85 Z1065 85),(R u85 Z1065 85)⟩,Z1801,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z403 u80 80),Z3840,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1225,(R u101 Z1987 101),Z2892⟩,⟨⟨Z618,Z3949,Z618,Z618⟩,Z1432,(R u108 (R u106 Z2262 106) 108),Z3186⟩,⟨⟨Z920,Z4032,Z920,Z920⟩,Z1566,(R Z2485 u80 80),Z3401⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1105 85),Z4136,(R u85 Z1105 85),(R u85 Z1105 85)⟩,Z1848,Z2778⟩,⟨⟨Z471,Z3883,Z471,Z471⟩,(R u121 Z1277 121),Z2029,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z702,(R Z3966 u79 79),Z702,Z702⟩,(R u85 Z1478 85),(R u101 Z2317 101),(R Z3237 u59 59)⟩,⟨⟨Z943,Z4049,Z943,Z943⟩,(R Z1603 u79 79),(R Z2589 u122 122),Z3472⟩⟩,⟨⟨⟨Z172,Z3761,Z172,Z172⟩,⟨(R u21 Z1145 21),Z4153,(R u21 Z1145 21),(R u21 Z1145 21)⟩,(R u101 Z1894 101),Z2812⟩,⟨⟨(R u106 Z504 106),Z3913,(R u106 Z504 106),(R u106 Z504 106)⟩,(R Z1338 u122 122),(R u57 Z2080 57),(R u121 Z3036 121)⟩,⟨⟨(R u16 Z783 16),Z3986,(R u16 Z783 16),(R u16 Z783 16)⟩,Z1517,(R u106 Z2368 106),Z3297⟩,⟨⟨Z981,Z4067,Z981,Z981⟩,(R Z1655 u80 80),Z2641,Z3519⟩⟩⟩,⟨⟨⟨⟨Z35,Z3579,Z35,Z35⟩,⟨Z1036,Z4094,Z1036,Z1036⟩,Z1754,Z2690⟩,⟨⟨(R Z294 u69 69),Z3821,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1203,Z1957,Z2859⟩,⟨⟨Z554,Z3936,Z554,Z554⟩,Z1393,(R u108 Z2203 108),(R u121 Z3143 121)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4019,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1546,Z2406,Z3320⟩⟩,⟨⟨⟨Z87,Z3656,Z87,Z87⟩,⟨(R u85 Z1073 85),Z4113,(R u85 Z1073 85),(R u85 Z1073 85)⟩,Z1813,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u1 Z408 1),Z3866,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1231,(R u101 Z1997 101),Z2906⟩,⟨⟨(R Z643 u5 5),Z3954,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1437,(R u108 Z2266 108),Z3199⟩,⟨⟨Z924,Z4036,Z924,Z924⟩,Z1572,(R u121 Z2516 121),Z3424⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1109 85),Z4140,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u108 Z1855 108),Z2793⟩,⟨⟨Z486,Z3895,Z486,Z486⟩,Z1305,Z2045,(R u121 Z2938 121)⟩,⟨⟨(R Z719 u80 80),(R Z3971 u79 79),(R Z719 u80 80),(R Z719 u80 80)⟩,(R u85 Z1488 85),Z2332,Z3258⟩,⟨⟨Z954,Z4053,Z954,Z954⟩,(R (R Z1628 u28 28) u64 64),Z2594,Z3491⟩⟩,⟨⟨⟨Z179,Z3769,Z179,Z179⟩,⟨(R u85 Z1159 85),(R Z4157 u60 60),(R u85 Z1159 85),(R u85 Z1159 85)⟩,(R u101 Z1901 101),Z2823⟩,⟨⟨Z515,(R Z3919 u79 79),Z515,Z515⟩,Z1352,(R u121 (R u106 Z2100 106) 121),(R u108 Z3086 108)⟩,⟨⟨(R u16 Z788 16),Z3994,(R u16 Z788 16),(R u16 Z788 16)⟩,Z1524,(R u106 Z2373 106),Z3301⟩,⟨⟨Z988,Z4072,Z988,Z988⟩,(R u37 (R u1 Z1666 1) 37),Z2645,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3563,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1012 u52 52),Z4077,(R Z1012 u52 52),(R Z1012 u52 52)⟩,(R u101 (R u65 Z1698 65) 101),Z2678⟩,⟨⟨Z191,Z3780,Z191,Z191⟩,⟨(R u85 Z1170 85),Z4163,(R u85 Z1170 85),(R u85 Z1170 85)⟩,(R u37 Z1908 37),Z2838⟩,⟨⟨Z521,Z3924,Z521,Z521⟩,(R (R Z1366 u28 28) u59 59),(R u108 (R u106 Z2154 106) 108),(R Z3100 u122 122)⟩,⟨⟨(R u16 Z794 16),Z4002,(R u16 Z794 16),(R u16 Z794 16)⟩,Z1533,Z2383,Z3306⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1041,Z4099,Z1041,Z1041⟩,Z1765,Z2696⟩,⟨⟨Z336,Z3828,Z336,Z336⟩,Z1216,(R u37 Z1970 37),(R Z2882 u52 52)⟩,⟨⟨(R u16 Z566 16),Z3942,(R u16 Z566 16),(R u16 Z566 16)⟩,Z1425,(R u108 (R u106 Z2252 106) 108),Z3168⟩,⟨⟨Z897,Z4025,Z897,Z897⟩,Z1554,(R Z2430 u79 79),Z3328⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3665,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1080 21),Z4129,(R u21 Z1080 21),(R u21 Z1080 21)⟩,Z1831,Z2766⟩,⟨⟨(R u65 Z443 65),Z3876,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1245 57),Z2016,Z2911⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z3959,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1444,(R u37 Z2281 37),(R Z3210 u122 122)⟩,⟨⟨Z930,Z4042,Z930,Z930⟩,Z1583,(R (R Z2563 u52 52) u58 58),Z3439⟩⟩,⟨⟨⟨Z155,Z3745,Z155,Z155⟩,⟨Z1129,(R Z4145 u60 60),Z1129,Z1129⟩,(R u37 Z1879 37),Z2798⟩,⟨⟨Z496,Z3902,Z496,Z496⟩,Z1315,Z2053,(R u121 Z2943 121)⟩,⟨⟨(R u16 Z728 16),(R Z3976 u79 79),(R u16 Z728 16),(R u16 Z728 16)⟩,Z1501,(R Z2351 u42 42),Z3263⟩,⟨⟨Z968,Z4060,Z968,Z968⟩,Z1641,(R (R Z2618 u52 52) u59 59),Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3569,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1017,Z4084,Z1017,Z1017⟩,Z1724,Z2682⟩,⟨⟨Z286,Z3786,Z286,Z286⟩,⟨Z1189,Z4167,Z1189,Z1189⟩,(R u101 Z1932 101),Z2842⟩,⟨⟨Z530,Z3928,Z530,Z530⟩,Z1378,Z2170,(R u57 Z3112 57)⟩,⟨⟨(R u16 Z798 16),Z4010,(R u16 Z798 16),(R u16 Z798 16)⟩,Z1539,Z2390,Z3311⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3632,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1061 85),Z4106,(R u85 Z1061 85),(R u85 Z1061 85)⟩,Z1782,Z2700⟩,⟨⟨(R Z400 u80 80),Z3832,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1221,Z1983,Z2886⟩,⟨⟨(R u108 Z600 108),Z3946,(R u108 Z600 108),(R u108 Z600 108)⟩,Z1429,(R u108 Z2259 108),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z901,Z4029,Z901,Z901⟩,Z1562,(R (R Z2456 u44 44) u64 64),Z3337⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3680,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1102,Z4133,Z1102,Z1102⟩,(R (R Z1843 u44 44) u52 52),Z2770⟩,⟨⟨Z459,Z3880,Z459,Z459⟩,(R u121 Z1268 121),Z2023,(R u57 Z2926 57)⟩,⟨⟨(R u16 Z683 16),(R Z3963 u79 79),(R u16 Z683 16),(R u16 Z683 16)⟩,(R u21 Z1461 21),(R u101 Z2304 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z934,Z4046,Z934,Z934⟩,Z1592,Z2583,Z3465⟩⟩,⟨⟨⟨Z159,Z3758,Z159,Z159⟩,⟨(R u21 Z1140 21),Z4150,(R u21 Z1140 21),(R u21 Z1140 21)⟩,(R u101 Z1890 101),Z2804⟩,⟨⟨(R u106 Z501 106),Z3906,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1328,Z2060,(R u121 Z3027 121)⟩,⟨⟨(R u16 Z778 16),(R Z3980 u79 79),(R u16 Z778 16),(R u16 Z778 16)⟩,Z1511,(R u106 Z2362 106),Z3294⟩,⟨⟨Z972,Z4064,Z972,Z972⟩,Z1650,Z2630,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3575,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1028,Z4088,Z1028,Z1028⟩,(R Z1737 u42 42),Z2686⟩,⟨⟨Z290,Z3792,Z290,Z290⟩,Z1198,(R u101 Z1938 101),Z2852⟩,⟨⟨Z541,Z3933,Z541,Z541⟩,Z1390,(R (R Z2194 u44 44) u59 59),(R u121 Z3132 121)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4016,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1543,Z2399,Z3317⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3652,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1066 85),Z4110,(R u85 Z1066 85),(R u85 Z1066 85)⟩,Z1808,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z404 u80 80),Z3841,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1226,(R u101 Z1988 101),Z2894⟩,⟨⟨Z631,Z3951,Z631,Z631⟩,Z1433,(R u108 (R u106 Z2263 106) 108),Z3192⟩,⟨⟨Z921,Z4033,Z921,Z921⟩,Z1569,Z2488,Z3408⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3721,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1106 85),Z4137,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u108 Z1849 108),Z2790⟩,⟨⟨Z473,Z3884,Z473,Z473⟩,(R u121 Z1280 121),Z2030,(R u121 Z2935 121)⟩,⟨⟨Z714,(R Z3967 u79 79),Z714,Z714⟩,(R u85 Z1481 85),(R u101 Z2322 101),Z3246⟩,⟨⟨Z944,Z4050,Z944,Z944⟩,(R Z1605 u79 79),(R Z2591 u122 122),Z3473⟩⟩,⟨⟨⟨Z173,Z3762,Z173,Z173⟩,⟨(R u85 Z1156 85),Z4154,(R u85 Z1156 85),(R u85 Z1156 85)⟩,(R u101 Z1895 101),Z2813⟩,⟨⟨(R u106 Z505 106),Z3914,(R u106 Z505 106),(R u106 Z505 106)⟩,(R Z1339 u122 122),(R u57 Z2083 57),(R u121 Z3038 121)⟩,⟨⟨(R u16 Z784 16),Z3988,(R u16 Z784 16),(R u16 Z784 16)⟩,Z1518,Z2370,Z3298⟩,⟨⟨Z982,Z4069,Z982,Z982⟩,(R Z1656 u80 80),Z2642,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3593,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1037,Z4095,Z1037,Z1037⟩,(R u106 Z1755 106),Z2691⟩,⟨⟨(R Z296 u69 69),Z3823,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1206,Z1958,Z2862⟩,⟨⟨Z558,(R Z3937 u60 60),Z558,Z558⟩,Z1421,(R u108 Z2205 108),(R u121 Z3144 121)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4020,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1547,Z2411,Z3321⟩⟩,⟨⟨⟨Z88,Z3658,Z88,Z88⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4124,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,Z1818,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u1 Z421 1),Z3868,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1232,(R u101 Z1998 101),Z2907⟩,⟨⟨Z650,Z3955,Z650,Z650⟩,Z1438,(R u108 Z2268 108),(R Z3205 u122 122)⟩,⟨⟨Z925,Z4037,Z925,Z925⟩,Z1573,Z2537,Z3432⟩⟩,⟨⟨⟨Z141,Z3735,Z141,Z141⟩,⟨(R u85 Z1110 85),Z4141,(R u85 Z1110 85),(R u85 Z1110 85)⟩,(R u108 Z1858 108),Z2794⟩,⟨⟨Z488,Z3896,Z488,Z488⟩,(R (R Z1310 u28 28) u58 58),Z2046,(R u121 Z2939 121)⟩,⟨⟨(R Z720 u80 80),(R Z3972 u79 79),(R Z720 u80 80),(R Z720 u80 80)⟩,(R u85 Z1490 85),Z2339,Z3259⟩,⟨⟨Z956,Z4055,Z956,Z956⟩,Z1633,Z2607,Z3495⟩⟩,⟨⟨⟨Z181,Z3773,Z181,Z181⟩,⟨(R u85 Z1166 85),Z4158,(R u85 Z1166 85),(R u85 Z1166 85)⟩,(R u101 (R Z1904 u69 69) 101),Z2824⟩,⟨⟨Z516,Z3920,Z516,Z516⟩,Z1358,(R u108 (R u106 Z2144 106) 108),(R u108 Z3088 108)⟩,⟨⟨(R u16 Z789 16),Z3997,(R u16 Z789 16),(R u16 Z789 16)⟩,Z1527,(R u106 Z2374 106),Z3302⟩,⟨⟨Z989,Z4073,Z989,Z989⟩,(R u37 (R u1 Z1672 1) 37),Z2646,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3564,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1013 u28 28) u52 52),Z4078,(R (R Z1013 u28 28) u52 52),(R (R Z1013 u28 28) u52 52)⟩,(R u101 (R u65 Z1703 65) 101),Z2679⟩,⟨⟨Z259,Z3782,Z259,Z259⟩,⟨(R u85 Z1171 85),Z4164,(R u85 Z1171 85),(R u85 Z1171 85)⟩,(R u37 Z1910 37),Z2839⟩,⟨⟨Z522,Z3925,Z522,Z522⟩,(R Z1367 u59 59),(R u108 (R u106 Z2156 106) 108),Z3105⟩,⟨⟨(R u16 Z795 16),Z4004,(R u16 Z795 16),(R u16 Z795 16)⟩,Z1536,Z2387,Z3308⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3614,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1050 21),Z4101,(R u21 Z1050 21),(R u21 Z1050 21)⟩,Z1770,Z2697⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3829,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1217,(R u37 Z1971 37),(R Z2883 u64 64)⟩,⟨⟨(R u16 Z570 16),Z3943,(R u16 Z570 16),(R u16 Z570 16)⟩,Z1426,(R u108 (R u106 Z2253 106) 108),Z3178⟩,⟨⟨Z898,Z4026,Z898,Z898⟩,Z1557,(R Z2434 u79 79),Z3331⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3666,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u21 Z1081 21),(R Z4130 u60 60),(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R (R Z1839 u44 44) u52 52),Z2767⟩,⟨⟨(R u65 Z447 65),Z3877,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u57 Z1248 57),Z2017,(R u57 Z2923 57)⟩,⟨⟨Z671,Z3960,Z671,Z671⟩,Z1445,(R u37 Z2284 37),Z3211⟩,⟨⟨Z931,Z4043,Z931,Z931⟩,Z1584,(R (R Z2565 u52 52) u58 58),Z3443⟩⟩,⟨⟨⟨Z156,Z3749,Z156,Z156⟩,⟨(R u21 Z1130 21),Z4147,(R u21 Z1130 21),(R u21 Z1130 21)⟩,(R u37 Z1885 37),Z2800⟩,⟨⟨Z497,Z3903,Z497,Z497⟩,Z1319,Z2057,(R u121 Z2944 121)⟩,⟨⟨(R u16 Z734 16),(R Z3977 u79 79),(R u16 Z734 16),(R u16 Z734 16)⟩,Z1506,(R u106 Z2356 106),Z3291⟩,⟨⟨Z969,Z4061,Z969,Z969⟩,Z1643,(R (R Z2619 u52 52) u59 59),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3570,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1020,Z4085,Z1020,Z1020⟩,Z1725,Z2683⟩,⟨⟨Z287,Z3787,Z287,Z287⟩,Z1192,(R u101 Z1934 101),Z2849⟩,⟨⟨Z531,Z3930,Z531,Z531⟩,Z1384,Z2181,(R u57 Z3117 57)⟩,⟨⟨(R u16 Z801 16),(R Z4011 u60 60),(R u16 Z801 16),(R u16 Z801 16)⟩,Z1540,Z2392,Z3312⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1062 85),Z4107,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1785,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z401 u80 80),Z3833,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1222,(R u101 Z1985 101),Z2887⟩,⟨⟨(R u108 Z611 108),Z3947,(R u108 Z611 108),(R u108 Z611 108)⟩,Z1430,(R u108 (R u106 Z2260 106) 108),(R Z3183 u58 58)⟩,⟨⟨Z903,Z4030,Z903,Z903⟩,Z1563,(R u108 Z2466 108),Z3339⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1103 85),Z4134,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R (R Z1844 u44 44) u52 52),Z2771⟩,⟨⟨Z462,Z3881,Z462,Z462⟩,(R u121 Z1271 121),Z2025,(R u57 Z2927 57)⟩,⟨⟨(R u16 Z684 16),(R Z3964 u79 79),(R u16 Z684 16),(R u16 Z684 16)⟩,Z1470,(R u101 Z2310 101),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z936,(R Z4047 u60 60),Z936,Z936⟩,Z1597,Z2586,Z3470⟩⟩,⟨⟨⟨Z160,Z3759,Z160,Z160⟩,⟨(R u21 Z1142 21),(R Z4151 u60 60),(R u21 Z1142 21),(R u21 Z1142 21)⟩,(R u101 Z1891 101),Z2806⟩,⟨⟨Z502,Z3908,Z502,Z502⟩,(R Z1336 u122 122),Z2064,(R u121 Z3028 121)⟩,⟨⟨(R u16 Z781 16),Z3982,(R u16 Z781 16),(R u16 Z781 16)⟩,Z1513,(R u106 Z2366 106),Z3295⟩,⟨⟨Z979,Z4065,Z979,Z979⟩,(R Z1653 u80 80),Z2636,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3577,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1030,Z4089,Z1030,Z1030⟩,Z1750,Z2687⟩,⟨⟨Z291,Z3816,Z291,Z291⟩,Z1200,(R u101 Z1939 101),Z2855⟩,⟨⟨Z546,Z3934,Z546,Z546⟩,Z1391,(R (R Z2195 u44 44) u59 59),(R u121 Z3137 121)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4017,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1544,Z2400,Z3318⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3653,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 Z1068 85),(R Z4111 u60 60),(R u85 Z1068 85),(R u85 Z1068 85)⟩,Z1810,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z405 u80 80),Z3854,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1227,(R u101 Z1995 101),Z2896⟩,⟨⟨(R Z639 u5 5),Z3952,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1435,(R u108 (R u106 Z2264 106) 108),Z3193⟩,⟨⟨Z922,Z4034,Z922,Z922⟩,Z1570,(R u57 Z2490 57),Z3410⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3722,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u85 Z1107 85),(R Z4138 u60 60),(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u108 Z1853 108),Z2791⟩,⟨⟨Z476,Z3885,Z476,Z476⟩,Z1282,Z2031,(R u121 Z2936 121)⟩,⟨⟨Z717,(R Z3968 u79 79),Z717,Z717⟩,(R u85 Z1482 85),Z2325,Z3251⟩,⟨⟨Z945,Z4051,Z945,Z945⟩,Z1606,(R Z2592 u122 122),Z3475⟩⟩,⟨⟨⟨Z175,Z3763,Z175,Z175⟩,⟨(R u85 Z1157 85),Z4155,(R u85 Z1157 85),(R u85 Z1157 85)⟩,(R u101 Z1896 101),Z2814⟩,⟨⟨Z506,(R Z3915 u60 60),Z506,Z506⟩,(R Z1340 u122 122),(R u121 (R u106 Z2093 106) 121),(R u121 Z3040 121)⟩,⟨⟨(R u16 Z786 16),Z3991,(R u16 Z786 16),(R u16 Z786 16)⟩,Z1519,Z2371,Z3299⟩,⟨⟨Z983,Z4070,Z983,Z983⟩,(R Z1657 u80 80),Z2643,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3602,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1038,Z4096,Z1038,Z1038⟩,(R u106 Z1756 106),Z2692⟩,⟨⟨(R Z298 u69 69),Z3825,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1213,(R u37 Z1960 37),Z2875⟩,⟨⟨(R Z560 u79 79),Z3938,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1422,Z2214,(R u121 Z3150 121)⟩,⟨⟨Z883,Z4021,Z883,Z883⟩,Z1550,Z2414,Z3322⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3660,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1076,Z4125,Z1076,Z1076⟩,Z1819,Z2753⟩,⟨⟨Z429,Z3873,Z429,Z429⟩,Z1235,(R u101 Z1999 101),Z2908⟩,⟨⟨Z654,Z3956,Z654,Z654⟩,Z1439,(R u108 Z2269 108),(R Z3206 u122 122)⟩,⟨⟨Z927,Z4038,Z927,Z927⟩,Z1574,Z2541,Z3433⟩⟩,⟨⟨⟨Z149,Z3737,Z149,Z149⟩,⟨(R u85 Z1111 85),Z4142,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u108 Z1859 108),Z2795⟩,⟨⟨Z491,(R Z3897 u79 79),Z491,Z491⟩,(R (R Z1311 u28 28) u58 58),Z2047,(R u121 Z2940 121)⟩,⟨⟨(R Z721 u80 80),(R Z3973 u79 79),(R Z721 u80 80),(R Z721 u80 80)⟩,(R u85 Z1493 85),Z2343,Z3260⟩,⟨⟨Z959,Z4056,Z959,Z959⟩,Z1634,Z2613,Z3500⟩⟩,⟨⟨⟨Z184,Z3775,Z184,Z184⟩,⟨(R u85 Z1167 85),Z4159,(R u85 Z1167 85),(R u85 Z1167 85)⟩,Z1905,Z2829⟩,⟨⟨Z518,Z3921,Z518,Z518⟩,(R (R Z1363 u28 28) u59 59),(R u108 (R u106 Z2145 106) 108),(R u108 Z3095 108)⟩,⟨⟨(R u16 Z790 16),Z3998,(R u16 Z790 16),(R u16 Z790 16)⟩,Z1529,Z2375,Z3303⟩,⟨⟨Z990,Z4074,Z990,Z990⟩,(R u37 (R u1 Z1677 1) 37),Z2674,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1014 u28 28) u52 52),Z4079,(R (R Z1014 u28 28) u52 52),(R (R Z1014 u28 28) u52 52)⟩,(R u101 (R u65 Z1704 65) 101),Z2680⟩,⟨⟨Z284,Z3783,Z284,Z284⟩,⟨Z1180,(R Z4165 u60 60),Z1180,Z1180⟩,(R u37 Z1911 37),Z2840⟩,⟨⟨Z525,Z3926,Z525,Z525⟩,Z1372,(R u108 (R u106 Z2158 106) 108),(R u57 Z3106 57)⟩,⟨⟨(R u16 Z796 16),Z4007,(R u16 Z796 16),(R u16 Z796 16)⟩,Z1537,Z2388,Z3309⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4104,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1773,Z2698⟩,⟨⟨Z353,Z3830,Z353,Z353⟩,Z1219,(R u37 Z1972 37),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u16 Z576 16),Z3944,(R u16 Z576 16),(R u16 Z576 16)⟩,Z1427,(R u108 Z2255 108),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z899,Z4027,Z899,Z899⟩,Z1559,Z2435,Z3333⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3668,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1083 21),Z4131,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R Z1840 u44 44),Z2768⟩,⟨⟨(R u65 Z449 65),Z3878,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 Z1251 57),Z2019,(R u57 Z2924 57)⟩,⟨⟨(R u16 Z672 16),(R Z3961 u79 79),(R u16 Z672 16),(R u16 Z672 16)⟩,Z1447,(R u37 Z2291 37),Z3231⟩,⟨⟨Z932,Z4044,Z932,Z932⟩,Z1586,(R (R Z2567 u52 52) u58 58),Z3445⟩⟩,⟨⟨⟨Z157,Z3752,Z157,Z157⟩,⟨(R u21 Z1131 21),Z4148,(R u21 Z1131 21),(R u21 Z1131 21)⟩,(R u37 (R Z1888 u5 5) 37),Z2802⟩,⟨⟨(R u106 Z498 106),Z3904,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1325,Z2058,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z740,(R (R Z3978 u60 60) u79 79),Z740,Z740⟩,Z1507,Z2358,Z3292⟩,⟨⟨Z970,(R Z4062 u60 60),Z970,Z970⟩,Z1645,Z2627,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1022,Z4086,Z1022,Z1022⟩,Z1728,Z2684⟩,⟨⟨Z288,Z3789,Z288,Z288⟩,Z1195,(R u101 Z1935 101),Z2850⟩,⟨⟨Z532,Z3931,Z532,Z532⟩,Z1388,(R (R Z2191 u44 44) u59 59),(R u57 Z3118 57)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4012 u60 60),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1541,Z2394,Z3314⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 Z1064 85),Z4108,(R u85 Z1064 85),(R u85 Z1064 85)⟩,Z1797,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z402,Z3835,Z402,Z402⟩,Z1223,(R u101 Z1986 101),Z2889⟩,⟨⟨(R Z612 u80 80),Z3948,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1431,(R u108 (R u106 Z2261 106) 108),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z906,(R Z4031 u60 60),Z906,Z906⟩,Z1565,(R u108 Z2478 108),Z3341⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3718,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1104 85),Z4135,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u108 Z1846 108),Z2776⟩,⟨⟨Z465,Z3882,Z465,Z465⟩,(R u121 Z1274 121),Z2028,(R u57 Z2928 57)⟩,⟨⟨(R u16 Z687 16),(R Z3965 u79 79),(R u16 Z687 16),(R u16 Z687 16)⟩,(R u85 Z1475 85),(R u101 Z2311 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z941,Z4048,Z941,Z941⟩,(R Z1600 u79 79),(R Z2588 u122 122),Z3471⟩⟩,⟨⟨⟨Z161,Z3760,Z161,Z161⟩,⟨(R u21 Z1144 21),Z4152,(R u21 Z1144 21),(R u21 Z1144 21)⟩,(R u101 Z1892 101),Z2811⟩,⟨⟨(R u106 Z503 106),Z3909,(R u106 Z503 106),(R u106 Z503 106)⟩,(R Z1337 u122 122),(R u57 Z2076 57),(R u121 Z3029 121)⟩,⟨⟨(R u16 Z782 16),Z3984,(R u16 Z782 16),(R u16 Z782 16)⟩,Z1516,(R u106 Z2367 106),Z3296⟩,⟨⟨Z980,Z4066,Z980,Z980⟩,Z1654,Z2639,Z3517⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3578,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1031,Z4090,Z1031,Z1031⟩,(R u106 Z1752 106),Z2688⟩,⟨⟨Z293,Z3820,Z293,Z293⟩,Z1201,(R u101 Z1941 101),Z2856⟩,⟨⟨Z548,Z3935,Z548,Z548⟩,Z1392,(R u108 Z2201 108),(R u121 Z3138 121)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4018,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1545,Z2401,Z3319⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3654,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1069 85),Z4112,(R u85 Z1069 85),(R u85 Z1069 85)⟩,Z1811,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z406,Z3861,Z406,Z406⟩,Z1228,(R u101 Z1996 101),Z2902⟩,⟨⟨(R Z642 u5 5),Z3953,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1436,(R u108 (R u106 Z2265 106) 108),Z3198⟩,⟨⟨Z923,Z4035,Z923,Z923⟩,Z1571,Z2511,Z3412⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3724,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1108 85),Z4139,(R u85 Z1108 85),(R u85 Z1108 85)⟩,Z1854,Z2792⟩,⟨⟨(R Z481 u42 42),Z3886,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1288,Z2043,(R u121 Z2937 121)⟩,⟨⟨(R Z718 u80 80),(R Z3969 u79 79),(R Z718 u80 80),(R Z718 u80 80)⟩,(R u85 Z1487 85),Z2329,Z3252⟩,⟨⟨Z946,Z4052,Z946,Z946⟩,Z1608,(R Z2593 u122 122),Z3488⟩⟩,⟨⟨⟨Z178,Z3764,Z178,Z178⟩,⟨(R u85 Z1158 85),(R Z4156 u60 60),(R u85 Z1158 85),(R u85 Z1158 85)⟩,(R u101 Z1898 101),Z2815⟩,⟨⟨Z512,Z3918,Z512,Z512⟩,Z1341,(R u121 (R u106 Z2096 106) 121),(R u121 Z3041 121)⟩,⟨⟨(R u16 Z787 16),Z3992,(R u16 Z787 16),(R u16 Z787 16)⟩,Z1520,(R u106 Z2372 106),Z3300⟩,⟨⟨Z985,Z4071,Z985,Z985⟩,(R Z1658 u80 80),Z2644,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3608,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1039,(R Z4097 u60 60),Z1039,Z1039⟩,(R u106 Z1758 106),Z2693⟩,⟨⟨Z332,Z3826,Z332,Z332⟩,Z1214,(R u37 Z1961 37),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z564 u79 79),Z3939,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1423,Z2222,Z3155⟩,⟨⟨Z894,Z4022,Z894,Z894⟩,Z1551,Z2416,Z3325⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3661,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1077 21),Z4127,(R u21 Z1077 21),(R u21 Z1077 21)⟩,Z1822,Z2764⟩,⟨⟨(R u65 Z434 65),Z3874,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1239 57),(R u101 Z2000 101),Z2909⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z3957,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,Z1440,(R u108 Z2274 108),(R Z3207 u122 122)⟩,⟨⟨Z928,Z4040,Z928,Z928⟩,Z1577,Z2560,Z3436⟩⟩,⟨⟨⟨Z150,Z3739,Z150,Z150⟩,⟨(R u85 Z1112 85),Z4143,(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u37 Z1873 37),Z2796⟩,⟨⟨(R u106 Z492 106),Z3899,(R u106 Z492 106),(R u106 Z492 106)⟩,(R (R Z1312 u28 28) u58 58),Z2051,(R u121 Z2941 121)⟩,⟨⟨Z722,(R Z3974 u79 79),Z722,Z722⟩,Z1496,Z2345,Z3261⟩,⟨⟨Z962,Z4057,Z962,Z962⟩,Z1636,(R (R Z2615 u52 52) u59 59),Z3501⟩⟩,⟨⟨⟨Z189,Z3776,Z189,Z189⟩,⟨(R u85 Z1168 85),Z4161,(R u85 Z1168 85),(R u85 Z1168 85)⟩,(R u37 Z1906 37),Z2832⟩,⟨⟨Z519,Z3922,Z519,Z519⟩,(R (R Z1364 u28 28) u59 59),(R u108 (R u106 Z2147 106) 108),(R u108 Z3097 108)⟩,⟨⟨(R u16 Z792 16),Z3999,(R u16 Z792 16),(R u16 Z792 16)⟩,Z1530,Z2379,Z3304⟩,⟨⟨Z1001,Z4075,Z1001,Z1001⟩,(R u37 (R u1 Z1678 1) 37),Z2675,Z3546⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
