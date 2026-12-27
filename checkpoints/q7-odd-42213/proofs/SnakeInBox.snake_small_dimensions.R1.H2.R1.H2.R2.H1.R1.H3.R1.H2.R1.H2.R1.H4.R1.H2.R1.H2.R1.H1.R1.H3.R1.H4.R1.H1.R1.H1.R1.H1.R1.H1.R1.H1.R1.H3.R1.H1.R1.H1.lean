import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2756144 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473749) (lf 57349) (lf 57349)) (lf 22542605918217) (lf 119310502109321) (lf 61029808136231)) (node (node (lf 86321394720901) (lf 1179664) (lf 86321394720901) (lf 86321394720901)) (lf 35737416622121) (lf 15101206733) (lf 140203773452463)) (node (node (lf 47830433718291) (lf 138551351017536) (lf 47830433718291) (lf 47830433718291)) (lf 12819325107) (lf 119311307448473) (lf 8389615675)) (node (lf 1318945) (lf 106115557105825) (lf 6510338135) (lf 3326235))) (node (node (node (lf 13221601413) (lf 3440993) (lf 13221601413) (lf 13221601413)) (lf 101716705222793) (lf 5436448837) (lf 57731273269289)) (node (node (lf 10134659219) (lf 123155503644696) (lf 10134659219) (lf 10134659219)) (lf 11879686289) (lf 14295916691) (lf 1007667)) (node (node (lf 18143619751945) (lf 126458199326806) (lf 18143619751945) (lf 18143619751945)) (lf 68723570810925) (lf 1810525) (lf 1711436585126035516)) (node (lf 35736342700049) (lf 11953868503918762827780) (lf 9371954918371161194702) (lf 3162411))) (node (node (node (lf 13355901063) (lf 3178861) (lf 13355901063) (lf 13355901063)) (lf 4094009381) (lf 1695823) (lf 128108474212521)) (node (node (lf 29138736029701) (lf 98967321215016) (lf 29138736029701) (lf 29138736029701)) (lf 1387141674136125460) (lf 9003002018649834406036) (lf 2056371)) (node (lf 7969822190145161576596) (lf 139100905971885) (lf 105181121531399715726983196) (lf 140203773386943)) (node (lf 1351717) (lf 56630687899719) (lf 123709622460577) (lf 3350935))) (node (node (node (lf 110511187370119) (lf 3375485) (lf 110511187370119) (lf 110511187370119)) (lf 4228259887) (lf 8781650092566125265038) (lf 139104127590605)) (node (node (lf 117108525703317) (lf 139650057355316) (lf 117108525703317) (lf 117108525703317)) (lf 106115288703145) (lf 9076770979996205891734) (lf 2023655)) (node (lf 85837127663781805736230924) (lf 105565935583406) (lf 139103053717709) (lf 3449251)) (node (lf 1026915284316102788) (lf 1035945575865442438) (lf 59930162274341) (lf 3424585)))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 1204359) (lf 1204359)) (lf 10920940892388331929636) (lf 8560262138234951729288) (lf 128108608413863)) (node (node (lf 112711552868493) (lf 123154966773776) (lf 112711552868493) (lf 112711552868493)) (lf 35737416605713) (lf 123709085524113) (lf 16040927441)) (node (node (lf 5838659603) (lf 123158724870216) (lf 5838659603) (lf 5838659603)) (lf 35738222026805) (lf 15101272217) (lf 16980599003)) (node (lf 6509830173) (lf 869299194305118368) (lf 69825364451415) (lf 3359007))) (node (node (node (lf 1105927) (lf 3375461) (lf 1105927) (lf 1105927)) (lf 8560118009301034123400) (lf 7315497029) (lf 128108608659625)) (node (node (lf 10403111059) (lf 139648178307096) (lf 10403111059) (lf 10403111059)) (lf 7084346957107568115856) (lf 51132995510293) (lf 1666398938913718322)) (node (node (lf 1261021641035644936) (lf 138553498501216) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 106115557187741) (lf 68725718605909) (lf 1139548161054572732)) (node (lf 88521223381137) (lf 125908377215173) (lf 53332689952801) (lf 3391789))) (node (node (node (lf 40133852209159) (lf 3211631) (lf 40133852209159) (lf 40133852209159)) (lf 90673421238059478307602444) (lf 5436465167) (lf 15638012073)) (node (node (lf 46731190509573) (lf 123156577386536) (lf 46731190509573) (lf 46731190509573)) (lf 103916265447603) (lf 1761367) (lf 9224480056518695862450)) (node (lf 1269787) (lf 9298023808194401632412) (lf 123709890978005) (lf 1148555359906676926)) (node (lf 55528894308389) (lf 56630687883271) (lf 1013431976714698912) (lf 3473729))) (node (node (node (lf 110511187370117) (lf 3473789) (lf 110511187370117) (lf 110511187370117)) (lf 7449600047) (lf 53331750412305) (lf 1957999)) (node (node (lf 99516339626117) (lf 1753174) (lf 99516339626117) (lf 99516339626117)) (lf 12416622761) (lf 119311441764553) (lf 16577781975)) (node (lf 103914654638221) (lf 35738356260897) (lf 9298167940976811344076) (lf 3383707)) (node (lf 56628003282983) (lf 12101532530700077023300) (lf 13134568226422339960868) (lf 3162443)))) (node (node (node (node (lf 4630618117) (lf 3539287) (lf 4630618117) (lf 4630618117)) (lf 101716168335525) (lf 745549) (lf 9076870068535266394278)) (node (node (lf 6493974569610265067656) (lf 85772107743256) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879702697) (lf 1728595) (lf 130857723298000)) (node (node (lf 83573018345606) (lf 139651399532616) (lf 83573018345606) (lf 83573018345606)) (lf 68723570860085) (lf 6376104027) (lf 1144052860663316666)) (node (lf 4362346513) (lf 1613893) (lf 8523604047) (lf 3309863))) (node (node (node (lf 4764917767) (lf 3506533) (lf 4764917767) (lf 4764917767)) (lf 1433773) (lf 14027432133) (lf 15638257865)) (node (node (lf 15944596496403) (lf 109961632350236) (lf 15944596496403) (lf 15944596496403)) (lf 1378133375302656018) (lf 12544200348022960848916) (lf 2007251)) (node (node (lf 101715094462601) (lf 139653278580836) (lf 101715094462601) (lf 101715094462601)) (lf 139100906021021) (lf 68725987057749) (lf 2089087)) (node (lf 123705863938193) (lf 125908377182341) (lf 12986944728738600452128) (lf 3277107))) (node (node (node (lf 40133852209157) (lf 3482023) (lf 40133852209157) (lf 40133852209157)) (lf 12684992677) (lf 14027448519) (lf 1639370194458083372)) (node (node (lf 83418980840616371454885892) (lf 1474612) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 103916265447573) (lf 1540282755446259734) (lf 2007221)) (node (lf 10404369013426366930962) (lf 69823350956091) (lf 121510733455517) (lf 3195139)) (node (lf 55528894275589) (lf 127007486189767) (lf 6913040483) (lf 3178821))) (node (node (node (lf 110512261177481) (lf 3383707) (lf 110512261177481) (lf 110512261177481)) (lf 16040468655) (lf 12396576851988690042896) (lf 1648386740299874350)) (node (node (lf 6641530511650192507012) (lf 2064508) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953526425) (lf 15101272279) (lf 135256306679992)) (node (lf 8117414157133615939724) (lf 1441187619047604256) (lf 9298154428528259072156) (lf 3277077)) (node (lf 96218610196615) (lf 12101532530700077006856) (lf 130307497435301) (lf 3293515)))) (node (node (node (node (lf 10000343173) (lf 3342685) (lf 10000343173) (lf 10000343173)) (lf 101716705222821) (lf 1794253) (lf 9076870067985174806694)) (node (node (lf 1204243) (lf 105563317338136) (lf 1204243) (lf 1204243)) (lf 106114751766697) (lf 6107619411) (lf 130857454665904)) (node (node (lf 117657878806662) (lf 126458065109076) (lf 117657878806662) (lf 117657878806662)) (lf 35738221912093) (lf 14967070931) (lf 1711436586065690716)) (node (lf 35736342732825) (lf 46734143692805) (lf 140202833862871) (lf 3424553))) (node (node (node (lf 13355786375) (lf 3424615) (lf 13355786375) (lf 13355786375)) (lf 1417261) (lf 15906480325) (lf 15638241481)) (node (node (lf 46732801122323) (lf 125354795368476) (lf 46732801122323) (lf 46732801122323)) (lf 1482805) (lf 119311307415701) (lf 2023635)) (node (lf 119307280490633) (lf 106115557073053) (lf 68725987057693) (lf 1720444884831944766)) (node (lf 123708011454617) (lf 1026937276964839556) (lf 123710025212065) (lf 3473717))) (node (node (node (lf 40134926082057) (lf 3252619) (lf 40134926082057) (lf 40134926082057)) (lf 15906349229) (lf 14966972615) (lf 15906676909)) (node (node (lf 117108525670547) (lf 123157382692916) (lf 117108525670547) (lf 117108525670547)) (lf 9002857885867424759956) (lf 122609976533143) (lf 16443547861)) (node (lf 1286173) (lf 8523341883) (lf 123709890928797) (lf 3293443)) (node (lf 125906229469349) (lf 127007083520135) (lf 59930162520101) (lf 3227975))) (node (node (node (lf 24740957921293) (lf 3506559) (lf 24740957921293) (lf 24740957921293)) (lf 12819226767) (lf 15101206735) (lf 17114718415)) (node (node (lf 7822230220957683957892) (lf 117660629778496) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4228341811) (lf 123709622493385) (lf 134155989614776)) (node (lf 6375858199) (lf 106115691421857) (lf 69825498701915) (lf 3473689)) (node (lf 126455112851590) (lf 114912455614601) (lf 9003056068993060733092) (lf 3342673))))) (node (node (node (node (node (lf 141838207991812) (lf 3490133) (lf 141838207991812) (lf 141838207991812)) (lf 26940786663433) (lf 119311039013001) (lf 13208364209916567371846)) (node (node (lf 95117487743109) (lf 109960827043856) (lf 95117487743109) (lf 95117487743109)) (lf 35737416622097) (lf 123709085556881) (lf 1144045712428351662)) (node (node (lf 1677910023) (lf 139650862661696) (lf 1677910023) (lf 1677910023)) (lf 12819325083) (lf 14564368537) (lf 8523833435)) (node (lf 2214830105) (lf 106115288670369) (lf 69825498701903) (lf 3440925))) (node (node (node (lf 11074183301) (lf 3490145) (lf 11074183301) (lf 11074183301)) (lf 8560118009301034123428) (lf 6241787981) (lf 57731139051561)) (node (node (lf 10403094675) (lf 125354526933016) (lf 10403094675) (lf 10403094675)) (lf 12953460905) (lf 14698602707) (lf 811091)) (node (node (lf 10330320810210796666888) (lf 139652339056726) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 68723570810909) (lf 53332555817045) (lf 139104127525053)) (node (lf 53328528744465) (lf 11953940561512800755716) (lf 1008928926708973774) (lf 3244331))) (node (node (node (lf 13356032135) (lf 3244397) (lf 13356032135) (lf 13356032135)) (lf 7315234853) (lf 5436465223) (lf 1908937)) (node (node (lf 46730922074117) (lf 1376296) (lf 46730922074117) (lf 46730922074117)) (lf 1387137825643986964) (lf 9002984002601856041108) (lf 1859795)) (node (lf 7969822186296669536392) (lf 139100905971869) (lf 105181121531399715726917660) (lf 1148555360443678942)) (node (lf 29140078370853) (lf 47833655336967) (lf 1013431976714764496) (lf 3375425))) (node (node (node (lf 110512261111943) (lf 3391869) (lf 110512261111943) (lf 110512261111943)) (lf 3288719375) (lf 1712209) (lf 139104127590573)) (node (node (lf 99516071190661) (lf 1572928) (lf 99516071190661) (lf 99516071190661)) (lf 106115288703129) (lf 9076798002144061472918) (lf 2023639)) (node (lf 103914654638235) (lf 139650863194298) (lf 121510330736797) (lf 3514795)) (node (lf 1026919682362613892) (lf 1646665) (lf 13134568226422340206660) (lf 3457353)))) (node (node (node (node (lf 9798992004) (lf 3424599) (lf 9798992004) (lf 9798992004)) (lf 10920940888539839889416) (lf 8560262142083443769480) (lf 127008828350631)) (node (node (lf 918828892453707908) (lf 125353990062096) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416572945) (lf 14027399313) (lf 16040927409)) (node (node (lf 5838659591) (lf 125357748158536) (lf 5838659591) (lf 5838659591)) (lf 35738222026781) (lf 14564270233) (lf 16980598971)) (node (lf 2214797329) (lf 869299194305052832) (lf 8523604059) (lf 3522847))) (node (node (node (lf 4764803079) (lf 3391845) (lf 4764803079) (lf 4764803079)) (lf 8560118009301034107016) (lf 7315628109) (lf 1908967)) (node (node (lf 12013756563) (lf 98966515908636) (lf 12013756563) (lf 12013756563)) (lf 1466419) (lf 1531274456545771588) (lf 2023669)) (node (node (lf 1261025489527685128) (lf 139653010145376) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 139101174472891) (lf 51133398294557) (lf 1139548160517701820)) (node (lf 106113677893785) (lf 117111478853765) (lf 1585320401457348688) (lf 3178801))) (node (node (node (lf 40134925950983) (lf 3244399) (lf 40134925950983) (lf 40134925950983)) (lf 11879686309) (lf 6375989319) (lf 1941613)) (node (node (lf 46732801187861) (lf 125355600674856) (lf 46732801187861) (lf 46732801187861)) (lf 101716973740197) (lf 1540282755446358086) (lf 2072821)) (node (lf 1946378259) (lf 9298010295745849426076) (lf 139103322218715) (lf 1148553160883421374)) (node (lf 55528088969221) (lf 12027736546106405347334) (lf 1013431976446263456) (lf 3506497))) (node (node (node (lf 110512261111941) (lf 3506557) (lf 110512261111941) (lf 110512261111941)) (lf 7449468943) (lf 53331750395977) (lf 69826438291535)) (node (node (lf 117108525670533) (lf 1835104) (lf 117108525670533) (lf 117108525670533)) (lf 12416622745) (lf 14564384981) (lf 16577667257)) (node (lf 103914386137229) (lf 11806208975238779502624) (lf 8265136760400524181660) (lf 3195149)) (node (lf 56627600613383) (lf 12101424440460528091144) (lf 130307766132933) (lf 3195211)))) (node (node (node (node (lf 2483200005) (lf 3178845) (lf 2483200005) (lf 2483200005)) (lf 101716705222823) (lf 745551) (lf 8781695141208057757862)) (node (node (lf 7674566190327676371080) (lf 92369177608216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751783057) (lf 5839167571) (lf 130857723297968)) (node (node (lf 117657945956498) (lf 117661971955796) (lf 117657945956498) (lf 117657945956498)) (lf 35738221977645) (lf 6241869851) (lf 2072701)) (node (lf 6509830161) (lf 46734412161093) (lf 123710025195735) (lf 3326247))) (node (node (node (lf 4765048839) (lf 3539301) (lf 4765048839) (lf 4765048839)) (lf 1532077) (lf 14832771277) (lf 15638257833)) (node (node (lf 29138736029715) (lf 116558702215196) (lf 29138736029715) (lf 29138736029715)) (lf 12550840499) (lf 1531274456545656852) (lf 2007219)) (node (node (lf 119309428007063) (lf 138553901154406) (lf 119309428007063) (lf 119309428007063)) (lf 106115557138605) (lf 53332555767837) (lf 69826438225983)) (node (lf 123708011454621) (lf 954875284611965060) (lf 1585320401457250336) (lf 3375413))) (node (node (node (lf 22541666230281) (lf 3359091) (lf 22541666230281) (lf 22541666230281)) (lf 11611185293) (lf 14966989007) (lf 1639378441399271468)) (node (node (lf 99516071190675) (lf 105565196386356) (lf 99516071190675) (lf 99516071190675)) (lf 101716973625493) (lf 119311441748167) (lf 16980549861)) (node (lf 120409073885339) (lf 4362592303) (lf 139103053766813) (lf 3227907)) (node (lf 99517413531813) (lf 113812943986823) (lf 15504023779) (lf 3293509))) (node (node (node (lf 110512261243017) (lf 3408255) (lf 110512261243017) (lf 110512261243017)) (lf 12819226791) (lf 12396644407632502292496) (lf 17114718439)) (node (node (lf 7822122132367603810436) (lf 2080894) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12416524441) (lf 123709622509721) (lf 135256306548920)) (node (lf 8117414155484147122316) (lf 1441187618913386528) (lf 9298167940976408625308) (lf 3375385)) (node (lf 127005338443943) (lf 119310502125765) (lf 9003074085041039229124) (lf 3342667)))) (node (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (lf 101716168319113) (lf 1794255) (lf 1908841)) (node (node (lf 1543675923) (lf 109961363914776) (lf 1543675923) (lf 1543675923)) (lf 11879686313) (lf 5839151123) (lf 129757943038128)) (node (node (lf 1253401) (lf 138552693194836) (lf 1253401) (lf 1253401)) (lf 68723839311917) (lf 16846151899) (lf 1711436586065690684)) (node (lf 53328528777241) (lf 55530236715013) (lf 140202833862863) (lf 3457321))) (node (node (node (lf 10134610055) (lf 3457383) (lf 10134610055) (lf 10134610055)) (lf 3288703013) (lf 13758931085) (lf 15638241449)) (node (node (lf 15944596496389) (lf 126454307012636) (lf 15944596496389) (lf 15944596496389)) (lf 33538661834789) (lf 121510330671253) (lf 2023603)) (node (lf 119309428007061) (lf 139101174472877) (lf 68725718556749) (lf 1720444884026638398)) (node (lf 123708011454609) (lf 1630279) (lf 123710025179345) (lf 3506485))) (node (node (node (lf 84122371432583) (lf 3449251) (lf 84122371432583) (lf 84122371432583)) (lf 8707709976289488437388) (lf 16040714439) (lf 16980484301)) (node (node (lf 117110136283283) (lf 125356405981236) (lf 117110136283283) (lf 117110136283283)) (lf 9002839869819446395028) (lf 9076798002144061571270) (lf 16443547829)) (node (lf 51129237069845) (lf 8523341871) (lf 139103322218701) (lf 3326211)) (node (lf 125906229502117) (lf 127008023109831) (lf 59930430971973) (lf 3342663))) (node (node (node (lf 42333143965709) (lf 3539327) (lf 42333143965709) (lf 42333143965709)) (lf 16040583343) (lf 123709085573265) (lf 17114718383)) (node (node (lf 7822230220957885309060) (lf 123158187999296) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12819341499) (lf 15101272277) (lf 2056315)) (node (lf 10551960982613844508694) (lf 106115691389105) (lf 6510338139) (lf 3490073)) (node (lf 126455515504774) (lf 128106595147913) (lf 9003074083391570215076) (lf 3375445))))) (node (node (node (node (node (lf 1106053) (lf 3539285) (lf 1106053) (lf 1106053)) (lf 57727649128457) (lf 8560262142083443769540) (lf 13208364209916567371814)) (node (node (lf 95118293082253) (lf 116557896908816) (lf 95118293082253) (lf 95118293082253)) (lf 35737416605737) (lf 14027432081) (lf 16040960233)) (node (node (lf 5838675991) (lf 116561655005256) (lf 5838675991) (lf 5838675991)) (lf 16845889723) (lf 15101272265) (lf 8523833403)) (node (lf 2214830097) (lf 7121298999747529801888) (lf 6510338127) (lf 3490077))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (lf 8560081976655523119240) (lf 7315529805) (lf 15638257893)) (node (node (lf 12013707411) (lf 126454038577176) (lf 12013707411) (lf 12013707411)) (lf 11879653521) (lf 14430134419) (lf 811059)) (node (node (lf 10330320810210796666888) (lf 125359358771296) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 95507501207548606221221916) (lf 68725987057755) (lf 1139548161054703836)) (node (lf 53330676293657) (lf 117111747322053) (lf 1144037465621479630) (lf 3309867))) (node (node (node (lf 1122313) (lf 3309933) (lf 1122313) (lf 1122313)) (lf 7315365933) (lf 6376005711) (lf 1908905)) (node (node (lf 46732801155093) (lf 105564391079976) (lf 46732801155093) (lf 46732801155093)) (lf 11363464594523139899412) (lf 9003002017000365523092) (lf 1859763)) (node (lf 7969822190145161576584) (lf 139100905906333) (lf 105181121517887267174711324) (lf 1148555360443678910)) (node (lf 24741763391493) (lf 56629748359175) (lf 8302034753247350751392) (lf 3408193))) (node (node (node (lf 84122371432581) (lf 3416479) (lf 84122371432581) (lf 84122371432581)) (lf 7449485359) (lf 53331750412361) (lf 139104127393965)) (node (node (lf 117108257235077) (lf 1638472) (lf 117108257235077) (lf 117108257235077)) (lf 12953526453) (lf 9076798001593970114710) (lf 17114783975)) (node (lf 103914654638229) (lf 1581121) (lf 139103053717661) (lf 3522821)) (node (lf 1026919682631049348) (lf 44535120453701) (lf 13134568226422340206628) (lf 3490121)))) (node (node (node (node (lf 1089541) (lf 3473751) (lf 1089541) (lf 1089541)) (lf 10920940892388331929608) (lf 8560262142083443753096) (lf 131407143297191)) (node (node (lf 96216999387271) (lf 126453501706256) (lf 96216999387271) (lf 96216999387271)) (lf 11215908654132681342992) (lf 15101206673) (lf 15906709713)) (node (node (lf 118207768879251) (lf 126457259802696) (lf 118207768879251) (lf 118207768879251)) (lf 68723839311931) (lf 8265118743802991411352) (lf 17114816731)) (node (lf 4362346521) (lf 869299194036617376) (lf 69825364418639) (lf 3211559))) (node (node (node (lf 1543626759) (lf 3424613) (lf 1543626759) (lf 1543626759)) (lf 385069) (lf 7315496973) (lf 15638257865)) (node (node (lf 7748434236364146507923) (lf 1277980) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959857203) (lf 1531274456545771540) (lf 2056437)) (node (node (lf 1261025489527668744) (lf 126459138850916) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 103916399665309) (lf 68725718605853) (lf 9335178535360133824700)) (node (lf 123705863938201) (lf 125907571875973) (lf 12986944728738600452128) (lf 3211569))) (node (node (node (lf 13745036271621) (lf 3285391) (lf 13745036271621) (lf 13745036271621)) (lf 12685025453) (lf 7449731143) (lf 68726792429645)) (node (node (lf 46732801122309) (lf 126455112319016) (lf 46732801122309) (lf 46732801122309)) (lf 101716973740181) (lf 1540282755446358038) (lf 2007269)) (node (lf 3959660571) (lf 1564735) (lf 123709890977949) (lf 3162371)) (node (lf 55528894341157) (lf 12027736550504854511622) (lf 1013430876934635680) (lf 3522881))) (node (node (node (lf 92919001391241) (lf 3539325) (lf 92919001391241) (lf 92919001391241)) (lf 11879702695) (lf 53331750395921) (lf 69826438291503)) (node (node (lf 117110136348821) (lf 1867876) (lf 117110136348821) (lf 117110136348821)) (lf 106115288604825) (lf 119311441764505) (lf 15638143161)) (node (lf 8117288054694580748428) (lf 1441187619047702576) (lf 9298167940976811344028) (lf 3244301)) (node (lf 1324083581899038726) (lf 12101532526851584983048) (lf 130307766132901) (lf 3244363)))) (node (node (node (node (lf 4630683653) (lf 3277149) (lf 4630683653) (lf 4630683653)) (lf 101716168335497) (lf 181425459019852) (lf 9076843046387410583718)) (node (node (lf 7674638247921714299016) (lf 98966247473176) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12953460911) (lf 6107603027) (lf 1071986469257216176)) (node (node (lf 963853893275631750) (lf 123159530176596) (lf 963853893275631750) (lf 963853893275631750)) (lf 35738221977629) (lf 6376087635) (lf 68727732019293)) (node (lf 6510092321) (lf 55530505183301) (lf 140202833862875) (lf 3375401))) (node (node (node (lf 10134560903) (lf 3359079) (lf 10134560903) (lf 10134560903)) (lf 1532079) (lf 15906513101) (lf 128108608430249)) (node (node (lf 46730922074131) (lf 117658213859356) (lf 46730922074131) (lf 46730922074131)) (lf 12148170899) (lf 121510599237829) (lf 2056439)) (node (node (lf 101715631349909) (lf 139653412798566) (lf 101715631349909) (lf 101715631349909)) (lf 106115557138589) (lf 68725987057741) (lf 1720444884832075870)) (node (lf 106113677861009) (lf 1026932878649892996) (lf 1585320401323032608) (lf 3391797))) (node (node (node (lf 40133852274697) (lf 3391859) (lf 40133852274697) (lf 40133852274697)) (lf 15906218149) (lf 16040730831) (lf 16980484325)) (node (node (lf 117108257235091) (lf 109963242962996) (lf 117108257235091) (lf 117108257235091)) (lf 6936804533563976614036) (lf 122610110881991) (lf 16980549845)) (node (lf 102265051635858) (lf 69823350956079) (lf 123709890928845) (lf 3252619)) (node (lf 125905692598437) (lf 127008023060679) (lf 15436906723) (lf 3342661))) (node (node (node (lf 6198790635083801870468) (lf 3441023) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11745419407) (lf 123709085573321) (lf 16040911055)) (node (node (lf 7822230220957885309074) (lf 109964048269376) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 864792845361676440) (lf 14564384969) (lf 1108019664322756792)) (node (lf 8117414157133615890572) (lf 106115691421881) (lf 1826911) (lf 3408153)) (node (lf 127004935774343) (lf 110514274869385) (lf 9003074085041039229092) (lf 3490125)))) (node (node (node (node (lf 13221568645) (lf 3375457) (lf 13221568645) (lf 13221568645)) (lf 128105521160357) (lf 14631420108) (lf 57731273498697)) (node (node (lf 1812127763) (lf 116558433779736) (lf 1812127763) (lf 1812127763)) (lf 106114751766673) (lf 14430150867) (lf 1007715)) (node (node (lf 18143619768341) (lf 139652204838996) (lf 18143619768341) (lf 18143619768341)) (lf 68723839311901) (lf 16846119067) (lf 1711436586065559612)) (node (lf 53328528777233) (lf 55531042086981) (lf 140202699612375) (lf 3506473))) (node (node (node (lf 13355835527) (lf 3506535) (lf 13355835527) (lf 13355835527)) (lf 4094042157) (lf 15906611405) (lf 15638241481)) (node (node (lf 29139004497941) (lf 138548935098396) (lf 29139004497941) (lf 29139004497941)) (lf 29140480991253) (lf 9003002018649834406084) (lf 2056419)) (node (lf 6789122479188201341064) (lf 139101174472861) (lf 51132995575837) (lf 14093884496544365527102)) (node (lf 864779649611399312) (lf 47834058006599) (lf 123709890961617) (lf 3522869))) (node (node (node (lf 110510650499207) (lf 3187075) (lf 110510650499207) (lf 110510650499207)) (lf 1433647) (lf 16040845519) (lf 16980484269)) (node (node (lf 86321931657349) (lf 126455917625396) (lf 86321931657349) (lf 86321931657349)) (lf 9002857884217955877012) (lf 8191327264458147414166) (lf 16443416757)) (node (lf 33537050976269) (lf 140200686117051) (lf 123709890863261) (lf 3350935)) (node (lf 125906229436549) (lf 963883583378350214) (lf 59930430971941) (lf 3375433))) (node (node (node (lf 9887797121270329483268) (lf 83572547584016) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8781505959783715618958) (lf 14027448465) (lf 16040714415)) (node (node (lf 1237015) (lf 125357211287616) (lf 1237015) (lf 1237015)) (lf 12685107379) (lf 123709622493337) (lf 8523849851)) (node (lf 10551960982613844508686) (lf 106115691389089) (lf 53332690001999) (lf 3522841)) (node (lf 1384489) (lf 119311039013061) (lf 9003074085041038983332) (lf 3391829))))) (node (node (node (node (node (lf 1204357) (lf 3359063) (lf 1204357) (lf 1204357)) (lf 10920688686960707141640) (lf 8560226109437932765320) (lf 13208337187768711561254)) (node (node (lf 112710479126669) (lf 117657408552976) (lf 112710479126669) (lf 112710479126669)) (lf 26941055115281) (lf 15101206729) (lf 16040960177)) (node (node (lf 47830433718279) (lf 117661166649416) (lf 47830433718279) (lf 47830433718279)) (lf 1548349) (lf 123709622395033) (lf 17114833147)) (node (lf 4362346525) (lf 869299194305118384) (lf 8523620447) (lf 3522845))) (node (node (node (lf 13221798021) (lf 3539297) (lf 13221798021) (lf 13221798021)) (lf 8560118005452542083208) (lf 6241755205) (lf 15638257893)) (node (node (lf 14161191059) (lf 138548666662936) (lf 14161191059) (lf 14161191059)) (lf 12953460881) (lf 1744981) (lf 679987)) (node (node (lf 1261025489527685140) (lf 126458870415456) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 106115557187765) (lf 53332555816989) (lf 1139548161054703804)) (node (lf 53330676293649) (lf 125907840344261) (lf 1843297) (lf 3326251))) (node (node (node (lf 22541666164743) (lf 3342701) (lf 22541666164743) (lf 22541666164743)) (lf 7315234829) (lf 7449747535) (lf 15638012073)) (node (node (lf 29139004465157) (lf 109962437656616) (lf 29139004465157) (lf 29139004465157)) (lf 1387141674136010772) (lf 9003002018649834291348) (lf 1728691)) (node (lf 7969822190145161560200) (lf 7084401006900703232156) (lf 105181121531399715324264476) (lf 1148555360443547838)) (node (lf 55528357437477) (lf 56630687948871) (lf 1013431976714764448) (lf 3440961))) (node (node (node (lf 92919001325701) (lf 3441021) (lf 92919001325701) (lf 92919001325701)) (lf 7449468967) (lf 44535523123217) (lf 1135037413527748780)) (node (node (lf 117110136316053) (lf 1736788) (lf 117110136316053) (lf 117110136316053)) (lf 101716973658265) (lf 123709622509781) (lf 17114783959)) (node (lf 121506840682645) (lf 35738356260913) (lf 139103053652125) (lf 3547567)) (node (lf 1368103) (lf 57729796874311) (lf 13134550210374361710628) (lf 3539273)))) (node (node (node (node (lf 4630585349) (lf 3490135) (lf 4630585349) (lf 4630585349)) (lf 10920940892388331913224) (lf 647245) (lf 9076870068535266394310)) (node (node (lf 113261375774854) (lf 139647641436176) (lf 113261375774854) (lf 113261375774854)) (lf 106114751783081) (lf 8265082710607389065360) (lf 15906709681)) (node (node (lf 118207768879239) (lf 138551887888456) (lf 118207768879239) (lf 118207768879239)) (lf 33539064504349) (lf 1794139) (lf 17114816699)) (node (lf 6509830169) (lf 869298094524989600) (lf 8523604055) (lf 3227943))) (node (node (node (lf 2617434119) (lf 3457381) (lf 2617434119) (lf 2617434119)) (lf 163831125229612) (lf 100344827939109294114897932) (lf 15638257833)) (node (node (lf 1220629) (lf 105563585773596) (lf 1220629) (lf 1220629)) (lf 3557187603) (lf 1531270608053633044) (lf 2007267)) (node (node (lf 101715631349911) (lf 138553766936676) (lf 101715631349911) (lf 101715631349911)) (lf 139100906021045) (lf 53332555767885) (lf 1139544861982818492)) (node (lf 106113677893777) (lf 125908377247941) (lf 1585320401457348640) (lf 3227955))) (node (node (node (lf 22541666164741) (lf 3342703) (lf 22541666164741) (lf 22541666164741)) (lf 15906250925) (lf 7449862223) (lf 68726792429613)) (node (node (lf 83418980732527781374738436) (lf 139649252048936) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103916265447589) (lf 1540278906820018198) (lf 2007253)) (node (lf 6107144219) (lf 4362592315) (lf 139103053766869) (lf 3187075)) (node (lf 55528357404677) (lf 118211393167559) (lf 1859683) (lf 3547567))) (node (node (node (lf 110511187435657) (lf 3359103) (lf 110511187435657) (lf 110511187435657)) (lf 12819243183) (lf 53331750363153) (lf 1648378493358686254)) (node (node (lf 117110136283269) (lf 1884262) (lf 117110136283269) (lf 117110136283269)) (lf 12953526441) (lf 123709622509769) (lf 135256306680024)) (node (lf 8117414157133615939732) (lf 1441187619047702560) (lf 9298167940976811278492) (lf 3178773)) (node (lf 1324114368627269638) (lf 12101532530700077023240) (lf 128108474179749) (lf 3260747)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3293533) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 128105521160359) (lf 1695949) (lf 9076870068535266164902)) (node (node (lf 7674638256168252833928) (lf 1245208) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702673) (lf 5704933395) (lf 130857723101360)) (node (node (lf 117657945956486) (lf 125358553464916) (lf 117657945956486) (lf 117657945956486)) (lf 68723839311925) (lf 14967087323) (lf 68726792364093)) (node (lf 18143888220177) (lf 55531042054213) (lf 123710025162959) (lf 3408169))) (node (node (node (lf 11208302727) (lf 3408231) (lf 11208302727) (lf 11208302727)) (lf 12483674284) (lf 14832738501) (lf 1908965)) (node (node (lf 29139004465171) (lf 123155772080156) (lf 29139004465171) (lf 29139004465171)) (lf 102266662445202) (lf 121510599237781) (lf 2023651)) (node (node (lf 119307817394325) (lf 139654889193596) (lf 119307817394325) (lf 119307817394325)) (lf 139101174472885) (lf 53332555702301) (lf 1720444884832075838)) (node (lf 123705863905425) (lf 1026937276696404100) (lf 123710025212121) (lf 3424565))) (node (node (node (lf 40134926016521) (lf 3539315) (lf 40134926016521) (lf 40134926016521)) (lf 12684992653) (lf 14027448463) (lf 15906676941)) (node (node (lf 99516339626131) (lf 117659824472116) (lf 99516339626131) (lf 99516339626131)) (lf 9002857885867424759972) (lf 119311441649815) (lf 16980549813)) (node (lf 119859250946194) (lf 8523358271) (lf 139103322218709) (lf 3260675)) (node (lf 99517145063557) (lf 118210990497927) (lf 1876069) (lf 3211591))) (node (node (node (lf 15944059559941) (lf 3473791) (lf 15944059559941) (lf 15944059559941)) (lf 16040452263) (lf 14027448521) (lf 16040911023)) (node (node (lf 7822230218758660702340) (lf 116561118134336) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 4228358203) (lf 14564384921) (lf 135255501242552)) (node (lf 6375563287) (lf 106115691421873) (lf 53332690034775) (lf 3424537)) (node (lf 95668787273862) (lf 119311039013063) (lf 8707908163813707907236) (lf 3211601)))) (node (node (node (node (lf 11074117765) (lf 3408225) (lf 11074117765) (lf 11074117765)) (lf 128104447385737) (lf 1679437) (lf 57731273498665)) (node (node (lf 5570224147) (lf 117657945423896) (lf 5570224147) (lf 5570224147)) (lf 12953460909) (lf 14698586323) (lf 1007699)) (node (node (lf 13745439023113) (lf 125358687682646) (lf 13745439023113) (lf 13745439023113)) (lf 33538661785629) (lf 9224371956933029675162) (lf 14020088513050138345532)) (node (lf 53330676293661) (lf 55531042021381) (lf 140202699579599) (lf 3522857))) (node (node (node (lf 11208417415) (lf 3539303) (lf 11208417415) (lf 11208417415)) (lf 7315267629) (lf 8707854109071898083468) (lf 15638241449)) (node (node (lf 46731190542357) (lf 139648446742556) (lf 46731190542357) (lf 46731190542357)) (lf 1387141674136125476) (lf 8117540287063797563540) (lf 2056403)) (node (lf 7969714099905612644488) (lf 103915996946589) (lf 68725718556701) (lf 140204578824415)) (node (lf 1008894837687255184) (lf 56630151028807) (lf 123709890961569) (lf 3178813))) (node (node (node (lf 92919001325703) (lf 3219847) (lf 92919001325703) (lf 92919001325703)) (lf 3288719399) (lf 14966972559) (lf 15906480301)) (node (node (lf 99516339658901) (lf 138550545711156) (lf 99516339658901) (lf 99516339658901)) (lf 9002857885867424645268) (lf 9076798002144061571222) (lf 2089207)) (node (lf 85837127663781805736280084) (lf 140200686117039) (lf 139103322218653) (lf 3416479)) (node (lf 810742502202318980) (lf 1035941177416278150) (lf 57731139018789) (lf 3408201))) (node (node (node (lf 9887797121271134814221) (lf 85771570872336) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 1450033) (lf 14027432137) (lf 140203773452495)) (node (node (lf 1677910035) (lf 126456722931776) (lf 1677910035) (lf 1677910035)) (lf 12685107355) (lf 14564368585) (lf 8389615707)) (node (lf 10551960982613844475918) (lf 106115557171361) (lf 69825498701911) (lf 3277083)) (node (lf 26940786663461) (lf 128107668906181) (lf 1892455) (lf 3424597))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x132a49cc3c10995 0x208249dc3c70afa 0x16bc49ec77710b6 0xb5435982de927f) (w 0x3a607481d705ab 0x13324a0c6fd0e71 0x1a7c25549438926 0xd7c11b49458e32)) (q (w 0x1a7c39c494786ba 0x252e432882a9293 0x1dcc3b4880709a1 0x16044a7c12b129b) (w 0x1cbc356872a92a3 0x1cbe2c084d08e57 0x136a4a9c2e305b1 0x201a4aac6e70b3e))) (q (q (w 0x25663ee895790e2 0x207c4adc86510c5 0x257e2d7871912bb 0x5ca4b0c64d0a6a) (w 0x17f24b1c43b086e 0x1d0a2fbc5f70d5e 0xed22fec6b90d7e 0x12f42608655004a)) (q (w 0x127c36a87090e4a 0x5d417f815692cb 0x255c3b9416d82da 0x13324b4c4cd12cf) (w 0x364005496b8d4e 0x131c35884be92db 0x1c9435f84c0897f 0x1c1c39244c78daa)))) (q (q (q (w 0x12b24b8c6d512df 0x1b9c26f49738926 0x25de438886e92eb 0x1c7439c897990c2) (w 0x25f637e858f12f7 0x137626e86b909c5 0x138e07783ab0985 0x1a9c18a80bd0581)) (q (w 0x1cbe082872e92ff 0x23124c0c27303f5 0x1b2c4b7498385e6 0x237c32a88da92df) (w 0x261e35a8724930b 0x24124c4c5d10c05 0x22724c5c5030a16 0x262e4c5889b09fe))) (q (q (w 0x263628585091211 0x263444d85051141 0x26463838728931f 0x264e40388710ff5) (w 0x1ad436f8727126d 0x21943e249958de6 0x260e1788982932f 0x1be637c86ab0ded)) (q (w 0x170a4ccc85f0fd5 0x1b5c4c8499b890e 0x267e438881c933b 0x268e2d989a190de) (w 0x1aa24d2c993095d 0x1bba429c76910a6 0x216c3db49a78d9e 0x20ec428880c9353))))) (q (q (q (q (w 0x26b632486f89357 0x1ff24d7c6a30bcd 0x26ce40f89b190ca 0x201a4dac6410be5) (w 0x26de265899f933e 0x1f2c411c8251045 0x1ed24ddc5b31373 0xf5427049bd932e)) (q (w 0x224c1778898937f 0x1b2c37949839306 0x270e42d87fe9383 0x207a4e2c69f0e69) (w 0xe9425e49c790ca 0x272e38387269393 0x1f0a4e6c2e91359 0x190c37c49cf90e2))) (q (q (w 0x274e35d82d893a3 0x23524eac299046d 0x251c48e49d78a16 0x276e1d284be93b3) (w 0x17324eec2a3071d 0x1b8c49149df890e 0x39c47349e18dbe 0x195439549e391a2)) (q (w 0x279e360872693cb 0x1a4a3c2c7630f09 0x206c3f849e98546 0x27ae11784150f4a) (w 0x241c4f6c6e30de5 0x27c636888d493df 0x2a4f9c2b505b1 0x192437a49f581b6)))) (q (q (q (w 0x1b5c19b872893ef 0x1484183872893f3 0x8bc3ae87a693f7 0x27f624e84c08f4f) (w 0x1ca24ffc6a50bcd 0x1302500c3430dae 0x1072501c5650daa 0x102a502c5510ac6)) (q (w 0x8da503c4090862 0x21943da4a098496 0x283635887289417 0x159c507c65b0e55) (w 0x200c41287ba9423 0x285625782c31427 0x285e41788511001 0x16d250cc5e7095e))) (q (q (w 0x273c4374a1b9366 0x12c24e7c37110df 0x12ca50ec2c50d4e 0x20944014a1b9436) (w 0x288636f86f0943f 0x1bc2511c531114d 0xa8c1154a2585d2 0x28a6325872a944f)) (q (w 0x1ce2515c8711069 0x19543484a2d8e06 0x28c6384851e945f 0x1072519c5210e51) (w 0x1a9c2574a358aa6 0x1e963d2822e946f 0x280251cc6df0de5 0x116c3414a3b8abe)))))) (q (q (q (q (q (w 0x28fe21c8690947b 0x145c520c4370839 0x290e2e585cd08b2 0x8ac522c2550d25) (w 0xa8c1144a478c8e 0xcf41c74a498c8e 0x8d415b4a4b8356 0x293617782e503ee)) (q (w 0x219a4d4c9a910cd 0x26a438e4a4f90b6 0x27d2529c2c714a3 0x14e438e49f581de) (w 0x276e2b189da94ab 0x295e13f818106e5 0x234252cc9790e35 0x297644b8a5b85d6))) (q (q (w 0x218a52fc7c306dd 0x29861b78997932e 0x1ed4531c8650f2d 0x1e6442d87c694cb) (w 0x29a61d485f894cf 0xc8c29c8a51057d 0x29ae35382c094a3 0x16ba536c0a10015)) (q (w 0x26644244a6f832a 0xd544ccc66f082a 0x29ce42d880a94e3 0x29de2658a7590ea) (w 0xdc253cc2b914b9 0x29f60ca8a7b86ae 0x208453fc85b0fc1 0x16cc541c3ef1503)))) (q (q (q (w 0x7dc1098698950b 0x2a263838742950f 0x15c3b087e107dd 0x9b434c47e19042) (w 0x2a3602b887c9517 0x1e8c547c8590ea5 0xd0411b4a918006 0x1e6642d87989527)) (q (w 0x1fb2549c32f1525 0x2a3e20a8003151e 0x16d44aec95d0e39 0x2a5e430871a952b) (w 0x1f7a54cc57f0995 0x8da54dc7fd10ca 0x28d254ec331068a 0x7242f34a358ace))) (q (q (w 0x2a864d08738953f 0x2a8e1ab85870b66 0x178a3adc75d0eb5 0x1ff441584ab0d46) (w 0x10c0fb475d8ebe 0x2a961c885f29057 0x203a553c81f0b5d 0x35c4f9480f904a)) (q (w 0x8260e4820893e7 0x16bc38e83691281 0x1d8440e886110ea 0x132c403880b0ed2) (w 0xda629886fd0926 0x12b2405c7090d91 0x8da554c5330196 0x1c24385841d0cca))))) (q (q (q (q (w 0x28d454e872b0e52 0x2aae32586928ccb 0x1072556c4630d31 0x1bf438e4aaf8cb6) (w 0x271e4e387b49563 0x2ace0e486230bcd 0x143455ac3f70d31 0x2ae655a83dc956f)) (q (w 0x2aee2d789b906dd 0x124c4dbc9b70b5d 0xbbc46988d7034a 0x1bbc37884d505d2) (w 0x2af62ba85310776 0x2af455fc6d111a1 0x9cc0fb86090dc2 0x26cc2d74abd8086))) (q (q (w 0x23941cb818f0966 0x15d41ea853111da 0x23a2560cabd018a 0x1fec3b488070e5e) (w 0x12b424988e89587 0x31429883bb1586 0x2b0436686ee9587 0x1b8455e8ac309aa)) (q (w 0x124c2654abd8c12 0x1bbc26a85a29583 0x2af43a286ad0e1a 0x18242d386e108b2) (w 0x1c7255ec8970c1a 0x26f41b74ac394c2 0x1072562c2c1137b 0x1a6434984510cbe)))) (q (q (q (w 0x7dc11b8213158f 0x1c3438782730de2 0x2af43a1874b0d5a 0x183430480430dc2) (w 0x25764ae85ae957b 0x2b2634c824f0d21 0x1cbc565c99f0b5d 0xd82567c18f159b)) (q (w 0x9cc0fb8ad185de 0x11643a1874b0e1e 0x1bbc37884ff07ba 0x2b4e02189130d9e) (w 0x1be435684d50e85 0x1ab43774ad58de2 0x2b5e3a5874509aa 0x1bbc56cc6cf11cd))) (q (q (w 0xd84182874309aa 0x2b5c13981f705de 0xc160218ad315aa 0x2b4e36784eb0ddd) (w 0x1b2436686670d25 0x84c1b082330602 0x199a180c27305de 0xfdc564c6911592)) (q (w 0xc0437886f90d9a 0x168c1ee84190a32 0x9cc0fb874308b2 0x2b4437843018086) (w 0x7dc18086ad0e1e 0x1c4c2d3804304e6 0x84c0fb43018992 0x1bc455a851984da))))))) (q (q (q (q (q (q (w 0x116435683dd0dde 0x10c180874b0e8a 0x183430486e10992 0x1c3c11b43018c16) (w 0x2af4180830495a3 0xc0630686090dc2 0xdcc182c9970e35 0x2a2c5434abd862e)) (q (w 0xf74545c451150f 0x2b76228869895b7 0x2b8655a8adf87ba 0x2b8e02181f704da) (w 0x25460c7810512a1 0x18343708ae30ddd 0x20943f24ae38c12 0x2b8c1098ae095cb))) (q (q (w 0x1b84377860d0086 0x1d9c3be4ae38c12 0x21b4573c12d0efb 0x2bae56988e695d3) (w 0x2b6430486e115c6 0x2bb613681f695c7 0x18243708ad90de1 0xf544724ad995c6)) (q (w 0x124c1cb88e915c7 0x12aa577c4ad0966 0x2fc4554af1872e 0x207c23185b495e7) (w 0x1c64431875f0d32 0x234c55586fd034a 0xba4177821311c2 0x18243708abf0de2)))) (q (q (q (w 0x289257ac5310c1a 0x270c4334a258da2 0xe4438c84b31387 0x2bde2fa85f90c96) (w 0x200c38e869f0959 0x1eec3b0876310ce 0x287c5774af98f6e 0x1c74577c8ed10d6)) (q (w 0x1bf418b8af715f7 0xbbc10888f311c6 0x314298860b0de2 0x2bf6370860915ea) (w 0x314298831715f5 0x3145774afb8dfa 0x1d543a9800295df 0x192c4f488e28ea7))) (q (q (w 0x1bf457d8aef0e32 0x23cc298860d0c12 0x1d5657a8afd0d9a 0x24c44f4c6cd15ed) (w 0x1a84577c1c10392 0xc5c57c82c1058e 0x1ffc2564af58a62 0xb0443386a70ec2)) (q (w 0x223a57dcaf90e3a 0x9fc153820700a6 0x219c38c864b0d26 0x1ffc3af87610f2e) (w 0x1a9c15d84ad0ffa 0x17ca57ec0c515f6 0xe5c4988aff8d9a 0x124c49183d51222))))) (q (q (q (q (w 0x12cc256864b0722 0x1d8c43388030e32 0xb0c3db87bb0ec2 0x2bbe0628afd15de) (w 0x1c2698a4d0d91 0xfcc21c83b30a1a 0x17d42fc86ef0de2 0x7040e489310d9a)) (q (w 0x200c3b187bb0586 0x1a7c35086fb095a 0xfaa526c4a70086 0x4b257ec4b31536) (w 0x29345774b018eea 0x1b844678af51206 0x183430481e70b4e 0xc043aa85310c16))) (q (q (w 0x293656c8897018a 0x192c0218aed0d25 0x1d863b088670e32 0x14c435384ad0ffe) (w 0x27a448f4aef8dfa 0x2a6257ac1c10392 0x2c0e24984ad1326 0x2bd416187610f6d)) (q (w 0x183430483d515de 0x1bf41dd8b030c16 0x2a2c37c47618a62 0x10c2d3850d07ba) (w 0x1d84253860d0c12 0xc043aa80c5149a 0x1ff23dbcad9112e 0x188c259820b14c6)))) (q (q (q (w 0x6045744a63872e 0xbd4325838b0e32 0x2a2e139826d0d26 0x123c1c581af1161) (w 0x1a4c17a8059086a 0x9cc1368a8b0d32 0x1b8436686f103ee 0xf6c30686090086)) (q (w 0xe2c13981f695d3 0x23d445882a7035e 0x2bbe02980591106 0x298e47e8a6311e9) (w 0xe1a57aca8b03ed 0x7dc582c27304da 0x2ba45778a6315ea 0x182402181e70b4e))) (q (q (w 0xc5c18382b90c1a 0x14c437e8afb0646 0x1d540628a4d0ec2 0x1edc56c88970602) (w 0x298e35384ac8f6f 0x2a2a49fc93f0259 0x7dc582853100b2 0x7244f4890b11fa)) (q (w 0xc5c3b087b70382 0x18240218afb060e 0x1d54298860b0c1a 0x225c06282b90602) (w 0x1d8652686fd15b2 0x230a3dbc4630d21 0xc0456c87550ec2 0x14740564761912e)))))) (q (q (q (q (q (w 0x774364800b0e22 0x2b611a82cb05a6 0x1bc438981f711a2 0x10d433342cb8d9a) (w 0x9b428ec6930d32 0xfb2388c1f70462 0x1c4c38849e98c46 0x192c16585f48e23)) (q (w 0x2512526c6fd0e32 0x17d42fc864b0722 0x293447081f7015a 0x14c438987fd10c6) (w 0xe4455683ea815b 0x7dc165826d0bf2 0x1f7c02c80430776 0x134c26b80ad0ebe))) (q (q (w 0x169c25386ef0a1a 0x1d543b083e30e22 0x182c1808ad9112e 0x1b8402186090c1a) (w 0xc0456c87551186 0x10c38886cd112e 0x2b643aa860d0c12 0x832056c8970602)) (q (w 0x1e7438c8aab04fe 0x1f943af876310c6 0x1bf41cb83ed0fbe 0x238446d80590c46) (w 0x1bc436886cd1182 0x79c37083bb015a 0x1d54298860d0c12 0x1d8444b830115b2)))) (q (q (q (w 0x176c2f0820a815b 0x12ac2d787190242 0x1e543fd881d10c2 0x2c0c54c88070ed2) (w 0x1bf446b84930afe 0x230447088db07aa 0xeec36886cd13e2 0x4aa165c53103ce)) (q (w 0x169c55b44d780a6 0x7dc1368ae3094e 0x1d8405682cb0dde 0x1b841808ad90eaa) (w 0x225c30686090086 0xb2e02c89e8815b 0xc0646a839711b5 0x176e062831715f5))) (q (q (w 0x2392388c7a7109d 0x23423aac8ed072e 0x10a438c476185d2 0x1f9601383b68ec7) (w 0x8da3cfc7670f3d 0x1d9c3de48d783e6 0x27a6548822e8ecf 0x16d24f8c4390765)) (q (w 0x2be41604a4d9502 0x314548c6a11517 0x8ba2edc5db062e 0x270c25647a38f46) (w 0x1a843538aab8e32 0x2b6634e85e2956f 0x1052574c05907d9 0xc9c11b47ed8fda))))) (q (q (q (q (w 0xcfc196823695df 0x223e237888e867f 0x218c255869f0e39 0xfa257ac75f0ffa) (w 0xd8257cc5b51502 0x1140964b058466 0x2c2632a85f4960f 0x2c2e3da88650ee9)) (q (w 0x1f7a586c25103bd 0x252c3cb4b0f9296 0x2c4e12882d89623 0x1d5258ac0c50585) (w 0x1a4c2318a1b0caa 0x22b41098a870a66 0x238c0d286650de2 0x7cc3658043018a))) (q (q (w 0x183444b83d507b6 0x286a58bc6e10c12 0x14cc05f86550602 0x2a1c455869308c6) (w 0x69437886650426 0x10c3708b1711a6 0xf6c1ea860d0c12 0x19960f986cb112e)) (q (w 0x234e36582ef0de1 0x18244698a250cc9 0x21443f146658dc2 0x2bca469c7790fc7) (w 0x2ac15b4af3818a 0x226044825a8157 0xdc258bca9b095d 0x24f42da4b198f8e)))) (q (q (q (w 0x17d258ec12d1637 0x134c3774b1f8cc6 0x2c8637086f089a7 0x1d5457e4b238d96) (w 0x28d457988c300b2 0xb94055851f0a42 0x10c0fb82350776 0x2fc57e40ab8e12)) (q (w 0x230a57ec755115a 0x22ba57ecafd00b2 0x2bf2592c1a50336 0xb243948521146a) (w 0x1c2436480ab05ea 0x118c32d8655083a 0xeec26a8a870d26 0xf6c1ea860d0dc2))) (q (q (w 0x10c0fb826d0d96 0x225c3328ae31646 0x1ce2055c6090c16 0x2ac377460b8d42) (w 0x134c36586090dc2 0x2ae30486e10d96 0x12aa269c9b10ee9 0x1d3400146658a5e)) (q (w 0x2ac478474d8e9e 0x1f141b940ab815a 0x2b8e4ab87b28e9f 0x1de43cdc8510f35) (w 0x1da4403872e95fb 0x1cbe1dd872e8ed3 0xda2591c5330b5d 0x160456743698afe)))))))) (q (q (q (q (q (q (q (w 0x2c52567c5310776 0x2adc4368b278ece 0x134c0934ab78e32 0x2b3c4744b29895a) (w 0x2b3e44b80ab11e2 0x1f1c3bbc85b0eed 0x15fc5658a989657 0x2cb62498b289597)) (q (w 0x2a1a597c7070e89 0xfdc378860d0086 0x2b3c36586ef0a1a 0x129c05586090dc2) (w 0x124c54c40ab8b4e 0x2a1e29988ac87ef 0x244c567c4ff07b9 0x18340218add15d6))) (q (q (w 0x1b8436586ef0156 0x13245704add8c12 0x1834021826d15ba 0x1b2c30486e10dde) (w 0x19bc1a8871095bb 0x2cc639a873904d2 0x2cce0968b0b0585 0x2b8259ac0510259)) (q (w 0x1834021821315d6 0x1b8437886ef0156 0x2b740fb86cb0c12 0x13fc37a40ab8086) (w 0x2b861d885f895bb 0x4b2575c0590255 0x188c1054b378182 0x1a8438e4b398392)))) (q (q (q (w 0x218c59ec2c11677 0x253a3afc75f0f6a 0x267c2d947b580b2 0x234c095486389a2) (w 0x2cfe1d884be91a7 0x23c25a0c0591671 0x2b3a055c0ab015a 0x2b636786ef15a6)) (q (w 0x16bc0578ae7104d 0x2b9e35082c0959f 0x2cf643587bb1679 0x1bc427b850b15b5) (w 0x182402186e10dde 0x2c0a56dc0ab0c1a 0x17a25a1c0cb0a66 0x24a5a2c8251062))) (q (q (w 0x1b3c37a409380ca 0x21c43ca4b478a06 0x2d2e2b284c09693 0x2b6e56d86cb11e1) (w 0x2a2e19180cb1515 0x12b24dec9bd057d 0x25725a6c5e5142e 0x19ba5a7c3230312)) (q (w 0xbcc5a347118e22 0x16040ca89b696a3 0x24e040809296a7 0x1bd25aac28b06e5) (w 0x12aa5abc2eb0da2 0xccc5774b599292 0x105c2288ac895df 0x1b3427b850b07ba))))) (q (q (q (q (w 0x7dc17986f10dee 0x183430480430dc2 0x2d6e56d87130156 0x14725aec503134d) (w 0x2b7a5afc6ef0d9a 0x1c4c5af84f70a16 0x2d6c118826d0086 0x1b84304860d0156)) (q (w 0x2ae437740ab95b6 0x1d143a586ad08b2 0x14640fb827315ae 0x2b1c5684ab98086) (w 0x8cc28e4ad78e1a 0x1bbc1b086cb0d9a 0x11641ee87450a0a 0x7cc1778ad70e86))) (q (q (w 0x1b8430485191572 0x2ac47580430c1a 0x2b7e2cc88ea95b7 0x2b6c56f8ad70e85) (w 0x1b8428c8ab903e6 0x2ac30686090086 0x2b5e28288ea9573 0x1ab43a1845907ba)) (q (w 0x2ae437886f715aa 0x183430480430dc2 0x2d5a304c8f30156 0xe4425f460d8a12) (w 0x1c844e184aa8def 0x2a2a56ac3971573 0x21c44144a8b8a7e 0x163c1ab873895b7)))) (q (q (q (w 0x2d6e35285e495bf 0x1ef44168b5f8586 0x21b443387cf10b6 0x2b763678adc8f7b) (w 0x14fc4b989c30e39 0x2d1a5b0c3230196 0x10d43494b6385e2 0x13ac37a4b658d32)) (q (w 0xf442864b678d9e 0x1a7439e4b6987b6 0x163c268473d8c06 0x1a8c3014b6b8782) (w 0xe241498aee96db 0x2fc4564b6f871a 0x2dce29f897296e3 0x1aec39385ed05ad))) (q (q (w 0x1b4437c86f30d6a 0x2dde31b86f096eb 0xb5a4f6c4f113d9 0x93c39386c10496) (w 0x2de614a838c849f 0x27aa5bdc53f0959 0x1bca5bec14d029e 0x1bc25bfc6cf09f6)) (q (w 0x18525c0c6e10c56 0x2e0e37086270ba6 0x27b25c2ca9b07e1 0x293c4164b878da2) (w 0x136a5c4c71b149f 0x164c26d4b8b8b2e 0x92c16a4b8d8946 0x3f40924b8f871e)))))) (q (q (q (q (q (w 0x250c4c984ac9723 0x16402988829727 0xca419c8236972b 0x2e6614f838e972f) (w 0x8cc15981e105ad 0x2e760d9838e9737 0x23925cfc865106d 0x2c3c1f64ba18c86)) (q (w 0x19ac33689ea9747 0x2e9e3518606974b 0x27425d4c4870819 0x18ac37c4bab8a0a) (w 0x25664ac83ec975b 0xf044b98993099d 0x14fc50e4baf8926 0x2e6250ec0cb0646))) (q (q (w 0x270c38f4b998666 0x20b25d9c4b11763 0x293c2f2482d90b6 0x293e32781c70e3e) (w 0x178a5dac8251061 0x192c3934bb7942e 0x2eee31b88ec9773 0x1ff241dc8511075)) (q (w 0x11e42e54b9f973e 0x11e42cb85ca977b 0x164c2a685c6977f 0x20d65a488349783) (w 0x2872401cb451005 0x20ba50ec8010f72 0x14245d6482f90a2 0x2d16136838c90a3)))) (q (q (q (w 0x1ca45a4c6c105b1 0x12ac2578521015e 0x1b045dc85e89787 0x2ee616f82d90382) (w 0xb525e2c3910bcd 0x1c9a5e3c0190036 0x2b6c4034bc98caa 0xf041cb84cf0bce)) (q (w 0x9bc50448078ba2 0x2b6e01c86149413 0xb6416f82b31411 0x39c26142df871e) (w 0x2f3635e87449797 0xb5a5bcc94716f1 0x1d0a5e7c6af0d8a 0x1b1416d4bd18ce6))) (q (q (w 0x9c43a24bd38d5e 0x18e4243869897ab 0x1d6e3ad800297af 0x57c0b0807916f9) (w 0x9ec34b4bd9830a 0xfc25edc295071a 0x5dc0af4bdd80ae 0x216c40487830996)) (q (w 0x5de3fe87ff10ca 0xd223c1c35712f9 0x17443024349846a 0x1ffe58982da8ffb) (w 0x4624bec59912e9 0xfb2589c007000a 0x1f3c3e64bdf962e 0xf042e886068f9b))))) (q (q (q (q (w 0x2b7c53a84cc97c3 0x1d1253ac6fd0b1e 0x2ed43bd4be395a2 0x45c0048112976b) (w 0x45e42d88388227 0x171a41cc5570981 0xcac11b485b8aea 0x32c5bd4be58676)) (q (w 0x8c411a834a97cf 0x2e4e2498b928697 0x3940a3801d0985 0x1e2a5f4c6b90d56) (w 0x29644a0478b8f9e 0x200e40184aa94b3 0x2b7a5f5c52110b5 0xc744564bed8dfa))) (q (q (w 0x19ec5684bef91e2 0x273a568c74b0e8e 0x17ea4e7cbed06ae 0xe225f8c7250d7a) (w 0x1d2a16fc33705be 0x4623a4c7490d6a 0x163c4a04119856a 0x7c12981e08e97)) (q (w 0x2b4e3718ad2803f 0x29a25b3c6e316cd 0x1b4c58f4a698db2 0x24e0d48092963f) (w 0x2f2a570c6d915c1 0x18745f04bcb8dba 0x2dae0828b6a97c3 0x93a5f8c6d317e1)))) (q (q (q (w 0xa6c523424f8682 0x2d3e29c8b4e948f 0x2ee25e1c6d71785 0x1d640014bb98dae) (w 0x1d463a880028eb3 0x5a001c7570005 0x1e8411740178eca 0x9263d48248845f)) (q (w 0xac23abc7af0561 0x1fa420a42b18f62 0x1e863f584148ecb 0x10523d4c7ef0829) (w 0x1fcc20a47af8fe2 0x10be3fa842e882b 0x1aa23d8c8550d51 0x21c43c446a990ae))) (q (q (w 0x92643282488f13 0x1dea3d8c8650f61 0x2094217477b904a 0x1e1e3e78786885f) (w 0x8ba00bc7cf002d 0x21743b2422f90ba 0x1dae42f876a8ecb 0x1e823a8c85f0ea1)) (q (w 0x21643c747a190be 0x1f3e42c87d88f1f 0xa3abc8590ead 0x21343d44003909a) (w 0x1f4e40d87d28f53 0x1d623ecc81b102d 0x206c3d747599036 0x1e063e087808f5f))))))) (q (q (q (q (q (q (w 0x93a3c9c7c10f25 0x10644b2424f8dae 0x1fa60ca8aa28f83 0x2d7a3f5c61d100d) (w 0x19e420e47ef8392 0x7242f447f18bfa 0x7244ff82be8fe7 0x1fc42cd841c8feb)) (q (w 0x1304263849f0cb6 0x22f23f8c6d50aae 0x27a2403c315062e 0x103240bc2af055a) (w 0x121c40dc6390752 0x1ffc00d81e0904b 0x252c3fa484d85b6 0x5dc5d747f59416))) (q (q (w 0x124c065832317ce 0x1ca20bbc53f0782 0xad416d485584b2 0x191c205485783b2) (w 0x10a44f54859890e 0x21762f285e7047e 0x2a243a3827b06c1 0xf0c3a9485f8e0e)) (q (w 0x219626684d10936 0x21c649883971221 0x22aa4b2c35711e5 0x170a455c317063a) (w 0x2a8e2cd89ff88f2 0x13125afc35f0719 0x3f42704bf38722 0x2fde01182d697eb)))) (q (q (q (w 0x8dc5cdcb9b0566 0xe3c1c4824f04de 0x1f441d0424f85be 0x125c24a8a8e97f3) (w 0x2ff605f84b297f7 0x2ffe29980bf1435 0x4b4269c4d30965 0x300e29980bf1803)) (q (w 0x179a526ca4d07e1 0x2bc35182d50382 0x26c44a584b30956 0x26c451b82c0980b) (w 0x2a4457d4a379416 0x1b3c27586f29523 0x7ac4f44afb8dc6 0x1c1c3a34c0783d2))) (q (q (w 0xcdc36b824e9813 0x8c12a81e0849f 0x1ca436082d705b2 0x2e6c16c4c0b8e56) (w 0xa4c11b4b9b8566 0x15e45164293853a 0x28b635f84e0853b 0x16ba606c0bb0259)) (q (w 0x940794c0f8af6 0x304e29184149823 0x305644081af1159 0xa7460bc9a10b5d) (w 0x12aa60cc5230af2 0x15e42d74c1b8a46 0x302260fc523183b 0x148c6074c218dce))))) (q (q (q (q (w 0x2d407f81269847 0x25dc4a484ac984b 0x16bc40f881d1362 0x30a62ce841c984f) (w 0x1dc2615c70b0e51 0x149c60e47718006 0x22e21d808a983b 0x2552616c0ed0981)) (q (w 0x153c20e4955879e 0x30c62b089c8985f 0x1cd2619c0b10eb1 0xe5c1f8487790ee) (w 0xd6439c4c3580b2 0x11c081812a86b3 0x2fd65fa812a986f 0x30e643d878b02f5))) (q (q (w 0xc9261dc5310b69 0x13a426043258f7e 0x30f6380871c8f7f 0x1cda271c6dd09c5) (w 0x2a3a61fc26104ca 0x251c6104c418206 0x1fda621c9cb0cba 0x21043294c458f42)) (q (w 0x311e11f88418eca 0x1eae146822f0f55 0x136a624cc4508e1 0x194a625c6e907aa) (w 0xf3c20e4653847e 0xe843ad87d4879f 0x310c4794c4d802a 0xbe43ab87a29887)))) (q (q (q (w 0x313e2e887b08eaf 0x1d72628c23d0e41 0x30f2629c64d073a 0x2b6438c4c3d861a) (w 0x27aa62ac64d0842 0x1dc40684c578af6 0x1dc60c785ae81a3 0x4b262cc0310c0d)) (q (w 0x180a62dc04f0186 0x112e225844f889e 0x317619b83351179 0x1a62017c02f18b1) (w 0x17442f14c598ce6 0x318623287ec98bf 0x30dc09580ff0ea1 0x10f42cf841c98c7))) (q (q (w 0x26444e58c430a2e 0x238c47986d7066e 0x2c42a24c4391e2 0x1ea43a98815016a) (w 0x12743df4c658fda 0xb7436087288f7f 0x31a62158c4698cf 0x194c423c7a7108d)) (q (w 0xd4438287388ca7 0x31b621585e298d7 0x1efa633c6d718cd 0x122c20347bf8dba) (w 0x31c6325872498df 0x1cd2639c05907dd 0x31d62c185b3088e 0x31de327823d0e35)))))) (q (q (q (q (q (w 0x1c6a63cc35106dd 0x9c0054ad995b2 0x239c3df88e498f7 0xc341a7836e8f7f) (w 0x31fe32e81e098fb 0x27e05a809f0959 0x26fa628c23f18a1 0xdc2640c49d09d2)) (q (w 0x3b43df4c8386a6 0x49a3dfc8ad11ce 0x2bf41074c858ef6 0x1a7463a4c87825a) (w 0x5cc00381569913 0x16ba0b9c01f03c2 0x7042f4417982f2 0x323615388809917))) (q (q (w 0x7ba647c84b0cdd 0x3fc6204c918f1e 0x324e33c8a889883 0x1b5c1a0865d1395) (w 0x10842128944992b 0x30dc6128a8e8843 0x19424a2cc5b1846 0x27a2422c7af108a)) (q (w 0x31f462d8c37184a 0xa1414087cd0efa 0x108422289ea992f 0x16d42d78c23187a) (w 0x325c402882710da 0x325e29882850502 0xd4c64cc31b13d1 0x31f462d8c37184a)))) (q (q (q (w 0x1f343be837106e6 0x326e29885af104e 0x2a4a64ec93d0255 0x327e4ce8a890cf6) (w 0x1e9263cc30d18f1 0xfc2650c281050a 0x31e2540c5b31502 0x25dc39c4ca38f9a)) (q (w 0x265c63e4ca58f86 0xc6c1a989eb187a 0x1ddc3e3837306e2 0x299c1064ca7928a) (w 0x1f341b74ca986e2 0x2a0e54185b49957 0xdba656c1eb0c0d 0x31ac4f54ca5994a))) (q (q (w 0x32be24a84aa98d7 0x32c63bb87c706dd 0x1cea659cb2b0259 0x21bc39d4cb592ee) (w 0xd5c6134cb786e2 0x32ee1ab8cb69973 0x2f8a65ec94715a1 0x2f8e14f8295128e)) (q (w 0x82a65fc39b07d9 0x8fc2f24b119622 0x13a424e8c4a9983 0x330e33487349897) (w 0x18543078277046d 0x1ca432e86bd0e16 0x19d420e4cc58e56 0xc1c1a68386998f))))) (q (q (q (q (w 0x18b41ea840a9993 0x333623f841c9997 0x325c64d4ccf88ee 0xed2668c5871937) (w 0x334e26084c3086e 0x2ac266ac00701b6 0x1c2c3934a6194c2 0x10466a811099af)) (q (w 0x127427584df09b6 0x239266cc6e30da2 0x305c4a04cdb80b2 0x33762c38936982f) (w 0x185a66fcbb50259 0x32cc1b84ce18cee 0x2a4c32e87269967 0x1040884ce3846e))) (q (q (w 0x1eba672c4df09b6 0x29342bd858508d6 0x8e42988c9b0f4a 0xd4c6108ad111e2) (w 0x2b461a68965069e 0x11ac3e58823194d 0x29341b8857b0b0a 0x15ee2988c971936)) (q (w 0x28d2526c5670839 0x23c45448c9f0cf2 0x2b4460188ad0af6 0x15ee37188ed0c46) (w 0x20841e68a7f07d9 0x316c63189450fae 0x9fc34c43cd986e 0x1f1c39d83710cd2)))) (q (q (q (w 0xf343b9877712ee 0x119423185ff0c56 0xf362c38a8108d6 0x30dc6128c5b0ea5) (w 0xdc463485ae8faf 0x252c3e388210bc6 0x1fb43eb87750eee 0xf3447785d11832)) (q (w 0xf36540846508d6 0x15ec479858719a2 0x3364473875515a2 0x23b431186e30236) (w 0x25722bdccdb11ca 0x2b462c389458dfa 0x2b3a2bdc57b11c5 0x2b3e25e84c30a42))) (q (q (w 0x258e07689630839 0x22b45f7853912b9 0x1c3c0ab8963186f 0x55e38986c90df6) (w 0xb440ab89cb11e1 0x10e421b84c1059a 0x18ac2ea8acf083a 0x16742cf8afb15a6)) (q (w 0x13ac66a85750dc6 0x25720abc6d1093a 0x130c29080ed17de 0x23c24b1c8f1097a) (w 0x4442704acf986e 0x16941da8459000a 0x3b42608517086e 0x23c437e8963159e))))))))) (q (q (q (q (q (q (q (q (w 0x127466a85750b4e 0x1df45fa496391e6 0x1ce42d2887b08b2 0x2b3e2ba86fb0a36) (w 0x1422f81f904f9 0x1a1428b83b5083a 0x1ca4261865b0d1e 0x2bec16482cd0e4e)) (q (w 0x1b24159836319c6 0x2b4c31585d5159e 0x55c479896512c6 0x1b8c36885a70236) (w 0x55e275849d11c6 0x7e62608a410985 0x16742cf8a4d1339 0x25941e6427d8686))) (q (q (w 0x326c478827d11e6 0x300c45686230aea 0x238c0ab88e70eaa 0x7f4472857b11da) (w 0x1af4308415799b6 0x9f631586730e86 0x2ac3a186bd0c1d 0x9f6315827d0ce6)) (q (w 0xb2629c831d1585 0x1eba182c30506dd 0x1fb21b1c5830af2 0x309a1e6c5830af2) (w 0x306a2bdc533017e 0x299c1b54963892a 0x290665a881c933b 0x293624e84eb0981)))) (q (q (q (w 0x2842561c9b90b5d 0x2bf40954acf8686 0x2fd629085ae95fb 0x16d260dc5310b5d) (w 0x11bc61a4c3788da 0x239a631c7df182a 0x8da634c2e515f6 0x2a0264dc29f052a)) (q (w 0xe3c60a858708de 0x22b419a8b9b1936 0x300c378861b03fa 0xb943688059072e) (w 0x318a634cc6911da 0x326c298838f180a 0xd940fe8b9b1886 0x318e02c83971806))) (q (q (w 0x300c63183351159 0x239c4768059072e 0x1b8c378861b15f6 0x251a631c2e50da2) (w 0x318c4724c9f992a 0x59c0794c6382ae 0x1b8c63488e4994f 0x16ca0abc15718c6)) (q (w 0x23c2631c12d127a 0xc1c57a4c698a62 0xa9c1c74cb5980a 0x55e0c7815699a3) (w 0x10224cbc99706e5 0x7da66cca070772 0x336e30a860f04ee 0x102a58cc7771631))))) (q (q (q (q (w 0x101202ec05d0916 0x1012673c40b003a 0x36c2614ce98772 0x33b64d984ac99d7) (w 0x2fdc16c4cef8b5e 0x14cc50088ac97ef 0x190c3774cf18a42 0x13d437186d119e7)) (q (w 0x268439a415782ae 0x1bf439a4cf58b5e 0x33e633c8ac899ef 0x25c267dc67b0e89) (w 0x23a267ec65b0ac2 0xcfc16c415782ae 0x161c65d4cff81da 0x340636f86ee9977))) (q (q (w 0x1432681c9a11281 0x31fc16b4d058c86 0x1ad435d872717ee 0x31fe1418c8297ef) (w 0x341e1ca864d0bc5 0xed2684c3bb09b5 0x16142d94d0b8872 0x112c2d94d0d88ca)) (q (w 0x20c450f84aa8897 0x111c22186029a1f 0x19c2225c44b1a23 0xa241b946719092) (w 0x344e2ce84da9093 0x1cc430786090c21 0xc5c38d46098dbe 0x345e22d83de9a2b)))) (q (q (q (w 0x10422c84d907b9 0x1b8c27b86f289b3 0x15cc20c856c9a33 0x15ce27f89d08adb) (w 0x68c68dc46f0b65 0x2c8e0cf8b229a3b 0x172a236c46d0b61 0x11641f0447588ea)) (q (w 0x348636784c29a3f 0x2e3a030c0610015 0xb7a5c7c9470666 0x195439242df8dae) (w 0x34962ab84be9a47 0x1c24693c6d31a45 0x1a743518bb29a53 0x12c650f84b09767))) (q (q (w 0x1c7c2f1869f1062 0x19cc5f14d2b9766 0xe41ef4d2d8dca 0x34c6240841c9a5f) (w 0x28e256dc03715b5 0x1332699c5090d9a 0x272a69ac5af133e 0x19ec5f283870d0e)) (q (w 0x1bf45a74d37965e 0x19743954b4f8b0e 0x34ee34f895c9a73 0xf7a69ec065028d) (w 0x138469fc4df08b2 0x1be26a0c6e3094a 0x1b8c4e04d438c6e 0x351e4a383889a8b)))))) (q (q (q (q (q (w 0x17bc0f04d499732 0xd40a34d4b804e 0x1f441d14d4d8282 0x2e9c49c47d18e9a) (w 0x19640ed85f4974f 0x200e1cb88029a9f 0x1842342c6850e85 0x2bc2055c60f0156)) (q (w 0x17d26a8c9391326 0x255c2664d538ba6 0x189c2e98afe9aab 0x356624e84e09aaf) (w 0x1fa440e869f1aa9 0x327c69b47e98b66 0x35562318696993f 0xe5c5fe4d5b8c96))) (q (q (w 0x35763668b7697fb 0x15944c84d5f8dbe 0x2a8655085ae9ac3 0x1b8431385d30155) (w 0x1b8431386f09ac7 0x359e34783869acb 0x1d6a6b4c2431081 0x21946b5c101020e)) (q (w 0x14326b6c7ed082a 0x35be37886f90d9e 0x1b3432a898716ed 0x6bc149838e96ef) (w 0x35ce32186f09ae3 0x9e40f08bc70129 0x13d41ea8404978f 0x35de1c884bc9aeb)))) (q (q (q (w 0x352a6bcc49d0979 0xe5c50c4d4b8ffe 0x35f62e8861d1af7 0x7824fec4e713f9) (w 0x155c3954d7f8c6e 0x360e243869a9b03 0x12ca6c2cbb7095d 0x126469a4d87872e)) (q (w 0x362e29285771b13 0x314618d8c5106e5 0x13bc6c6c4870b95 0x277617089dc9b1f) (w 0x1302642cc850f75 0x1b3c6c8c4bd004a 0x300e0cd8c029b27 0x14cc269c4d3024d))) (q (q (w 0x31ea6cac0bf0336 0x31ee16a82d9056a 0x13126cbc0bd024d 0x15fc5914c7b98f6) (w 0x366633d87489647 0x366e24384ef0b85 0xeae07583ab097d 0x367617381d905a9)) (q (w 0x2f225e8c6e517a1 0x1b6c42b4d9f8da6 0x368612a81de90af 0x292a6d1c33d0e55) (w 0x1ba44df4da58546 0x369e19e8728937f 0x130a6d4c5f10989 0x339c6744dab8752))))) (q (q (q (q (w 0x1c1c19d872699d3 0x27da6d6c6630da6 0x11ec2e549f785e6 0x36c63b388329b5f) (w 0x13826d9c967024d 0x5026dac4df08b2 0x36de17885090372 0x36e637184eb09bd)) (q (w 0xb626d9cdb3099d 0x190c6804dbb85d6 0x214c3d982c09b7b 0x370617282d89b7f) (w 0xdca6e1c2f11a31 0x1b843774dc58f9a 0x1b2c27d88389b8f 0x130421b84c29b93))) (q (q (w 0x373615282289b97 0x1d226e7c59f1b71 0xa2c1b84dd18cf2 0x36ee3688dba9ba7) (w 0x14246eac2f10df1 0x20f457282ca9baf 0x376631586ee907b 0x189c6e34ddb8dc2)) (q (w 0x377e0c6812a9bbb 0x137a6f0c6370ddd 0x13ac6f1c4db0082 0x1bba6f2c6e3093a) (w 0x10726f3c6cb0dc6 0x138426e84530946 0x1b8c27a840b140e 0x1bba503c037007e)))) (q (q (q (w 0x17326f4c6e309e2 0x1b8413e4deb8902 0x1b3456d8cd884fb 0xf6437786af0d9e) (w 0xf6637080050c62 0x1abc304c6730c11 0x37b616785f495b7 0x37be32a865b0769)) (q (w 0x37026f8c0550255 0x142c4fb4dc18da2 0x36ae36c8daa93ef 0x127427486d51861) (w 0x1b540708b4a9863 0x13b624e84ed1697 0xee46f9c4770819 0x283635f8a0c9beb))) (q (q (w 0x378a6fbc3071421 0x363a6fcc6b50d7e 0x6341b74dfb8b32 0x37fe19b89dc9bfb) (w 0x380607383a9097d 0x1302701c5990b85 0x195466b4e058942 0x381e339869099af)) (q (w 0x36aa704c26f0d2d 0x164c5184e0b8942 0x3f4022813e9c1b 0x114c22a87489c1f) (w 0x384e32286f89c23 0x1bca70ac4a31bc5 0x185270bc6e309ea 0xf543718cdb140e))))))) (q (q (q (q (q (q (w 0x268c39d4a078c62 0x1aec37582d89c33 0x1b3c0708a4c9c37 0x21e04380969c3b) (w 0x387e36882e50de1 0x1a62710c34313c9 0x11543494e2388ee 0xea42024e258d36)) (q (w 0x19f43494e278c72 0x38ae0cf836e9c53 0x1a5a716c3df09b5 0x14047004e119c22) (w 0x35e61d48d789c03 0x17ca717c4a309bd 0x36842f94e318d86 0x1ac43618da18bf2))) (q (q (w 0x35606a8e0a9c67 0x132a705c1ad0281 0x1c1c6914e358b1e 0x140c3794d238da6) (w 0x14846384e378d9e 0xaf43d84e398bc6 0x38f636586f09c77 0x12f256dcadb0de1)) (q (w 0xb6a71fc5570daa 0x1692720c0e70dba 0x18ac71e4e438832 0x76406982da9c8b) (w 0x166c64940d38db6 0x391e25c85f89927 0xee2724c31706dd 0x392e2028ce70872)))) (q (q (q (w 0x33e620b847919f1 0x39360ec82b305ad 0x2752727c3c707ed 0xa4434949d5851e) (w 0x39463958a9d0cee 0x394e0f982910451 0x1b8428586cb0de9 0x116c01c83e09cab)) (q (w 0xee272bc405081a 0x183a25dc0250976 0x8041f64e598dca 0x320272dcbe10782) (w 0x1b9430b4c818dd2 0x13ec4d34e5d8ce6 0x14c437e895e934f 0x397e01381de92bf))) (q (q (w 0x39862fa8aff04a2 0x19544f287250d7a 0x22be1a188ae9cc7 0x3996115826d044d) (w 0x180c303826703d9 0x14c437e8cf49ccf 0x385e3688e169cd3 0x39ae05c80cd0eb5)) (q (w 0x383257ac53115e9 0x8da706c54b0946 0x1ca4392825905f6 0x29416682b69cdb) (w 0x365e0c18d96859b 0x35e240bc8170581 0x128c6894d798db2 0xc8c52a4d138dce))))) (q (q (q (q (w 0xc8438e4a558dfa 0x27262aa89c89cdf 0x1faa738c4430795 0x26ac26847eb8926) (w 0x2572739c3c117c2 0x49a73ac539063a 0xf044a84cb19962 0xa2c6594e7780b2)) (q (w 0x142451c4cb380a6 0x39ee2818bca9cf3 0x179273ec35706dd 0x27142664e7f8c96) (w 0x3a06029812c938b 0x2c7a741c65b1395 0x1b9459741db83b6 0xbac68c4e858ce6))) (q (q (w 0x19143784d198da2 0x3a262788a389d0f 0x3902745c2eb1c6d 0x1cd2746cb470d76) (w 0x3a4637e8e8f8afe 0x33824b9c53112e5 0xc9c7264ce183e6 0x2bba170c2e10db6)) (q (w 0xc9e6a48b9916f2 0x2de6308845b07b9 0x34025ccc6791c45 0x2d1a6a4c6cf09fe) (w 0xe12711c6e10c56 0x142437c43858546 0x3a5628286ee9d27 0x28a2283c50713bd)))) (q (q (q (w 0x285c57849df860e 0x3a5e2af87289453 0x131274cc4b51aad 0x2bc37b4e9b8d7e) (w 0x3a762b287288def 0x173274fc67b17c9 0x108c2a24ea188a6 0x121c27c85cc9d47)) (q (w 0x110c34f8a989d4b 0x18ac56d4ea798ea 0x1826315860895b7 0x295e6c18a570b99) (w 0x1a0a754c2f11381 0x1156349869b08aa 0x1a6a755c0270765 0x20e2756c65b0902))) (q (q (w 0x20e624e86d509ce 0xe3a757c33d1421 0x10dc25d4eb1860e 0x3ace36589ca8977) (w 0x36e2526c6cf1499 0x1b7c4e04db9893a 0x13a62748d789d6b 0x387a06ac50101a9)) (q (w 0x1b9456d4d798dbe 0x209627c882495b7 0x373a055c6e10155 0x1b4c66b4dcf893a) (w 0x394e3178e5299af 0x393272ac6311ca9 0xb9c0694e4d8db6 0x386e3558e1a81a7)))))) (q (q (q (q (q (w 0x3382746c2eb1d19 0x153c3e04ce18c5e 0x335636e8cd48f83 0x31fa6a0c0091a81) (w 0x188c61a4c7f8322 0xb260cf82c8986b 0x34c267fc6dd19fd 0x1aac5fb4eb788f2)) (q (w 0x302e36b8c0a97ef 0x31ea65dc1951975 0x1b347314c7b8dba 0x32ce0d08cb29cc7) (w 0x338a5ffc19b17fd 0x66c2bd4ce38dae 0x1fa62bf87e88af7 0x3ea728c62f1ca1))) (q (q (w 0x185a07ac0f5000e 0x34a07dc6130d6e 0x128466a40d3856a 0x185e29d8c528c27) (w 0x3152629c6371cc5 0x14ec2104c558846 0x327e36b8c9e8843 0x3356204802519b1)) (q (w 0x5c2731c0630015 0x329a0b8c4370876 0x12aa653c0050012 0x12c5fd8e6b1826) (w 0xfa41f6846b08ca 0x14bc20a4c13819a 0x174454f4eb98a46 0xc4419087aa953f)))) (q (q (q (w 0x30ce05d8c329d77 0x36a2710c55f1c41 0x1ca43958c670d7e 0x36a607683430aca) (w 0xff434c867d0839 0x7841da821d0432 0xb6411b80270872 0x1c2412a84c1098a)) (q (w 0x1cac35f86c10e16 0x3b41a18a0118ce 0x226a10ec6d50aca 0x12ba546cb95151a) (w 0x7441614b959c76 0x7ac023820a9d7b 0x284e50982c69d7f 0x1c9c2908307095a))) (q (q (w 0x154c5004ec18e4a 0x191471e4a018e12 0x3b161fe86909d87 0x179a5cfcb9f17c1) (w 0x1f8c4178ec79cb6 0x2bc43fd88011456 0x1caa764c5d10926 0x352c7204ecb8872)) (q (w 0x1bcc35c86bb1796 0x352e28182eb01ce 0x17d4720c4371d55 0x19545bb85f31d9b) (w 0x12bc7358eb89d9f 0x4042674ed195e2 0x179a769c3c10936 0x250a76ac2c31b62))))) (q (q (q (q (w 0x2dea76bc12712ce 0x1a84353871d1386 0x9c2f783b49db3 0x3b6e02f800a8bdf) (w 0x1744301c3c10c05 0x19741a0872a9dbb 0x152c2ad841c8683 0x121c27c85c29dbf)) (q (w 0x4ac04d8c4c9dc3 0x4042664ee3825a 0x2400280f89dcb 0x3b9e1e38a8e81f3) (w 0x3ba64a184cb0202 0x1392775c3c1099d 0x12aa776c6e70946 0x256c4d8853b0ec6))) (q (q (w 0x1c7400a8c988ec7 0x256c4d884ad0956 0x32660718d3c802b 0x248e2c385811245) (w 0x3ea69ec5391159 0x267c2684eef8d02 0x6240c9887e933f 0x3a8675085c68327)) (q (w 0x1fba778c4e71c7d 0xc6c38e4ef39296 0x21260d088489deb 0x3bde38185890e69) (w 0x107277cc7db0795 0x131223dc48308f6 0x377a77dc6af0d86 0x108c2d74ddf820a)))) (q (q (q (w 0x118c34d4efd8b66 0x3c0623289ea9dff 0x227a6fec3571bf9 0x23ba781c4eb0a06) (w 0x13dc44e4f058dc2 0x6545624f079226 0x3c261ab85870c16 0x3a8c3d4c7a91029)) (q (w 0x5f4016875a902b 0x31c0ad80b702f6 0x5ec016817c82b7 0x3a8c05c8e6b02a2) (w 0x1d943c0881302b6 0x16cc77e8447082a 0x208c3e187890b5e 0x1e440f6402d8f96))) (q (q (w 0x56e04d802f0eb2 0xf0c33787531095 0x5ee49c8a99089a 0x111e624828913d5) (w 0xdba409cf031e0d 0x1ce43828f09005a 0x1cec0ca8941053a 0x8aa016c58706ae)) (q (w 0x21ea425c64900e6 0xd5c0168cab9956 0x1b7c479402d832a 0x2a22781c6f11d47) (w 0x23cc4788f078dbe 0x3c2e27889c09e13 0x33ba786c57f184d 0x35ea787c5770a46)))))))) (q (q (q (q (q (q (q (w 0x1b8449a4d7b8ba2 0x11fc3484f118dbe 0xef41f44f138cb6 0x2e5c5ce4f1588ca) (w 0xb142ec8bb2973b 0x6bc1c542c58d4a 0x2ece32a869a8bb3 0xb0a765c4371d95)) (q (w 0x3a7c5974f178392 0x3c6632689ea9d3f 0x3c6e114801b0445 0x3c7606280bd1165) (w 0x3c7e0dc84f30b99 0x178a790c8d701f5 0x20c0484ba39746 0x3b5a041c0650526))) (q (q (w 0x3c8e0c68293820a 0x3c961188235068d 0x2a3a793c1030ea5 0x14c45374f298726) (w 0x163c08284cc9e57 0x3cbe01c83dc9e5b 0xf2a798c1c9041d 0x51a1e5c7ed0f9e)) (q (w 0x2e923e7c1450142 0x162e39b89410b16 0x4a239bc0c50251 0x7241634f338efa) (w 0x3cde1cb8ec89e6b 0x17323dac3c10f69 0x1d6c77c41bb8376 0x17d472f85f29df3)))) (q (q (q (w 0x3cee24d87b09e73 0xf726efc0591bbd 0x3bc279ec4f10a0a 0x12746c84ef1893a) (w 0x131279fc5570daa 0x1041f04bc5978a 0x90412285e49e83 0x3d0e15a82d68483)) (q (w 0x1e9a7a2c0c51e45 0x24e27a3c3090626 0x3d264ab89771292 0x3d2e15682af180d) (w 0xf327a6c5310bb5 0x16465443cd8ea6 0x378c7164f4f834a 0x1f6e3ad87da9c5b))) (q (q (w 0x2a7a7a8c66d0f45 0xf045d34f53872e 0x3d560d28370974f 0x3d5e2ba81051285) (w 0x3d660c68105129d 0x3d6e35586bb05ad 0x4fa7aec059041d 0x2e9a7afc4e11a5e)) (q (w 0x21625d3c9571456 0x10c0fd4f6189f2 0x3d963108ec89ec7 0x3d9e10488350ff9) (w 0x3da6257839f1dd1 0x3baa7b5c3170059 0x7041154f6d92ae 0x399c3ac87909edf))))) (q (q (q (q (w 0x3dce0e082c69ee3 0x45c49c86a30c05 0x15fc748887514e6 0x3dd62bf85aa822f) (w 0xfa27bbc0c5146d 0x24e27bcc5e3161e 0x2b0c1b94f7b8d4e 0x270e4e18af09587)) (q (w 0x72415f4f7d8e32 0xdcc533820e9eff 0x3e061cb84ae94cf 0xfc42f380451edd) (w 0x3e0e0598a8e9edf 0xafa7c2cba50e69 0x3aec3d58f87855a 0x160c33587349d77))) (q (q (w 0xe5c2948cae9f13 0x71c142820e995f 0x311662284729f17 0x11ac1f884270b69) (w 0x39260d28e489f1b 0x1e927c7c39507d1 0x2cfa7c8c35506a2 0x148439240eb81d6)) (q (w 0x3e4e2468696967f 0x18127cacc1f1081 0x14d461b4f978d3a 0x31fc23489ea986f) (w 0x26be1cb89ae88d3 0x69c6e94c7f95e2 0x3e6e0f282249f33 0x3e7602381070251)))) (q (q (q (w 0x12aa3edc7db1ce1 0x113a636c39d18da 0x33da227cee9078e 0x39c62c684cb089a) (w 0x124c3a9844f0fd9 0x2a22227ca2b12ae 0x150a7cfc6730dca 0x193c38d44138826)) (q (w 0x22be19b88ae8a87 0x7ba7d0c9770e69 0x3e8e105820f04be 0x15347d2c55d0839) (w 0x3ea66b58eb89f4f 0xb1a7d5c0330415 0x19427d6c1c9062a 0x7341634ef59dea))) (q (q (w 0x3e2c7c84faf8626 0x150e18d85429f63 0x2a3a7d9c5950839 0x1e8a7dac399077a) (w 0x192c6454c919922 0xb1a645c72b18ce 0xd627dbc1c30626 0x1c0c20a43598e0a)) (q (w 0x1cec39c844d1f73 0x19cc2e98e589f77 0x3efe0d685069f7b 0x3f06456833d11c5) (w 0x3f0e29d85290fd9 0x3f16492855f1171 0x3f1e484855f1161 0x1e8a7c3c3111f0d)))))) (q (q (q (q (q (w 0x104a7e4c34f06a6 0xcdc6cf440f881e 0x3f2e17182d48827 0x27941838f7317e1) (w 0xf0c7da4bf18caa 0x1c2420e4f738726 0x3f362af8fbe9f6b 0x42c267802b1f55)) (q (w 0x3eae60386048057 0xfb215dc2bb10a5 0x10727e7c3c30096 0x3f462a5855b1926) (w 0x2a227e9c6bd0be5 0x17ca7eac6e50d02 0x2e3c1c44fd78c4a 0x3f5a5c7c2e30372))) (q (q (w 0x8bc1924fd78ba6 0xc964d88af0845f 0x251a4c9c9931dd5 0x3f661c4838f0532) (w 0x217a7edc5d10bc9 0x274a7eec6bb0566 0x31444b49d38d56 0x399a7f0c8d11fbf)) (q (w 0xc5c390402f805e 0x3f9635082be9fc7 0x3f9e18483130f49 0x3fa645080c511b1) (w 0x179a7f2cfe50e39 0x32c44a4feb8ba2 0x228a7f6caf31122 0x191c6c14fef818a)))) (q (q (q (w 0xa4414d82369fe3 0x3fd60828d969fe7 0x2e4a7fbc1ad1159 0x116c3a14ff9820a) (w 0x3ff61f084591ff7 0x3024597845d0b45 0x1a6c1388a929fff 0x196c23f8f130e4e)) (q (w 0x9443954f138dae 0x400e5b88896a003 0x401624386470d31 0x21fe0d681b710fd) (w 0x1052803c42308e5 0x307c77e8d6b0886 0x15fc08e80c30b66 0x402e082889aa013))) (q (q (w 0x1b5c19b8b4913f1 0x14843258b4c9693 0x19044ea822a969b 0x3ca2170c1d905c2) (w 0x30c3ad49d58732 0x18a41134f29816a 0x9a433741f583ea 0x10540618d6a8cdf)) (q (w 0x1744636500d8a52 0xdb2636c94b1362 0x1d4c7e1436d987e 0x12ac05c80cd201f) (w 0x25642655011895e 0x1e3c3f649598782 0x238c6d288f08f1f 0x405623b8682a027))))) (q (q (q (q (w 0x2f9c29f83231761 0x87e10f81469763 0x2de63198b790c29 0x5025f3c5051359) (w 0x28820a0c1ad0a12 0x132a80bc63f0d9a 0x203c41189432012 0x65469a50098926)) (q (w 0x9a4122822ea033 0x33dc38e871905ee 0x8be37e85311282 0x33b2122c10514e9) (w 0xbde2498b230a66 0x181c34e85cf15ed 0x25dc435822e99db 0x14c425687fb143e))) (q (q (w 0x40763198b20a037 0x2ac20eac1d5163d 0xc7429f901f9386 0x7040578a18a043) (w 0x1842811c2d705b2 0x1141f650258cee 0x40662c09018a04f 0x40a614881f10451)) (q (w 0x1a5a815c48d0b99 0x264c578502d8cfa 0x63c69a49938926 0x17ec15a8c10a05f) (w 0xc1c16a8bcf05ae 0x129c555871d0c96 0x18ec2fa45fb8db6 0x2c7c11b4c118caa)))) (q (q (q (w 0x37fe0dc8dfea063 0x2a4c7268bcf2061 0x3936113822b04da 0x40c60ec80730c82) (w 0x4624e1c9c30e39 0x6b40a082db1a9a 0x46628486d101be 0x3c620a0c5091c25)) (q (w 0x97437f87010c9e 0xc1c19f89c315aa 0xe12380c0df05aa 0x238c183834d0302) (w 0x40844e189410b5e 0x14c424986fd0afe 0x270e3228f02870b 0x23cc2bf8b31045d))) (q (q (w 0x174432788ef15b6 0x7042f385e90d3a 0x3c5443981590e02 0x287c4358cb50fbe) (w 0x124c5788801105e 0xe144e1422f8a62 0x207c439822f115a 0x1d544758531196a)) (q (w 0x175c36888f111ca 0x1914732422f8282 0x1c062ba8958870b 0x3b6a65ac6df1d0d) (w 0x192c55c406780ce 0x17e42fa85310722 0x4645e9830711d6 0x23b431f81d91b3a))))))) (q (q (q (q (q (q (w 0x37c36884930992 0x1aec3784119845e 0x76431f86d105b6 0x79c1e08cec9573) (w 0x28ac0fa822711de 0x2dec00587fb00be 0x14fc55c80af01c6 0x22b431f81d901a6)) (q (w 0x1b4424988e511da 0xb5202fc22f0232 0x3a4a08cc0df067e 0x288449b4ced8c7e) (w 0x33b449485331606 0x2c0fa89330782 0x22f455c80af01c6 0x8ac113826d0232))) (q (q (w 0x18fc0ec80d300ce 0x8bc02f890f125e 0x105c6fa405f8da2 0x9b47b18cd481c7) (w 0x1924425822705b6 0x1b8435d850b00e6 0x1be208cc6d113ee 0x89e32481f58a16)) (q (w 0x14244e0405f80be 0xb6c35d8ec2845f 0xe14549484b8da2 0x3d6c32286f90272) (w 0x2f0a09cc84b1d86 0x179a1c2cbb9142e 0x3b0c02f484b9a1e 0x26ce4d98af093ef)))) (q (q (q (w 0x20a4515815b17c1 0x35ec3f585e70192 0x124c47788ad0ba2 0x1b840e081fd072e) (w 0x274c549825d0686 0x4e44fb88e500be 0x35ec477415b80be 0x3b0c47286e10926)) (q (w 0x4e40e0815b015e 0x393209cc8ed00be 0x34c033815b83b2 0x89c02f81390c7e) (w 0x19e3228a2480bf 0x1eda069c9ab1db9 0xf0476e83e90cd2 0x2b6432588ef0273))) (q (q (w 0x23c41cb83070dc2 0x28ac3f1882f10d6 0x12bc3fd8801143e 0x19144728493072e) (w 0x1aec16d80af1eb6 0x1ede47680670da2 0x113a4d5cf331021 0x30c414853b0a52)) (q (w 0x179c42581070136 0x23bc2e887eb1af6 0x7041cb8493112e 0x17c47288f10dc2) (w 0x19e47680670f6e 0x664115877d160d 0x238c7f981c1100a 0xcdc1978d7b095e))))) (q (q (q (q (w 0x28ec8119003115a 0x191476186b50d76 0x174444b83970926 0x26e368901d11de) (w 0x384a3dbc3430709 0x129c04d89f78a1a 0x2394033805f0992 0x944f8406791da)) (q (w 0x3a1a04dc5f90bea 0x27c655c809b0d6e 0x129c0ec863f0da2 0x1aec04d82da942f) (w 0x285c0334ab98d6e 0x3b0a50bcbab00cf 0x274c7614ad98dc2 0x28925dcc343160f))) (q (q (w 0x17c44b4bc38dbe 0x541aa894099ab 0x41c080830d12ee 0x34d44ae881f103a) (w 0x14c424981a51836 0x274a00ac57f0dfa 0x33b60579003066a 0x39a4134875710a5)) (q (w 0x15ec3fd81010c9e 0x12b45c98aab0336 0x23bc2e88ced2036 0x544718e1f203a) (w 0x23ac29886fd0afe 0x1b4424988f111da 0x285c033864900be 0x1b44781457b99aa)))) (q (q (q (w 0x15ee033857b0c92 0x2aae0578bb92005 0x101c3c983bb1ccd 0x112c1c884631d72) (w 0x20ec40e84af0b66 0x202440689571362 0x36140e788409773 0x393c774839f1432)) (q (w 0x3c3c2bf852f1772 0x73e2e881a50926 0x18c56c88ef19de 0x3a44f9800b0052) (w 0x23b417b88ad0686 0x192436881fd0926 0x23ac0d2857f0e26 0x19245e188f31556))) (q (q (w 0x7040578b4c9083 0x274c2e8872713f2 0xcdc49386b51eb6 0x249447d901d0de2) (w 0x22bc5834aab8da2 0x3c32457c0af017e 0x14841c38181069a 0x1ad439482a313ba)) (q (w 0x1b4447183370de2 0x27e435a86f095b3 0x22bc56c49f98da2 0x210455588f30c92) (w 0x285c66a857b1786 0x19c324805f0926 0x1aec3248a248af7 0x21060ec86d105b6)))))) (q (q (q (q (q (w 0x23c400a8d5f11e5 0x5644b8bab11d6 0x1bf443580d70bf5 0x1ac4548a1f0016) (w 0xb846bc84ad00c6 0x229c45088990a62 0x2bc5d581d90c92 0x27cc73145fb9082)) (q (w 0x317445e82e101d2 0x3a629885331202 0x15fc40f81a31835 0x1c447989b11102) (w 0x238c1708d79095a 0x2bc324849311e2 0x2eac42088eb01d2 0x124c00a85fb0da2))) (q (q (w 0x562bd806700be 0x22b2074c8570015 0x1f4206bc00b01ae 0x584259807b00ee) (w 0x207c08387871362 0x15fc5918d35104e 0x69424988f31102 0xad416b83070a66)) (q (w 0x35c0ac80f30132 0x3d0a03bc0af094e 0x1dc471800b066e 0x2f9c44b88eb01d2) (w 0x2f0c031806b00e2 0x175c0ec801502b6 0x19c1f186490af6 0x12aa00ac05f0da2)))) (q (q (q (w 0x1604817405f976e 0x1de3658a2080cf 0x234204cce390955 0xef48074015802a) (w 0x3a658c812a81af 0x3a5200ac2e90029 0x1f8c1f740f38c92 0xb5e32e8eb282b7)) (q (w 0x1dca00ac01511a1 0x7644f842e19eda 0x192c02f457b8c7e 0x28ac1cb85d10272) (w 0x2bc440087e30ff6 0x37c3db45fb8926 0x1f462c08b928f6f 0x15ea420c5170ad5))) (q (q (w 0x14322bdc6d105d2 0xe5c02f48578c92 0x277409b89d2915f 0x384c76188e3066e) (w 0x1c463749dd85d2 0x15ac20d81bf07c2 0x59c21e8ca70976 0xe3c39389d31b3e)) (q (w 0x27e428686b5066e 0x384c76188e30546 0xba4368901d0c8a 0x27c62e9860882cf) (w 0x1c2c11b88d72049 0xff457f49f38d7a 0x26c45ca4a178d36 0x124c77587eb1012))))) (q (q (q (q (w 0x179a3f5c5d1072e 0x252c3d884af057a 0xd541b642bd9362 0x3ebc0e8881706db) (w 0x21cc4028767058e 0x2aae2578a370f8a 0x2b6608380490251 0x1024206845107c1)) (q (w 0x2c6633480fa960f 0x12bc50c82bb0ff5 0x2c8e1e18a8e8577 0x2d3635586b70bf1) (w 0x2e5640f85811e55 0x124c476901f11e5 0x29ba5dbc531062e 0x26e41b94bb98b02))) (q (q (w 0x34c49c49b98b6a 0x317606582f681a7 0x24e2637c4931aa1 0x329e2498397134a) (w 0x1dcc4d889571ed1 0x73c022812d0eea 0x124c78781fd0a5e 0x3142bf8ed7020e)) (q (w 0x73e67781a5002a 0x3c8a66acf6b11e5 0x211c3284ced8b02 0xef47b990108ca3) (w 0x14a44d88a730996 0x424085887310ea 0x29d45f6858f0f06 0x264c38a85e28213)))) (q (q (q (w 0x252c2e883970fd6 0x178e2498eeb1012 0x3f22423c4810765 0x124c1224a758ea6) (w 0x16ac3348d5a9a1f 0x1bf42bf8e910e32 0x50617981409aa3 0x23cc44b8d0f11c5)) (q (w 0xeec7de4d5b8282 0x133e77584cf11de 0x225a6c6c5051b19 0x6340934d9d8282) (w 0x255c26787549beb 0x49c3ba87731eee 0x124c1f18105031a 0x15d46c644cf818a))) (q (q (w 0x3144728f231c73 0x36744718317099e 0x393632280151ab6 0x25aa725ce4b1b05) (w 0x255c2e182c10aea 0x1dd43b985211416 0x121c727c1271652 0x124c47281050a0a)) (q (w 0x5418b84cf018a 0x356c6ce88e30c8a 0x36126adce4d0302 0x36162e881390c96) (w 0x1be26adcd5b11e1 0x207c5dc4e4d8c66 0x2d4e1e08b529cc7 0x15dc0178d070f1d)))))))))) (q (q (q (q (q (q (w 0x191409c478f8afa 0x192c3ef883711de 0x124c1cb8ad515ea 0x23942988015062e) (w 0xbcc113413991d6 0x4e456ac897044f 0x225c1798ada8273 0x23942eb8015176e)) (q (w 0x4e609c8ad511d6 0x2b5631f86cd0de1 0x335447682f3202d 0x4e400a88eb112e) (w 0x2ede7a688ea8273 0x238c6ad80150272 0x15fc0e7413991e2 0x69400a80c50926))) (q (q (w 0x249c0a088a4839f 0x18cc6eb88969ab7 0x399e13d851c9ccb 0x23aa76dcb971fb1) (w 0x2f7a6adcd5b1cca 0x36dc0a280af008a 0x22420a2c5090372 0x51444b4db78a7e)) (q (w 0xf041cb82ef0926 0x23ac6ad85e301fa 0x356e1778e12828b 0x540a2898f0272) (w 0x2b6c47941458272 0x2e5c1c74e6591de 0x192c77f4f0d8356 0x34ac78ccf6f1dff)))) (q (q (q (w 0x22fc0658323058a 0x2ac56d86771e1a 0x3c4437886af11de 0xe5c17782a31aa2) (w 0x20bc3f188050ece 0x207c50f886b1002 0x2bc43fd89771362 0x34ae24986450a62)) (q (w 0x5276dc1ab1db5 0x34ae0a281391a56 0xf042f1878f18dd 0x28ac00a81fd0ba2) (w 0x2bc4400882f0ff6 0x1be22f1c5310926 0x1914695878f8a1a 0x132425383e30bc6))) (q (q (w 0x5142d3813905de 0x178e11388e4828b 0x3b6c1af828f0719 0x14742018a469a57) (w 0x178c44b4a478d32 0x3c620a2c1451db7 0x14fc1918bb1058a 0x20bc3f188050ece)) (q (w 0xb161cb84af1002 0x2e741c682311ccd 0xb144564e678366 0xa8c06284930dfa) (w 0xbbc73282ef0c8a 0x1be42868e671b0a 0x132425386450546 0xf8c08d85d705de))))) (q (q (q (q (w 0x20043f187fb1456 0x3142498397095e 0x2de63708b78858b 0x540a282c50271) (w 0x23945f388ea858b 0xb1409c82ef1b0b 0x100c12a869a858b 0x88c78d822903ca)) (q (w 0x39942e8860503ce 0x1be42868a470cd2 0x129c32282a31aa2 0x4e417782b90992) (w 0x28ac2d3811b0bae 0x26c440f87fb12ee 0x14c42568a1f10d6 0x124c0a280c5058a))) (q (q (w 0x118c0ad4145802a 0x8a434c880d008a 0x8a66ce88ea82b7 0x256c40e88791aa1) (w 0xb164048957101e 0x15fc249893911dd 0x1b3480e82c51db6 0xa8c177853111da)) (q (w 0x18163668f02858b 0x19140a28a4791da 0x8a4162813905de 0x228a162c1450272) (w 0x2daa6cec9251bae 0xe34139827b02b6 0xf0415181b3173a 0x14fc0828bae82b7)))) (q (q (q (w 0x314477815b115a 0x1be480e850d002a 0xf8c476863f0d9a 0x4e417784c9094e) (w 0x3614162811b028a 0x18120adc13905de 0x56c17788ed0c7e 0x35420adc1450272)) (q (w 0x207c3fd89770546 0x12b450f886b1362 0x181624980c50a62 0x356c2868649148d) (w 0x46c0ad85a70c0a 0x13242538145058a 0x23c409c82ef002a 0x5160c78ed68273))) (q (q (w 0x3b9a0adc1ab1a55 0x1abc30442c58792 0x18161dd8b188793 0x1cec224826b18d5) (w 0x203c3c5887902fe 0x40644a184231022 0x30642bf84930fd2 0x2aaa224c357032a)) (q (w 0xaee35286a10576 0x12bc256839f1f51 0x3ea42d747e98926 0x26c43b3881f1d7a) (w 0x69406287e9100a 0x2c6623183e8948f 0x11225b5c65d046d 0x5f2224c02d0626)))))) (q (q (q (w 0x1e260a887c30f12 0xcc454e8ff31c51 0x335c7f98e249a57 0x18ee31d86551a56) (w 0x3c52695c58f1e45 0xaec4008a470fc6 0x41c2498397095e 0x3140d2857f1dae)) (q (w 0xe9c7e987248577 0x1cf2330c6d30cc2 0xd6477e8313174a 0x65401683571846) (w 0x1be428489268e7b 0x33126a8c2f3203a 0x384a6adcce1153a 0x14242e54e2585e6))) (q (w 0x5406282289c53 0x207443c873c9ccf 0x20344ab880f1076 0x124c47783c11272) (w 0x4e436582f3203a 0x225c733858f002a 0x225c2f18015018a 0x2f1c015018a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289377796),(10,761165517469425716),(11,130868728892618215167950853),(15,125355601207437),(21,846840451219166216171825692679),(22,572010483352567861),(23,886453928013460644046087454743),(46,8560262138234951311495),(47,267426484283635825972804730948),(48,905307647540011140),(51,3579082729299630039062),(59,140204712984760),(65,477901076598062975933941399685),(67,62871706577752443885592712),(68,71334187369106840803901585),(69,887303695062114436),(73,7674552683927042113669),(76,484618587817305904388271534356159368151108),(77,604184865318429938479321612437),(79,12544200348019135275027),(85,1071984270166999137),(86,9076843036490463764614),(104,25389360799403214108672004),(105,272378244514577835265767391305),(106,1031441426146336915),(107,2535531483601038735637059490332676),(113,574473094970082798192624205956),(116,19647332181193240051105800),(117,8449599696438547423365),(121,1108019663852871849),(122,954862087519273109),(124,954862087519248519),(125,1071984270166769830),(132,2576175530970856381356046849376309),(137,14362542231),(139,314474552969101674194794111049),(140,564564738398992860180081049753),(156,1135000021809946709),(160,15100879001),(162,29319919505400513385644052),(171,8412530502476195242009),(173,9408708773486366269593),(179,626465367620462164518575996992),(182,66498963579883003948712076),(184,7564052382712339865754),(185,37887460549781589250162963966414004372),(187,309516142871316460355549659165),(188,12986944727637142274071),(189,465527381693864558343302455483131960115204),(201,85771571437601),(221,8302025743848535761041),(231,21194015196242528689842954769341113449526705266713),(234,9335097462319832473769),(237,9335097462319832539309),(250,127556839211161),(252,73752518749803148616515732),(260,89464348029142593159110694),(270,1139536064345972893),(271,576945347090409416261014593684),(275,13490266265),(276,11342184472),(279,1139545960755953817),(288,13134550210374361653293),(290,4686035992509906690073),(292,126034501461787381667758092),(295,76472970675218802156044448),(318,140203236507745),(329,3468379745756368805908),(334,1720444883154198590),(344,1801471740275482642),(349,21103604053777526852960812813519331353),(350,8458066893528130193255825274339381),(354,31133160660864922755940356),(356,4612235510912603635741),(357,99135643779503741924089881),(358,102266997989525),(362,846777897163456660),(363,140204712624301),(367,9334921797192333394068),(368,10367534088020646502422),(379,38386973832974677137661972),(384,8412616116498780954676),(386,37783433354935644885319712),(402,15385039471619370270793),(403,1148524020201070752),(415,103915996954781),(416,139102986346669),(420,9298023808193663434908),(421,1135011022027219100),(428,210015244501051),(433,1824027674583752780),(436,38388006895679902000398401),(438,115464222261428487545389103),(450,42040648915320094805684779207956774980),(469,8117540287063193264261),(484,17114767591),(485,30830929165428868883472390),(486,38386973868998523199995908),(487,981902929958609095),(492,127008090169479),(507,12618144956902162473030),(519,12839492374438441771036),(521,1139548160047718581),(522,224306412503116),(528,14021056788617746849869),(535,129661279064764051601522700),(547,1825617434191872281639170223775790),(548,38386973832974677137858582),(549,886471457437845056170932953120),(551,4605245458077011133855380658710488512095895556),(554,9372008966515296960686),(564,6490611260739975555614857920610321),(566,106389051217826614702506001),(570,8302034751047723458720),(573,123709689569425),(600,15827720793143261036564),(605,125359158239381),(607,990910679573102740),(611,9335115471769868869780),(615,5172588879406677226463328398123033),(617,27808430103891370167156756),(619,10330361346455935041553),(620,122608969900183),(622,999917878962077846),(625,7969952822025367494789),(628,1031445275377049801),(630,1139528917520195737),(643,1013430875927609497),(652,101716705206406),(654,9298230997419579277484),(673,14020088513049668362285),(694,1135030266232471708),(697,14295834808),(701,1031440876323643561),(709,7748194943148349920961368431214636),(748,7121298999746992775313),(749,4612100396326712680473),(753,51081801820135000564572181),(759,1049450876786745509),(763,1062977070777794724),(765,574435614100210621241642098761),(766,140203706269907),(769,108202919607636519910301769),(770,1044962118283944007),(772,17114652898),(773,1720444882952634419),(774,1108013066782941337),(777,8412688192242479177875),(779,15385147564608570695757),(797,1139536613699035293),(808,4021840609816753848364),(809,37480722140567033904218156),(816,9335097462319430082761),(818,12544222866021097775172),(823,1648378493358686271),(824,1765480330611507246),(834,9408965512754550874334),(852,1945622115810689074),(891,990910679572062229),(892,15571026104),(896,552152693393010720400176873480),(904,4095636594410358423596),(917,139104060407996),(919,1540340480477945881),(923,10330559516384411435016),(932,140203706269886),(933,1720444885033214014),(934,213856219611140),(935,1873533183140954144),(936,216055242866692),(937,218254266122244),(938,125357748035653),(939,2324523968508660645906),(940,222652312633348),(941,224851335888900),(942,126034501659974905484714052),(943,15385147558008749203476),(944,12416524340),(945,15385147574503101579341),(946,213861052039244),(947,3547445),(948,1860039978257006617),(949,3219725),(952,1585320401457348633),(955,3449113),(957,3514649),(958,3547417),(960,3350811),(961,4686035995259021303868),(962,3514653),(963,3547421),(964,53340993203137909675575123768514854926),(965,3547423),(967,70125962642880395925192856),(969,3350823),(972,3449129),(973,3481897),(975,3547433),(976,216060075294796),(977,217707194990636),(978,222105241501740),(979,224854020571180),(980,191870819483724),(981,2361444477154332344336),(983,222657145061452),(984,1878068121400131634),(986,255044061059611534555221270550),(987,42040567778246786592840554731604164676),(990,115154169283443240294711316),(991,8117535765863527415836),(992,1139531116745236680),(998,3547457),(999,7969822190145161552008),(1000,3579082729299831341076),(1001,3318085),(1003,14647975849153043628057),(1004,3318109),(1005,30830597097011191943839748),(1008,106691540864086463316566033),(1009,3481929),(1010,1026937276696404133),(1012,6896269358449164832930028966830100),(1013,302088503152122026567689216022),(1014,217709342736460),(1015,881506399244266231986032812052),(1016,9408979012007151444116),(1017,107598382910851808959569961),(1018,126034354072493372836585513),(1022,13208364209916567396390),(1023,9002839869819446468756),(1025,267426484283608800526548410404),(1027,1134992872366907445),(1029,76473634987712128990462130),(1031,3514711),(1033,119302783664152),(1034,307037240588872628475169177628),(1035,762589200042650530362150666244),(1037,8449581680390435315848),(1041,3514721),(1042,1031448024021803144),(1045,109413085282471),(1046,3449189),(1047,3481957),(1050,2941225),(1052,1139534415213011092),(1053,3481959),(1054,108504818881517118028062745),(1056,8265145769249046364316),(1058,4021840617514677665836),(1059,8301989711202689261700),(1060,11806208974138261053457),(1061,257522057164280582913217036324),(1062,604183654732200676539210301577),(1064,127008694010009),(1065,1860053722890649650),(1066,9335178535360200933549),(1067,70428194111295952417792152),(1068,8302007721203017785480),(1069,1013430876934242399),(1070,59152755433121046056936124568792580132),(1071,9408979023552426016954),(1073,29319919505397767626555414),(1074,119998505593084561550655492),(1079,3137857),(1080,9371972920119111884869),(1083,1909596069181636702),(1087,1013398437112283152),(1095,9371594577066536345673),(1109,810733703222796349),(1111,267426484283635825972804730953),(1129,1481701871268839432),(1131,1040433780048076967),(1169,139652338819167),(1180,12618036868861838114889),(1181,12618036870511105556559),(1182,2892057),(1183,29319919527889374464344072),(1184,1720444885033271358),(1185,1540282755446382614),(1186,38388006895683750760775712),(1187,140200686117036),(1188,1720444882952806462),(1189,3416421),(1190,1265563178176659478),(1191,28412966809682178847457288),(1192,436896997308571656),(1193,73751596286481079238598804),(1194,9408812373322977894601),(1195,3383639),(1196,257522661479593917990119702536),(1197,3416445),(1198,37783433305411993916112928),(1199,38388006945224996063715360),(1200,37783433323428041827393568),(1201,1531277205727518788),(1202,17046183999),(1203,2810137),(1204,1265563178176757782),(1205,1540282755446104086),(1206,959353042293014660),(1207,140204713017564),(1208,1148557009039884501),(1209,12544348973408069525524),(1210,9408839395470833500310),(1211,3383679),(1212,3137917),(1213,38388007008273741445054524),(1214,9408852906269715611798),(1215,11363568183911840456729),(1216,126456656355462),(1217,101709120864280),(1218,1067452076055625780),(1219,1139546511787262172),(1220,13208364209916567396422),(1221,119302649348120),(1222,119307280056392),(1223,119303454654488),(1224,1148557009576755388),(1225,31133566511758590756855830),(1226,73753182832576056519540860),(1227,1715907196182986784),(1228,4095636601008770613294),(1229,1013431976714764489),(1230,10957658747848140128288),(1231,1589822351347335190),(1232,3137889),(1233,1724931989905735712),(1234,1544781406935744532),(1235,135255501316309),(1236,3121461),(1237,1544748417559986184),(1238,118760746188969),(1239,107598235323379625314820132),(1240,3416405),(1241,13023856230184547663945),(1242,73753182891143743537709225),(1243,29319919527919614859722784),(1244,29319845686888028388589600),(1245,1445708813008764960),(1246,19647332235247982129479712),(1247,8523368657784919367830),(1248,139104731463864),(1249,134152768004222),(1250,115465033918161135642271766),(1251,2892085),(1252,73752777004220180550230217),(1253,1148557009576886460),(1254,118760746164393),(1255,4686035992508765700128),(1256,14497161400),(1257,1112492474403037332),(1258,27203967239142594794635270),(1259,977380085454143540),(1260,7822288786995836600404),(1261,7969952819276588228756),(1262,1139510222869700672),(1263,139102985756733),(1264,16576921686),(1265,84122639433780),(1266,139103590645948),(1267,1139544861982556339),(1268,2140029502323630850052),(1269,3320765255823988736044),(1270,134155519844536),(1271,9002983995453284728904),(1272,17114652901),(1273,76473819464163364680597673),(1274,117110136283270),(1275,67707742059755865986375832),(1276,9335097457369815646389),(1277,1139548161053532221),(1278,9003024538847128756372),(1279,1013431976714764495),(1280,139102919237789),(1281,9335025395928627650708),(1282,121510330744989),(1283,1040455773166575784),(1284,105015844151461),(1285,3416373),(1286,139102986592444),(1287,139102986543292),(1288,139101979771037),(1289,1535760461839237140),(1290,25692699239112873404039188),(1291,71335183677961896585666736),(1292,257522057164249056065618214932),(1293,29319845709414273399390228),(1294,128150748948012475185659933),(1295,3514709),(1296,140204109004984),(1297,9297843613625530097688),(1298,135255500955817),(1299,8560158546095726952584),(1300,13171430182774224076873),(1301,3383655),(1302,9261373529272213880982),(1303,1139541563179573456),(1304,9335052421375286984858),(1305,1139548161054310493),(1306,139103053660317),(1307,15384967400829514850324),(1308,140204108873912),(1309,1139548159779184797),(1310,1144045712428294318),(1311,1071984268623323333),(1312,1589840494832894014),(1313,8302007725051375820960),(1314,1071984266475577509),(1315,137490195032269961346806627731399170531351),(1316,7416460413525734768776),(1317,9334921797191997825177),(1318,120960709206164),(1319,2535603289261842429467074712936489),(1320,37783433305389451108974621),(1321,37783433282875301464145940),(1322,14020097521897922011165),(1323,53173907054535285133682388721201586236),(1324,38388007008281438160666684),(1325,12416393268),(1326,12415565848),(1327,1855518784765788192),(1328,38388006873149807692054560),(1329,1531274456545517588),(1330,2531625),(1331,257511175429753319072771342344),(1332,8560320698775009566884),(1333,1387154318989631508),(1334,83023128215684),(1335,1585320401457348673),(1336,314470321433522053673241813055),(1337,3449175),(1338,2398360480549229871108),(1339,1724930340168548422),(1340,12416622616),(1341,1441221704109391904),(1342,1441221706257014832),(1343,3449161),(1344,257520848090832965900827885576),(1345,257520848017045989606123896840),(1346,257520848090832965900962103304),(1347,85768417288277),(1348,1148557009711120606),(1349,562996686222671901),(1350,900803498021822473),(1351,3320765255821304053764),(1352,4612100396326377136148),(1353,139100905971886),(1354,37783433305410893599178784),(1355,1855551774141546556),(1356,12618144956902162448454),(1357,2793801),(1358,139100905914525),(1359,107598235332395619655786537),(1360,38387896215219308503482400),(1361,1148541614803321039),(1362,9003074085041039228997),(1363,1873550777609060384),(1364,12544222866021097578525),(1365,172883715171506303967441663159300023025670),(1366,130857454403665),(1367,139104127500494),(1368,1711437685778513980),(1369,107598124629397786098835497),(1370,8781695133509798650032),(1371,2535603290470436149120139872378900),(1372,5010359356967280961596457462702244),(1373,29319919527907518889558048),(1374,37783433354935644281241632),(1375,2007092),(1376,1540282755446382662),(1377,29319919527907518755242016),(1378,19647332235247982129446932),(1379,8781695134059420057773),(1380,9298230997419579539660),(1381,38386973855493775927328800),(1382,29319919527919614054105113),(1383,139101979713693),(1384,4686035998008135876640),(1385,15571017941),(1386,135255299653801),(1387,14564270176),(1388,10330568534578782437383),(1389,17114652856),(1390,1108013065977798840),(1391,1720444884831887425),(1392,8560320698775009263749),(1393,2810165),(1394,3514697),(1395,1387176309222187028),(1396,99135754459968184181399577),(1397,10330505466592283009046),(1398,97318054715526),(1399,106115557138606),(1400,12544240884268099321929),(1401,810733700538114069),(1402,15385147560759206117436),(1403,40546159957512829663711936759556907028),(1404,257520848017045989606124191776),(1405,14430150840),(1406,1337586683192983560),(1407,1062977070778040516),(1408,1873515038850056200),(1409,38386973855493776128655380),(1410,105565935485101),(1411,574473699433001609407595872390),(1412,9335151507164830122148),(1413,2531609),(1414,851279296895164548),(1415,2924873),(1416,13171443665532405186568),(1417,14362534021),(1418,11363577184513824161817),(1419,1481731012152557588),(1420,12102005421855090458692),(1421,1265564827779727392),(1422,29319845686869884097691656),(1423,9335097462319832473764),(1424,134155989737656),(1425,222855504085979456873701720068),(1426,864776896871931929),(1427,15975263202941212065817),(1428,27808430166941764950343700),(1429,2629913),(1430,27808503967428858670661652),(1431,1148557009711120574),(1432,945824577910268267328631742508),(1433,16020111946448387969286152),(1434,10330505461644010881029),(1435,10330415389651463372805),(1436,89464237222577360865640456),(1437,1711436584052031539),(1438,15790975927630359339028),(1439,1139548161054703709),(1440,89464237222577360865640473),(1441,38386973832974677473402909),(1442,7121298997547902492832),(1443,1108013065977659545),(1444,9335043399330276221076),(1445,9335025395928627650713),(1446,1112516666678870180),(1447,572025878662783005),(1448,1108013065977536665),(1449,31133418937806000879116353),(1450,11806208974137992675345),(1451,1108013066178961561),(1452,945888953394594157173219557438),(1453,13134568226422339821604),(1454,135255501217945),(1455,9408708773486836179104),(1456,4612235505416387600413),(1457,1108013065977733273),(1458,130857454641328),(1459,127557778972856),(1460,69823731201487537983512728),(1461,139104127238318),(1462,13208364209916567248966),(1463,7121298997548305088657),(1464,85767611424789),(1465,12544348967910376710164),(1466,9335083944371574735029),(1467,139103590645944),(1468,69823804974946434319433862),(1469,12544348966810663755796),(1470,2878034374362090676251),(1471,135255031455928),(1472,16376455352),(1473,127008962560166),(1474,12581147876616525348872),(1475,123709488038069),(1476,1607853794636169276),(1477,74357239914028594649227462),(1478,9076811514592278274246),(1479,77077322904563873509220500),(1480,10330856742414945779720),(1481,3468402264857574031380),(1482,15348254072611921371201),(1483,106115557081245),(1484,1148545462221480112),(1485,73752887558569537844977832),(1486,8301904129064263073949),(1487,12581143384562709635110),(1488,1908808),(1489,267426484283635815526437519368),(1490,38387490413869084560539692),(1491,124825428261900238379884582),(1492,8560302678878136598664),(1493,15101141176),(1494,15503917240),(1495,31133234447846165530722324),(1496,37783433354946641343717405),(1497,1139538264443191472),(1498,2924825),(1499,8264704341708907126809),(1500,1585320401323089985),(1501,1908836),(1502,1013431976446255264),(1503,1013428677844263072),(1504,8302021240249377882269),(1505,140203303280809),(1506,59155595265130047685563758155202838564),(1507,20828717869472982687118714755260691850276870693004),(1508,1139548161054646460),(1509,7969952822025031950489),(1510,1148553160883462334),(1511,1022420481855627428),(1512,140204511650014),(1513,1022418282630906004),(1514,9408965512751396298927),(1515,1071982620496699568),(1516,5760432131981160568197341918691345),(1517,8707800057628622971040),(1518,99135754491495030840434705),(1519,257517220870620737397615394824),(1520,13208332683068834390054),(1521,1148553160883183793),(1522,139101174472878),(1523,123708548513961),(1524,74659139314011080502747269),(1525,1013428674152357981),(1526,1720444885033214017),(1527,138548934615101),(1528,93096623194273017586163732),(1529,9003002017000365129797),(1530,1585388571379613728),(1531,76473671809121789301661864),(1532,14315051745353585434628),(1533,3136320334185749331972),(1534,102762421323924269040902169),(1535,3579051200253008257049),(1536,27808430103891370167140360),(1537,3579051193653321211912),(1538,8458230325794783761826883509592132),(1539,31131979875570177766735876),(1540,1148557009710989502),(1541,76472970796818191319736488),(1542,10330320812410021150725),(1543,1585320401323122720),(1544,9335151505515360886948),(1545,462838519469914276700740816795513250979861),(1546,106113676836880),(1547,38388006895683750760792096),(1548,4685909893919564873760),(1549,12987070831177568526368),(1550,12987079838376621506589),(1551,12987079838376621940768),(1552,1148557008100319422),(1553,1585320401255964704),(1554,1261054627055607827),(1555,314466089898014508338383159316),(1556,1148540514956067020),(1557,1139544860908814523),(1558,73752592536779443454517405),(1559,1139532216055480524),(1560,1139528917520589001),(1561,1823973793681547270),(1562,99135643833552435346219033),(1563,12987070831176427241489),(1564,14130629332913497522198),(1565,12987070831176964505632),(1566,1711436584052072507),(1567,1720444884831576111),(1568,3320765255821773955076),(1569,968373434143703104),(1570,3542180230654153293840),(1571,4575283472122610548785),(1572,3320778767723590647824),(1573,1040453574143418569),(1574,25390246441303524251942918),(1575,15385134053259932745778),(1576,114859759342597481028755488),(1577,1139536614571540648),(1578,114861087508177387602452557),(1579,29319956358351318570876972),(1580,1148545463832150192),(1581,10330559509787811454981),(1582,38386973832974677137858589),(1583,13134568226422474448964),(1584,14610258205025279508553),(1585,29319919473846178935898120),(1586,2515249074903823188992562502352900),(1587,9335043396581295685780),(1588,138544975421525),(1589,7748194933777994114737284432904236),(1590,126034354081518715711144013),(1591,31133566520768538924982345),(1592,1139548161054572653),(1593,99135754491495030974652441),(1594,115465402853049207104331808),(1595,14020088513049668231213),(1596,11806488233050628382752),(1597,544758000333941088814342766726),(1598,1441220604597854240),(1599,881516070503235680685217357860),(1600,1040449725718405270),(1601,1441187618108071968),(1602,1391629878721429524),(1603,257506036793989633953746812936),(1604,115465402853036562720612384),(1605,7221164283057729943153543209590852),(1606,12953460752),(1607,1783486482179801134),(1608,3763397025106856566790),(1609,1148557009711014095),(1610,140204712566957),(1611,309514329408709976929457143833),(1612,65288783476248604302254213),(1613,12953534641),(1614,1589788262325731336),(1615,9408979023550479794357),(1616,1819489987478298665),(1617,15975452393708987047968),(1618,38387896201692564689485856),(1619,31133566520765790011596820),(1620,257511175503540295367743766536),(1621,1724914395572043808),(1622,108202698242201285109817351),(1623,12544348975607361216585),(1624,19647332235236435579551764),(1625,2398355975300804935697),(1626,140204108611753),(1627,38387453479834795660148768),(1628,314466089898014508338584485908),(1629,572017632325673008),(1630,1148553159809441964),(1631,99135754586070623149162501),(1632,107598235323386769858469924),(1633,1720506457818873950),(1634,626472017819364788885371011260),(1635,131407143452876),(1636,869295894963937341),(1637,8523368657784785150088),(1638,119860794867913),(1639,14631444681),(1640,869298094524858513),(1641,604183655912936430039030988932),(1642,1143983031338934325),(1643,139103590383803),(1644,574473094970082794893887996036),(1645,74357498236005667501834374),(1646,1144052852139499615),(1647,1607802660835196936),(1648,1108012515215138985),(1649,1139548157161939118),(1650,74357129233564152391467154),(1651,8560262142083443769477),(1652,574473094970082798742581878982),(1653,73752444949314404689027219),(1654,3579060210200840708116),(1655,29319919527918515347783700),(1656,9335178500716188377173),(1657,135256306548937),(1658,38387896273767753061204000),(1659,1720444885033402462),(1660,9408974512256620175567),(1661,1148555360443285679),(1662,140204712829133),(1663,7859141737249454276765),(1664,140204109005016),(1665,1589840495839526974),(1666,8597191663976556691608),(1667,107599010100150317097787465),(1668,9076798002144061571143),(1669,1067478469435760772),(1670,1585320400450560032),(1671,4686035992510108016665),(1672,13208337187768711651407),(1673,1148538315999994054),(1674,14020088513050138124341),(1675,1076486768202145926),(1676,14429888665),(1677,12986944728737324990481),(1678,12986944728737324933137),(1679,1035950524204638342),(1680,972894631594852500),(1681,140204712960220),(1682,9335065929974743072916),(1683,139105000005852),(1684,139103590645979),(1685,4685864854623413805076),(1686,140203236270257),(1687,1035941177416278153),(1688,123709689569486),(1689,1148543814161858713),(1690,29319919527919614859411478),(1691,77078356160953568625934520),(1692,139102986404013),(1693,37782510954696409440813088),(1694,85770296369245),(1695,4990042280206309504225034221305990),(1696,8486475169636828758163),(1697,15369699512),(1698,139102718189752),(1699,9408708775686396280992),(1700,140203303542985),(1701,9003060563793574953113),(1702,7969822190145161560199),(1703,9003056068993060610221),(1704,9003056036002812182624),(1705,9003074085041173471396),(1706,130857722839121),(1707,129757876101316),(1708,9076770979996407218326),(1709,5132058769976236350548959324086429),(1710,16510656696),(1711,17114636472),(1712,9408979022452310376605),(1713,130857387728993),(1714,134155922612408),(1715,8744806135767129096376),(1716,4575283472122610548773),(1717,1842020078028251140),(1718,6936816844380297962602180143947780),(1719,74357498204473873174823064),(1720,7121289991448763277457),(1721,135256306426040),(1722,8560329699926614810820),(1723,9003002018649834405957),(1724,140203303379125),(1725,257522661737839327822798422036),(1726,31133566480230643780583444),(1727,1049433282452955268),(1728,1139540463198052540),(1729,1062977070509400240),(1730,101166411939912),(1731,12544240884268099248148),(1732,29319919527921814218211350),(1733,4612122917624860639254),(1734,123709957939360),(1735,1013431976379097248),(1736,9003002018649834406021),(1737,990910679573217413),(1738,3579051193653321211926),(1739,1261037034668236822),(1740,140202632265903),(1741,1013431976714756297),(1742,8560316177025856176152),(1743,139105000005820),(1744,604184865318429929681886445700),(1745,1139540462862344349),(1746,9334921797191528063129),(1747,9335178535359059861661),(1748,9335151505514488570013),(1749,8449581680390569533588),(1750,1148557008569901229),(1751,8302034751047723122833),(1752,2924853),(1753,26297162157915840696205332),(1754,9076770979996205965462),(1755,5756068766866458976280),(1756,122060220833942),(1757,846776247694598292),(1758,140204108873929),(1759,36875853429412795251048468),(1760,869298094323679380),(1761,134154848575641),(1762,1950094376806252576),(1763,134155989737688),(1764,1139534415078768788),(1765,9002984002601856114836),(1766,8560118005452541927560),(1767,1148536116775346326),(1768,140202632405182),(1769,11806208975237504303121),(1770,127557845917849),(1771,127558449897625),(1772,135256306671832),(1773,16376455384),(1774,134155922612440),(1775,10330568534581466963993),(1776,135256306655448),(1777,9076798002144061571207),(1778,122060220833927),(1779,139103791939799),(1780,134155989688535),(1781,1013430876934611104),(1782,604186074354943536045479108789),(1783,1139541011276013700),(1784,10330505461644010897425),(1785,8560262141533687939208),(1786,1261043631469543444),(1787,139101979516989),(1788,1130525566757953671),(1789,1148541614467653792),(1790,1441221704109490201),(1791,9335065917328211648665),(1792,8449599694788474871961),(1793,9408852908468806017232),(1794,9003002018649833898131),(1795,1148547662922703056),(1796,1071986467646464175),(1797,68010047175511386971357332),(1798,1139534415481462938),(1799,7969714099905477402633),(1800,9408911464059450671280),(1801,14497022121),(1802,9076798003793396162695),(1803,118210990375093),(1804,38387453493361538668937248),(1805,1112508417590075540),(1806,990910129816969369),(1807,135255501054133),(1808,1139536614907093149),(1809,127007888703641),(1810,14496899225),(1811,8449581680390435315910),(1812,1013431975908999321),(1813,11806353092076257116189),(1814,609136020754362200886062203080),(1815,9076798003793396162710),(1816,9003074085041039106244),(1817,70126147096801536703266948),(1818,1540300897388216390),(1819,135254225911961),(1820,123708548317279),(1821,126035018141776923609833493),(1822,139104731594936),(1823,9335065929974743187652),(1824,995412079304810661),(1825,1144037465621381325),(1826,139104731586744),(1827,604184865318429941228973097109),(1828,96718677692073663508422681),(1829,4706083596715148973401333604860080),(1830,127008090030249),(1831,2509127873361407464773122923824372545501708308),(1832,9335115477817450897565),(1833,1040432680737775752),(1834,1139537712808132761),(1835,591805464962424588981524570308),(1836,9408911461862038323398),(1837,59489605699247644798192750719882567717),(1838,1148545463832068262),(1839,887308094182588581),(1840,604186074354943536045479067816),(1841,1873550777474801729),(1842,12349063270),(1844,38388006954232195318456352),(1845,1842018980395655174),(1846,9335178535359059845294),(1847,14020088513049064284205),(1848,115465033918169381509677135),(1849,31133566520765789206003734),(1850,37783433305411992103944221),(1851,3800466176181677662233),(1852,1148552060499067033),(1853,959382182505652377),(1854,1441221704109490208),(1855,13135149190774271000612),(1856,10330361346455935025169),(1857,1148557009576632508),(1858,140204712976574),(1859,135256306286761),(1860,1148552060499321016),(1861,135254225887385),(1862,1044952223686361241),(1863,14093884496544365551703),(1864,14093884498193632993367),(1865,127558449823897),(1866,1108019664322830537),(1867,9335178535359395365021),(1868,8707903660213745164501),(1869,9261364524271848161428),(1870,9335178535358590058653),(1871,9408979023550479843517),(1872,1013430876934627488),(1873,2023550),(1874,1013430876733251744),(1875,7748752081750438496603893685411872),(1876,1139545960152047769),(1877,954875284611965093),(1878,1139538264174731440),(1879,139101979811997),(1880,869295894964731965),(1881,140204713017532),(1882,140204712853688),(1883,15101280465),(1884,1837521980522930254),(1885,6247291662279304525052031646597136),(1886,11363649242107861958661),(1887,89464348038143194538647559),(1888,5132068673496697549942326563209236),(1889,139104731201705),(1890,8781713156155719098565),(1891,487343506729484181095382454188539709521961),(1892,2109625644956638050465994297081897),(1893,139101979844796),(1894,4949492321115697447302158857339077),(1895,626471412913719610253556383928),(1896,56494238584414953737772551930726752262),(1897,12618036865012607426579),(1898,257522057164172478927826354196),(1899,28412966877236173258014740),(1900,37782326446705681365180436),(1901,11341987864),(1902,108202919607636520111628361),(1903,139103322218702),(1904,1013431976714739913),(1905,5679282685921314877181950060199942),(1906,12617996332616565071891),(1908,465523393665058907057361380230751223595012),(1909,12618036865013211799574),(1910,9408839397120100843670),(1911,9408884439712303276198),(1912,1139534415213011140),(1913,1032535084037082625523725967380),(1914,7708216907519667877398570030694465),(1915,1720444884026613847),(1916,30830486416546749686530052),(1917,1022438075987951764),(1918,1585320401457225760),(1919,127555160875089),(1920,240187571441019956135555612716),(1921,134155989352574),(1922,2023526),(1923,140204713033950),(1924,130856782905468),(1925,1139545960756207800),(1926,7121271971552024567961),(1927,29319808824936074953621524),(1928,16576921702),(1929,9335178528760983527605),(1930,99135754568063921825587268),(1931,11363649242107862130708),(1934,954848886466486293),(1935,8302025743298779947161),(1936,71939646596761015184359593),(1938,864795044384989340),(1939,1787942797505085444),(1940,1842018978516606982),(1942,1540300897388216345),(1943,963883583378350217),(1944,89464348029142593159110664),(1946,11363649245956354154516),(1947,257522661737870855769774694441),(1948,604186074354943536044875022504),(1949,15385134050510213890067),(1950,1013429226996031622),(1951,9335065929974877429893),(1952,1035945575865442455),(1954,3468379745758583627801),(1955,1842007985816510510),(1956,124826276812127629019258942),(1957,31131795439656287464644612),(1958,4612122914324849532953),(1959,2109610781212689651809977171755033),(1960,14610393324560448962604),(1961,881444743842984925567394422825),(1962,11806353092076257017881),(1963,1540353673946374169),(1964,3468379737512246190088),(1966,89464347903039054343864345),(1967,334876068736615116461166612390952561721492),(1968,8301994210404135673992),(1970,255046176864326375480163336233),(1971,272378244514577812723161440294),(1973,572025878662881333),(1976,7261360160768925103059408655532036),(1978,12987079838376689066064),(1979,15384967400829514850329),(1980,267426484283635819374929559620),(1981,12618036868861838041139),(1982,309521886043794948981476966473),(1983,11363649245956354228265),(1984,12544240880419607224340),(1985,222852783928994738480156295172),(1986,7748194942240954539450896461807660),(1987,1387177408666705956),(1988,14093884496543895789647),(1989,89464348029149190027550728),(1990,871608923411475771952847912968),(1991,99135754586074471910154310),(1992,1819524072808636460),(1993,1071986468787191953),(1994,58488607987598038720321357927275659296),(1995,13208422760010325221414),(1996,11806353092076256960529),(1997,4706083583113257583045430704406660),(1998,10330568516986596392967),(1999,140204712976606),(2000,1860056473280561246),(2001,732949363142068955020605325318),(2002,1013431426824650909),(2003,123709890871453),(2005,59485184133954048623229245442920431620),(2006,93091014645392451370721300),(2007,11363649248705133256724),(2008,8194826378765763946828538405265416),(2009,1148541615004565708),(2010,139105066926284),(2011,11363487112520941248532),(2012,1837538475210555468),(2013,123324527485173324740878398),(2015,1013430875927584921),(2016,139100905013276),(2017,1783494178157273166),(2018,9335079443514820132892),(2019,9335047906772287815708),(2020,217707664891948),(2021,7121289988698641997972),(2022,1139534414273028249),(2023,99135754523020228232028167),(2024,1148557009711014109),(2026,1148557008704356527),(2027,1099008066954502340),(2029,13134568226422474448932),(2030,9408979010356273127603),(2031,83568588398613),(2032,98966247743509),(2033,14020088505352482988085),(2034,114859316620739711664037924),(2035,1819489987679658030),(2036,8264952076524132671509),(2037,13134550211474074664996),(2038,810733705034899477),(2039,8412399899736201928725),(2040,1062973220607885481),(2041,12483698857),(2042,1261055727976554521),(2043,123705863905308),(2044,3468402264857574055956),(2045,9408965512753544028359),(2046,77078245480481431196590214),(2047,77078356160942575187574974),(2048,1139540462862180517),(2049,85772108210197),(2050,1071980419862626473),(2051,12396644414229773402128),(2052,1062190940680720776838831611925),(2053,900803494196871191),(2054,2535531483601038758157806876155925),(2057,6789163013784072060992),(2058,9372022476213258363054),(2059,140203101978793),(2062,134155922243753),(2066,9076843046387410395302),(2067,12101681162681919782980),(2068,8560118008751278063751),(2069,1013430876934242449),(2070,1062963875161702575),(2072,76473007604735746594119833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2756144,get4 s2756144 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2756144 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe443aa852117e1 0x282c4d884af095a 0x2fc62af8cc48e7b 0x33162f18d2b0451) (w 0x8846088ead0771 0x216467384050436 0x14846934ce7890e 0xf046538b0311da)) (q (w 0x407437888ef0d6a 0x399e322857f0d96 0x195460881c11d81 0xaec35a86b711da) (w 0xbcc28688970dde 0x132425386451cce 0x178c36580150926 0xf8c66285a70272))) (q (q (w 0x3046179901c8577 0x1fa463a830715cd 0x26c440e88790e52 0x255c40787090ece) (w 0x2a6420e88111012 0x23b46ad83bb07a2 0x1b8472886550cb6 0x33bc2908ed70d96)) (q (w 0x1fa632284930afe 0x19863308fb51a4d 0x23bc0e788ed0c76 0x191447288ad0fd2) (w 0x33bc2908c5d0e26 0x4e415d8edb034a 0x542f18cc50afe 0x252c04c41cf8926)))) (q (q (q (w 0x1fac40486fb1362 0x17441cb84931dd6 0xaf437d80988577 0x23ca04cc9b11296) (w 0x39b215ec8ef1f3e 0x302433f8fd51dbe 0x23ac78488ef0e0e 0x3c44365871311e6)) (q (w 0x18ee2ba82bc8bc7 0x1d6441b8791005d 0x74404c8101020e 0x35ec1cb85d10576) (w 0x1fae1e080c50926 0x23ac69186df1fa1 0x7f43f588ed11e6 0x73c31d82290d96))) (q (q (w 0x264231dc0150272 0x23ac2db84cf060e 0x191415e86ef11e6 0x37d215ecf110d96) (w 0x18ec7a244cf820a 0x23ba2dbc0150452 0x18ee36588971822 0x1434377863311dd)) (q (w 0x129c788863b0236 0x169c1f186cb0992 0x1b7c1798e868c77 0x2b9e36588f3112e) (w 0x1b7c476863f0ddd 0x46c28688f30fd6 0x16dc2d3863b15ce 0x7f426484a707c6))))) (q (q (q (q (w 0x73c09c86cb002a 0x3ca31dcedb0b6f 0x23cc47588e50dbe 0x2a7439440f38d96) (w 0x31467680f28fd7 0x4e400a85b70c76 0x19a45444139839e 0x20dc5608edd0aea)) (q (w 0x17441cb80991012 0xf0436f86cb0926 0x1f7c813813c839f 0xe5c15d809901fa) (w 0x4f61e084930ba2 0x2662e883970131 0xf045a190131159 0x1b2c80e88ef0e26))) (q (q (w 0x7f44c188971386 0x3b6c00a82290d96 0x23f46d288b88453 0x3142998ff88b6f) (w 0x215c378463b8afe 0x148439486b51382 0x22b419e81051726 0x1b2c26484a70c76)) (q (w 0x15fc2d380c50236 0x3ad4479463b91c6 0x18ec78186490a1a 0x46c36584c9094e) (w 0x330c05548578b4e 0x304617788e29583 0x2ddc476485790ae 0x20244d884ad0a42)))) (q (q (q (w 0x31424983c10996 0xf0426588090132 0x36142c784930d96 0x8a6114801510ae) (w 0x215e365901d11dd 0x8a44e1c6cb1385 0x2742114cc1110ae 0xe5c50a48578a16)) (q (w 0x2fac2564c118392 0x1eec4ab8a1f099a 0x37625f5c4930f66 0x11442e44cc38a1a) (w 0x1af46cf45c988b2 0x18c428586ee998b 0x7246bd4da58dc2 0x376659088ee9af7))) (q (q (w 0x23ba4d9c9b30b55 0x1b2c1788dd90c56 0x23bc31388ec9beb 0x37d66fa88969ccf) (w 0x2f72743c52119dd 0x142c4724ead88de 0x2e8478cc6f91dcf 0x2644044f1b85e2)) (q (w 0x1b2c2498f1b1272 0x3f045e488ec9e47 0x1bc25e4c6cb0d6a 0x3c8c5e4cbc91776) (w 0x225c17886cb0afe 0x3a5a791c0cb1bea 0x1ad447588ad1f82 0x8bc4754f2b8d96)))))) (q (q (q (q (q (w 0xbc40658f231e56 0x18f44764f23912e 0x2d0c5e44f3391ca 0x15fc78d83c1194e) (w 0x37d444b82f10d96 0x2eac4724bc99e46 0xbc47a1c8eb194f 0x35ec5dd8dd69e8b)) (q (w 0x3d1424988c311d6 0x225c6fa8f231792 0x26425e4c8e30452 0x1a2c5f14df5867a) (w 0x24444588a4b0d17 0x1b2c75486f10a16 0x1a3c37c4f2385e2 0x142c19e8a4b132a))) (q (q (w 0x3c8c36f8911117e 0x265617886cb0e26 0x4f4791cd5d1261 0x22fc0d5862b126a) (w 0x1bc40658995015e 0x1fca09ec2f10d96 0x264432585211452 0x1d12514c3971396)) (q (w 0x22ec5f289470d02 0x3d16383833b067a 0x23361788adb1199 0x1b2c4668a291ccd) (w 0xbc436586f11e8a 0x28a63478a4a919b 0x6ac6a34a4b9172 0x251c28b8c0895b7)))) (q (q (q (w 0x292c6d68adb0ad6 0x1bc44e58e831322 0x292e178822f0d96 0x292c19e8d5d1171) (w 0x129c09e88cd039e 0x32c4ca82f10926 0x1a1209ecea30452 0x3a0c4c8856b0a2e)) (q (w 0x73e38386cb1396 0xcec2b5c9471a6d 0x142c48881cf0d0b 0x129c75486f1045e) (w 0x26540ac82f10d96 0x35ec79148cd9d46 0x124c467862b126a 0xbc436586f1119a))) (q (q (w 0x272c51481ce919b 0xbc411786cb0de2 0xbc4365856a839f 0x233425381cf0676) (w 0x225c7518229027a 0x1174604413d9792 0x238a2b5c7070e8a 0x3b9c754413d827a)) (q (w 0x23544eb89d0919b 0x35ca4cac337119f 0xb9444d89d78d96 0x292e6cf8bf69453) (w 0xcdc5148adb8d6a 0x233a514c89505ca 0x18f437c48cf97ee 0x367c4674bc98a16))))) (q (q (q (q (w 0x265446686b505e2 0x4f41148a2905e2 0x27042df850c919b 0xcdc16f8b4913a6) (w 0xe1216fc89505ca 0x399c46e8385872e 0x20ec76348cf8c56 0x2024406894b0fc6)) (q (w 0x236c1808a990ba2 0xf8c24988c111b2 0xe1447649958782 0x1bc424988cf132a) (w 0x233e178822f0d96 0xb546dd85ed13cd 0x35744674a298d96 0x28a449848cf85e2))) (q (q (w 0x124c46788e1070a 0xe1617886cb0de2 0x233e4ca862b11b9 0xe1419b88e11aba) (w 0xbc436586f1045e 0x236c1808ec8870b 0x175c4c2499587c6 0x230446e8521132a)) (q (w 0x1c4c4e987270e52 0x1b8435a82f10d96 0xcdc4684385870a 0x129c16f8385130b) (w 0x302a16fc3e30992 0xe1619b824f0b7e 0x270428685bf9aba 0x2b6c17283e30992)))) (q (q (q (w 0x265644a82e5066e 0x357412788cf11c1 0x8bc09b86cb0de2 0x2372467c2f11d52) (w 0x236c18088c11d92 0x14846cf83e317ee 0x1ad417886cb0e52 0x26544c288cf0dc2)) (q (w 0x8a425388cd05be 0x1b7c0e7413d827a 0x225c1788685094e 0x238c365813d0dbe) (w 0x73e0d184d6827b 0x3140a2c1050289 0xc060d18e8085bf 0x51226bc48b0d35))) (q (q (w 0x1a1609e80c50afe 0xb9470f8d050de5 0x132425388d1119b 0x233e36585a70236) (w 0x28624cac13d0d0a 0x2b6e6088a298d4a 0x23b43aa88e50392 0x3aaa5a4c0c50926)) (q (w 0x314c6ab85f50ab6 0x2d24608c5d30caa 0x13242538ad70a1a 0x18ac15c811b0d96) (w 0x1b2c31586ef1186 0x250e4d5894295af 0x2b6a5a4c6311d29 0x33ca56dc1c9072e))))))) (q (q (q (q (q (q (w 0x23ac3658cf38a0a 0x351e56d88e49a0b 0x124c265873d1011 0x1cf647283c1018a) (w 0x27524d5c9ab1dd5 0x2f7c39e858d0b12 0x1644d581070202 0x341447788e50782)) (q (w 0x230c56b80c50926 0x129c46688d88e7b 0x33cc365811b0992 0x2702466c73d0d96) (w 0x2b5e46c850d05ca 0x234417285bf0de5 0x132425388cd15ae 0x265439e811b0d96))) (q (q (w 0x397a2dfc13d0452 0x367c57f85f50676 0x2336476873d8caa 0x265617283371495) (w 0x16fc11486b511a2 0x60c76b46858d0a 0x2b5e082858f1497 0x2fde172833717ed)) (q (w 0x3cac56bc0bf15ad 0x16fe34285bf027a 0x20043b3882f0fdd 0x16040a24685900a) (w 0x145c20e4145818a 0x1c1c36587291d06 0x34160a2813c99e7 0x1c1c47083371b81)))) (q (q (q (w 0xcdc5794d738d82 0x15ac20e4d7b867a 0x2bcc4a385531d8f 0x17b416a4af391c2) (w 0x198c57982e51c3e 0x1b2c3948727087a 0x17b66bd80af1ae6 0x233e68288cf0279)) (q (w 0x1b7c0a2899511c1 0x4f411488cf0d6a 0x3fd47e248cf8b7e 0x12b440286850efa) (w 0x272c4c8864b0a42 0x2faa470c0c50926 0xb1c47281050a0a 0x23ac47681c915b6))) (q (q (w 0xc1c062849306fe 0x23b42828d46932b 0x23844ca86f311d6 0x314365849311e6) (w 0x265608289aa91c3 0x23ac4a3854b1d8d 0x26ae3658e831322 0x30242ba81051495)) (q (w 0x26521bac3751f82 0x3ccc733899580b2 0x26ac1ba86f11497 0x23842eb88f31b5a) (w 0x4f43658493018a 0x23421bac8cf0b7e 0xe1446848e185ca 0xe1636588e10de6))))) (q (q (q (q (w 0xe142eb85ed1495 0x124c47086f111d6 0x16fc09e82290d96 0x16fc7518375119e) (w 0x1fba09ec2291186 0x3a52114c2c713be 0x4f447143758c7a 0xe162848ea8827b)) (q (w 0x14246ff8b75049d 0x16fe19b82e50372 0x101a2f6c67501f5 0x233e00280370772) (w 0x1b2c37882f1112d 0x5160a2813d0c36 0x186c36588e10de1 0x251a0a2c13d028a))) (q (q (w 0x51447149ab8cba 0x277e3848728828b 0x292e475850511c9 0x3042579c8c30c46) (w 0x23ac47788ed0a0a 0x2bcc30d86cb094e 0x1bc41778e1f0dde 0x4f430d86cb028a)) (q (w 0x230c3108a4a95e7 0x1bc417786ef15e6 0x4f430d86cb028a 0x142c463414591c6) (w 0x260c37c8edb1126 0x3c1430e861f0c36 0x3b3a4c1c145027a 0xbc45e48af38d96)))) (q (q (q (w 0x186c25388a5125a 0x228a5f5c6e10d6e 0xb9417782f10e7a 0x1adc35a861b0d96) (w 0xcec19b8e5e8e7b 0x19546cf8aff0bea 0x1adc35a86cb1146 0x142c579890a9823)) (q (w 0x1adc0fe86211822 0x2bca608c61b0df2 0x186c44988cb0a16 0x19541518a169a0b) (w 0x129c28688a3142f 0x1be42d386b70992 0x27745a188da9a8f 0x242c49885b70782))) (q (q (w 0x186c37c850b0dbe 0x34146a3850b15e6 0x2fac39e86f91822 0x1adc09e861b094e) (w 0x2bca2dbc983028a 0x1cf437c898f07c6 0x129c4c185b71b3a 0x51435b813d0c36)) (q (w 0x1cf678281448b6f 0x23ca46dc2ef1185 0x234231dc6df0c76 0x169c461863b02ce) (w 0x236c08d84c9094e 0x5142db873d0c3e 0x236c37c8a4b027a 0x186c39e861d0c3e)))))) (q (q (q (q (q (w 0x1b2c4664167827a 0xbbc17286b70d6a 0xae446645b78c36 0x18ee0fe861b0d96) (w 0x18ec468841311d9 0x2bca209c6b70d6a 0x230c47686f9142e 0x186c2db86b7094e)) (q (w 0x4f40a281670826 0x19d434c413d91c6 0x3a144d58692828b 0x17e20b3cd2d0ce6) (w 0x18521d6c3ad03ba 0x11bc2d6403f807e 0x16de3698b088827 0x2f6231dc6810c21))) (q (q (w 0xc0203dc16100f6 0x336a340c8050efa 0x414594473d8012 0x260e2908ff8919b) (w 0xb1a4d5c53319dd 0x188c56d49dd9616 0x2c2666b8c9a942f 0xb1a2f6c3d10bd9)) (q (w 0x1d9c2efca370bbe 0x18ea51bc8111012 0x18ee372823711ae 0x1a6a0a2c4770289) (w 0xbd459046e58cb6 0x154c39448d79b4a 0x4f41b288d69643 0x2ac33b823691af)))) (q (q (q (w 0x2d0e32e86bd0e16 0x2fae1b2811b05e9 0x235e31588d711c9 0x1a62608cd2b0279) (w 0x9343494d05852e 0xb409e4d478cba 0x9ac3c44d73860e 0x1e943bf8cbb14fa)) (q (w 0x42c3ac80031942 0x112418983091832 0x15fc1ab802d032a 0x42e05c80cd18ba) (w 0x1a4a135c3070059 0x1b2c46b426d84da 0x1dfe77382f48893 0xd9447980771a02))) (q (q (w 0xbd23c4c13d0d96 0x2e843c448d7931a 0x3140d28cee8f13 0x287c08584ac931b) (w 0x23ba085c4931062 0x1a1625686850c3e 0x187c2e8810b0bc9 0x148447681c911de)) (q (w 0x1b2c39387290c96 0x142c17a410b827a 0x42c35a86f10dde 0x42e365813d06ca) (w 0x1b2c4938e971175 0x22b47e688ea9743 0x32ee06280cb112e 0x1ca432585210d0a))))) (q (q (q (q (w 0x1bba342c6cb0e4e 0x23b246bc6f111ae 0x42c46b86b50d0a 0xd9424988e50c86) (w 0x1e243658449027a 0x25dc7d88fba8217 0x35ac08f87590f3e 0x209c40e80b5020e)) (q (w 0x34d4565839f073a 0x148402f85af19de 0x124c39387290c96 0x1a1609e81a50afe) (w 0xc7dd82f90561 0x35ac63687b112ee 0x207405a80c3020e 0x33bc69a8acb103e))) (q (q (w 0x15fc2e884930b5e 0xac623b841c8007 0x3f6a085c10b11a1 0x1ec641782f98c3e) (w 0xb1c76087b90c96 0x19f43484c6d8392 0x9b613b826c9af7 0x124c4778cbb18d9)) (q (w 0x35cc46b86b511da 0xd943c488e50c86 0xc1c3658449027a 0x20ec225410b8216) (w 0x3ba43f6881d101a 0x9de2498753089e 0x9dc0e5839f1431 0x33bc08381010a5e)))) (q (q (q (w 0x187c2498ed71e1e 0x21bc30542778ba2 0x42e08588d08893 0xff4227c24b0d35) (w 0x174c6ab8f390bea 0x355c6e38ecd0c6e 0x367a1fec6370ba6 0x1b4c35a86b71cc2)) (q (w 0x22da305c6370caa 0xd943bf47898332 0x182c3778d5d027a 0x42e08586370da6) (w 0x113e79c844f0be9 0x92e79c824b0be9 0x1dfe3348fa10ff5 0x291c1608ae31275))) (q (q (w 0x230a46bc0c50926 0x287c609410b8216 0x2641e088310fbe 0x24c449a88711ea6) (w 0x22e204cc3e30926 0x2e92438c8bb1e6e 0x291e39c873506a2 0x1a743828ba50c05)) (q (w 0x20ec43c8fb7148e 0x203c29785230ece 0x24e45818811101a 0x124c50b8e670782) (w 0x200a301c57f0c36 0x285c47647058392 0x188c38248038926 0x192c5a18a330e0b)))))))) (q (q (q (q (q (q (q (w 0x331c0554a178d96 0x22fc35e87091422 0x23b450b89cb0e4e 0x200c06586cb0926) (w 0x26429089909467 0x23b424986230e0a 0x2b8e40186cb0c96 0x272c49886230131)) (q (w 0x200c3658a3315c6 0x212c35282be9397 0x1d6c4028eb90ece 0x1f7c78a8fcf1da2) (w 0x188c0e483970fea 0x212e05c80cd0926 0x28ce401830711da 0x18ac04c8ae31d65))) (q (q (w 0x200c51989cb0c36 0x1dfc05540998d96 0x148435e86fb15e2 0x1b2c50b872b0e4e) (w 0x24e478a8b308eff 0x255c4bb8ae50df6 0x148441488310e52 0x15fc24987050bd2)) (q (w 0xe5c0e48623027a 0x148463788ee8bd3 0x17a62f4864b0e56 0x2b6c42583130efe) (w 0x15fc36584930c46 0x1c1604c88ed027a 0x15fc42583130bd1 0x18ac3018bbb027a)))) (q (q (q (w 0x264365813d0e0a 0x26609e809904d6 0x3de22f4c1e701f5 0x3974231864b0776) (w 0x9bc13986990d26 0x173c6a382fb046e 0x18ac30486731d0a 0x42c04c88d08c07)) (q (w 0x103c02b90068133 0xf0476483ed07d2 0x2e8429085fa881f 0x371c37786b50e52) (w 0x32c36588970a12 0x124c3118adb018a 0x157c43845fb91d6 0x3fdc2e647058a42))) (q (q (w 0x1424382872b0d1a 0x23ac2fd862b112e 0x188c56d80cb018a 0x6b470745fb8926) (w 0x23bc456820f0576 0x1d9c15f82ad1942 0x1c9432587f31066 0x371c37787050d6a)) (q (w 0x72436588970a12 0x1e5c06580c5015e 0x3f3c06680b90eb2 0x2b6c1cb87f50fbe) (w 0xaee249813d0c46 0xaec315840f11dd 0x39ac3fc881911d6 0xc1c3fa87df1f9e))))) (q (q (q (q (w 0x2b6c1cb80cb0bf6 0x26438984930c46 0x26646888ed0216 0x2bfc2fa8ecb1d55) (w 0x19543658d9f0d7a 0x160449c42bb8c6e 0x12b4207c7fb12ae 0x114c34845fb8926)) (q (w 0x154c42f867b083a 0x22b454e83310ace 0x4f41b2865511e6 0x17ec01680cb0c6e) (w 0xc1c290813d11de 0x17ee25383e30576 0x17ec17a850911d5 0x314c1fe813d06ca))) (q (q (w 0x18dc37886ef0caa 0x2344253860b0d96 0x266461810b0132 0x354a085c3c11c69) (w 0x1bec56045fb8c4a 0x1b845a447058d7a 0x1e5c404802a8eff 0x41c02389429007)) (q (w 0x212e023812a9033 0x21c628481ad0b99 0x2c7a4e5c2fb068d 0x24e2331c6632002) (w 0x3ecc2e34a1792ae 0x2b060e182be9467 0x22a224c4491589 0x1b2c741408b8042)))) (q (q (q (w 0x2b8e2ce8eec95b7 0x3cfa58fc6e31e15 0x18b42f64b4989ce 0x2e863668ddc8bdb) (w 0x36a254fc61f153d 0xb944fc4c138db6 0xdd6366837493f3 0x194a1d6c6db0759)) (q (w 0x1b3c6a54653847e 0x32ee3118f5298db 0x56a173c2e72061 0x18ac5a1415b85da) (w 0x2d0e29f8ed885db 0x2bca55cc6ab1571 0x12647874af38c6e 0x351e30f8f66998f))) (q (q (w 0x356a6a5c61d1cb5 0xffc8144d538c5e 0x130421c83b50802 0x9540f082b3046e) (w 0x13142f88c7b000a 0xb64360872d0d8e 0x3b416a86d70aca 0x15cc1da43ff8686)) (q (w 0x10e437c85eb1b26 0x1c9427d86b9097a 0x1b2c5bf86b50aae 0x876609821c8803) (w 0x3d922f5c61d1db9 0x6d4041472d872e 0x19e08280668107 0x3ba2323c64719cd)))))) (q (q (q (q (q (w 0x1b847224c138926 0x339e365877e98f7 0x14626adc2eb1ca9 0xf445cc85ed119e) (w 0x2f4428685a308ee 0x1c1c365862b1a02 0x1b2c394851715b6 0x3972467c70717a2)) (q (w 0x2a4c139826f156a 0x19cc742850d119e 0xbac365862b1a02 0x2ad626484a7119f) (w 0x31ec55a877f11c9 0x23ca55ac8f30d96 0x2ad456dc5d30c12 0x2e661758c7a956b))) (q (q (w 0x1b8426484a71985 0x324c3018cf29987 0x23b43aa85e30c46 0x169c1f186e10bfe) (w 0x2e641f186cb1986 0x230c55a88f313e2 0x37c4e945e38132 0x1adc57946038686)) (q (w 0x33b409e4ab59aba 0x2bcc5258dbc95e7 0xae43658a5d11ca 0x330e2828dbc9733) (w 0x3ad444b8af31495 0x2bce04c88f31732 0x2bcc1758ee71d69 0x2652579c09911e6)))) (q (q (q (w 0x1cb45dd49958926 0x1dc4758cf11733 0x265444b8a5d1cf2 0x1c1c15c86cb11de) (w 0x124c5cf8f80932b 0x230c4ca88f2973f 0x178e04c85e315e6 0x316c1fb87db0b65)) (q (w 0x21e43be8a731046 0xfde2bf887b10ea 0x1c143edccf119dd 0x206476b810107ee) (w 0x23ac44b857f034a 0x17fc3188ce71ab6 0xfde472813d0926 0x124c1a18e8713c9))) (q (q (w 0x15fc0d2827711da 0x26ac4564277827a 0x23bc24981a504ee 0x9de09e857f07ee) (w 0xbdc456860313ad 0x9dc44b8a5d027a 0x2eaa13bc8e50572 0x9dc4758c1114ba)) (q (w 0x38e213bc2b911ca 0x60442d42f78302 0x1a44138823687ef 0xbac0fa47058d36) (w 0x26413b85e283eb 0x11dc0ed870484ef 0x190c0fa41db8d7a 0x231c60888930e0b))))) (q (q (q (q (w 0x9de2f1809904ee 0x24e47338dc711dd 0x1dcc4d889571f02 0x15fc0d2812d0eea) (w 0x129c28688eb0926 0xf8c09e86cb0992 0xd0c5f848198236 0x1df40968199115a)) (q (w 0x3e045ef88050776 0xf8c47687550c46 0xb3c2fd485b80b2 0x18ac42d86550576) (w 0x1b2c25386e118f6 0x1d545ef485b87c6 0x2cfc600499587c6 0x17dc0cc86bd0722))) (q (q (w 0x388416788ad0bea 0x2ad432a82bb0c6e 0x23bc1e08621132a 0x124c253881910b6) (w 0x16409e83e30d96 0x35f41008b9e9033 0x188c4ac885b8926 0x23b43aa88ef0afe)) (q (w 0x129c55a8c7b11d6 0xae452e83e30926 0x216c4ca49ab9032 0x124c2538ab51776) (w 0x23bc1e0861b07c6 0x8bc28486e10df2 0xae452e89ab112e 0x178c13b88c31032)))) (q (q (q (w 0x33b4475422f8132 0x270c09e82f3112e 0x9dc2d380f284ef 0x186c09c40f3845e) (w 0x1cac3858b6a84ef 0x206654e85e38e52 0x216e23b867d0d31 0x26563948a111f69)) (q (w 0x304c350839f1555 0x14bc6638a3711ae 0x3b5c0838493131a 0x23b246bc57f034a) (w 0x265418388d70cc2 0x23bc40c829110b6 0x263445685210fd2 0x124c2bf8c5d034a))) (q (q (w 0x4e447282770d96 0x34ac44b4661827a 0x23aa3f4c13d05e6 0x169c6c246618cc2) (w 0x216c33088d090b7 0x3cc1178edb0fd2 0x198617489c281e7 0x124c76186b50fb5)) (q (w 0x4f40d2857f05d2 0xba442d866111d6 0x239438288968cc3 0x3ce11780f30cc2) (w 0x4f409c861d0579 0x324c76f8d22857b 0x14342d382bd11da 0x1b7c09c861b0dde))))))) (q (q (q (q (q (q (w 0x132425388d111e6 0x46c1f1813d0d96 0x19861798896857b 0x8bc07982bd15cd) (w 0x68402a812c857b 0x1b2c30e8dd88fb7 0x23b23f4c13d04ee 0xf8c253885b956a)) (q (w 0x4e460886610fd2 0xf8c4fb48d7827a 0x26561798e92931b 0x8bc07988d70579) (w 0x18747888ec2857b 0x235e498813d0272 0x23b409e87e90271 0xf8c15e82e90af6))) (q (q (w 0x3ce253822f01e6 0x3aa2117c7b10f71 0xaf647188f30dbe 0x33ba3d8c2c50c0d) (w 0x66409347e98926 0x17b457681449357 0x11241b741458c5a 0x67c0d288908893)) (q (w 0x140a2841c9387 0x51401b840693ef 0x27dc1dc8b690bda 0x1bec342414588ee) (w 0x3ae430f85d10006 0x23cc46188ed11de 0x4f40d280c31ad6 0x14842548c8a8007)))) (q (q (q (w 0x402430f8d351062 0x230c47688ef0afe 0x694057849311e6 0x192c4f344a9827a) (w 0xee4013805f05ba 0x12a202fc4a70722 0x11040a280038006 0xd0c5678a01083a)) (q (w 0x190c15c86cb094e 0x195466b81da828b 0x28040a2841d1b3e 0x190c5b88343159e) (w 0xf8c52582b914ba 0x386c1a19002828b 0x51405781db93ae 0x10320a2c0f30132))) (q (q (w 0x19740f0801b004e 0x11dc6cf872705ba 0x1bbc20e86b50d76 0x2bc3218acf1402) (w 0x225c5b883430d96 0x14c0d080e88953 0x514254809881d3 0x376c001414581e6)) (q (w 0xaec500841d0882 0xd0c36584a7159e 0x143444b82b916e2 0x26447584c9094e) (w 0x262001c0f3028a 0x2a1a0a2c0030e0a 0x1d54310872d0f6e 0x124c47288ef11da))))) (q (q (q (q (w 0xbac55a84a998f6 0x26447588c3094e 0x81a001c003028a 0x1cb447741459942) (w 0x376c5dd88e519e2 0x129c264850d1a02 0x101a103c6d70e0e 0x1df422c812b008a)) (q (w 0x19e423b88111e0e 0x187c20e84cd00be 0x280408285810ba2 0x6944778f130686) (w 0x33c4467900311da 0x81c32189d714ba 0x2bc24984a70992 0x1b5c15c813d0e0e))) (q (q (w 0x19ec762405f8dbe 0x1bbc67185f70a1a 0x357c31b832f059e 0x1c1c25386551b3e) (w 0x132402f86df0dae 0x17e001809901e6 0xf0440f83251259 0x81e24989b70b5e)) (q (w 0xc9636b832f1735 0xbac75a850b0951 0x26402f82eb1abe 0x4fa001c8c30006) (w 0xc475405f80ca 0x1c2c12a81728007 0xd0c500872b18ce 0x264801855f1476)))) (q (q (q (w 0x5ce07980af0006 0x1ffc0a18b1303c1 0x270435d884d05b6 0x5cc36582eb0a12) (w 0xc07980af0992 0x388480141738132 0x5cc04c800301e6 0xbac5e48ab48007)) (q (w 0x26425381730006 0x26651d90028007 0x23440b9c0cb1159 0x1a1617d83608953) (w 0x3ca382c6cb1a01 0xc113872b9fc2 0xbcc13b8f188f6f 0x4e430e885a909b))) (q (q (w 0x4f436584a71bb2 0xbcc09e884d0c8a 0x1cae3db872b0006 0xba405781db1c25) (w 0xc39580f311ca 0xba425384c9131a 0x33620edc0030e56 0x4640eb80e31e82)) (q (w 0x356c03982e70286 0x9dc47282e90a16 0x2bc00184a70992 0x76c09e872b01e6) (w 0x67c299820680e7 0x46630e801481c7 0x15fc07188bb1172 0x354408c892481c7)))))) (q (q (q (q (q (w 0x31ec71e860301c6 0x15ec17482b90d96 0x15ec46b84a707c6 0x1cac17484a71786) (w 0xf8c0ed813d0006 0x1ce001864500e6 0x265451286b50131 0xc395807301e6)) (q (w 0xe001813d04ee 0x174c2fd82511e71 0x3fcc563863a80e7 0x2a4c61582368133) (w 0x1c40de40e38dae 0x394c7978f2081e7 0x1bba08cc2350cee 0xc54016413d89fe))) (q (q (w 0x76e1ab84488287 0x1fbc7c683090ca5 0x252c3f18827058e 0x1de43be82811416) (w 0x81e0968c870eea 0x252439a8c7514e1 0x1a7c413887b1dfa 0xb9e0e48b3284ef)) (q (w 0x694103457b80b2 0x8a2103c1c900b2 0x8a60e48a0b1296 0x180e1b282f518f5) (w 0x126c0808969024d 0x1cae4a681268c77 0x3ebc16381d1102d 0x1fbe5058ef28f6f)))) (q (q (q (w 0x143240bcf9106dd 0x376c32a8c531d32 0x21344d383fc909b 0x189c370865518a6) (w 0x153c2b0841c87fb 0xff609e83fc909b 0x216e06c84a11405 0x18c4001813d11cd)) (q (w 0x2fd2467c6cb0dc2 0x1df42bf8229104e 0x188c479812d0eea 0x23b4472816700b2) (w 0x18ac468818f11c6 0x23aa0b3c603119e 0x180e37088e7134e 0x180a467c2291601))) (q (q (w 0x59e00181670c56 0x59c31383fd11cd 0xc36584c91186 0x15946d141678dc2) (w 0x59e0b3889687fb 0xec45708023097d 0x1c1c42a89708763 0x113477c46038daa)) (q (w 0x235e74e889090ab 0x15fc266849904ed 0x2536137823684ef 0x302433f884d1cd9) (w 0x1c1c37087131e12 0xbb4394467f91e6 0x14847368e8485db 0x19fc38385750b5e))))) (q (q (q (q (w 0x1cbc777467f91e6 0x9dc479867f03e6 0x1dcc3be8957104e 0x239c2ff8105024e) (w 0x238c0d286330006 0x19fe365816711d6 0x239c3708633134d 0x18ce0b380030cfe)) (q (w 0x18cc33fc2ef2039 0x22ca0b3c1670d96 0x8da319c5570abe 0xc643d2472f84a2) (w 0x10c41da47a58616 0x263615682c092d3 0x10320b3c167112d 0x8ec1b944898912))) (q (q (w 0x4f24e0c313058e 0x235a4f3c6e10c62 0x235e36a8307062a 0x1fae36a85650fd5) (w 0x83a4fbc8191159 0xebc20e4a018516 0xfbc1ca8b22875f 0x11346474a0387e2)) (q (w 0x219626889c510ca 0x28ee02483c3129d 0x3bdc14e835502f5 0x15fc2328d6d0932) (w 0x212e083884a82f7 0x252251dc1071475 0x21944e284cd04d2 0xed400280ac90cb)))) (q (q (q (w 0x195434c8efb08a2 0x2b614890250cb6 0x208c7c6817b0b65 0x3e8a0bdc57f15ca) (w 0x21924a4c1c90c46 0x2b2432c95712ee 0x1b847288d5303e6 0x19dc6ed84ff0c56)) (q (w 0x2b636585651032 0x159419e82ed07f9 0x13ec6ed41f38d96 0x2b417a42ed8d96) (w 0x1dcc09540ad83e6 0xd44650486590ca 0x31ea538c37306de 0x10642d140ad815a))) (q (q (w 0x2b44754aab882e 0x2f405782ed115a 0x234400188e702ce 0x186410b860e82cf) (w 0x33a10bc6b50d7a 0x3182067c74d0ede 0x186677e85b3183a 0x34c20b3c167112d)) (q (w 0x1d362e68ea10f82 0x13f627e85570a0e 0x141e0e48b5b1efd 0x8a43fa80af17e5) (w 0x1bdc163476f8daa 0xed471f46f78fea 0x299653282c6958f 0x40b22fdc6d30bf5))))))))) (q (q (q (q (q (q (q (q (w 0xe065f287230702 0xea431c8e311b55 0xb72573c6d50caa 0x31b437c4aed83c2) (w 0x2c4e24f84bc95e7 0x2f9420e854f1321 0x2c8e36a867b0cf2 0x14843918d550b59)) (q (w 0x2cfe70885a29667 0x282c4ab896b0581 0x2d6e09387750ee6 0x1ce32a862500e5) (w 0x414312c0bd16b5 0x2dae13f820896d3 0x24325b8c18916d1 0x3e3a5cfc88d08de))) (q (q (w 0x1a8c5e24bc388d6 0x140c7544bc58922 0xcec4a38e9e9793 0x2f7c16b894697bf) (w 0x15c4ac42d78dbe 0x23bc46188e51102 0x12441c88d0b0126 0x3845a58697097e)) (q (w 0xd84792826f0aca 0x190c322861b05f6 0x376c36f8b5d0c6e 0x3c1c2ba86d50a06) (w 0x255c7bd8f7e8127 0xbe441988290ece 0x22b447281c9062a 0xaf45dd88ef1186)))) (q (q (q (w 0x159446886430c8a 0x24c75987290c96 0x3c1c2ba845f08a6 0x1f047ff841d0cf2) (w 0x140c5ae8ddb0c86 0x1cc42d386d50992 0x24e67e86df0e0e 0x1c06c8d0b0989)) (q (w 0x1b2417e82b7068e 0x153c24f860312e2 0x275c6af85d5083a 0x1c1c36a82f518f6) (w 0x25660498cfd0dbe 0x17541a382fd0d91 0x153c24f8d230c06 0x1c1c36a8e851ffe))) (q (q (w 0x342a17ecf250d0a 0xb3415b84c5000e 0x5ac0b28090856f 0x175479080ad1e5e) (w 0x123c24f82b70d92 0x2cbc34c85a304f2 0x25c433d829110be 0x20641a283311a46)) (q (w 0x32d409e82fd0aca 0x169c26489590c8a 0x1c1c36f8cfd0126 0x213439440918daa) (w 0x24638386d50122 0x2b632e824d0d2d 0x23940ca81050f69 0x399447188971186))))) (q (q (q (q (w 0x1a64322864305ea 0x1cc417d836104de 0x15d436f856b0126 0x24433c8f0708a6) (w 0x238c18a88ac82d7 0x225c5b888ac84df 0xb361778ad4856f 0x12f217ec2311609)) (q (w 0x1b543928d931a16 0xd166b387268663 0x2ccc44084630fc1 0xe3433e81b50702) (w 0x326c5f281890782 0x3f0447788c311ca 0xd941a2832b083a 0x248c30d86b505e2))) (q (q (w 0x1e1c03d43458992 0x34844408827015e 0x9ec1da847d1666 0x2f945f48bdb04ba) (w 0xc1c391837906ee 0x1f0420e84410a42 0x15cc35a83310ac2 0x2d2c456818905e2)) (q (w 0x1ee2818bc90d72 0x6d441184131101 0x1a3c17c838f1062 0x62403d87270c96) (w 0x22b446188e50392 0x248c1a288ed11de 0x1be436a8ddb0992 0x15842908b4b0f82)))) (q (q (q (w 0x2f2435a86b90662 0x182c28182f10ae6 0x18947e0407b9792 0x2ed46cb4345860e) (w 0x159432588ad05f2 0x7241a287290e4e 0x23bc4618105031e 0x1ad4370889711da)) (q (w 0x132449183650daa 0x365c5858f16868b 0x1a9c54c4347817a 0xd1c4ab896a86c3) (w 0x22b47fa81050ee6 0x225c47684c91246 0x190c09e43479186 0xde673b88e486ef))) (q (q (w 0x230c44b837711de 0x1b541a2834703e6 0x17cc1838cc483e7 0x159437784b5056e) (w 0x314c32a86370c16 0x1b54264892303e6 0x321478b407b80f6 0x24420f9c0bd0336)) (q (w 0x2ce215bc8a91cee 0x4b21a2cbe1106a 0xc5405e834793ba 0x1b542b28da68703) (w 0x2ddc25a8afe8827 0x140c71245a38caa 0x1ae437583308c07 0x234c1f743318d6a)))))) (q (q (q (q (q (w 0x12d469483ae87df 0x19546b18d570cea 0x3af2305c6d51bb6 0x13fc4d646859416) (w 0x12dc0028aec8dd7 0x9cc54980e303ee 0x3a2c44b40e38daa 0xbac57947b58dbe)) (q (w 0x1ed445447e18a06 0x12d42fb47b58fc2 0x18dc6cf8d01059e 0x1c1c36a8d230caa) (w 0xde446144b59abe 0xeec0718e5c86f3 0x376c74289510d8a 0x239402c862b0c12))) (q (q (w 0x12d41bc88c311de 0x1b5436f8c9506ee 0x2dd45fb40e38f6a 0xde619b82e50de6) (w 0x19743468bc7037d 0x1b0400f872719c6 0x12dc1c38dc105aa 0xc946058e1f1936)) (q (w 0x1f8410e824f17ee 0x1b5419b82e506f2 0x357435b85a2803f 0xb941bc801f0c6e) (w 0x13f200fc6d511c6 0xe443f941bf8372 0x93e35f864b098a 0x1afc3528e7f0e49)))) (q (q (q (w 0x155c36a876f1efe 0x1ca2192c1c91296 0xc941838d81049e 0x155c36a8229015e) (w 0x3a943a6424f9296 0xb1a192c55706fe 0x282c12744b59b62 0x13160738952849f)) (q (w 0x2523a6c47d1111 0xe6c2f347b58116 0x178a41ac6230396 0x2abc26345e397ca) (w 0x33f420e48d38f82 0x25660828b5a92a7 0x155c36a8d91158d 0x275e05080f092e3))) (q (q (w 0x37b24eec5031ba9 0x2ddc4f28c530d7a 0x2b1e31b86551a4e 0xcc44718385112d) (w 0x25c21c2c4010aae 0x3604394865b0d7e 0x155c36a832515ab 0x342c35f8e3e864b)) (q (w 0xb440778d810e52 0xa2c3e2836a95db 0x220412787f112ca 0x6b409a88c304de) (w 0x13ec27e8181036e 0xb1a1b5c3650802 0x20cc35f876711ae 0x192c32d82f912e2))))) (q (q (q (q (w 0x20bc54f47f18392 0x1edc25e87b90722 0x360439283070d7e 0x2bce7a5820a91af) (w 0x1d9c54682bf1f16 0xc1c22f8833012a 0xbe4006801d0042 0x1a3c68587290b86)) (q (w 0x349435f84790c96 0x1bbc6e488d3098e 0x13ec36a85570662 0x100412787970392) (w 0x865f58400801b 0x11e41c887010b85 0x37244698d250922 0x252380c4fb0aae))) (q (q (w 0x170c0de801d08be 0x3a843478d0b0116 0x234c2638d2508f2 0x1b5457648d38aae) (w 0xd044694aed8aae 0x349c35a89a691a7 0x3d62582c5570c6e 0x19ec6824b0b8b1e)) (q (w 0x1ca42b2826e9667 0x2dc638386d5060e 0x2dd623584650829 0x2dde23585370b69) (w 0x28025e3c28106e1 0x2bc74d4a0180ae 0x2f2636a82290e4a 0x8da5e3c355178d)))) (q (q (q (w 0x1afc6384bdb852e 0x252c36a876f0a0e 0x1dbe3d485448a0f 0x30323d4c04f1ad5) (w 0x13c59b4bdf809e 0x255c75385b297d7 0x29cc54c4bf192ee 0x2fce63a844310ea)) (q (w 0x2fd618c828506e5 0xf2a337c66f0e69 0xc626584cd0062 0xfb21e5c257046d) (w 0x24e41e084911aee 0xd6e1ad873a899b 0x2f843d082670ce1 0x9fc34d46718bd6))) (q (q (w 0x304059875a8f43 0x19041d4840697ef 0x10d421885f2880f 0x2ba61e08ae89813) (w 0x2b7c2c7869f1271 0x38ca605c97712ae 0xe420240e581ca 0x14465f4c0d881a)) (q (w 0x304e24d8ee49823 0x30ae1e08ed31ee1 0x2cd66198b350eb1 0x1c1200bc1cb002d) (w 0x27744714c538a06 0x1bec4398ade98bb 0x187c36a87251792 0x2b7e60588288df7))))))) (q (q (q (q (q (q (w 0x20443358c471b89 0x2b2c54c80d30a4e 0x2b2e0cf857f0782 0x2b0c1a8835510b9) (w 0x67c22084490932 0x22b420e80af1596 0x15942b084c304de 0x2d7437d86b90a42)) (q (w 0x1f041c883950c96 0x15fc56f85e705f2 0x23cc31085d10392 0x234446188e511da) (w 0x140c62988eb11de 0x31741b286d50e26 0xaf4398807a90bb 0x140c47188eb11a2))) (q (q (w 0x2b0c24c8c46857b 0x2b2e0cf8acb0882 0x158413788ad083a 0x192c37d85210aca) (w 0x2a7c17c8391072a 0x24c479857f15be 0x234446188e50392 0x1c4c5dd88eb11de)) (q (w 0x217428187c10c36 0x23fa049c2bd06ca 0x34da15ec92700f6 0xb5c597485d85ae) (w 0xb5e67e86df1646 0xb5c591ce771131 0x23ac47788c30126 0x24c03d8b2285af)))) (q (q (q (w 0xaf447582d71186 0x230203dc8e505ae 0x225446c88d51cee 0x24c03d82bd91ba) (w 0x255c5158c2a80f7 0x16cc0248051103a 0x2aea16bc3c1150a 0x2a24290857516e2)) (q (w 0x15ac33c8991069a 0x1b7c048816b032a 0x23ac03d83650daa 0x107418a8aca8123) (w 0x15942a785611122 0xe441ca86fb0a42 0x2b7c17c85e70c96 0x22a42e881c90afe))) (q (q (w 0x39dc31087131146 0x1e5c505850682d7 0x1d643c88fe71292 0x159440c810704ba) (w 0x2cc06088bb10ca 0x15fc0d280590702 0x22940e48623040e 0x230c0b5892d126a)) (q (w 0x2c2a0b5c6d50e26 0x2284103c3c100b2 0x5ac49388c91256 0x2394049807b0122) (w 0x126429389b680f7 0x24605d8d6b082a 0xd447c58c1d1749 0x3d243cd88270bd6))))) (q (q (q (q (w 0x1dcc3bc877d1456 0xaf2048c091025a 0xdaa03dc09300f6 0x6fc46588c50c3a) (w 0xe141b588ec8127 0x235a049c0930c42 0x2f843f881eb03d2 0x93c0068837015e)) (q (w 0x228c27d8621070a 0x155c36a80931126 0xc94462400d80f6 0x24e27d84010042) (w 0x202409683f70999 0x93c05787750fbe 0x1b5427d88ed0e02 0x24c02c86210aae))) (q (q (w 0x36477800d00f6 0x23d41b580211135 0x13ec200861f064a 0x34486890b118e) (w 0x225a006c8d100f6 0xada010c00d0fc2 0x22b203dc11b01c6 0x11ac232894f0122)) (q (w 0xf04310857f150a 0x87403d8059034a 0x8446188eb001a 0x86476800d003e) (w 0x23ba03dc46518d5 0x1cc407140218042 0x24e1a889ea8123 0x269a010c02111c9)))) (q (q (q (w 0xde4576833111a6 0x87427d84010fc2 0x842ab800d0daa 0x1df44ab8276801b) (w 0x31aa010c12b0ee6 0x25dc5e38b310e06 0xe541de80bb8f9a 0x2a045428827103a)) (q (w 0x38e2bf86230b66 0x2ee41380bb1039 0x5ae5e387a506dd 0x16cc60e828100f5) (w 0x208c1078f8b16ee 0x1f1c3e589770f32 0x1ee0cf86230f86 0x30743d78f9102d5))) (q (q (w 0x38c232846b0176 0x2ee5fa819f0afe 0x255c4bb81cb02f5 0x188c3e187cb00f6) (w 0x2ec02c819f0afe 0x1640d2802080f7 0x1ec456402194f2 0x1640d2810111da)) (q (w 0x31ec2ff802114ba 0x230c47281670572 0x1b845ae8167043a 0x86475800d0c56) (w 0x84475809111e5 0x1b843158b5d02ce 0x1fd43a74021801a 0x18ac5ae816680f7)))))) (q (q (q (q (q (w 0x3401086e1003e 0x7c176800c803f 0x166427784da801b 0xf5431a8614803f) (w 0xf243158d008043 0x3b543538a188123 0x2ee0e48623072e 0x136a071c4f11a01)) (q (w 0x25e468a416b8d62 0x6fe53584ac82f7 0x93e29c832312b9 0x1fb47e1852d019d) (w 0x39425e40cf8ea6 0x10b403e40e5897e 0x1844415860e80fb 0xade1398b4484ef))) (q (q (w 0x2a417f816302a9 0xbb624387c0857b 0x1f6a1b5c54b1335 0xe5c30e8c5f176a) (w 0x227c490891f017e 0x23e445a8907110e 0x376c693868d1bce 0x152c36587250c96)) (q (w 0x1f0448943798e12 0x121c1bc868d1bce 0x1c242a586cb0e4a 0x137400483de86f3) (w 0xaf617f82bd02aa 0x38b217fcde307bd 0xaf615e87290d56 0x147c34686b90ddd)))) (q (q (q (w 0x58e2e185c702c6 0x1a341bc837f0df1 0x1b2c3928729091a 0x1c940b187090a96) (w 0x171c38486cb0e52 0x58e001854b0b86 0x1ba4717812f1759 0x23a42518e0d057a)) (q (w 0xc0b181ad06d6 0x152c2e387090836 0x170c17688e682c7 0x34e20b1c1630a96) (w 0x97c10742bd8676 0xbb60e480591672 0x3ce21b5c39718bd 0x11d21bcc5f504a6))) (q (q (w 0x2a221c0c4ef0b2e 0x2efc20e43858dce 0xfde228841c8793 0x34c2216c6cb1b85) (w 0x165c6d744519d42 0x1336355898688eb 0x58a277c4811e3d 0x1aac0b545078b26)) (q (w 0x7e373801e82d7 0x442296c6b51459 0x155c473454b800a 0x18d602c8c9c8c2b) (w 0x181667b86050995 0x694142831b14cd 0x174c313860e8d1b 0xc8456046fb8dc2))))) (q (q (q (q (w 0x1d3e31789f28e03 0x7760ee8bd315c1 0x31223c8c5250829 0x3b44fe42838506) (w 0xc47347998dba 0x17e2415c8e90fe3 0x14e455d45f98c4e 0x15c4ce820e90cb)) (q (w 0x3dac48e48878516 0x3bac28a86709127 0x252c4ab8a2b1a0e 0xfbc3ba8773088a) (w 0x18742e8894f0256 0x2e5c1c445158782 0x13c470948958366 0x255c4bf8eea9183))) (q (q (w 0x26ac3ba87731416 0x14fc59648c5817a 0x232e3228a269193 0x234e05d86a31f01) (w 0x235631b86cd1b41 0x7e2cc85fd003d 0xfa22fdc6550bf5 0x17f668883e9877e)) (q (w 0x367a46bcdcb0769 0x67468d48d98e0e 0x23761788e12833b 0x215a48fc5751a11) (w 0x314469492185e2 0x25261778be691a7 0x824bcc1a11d01 0x15643cc40218dd2)))) (q (q (q (w 0x17262e483dc8f33 0xe3a39bc0590e6d 0x28e24c3c3891412 0x164c6f1499189f6) (w 0x26760c889ce9337 0x1c3438780991cb1 0x2f44339862f0d7a 0x6ee24681ba8133)) (q (w 0x18be34f869d115d 0x1d4202dc05b0015 0x3144ac469d8166 0x1f144ad8720915f) (w 0x18c41e88ce892b3 0x372c2f78d209357 0x273e36882d50bdf 0x3dfa4f9c95b1fc9))) (q (q (w 0x27f6505895b1676 0x27ca513c1a716a9 0x26bc25549f39416 0x39ea4d7c9b11296) (w 0x235e28186cf11ae 0x28b623585350b69 0x38ca533c6cf06ed 0xc5c1a34a798752)) (q (w 0x29e46d54ac1834a 0x2b2e18b89bc94f3 0x38a256fcccf0819 0x11944314ae188f2) (w 0xfc66d4aed8afa 0x16457e8b38807f 0x1ba41ed8b8a95fb 0x2c8e2a4841c8dd3)))))))) (q (q (q (q (q (q (q (w 0x174476a4b2d8aaa 0x2d1636e8cea9677 0xb1a5aac5551bd5 0x2d125b8c0bd0646) (w 0x11142384b458942 0x16ba238c5b50b5e 0x2e6c64d4b8b9246 0x2cee0e48b3a9737)) (q (w 0x17e25dac5931c5d 0x2d5a2fcc6cd0ba6 0x38445f4bc989ee 0x2f4e2a884c097a3) (w 0x302e27a86431bcd 0x30ae11e823b058d 0x320a623c1911ba5 0x11943d789eb1942))) (q (q (w 0x31442da8c2308d6 0x256c3e58827187a 0x14c43ba877b0efa 0x1bfc77a871898a7) (w 0x11ac23287ed195e 0x256c4d888430a62 0x31767e483709087 0x16d441387cd18a2)) (q (w 0x256c61e8ca11086 0x308c5ba48438a62 0x1d6c421881f0b6a 0x316c57581030eb2) (w 0x69462987d7184a 0x106c2b748438a62 0x15fc4a24b75882e 0x18d631a85b2928b)))) (q (q (q (w 0x40aa612c35714c1 0xa2c4ce4c53836e 0x2c4e3678b12933b 0x1bbc37884f705e9) (w 0x318613d823698b7 0x1b92633c8231061 0x2c6c3ed46e5890a 0xbbc7614b1b88de)) (q (w 0x31c600280f098db 0xff2641c9d719a5 0x159425e8d911a16 0x33421fec4eb093a) (w 0x20f43034c85835e 0x321a303c5d10c42 0x17320e5c1cb0186 0x164c75b483d8362))) (q (q (w 0x29ea645c5c70b9a 0xbbc7264a7b831a 0x1a6412c8c60991f 0x2c8a12cc2fb0d36) (w 0x139c6458bbf16aa 0x31861e283ec9647 0x322e34882950d05 0x18ac37886af0155)) (q (w 0x14c43f44c958dc2 0x1b7c5e680aa8fd3 0x327627a8dbc979b 0x2d7e0d58b5f1e19) (w 0x26b24f3c6cf13cd 0x322c34d4cb589ea 0x32fe3668de09917 0x1472033c49300cd))))) (q (q (q (q (w 0x33165cb83390cee 0x1722663c6cd1ac9 0x174c37d86110086 0x172637083750c4e) (w 0x183c30880430a31 0xa545f28b088a33 0x137c28d86c88c1f 0xf7a050c0a1014a)) (q (w 0x1052052cd131c2a 0x1243a9451b8b0a 0xefc4ea404980a2 0x340c2d84611878a) (w 0x27aa37dc58706ae 0x1a4030493b9276 0x1a620b8e4280c3 0xe122ecc2a70bb1))) (q (q (w 0x19921c2c6790b3e 0x19bc39c46658726 0x160c23285aa8cdf 0x30c5fd84aa9613) (w 0x32f63738cbc97cb 0x101e03183d3080d 0x3e4a033c53100cd 0x15d45424cd1854e)) (q (w 0x336627084df0776 0x25e0da82a7012d 0x36e2034c0690769 0x1dc2536cde514da) (w 0x2463847718b0e 0x338e0d18df098e3 0x1d1c736827b1511 0x29b45264a898e0e)))) (q (q (q (w 0x29b624e84eb1b26 0x23a2e2c1b10b89 0x1bf4127408f84f2 0x32c5358aa8849f) (w 0x207c4d888270ece 0x174c31481d484f3 0x18a6060869c83ab 0x1a643a1870f1fe5)) (q (w 0x1c3e2bf8bf08d3b 0x93617d824d1299 0x36d427083fb1a5d 0x13860cf8e7487f7) (w 0x1b603682f31b99 0xba007c00f0741 0x255c26884cb0d46 0x40c53a402f9456))) (q (q (w 0x3fc79344cb81fe 0x151c2088540929b 0x151e36d8d4e8a83 0x227a405c4a31015) (w 0x2d0a535c89d0006 0x31c253aca8b0196 0x127c26184bd0aa2 0x98421289ea9517)) (q (w 0x30f41b9836f0e42 0x212c3a9472198a2 0x39042fd4aa997be 0x3c022fdc6551fae) (w 0x3bf42d785b30a4a 0x2f965f284b29687 0x9a64a0826919ed 0x7da509ca13095d)))))) (q (q (q (q (q (w 0x1b2c6ed41f784ea 0x1f6123807c84eb 0x2e1a5e4c6e31791 0x16540b14b8785ca) (w 0x20e119808282c7 0x4f2119c6dd0989 0x3bc0ee413d8d9e 0x131627c89c883bb)) (q (w 0x266a27cc2ef1195 0x13fc71348cb8946 0xdde36583769337 0x1ca036c64500d9) (w 0x1b3456340738da6 0x1d3e35a874e8da7 0x9624e4c62115d1 0xc8c53a4259849a))) (q (q (w 0x2176365885c94eb 0x26aa46bc0e711ad 0xef457649ab882e 0x26be1cb89ae958f) (w 0xff2574c61f1675 0xa2c07443fd8d9e 0x466118811881d3 0x392211c4231029)) (q (w 0x68c58d40e58db2 0x2bb66da8f5e902b 0x72a464c0bf1191 0xa0c22341cb809e) (w 0x111e0ca86fa8507 0x237a37dc00311e1 0x212246fc8a7018a 0x28fc56448498636)))) (q (q (q (w 0x2c6e6968c58947f 0x213c20a85890cdd 0x8c41a445899f72 0x19be3228e1e8693) (w 0x144637f85110e39 0x213e5f6886f1bf9 0x381211dc23b0bc9 0x18dc6f44b3b81b2)) (q (w 0x17345e0847a97e3 0x27fa23dc1b10abe 0xd5c6524bc18b2e 0x316617586f298a3) (w 0x117433382310d05 0x266c1108ac91fe2 0x121c27d8ddb1ec2 0x269c35c86cf098a))) (q (q (w 0x190c6f44ceb8c8a 0x171c21985ca99db 0x1e6c5798b1499e3 0x48c3ba87791416) (w 0x2fec0248c6095e7 0x125424b85fd0fda 0x124c4d28eea99e7 0xbfe17f816a934b)) (q (w 0x3cc267bc4931f01 0x1a8c2584d038c46 0x101421b8ce88963 0x3bac4b387369a0b) (w 0x2c5c4e447378926 0x41439b49678926 0x20143528b269393 0x3140e488d30176))))) (q (q (q (q (w 0x2c5e5218ba891a7 0x2712514ca291429 0x209c38749c58c02 0x336a593c7730efa) (w 0x2aac5644d0987ba 0x33060e38cc09a23 0x2f32689c28b1951 0x3141494bcd8ce6)) (q (w 0x125424b89d48527 0xc9a4eac4b3095a 0x14ec6224d1b85c6 0xb2c2598caf0886) (w 0x2b9450f8979186a 0xe5c41988310efa 0x1d4403f80168887 0x315423987f70ed6))) (q (q (w 0x30dc611851a802f 0x3ca43e5882314de 0x3a46598f990206 0x24fa03fc531034e) (w 0x1ea4096447380b2 0x1b3c6de451b824e 0x193c4ac83728ea3 0x9a23b5c2850636)) (q (w 0x1d945fc47a98afe 0x1fde3188d748ecb 0x317249fc1a51875 0x1f5c7e449598fae) (w 0x146c3ea800e92f3 0x3e4258c4d1dc6 0x1936326853b1ef9 0x16242088c551405)))) (q (q (q (w 0x8847f844118eb6 0xa861508bda9407 0x10dc21e8a031751 0x29be3668bf09407) (w 0x2a8217fc6b105fd 0x2f6e1ab81950b0e 0x106c2b44bf18dfa 0x6c5344569882e)) (q (w 0x313a5fcc6c31c66 0x207c22687110eae 0x26dc18683550202 0x25145508d350b5e) (w 0x1bf40d28cf50ed6 0x39c4635444d8afe 0x255c4bb8bc70a86 0x207c40e87cd12b6))) (q (q (w 0x21ea388c6fd104e 0x1d5e63589eb1946 0x2fce2bf8bf30b65 0xc6c14289970a85) (w 0x2f1c43787a8932f 0x1f2c411870e9847 0x7143464c458f86 0x1b3431b8d00838b)) (q (w 0xc7429c89b8989f 0x267c5dc431d833e 0x7bc0a2499f8b02 0x146c6118c790026) (w 0x60008793034a 0x4e23283bd1509 0x14c45ed41458eae 0x11941df8af883df))))))) (q (q (q (q (q (w 0x15dc24c89b68a37 0x2be641d86709373 0x3156186831b1749 0x2cc262ec57f1cd1) (w 0x1bf40f74c798a86 0x328e14087a283df 0x17a657c4650b65 0x1484558405f81ba)) (q (w 0x16ac212871881bb 0x108462444258a6a 0x312629289988b57 0x7ea039c07313c9) (w 0x1441f841fb806e 0x1b5c3078b9a93cb 0xfda307c2a3066e 0x166c5de43f7886a))) (q (q (w 0x2e6e68d88d0886b 0x2c6a577caef11a1 0x922316c4870c5a 0x9040e3828700f2) (w 0x3a03cc94b0c9e 0x3e2f385e50852 0x1b745e78e4705a9 0x906299891a838f)) (q (w 0x231a018ce710061 0x1b8c3378d5d02ae 0xb94484850d0992 0x183c1c742499136) (w 0x19c4734287866e 0xa1c47888eb11d2 0x13d427f889705ca 0xb9447289d10a0a)))) (q (q (q (w 0x336a143cf1b11a2 0xf643bf83d50d5e 0x1b8c28289490c62 0xcde1778cb485ab) (w 0x1dc21ecc5310959 0x2e922f3c9b1103e 0x362c4b08cf50642 0x18c62bf86fd12ba)) (q (w 0x292427c82730e5d 0xe3c17d82590806 0xbbc15189ad071a 0x1bf452c44038c86) (w 0x27640c788ae89f3 0x1cbe41588f08cdf 0x192c474866f09f2 0x8dc13d89230d26))) (q (q (w 0xc1c17d834d128e 0x19be2c088e889f3 0x22d429882790b59 0x2da445942799226) (w 0x64c3378279115e 0x13e419c833b11e2 0xc1c12c84630916 0x15cc321838d071e)) (q (w 0x239a13cc9d109ea 0x23a449182df85be 0x1a044b9433986ba 0x3144748c8d1186) (w 0xe2419588f111ce 0x100c13c8c9b0672 0x9e64e884f50ae6 0xb7e474858105bd))))) (w 0x36ac534802311a9 0xcae27f86430752 0x299c35b86b911da 0x3398572)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2507465042780606432925876209954761625336400055097131859973),(1,16979255381),(6,9335079439123485098071),(7,32521533676514632347720556006952800649574948741138),(9,257520848090864494397089906696),(10,761165517469425716),(11,1459363454170425961443322657718391800203130205382385851362740371783686),(15,9408911458012673679558),(16,8523413693780588830886),(21,846840451219166216171825692679),(22,572010483352567861),(23,1022627332334852472087108960296),(24,520008283728189312830263320248296579629128),(31,74357498236005667501834391),(36,1787969185918369801),(45,689131017068421252),(46,8560262138234951311495),(47,65287897924442826694860933),(48,110511187443849),(51,563003285574426649),(52,76775202269755489650253956),(54,92919873872017),(57,9335092958719802507432),(59,140204712984760),(60,8458074321168365905515481684746257),(61,2109620683221846651329439890481184),(62,1207024624592855044),(63,309514329408709984076282667025),(65,7121222419309793493125),(67,62871706577752443885592712),(68,71334187369106840803901585),(69,108313439338637),(71,113262516625542),(72,17114652888),(73,314463973687462303789534789676),(75,7674714813513627435144),(76,140203236507817),(77,604184865318429938479321612437),(79,12544200348019135275027),(80,4990076945549871644891738849583251),(82,5172623584951930333818784113606856),(85,1071984270166999137),(86,1139541561568633005),(93,30528992889953937791459348),(103,2535531480880623379406947543465988),(104,25389360799403214108672004),(105,272378244514577835265767391305),(106,1031441426146336915),(107,2535531483601038735637059490332676),(110,1711489362959507516),(113,1148552060969165015),(114,4706086071084070274140598082797721),(116,2398355975300804952081),(117,8449599696438547423365),(121,60755606746556278678683785),(122,954862087519273109),(124,954862087519248519),(125,1071984270166769830),(132,2576175530970856381356046849376309),(133,12618144960200697331785),(137,14362542231),(139,314474552969101674194794111049),(140,574474001590633507422471577769),(156,761165517469425729),(158,135255501217993),(160,15100879001),(161,572010483352510493),(162,95044101607117074534537179095609599260724770795421704),(171,8412530502476195242009),(173,1148524019194241177),(177,1148557008301678808),(179,1139537711398584407),(181,1103503968993730758),(182,66498963579883003948712076),(184,7564052382712339865754),(185,85767611654165),(187,309516142871316460355549659165),(188,12986944727637142274071),(189,14130768977492395434037),(201,85771571437601),(206,12986944728737324965905),(221,1013430876934512785),(223,102770058275970783923052564),(226,2535558721303479567159450054754309),(227,574473397238435683150463410340),(229,257522056684467054420552785925),(231,10330613552982870114321),(234,1139537714687090857),(237,38386863053417298377572372),(238,8560320691626237665413),(247,572025878663045185),(249,250093206342352544623625445398),(250,127556839186585),(251,92370185085062),(252,73752518749803148616515732),(253,126455515504777),(259,38387195193896964582613017),(260,89464348029142593159110694),(267,9261337508720391168169),(270,139102516584605),(271,576945347090409416261014593684),(275,13490266265),(276,1032518465439133596883513319444),(279,11400574282943886073892),(281,7859182273494592667801),(285,107598382910851810972803117),(288,9298113844446847803421),(290,4686035992509906690073),(292,554662729647884770080879476808),(293,604186074354943536044875063464),(294,12819341489),(295,38388006895683748143300637),(300,127557309030589),(308,1720444885033271343),(309,851250155071479861),(310,129757942767783),(311,105563585749045),(314,16980435160),(315,74357719601440902301991080),(316,60755643707597866792296473),(318,140203236507745),(321,222853690697250034379781521457),(323,106113610088500),(329,3468379745757778149401),(334,1720444883154198590),(336,12483698833),(344,119860794851529),(347,869295894897680544),(349,1139536614034833596),(350,139102986444973),(354,31133160660864922755940356),(356,4612235510912603635741),(357,99135643779503741924089881),(358,135255299727529),(362,1040455223410761921),(363,141574580437472461531079393268393857777689),(367,963886874999824409),(368,10367534088020646502422),(371,250079908047615781915729231880),(374,732891939054826197901163962393),(379,123708547784737),(380,13134568225872583925796),(382,12886466733),(383,609140554521360683072675758280),(384,10330613552982870097937),(386,37783433354935644885319712),(398,4612122911576070422557),(402,626466576952128180762137075897),(403,1148524020201070752),(405,69219342060641019810447528),(408,76473671809139383434019001),(411,118210990448809),(412,959377232823615541),(415,103915996954781),(416,139102986346669),(418,255046176679795866753950859272),(419,18135842811238431282331656),(420,1135012671898640540),(421,1135011022027219100),(428,210015244501051),(429,1720444884026638383),(432,12618144956902162350131),(433,1824027674583752780),(436,38388006895679902000398401),(437,107598382910852910686052425),(438,115464222261428487545389103),(442,135255299989705),(443,139104731439305),(444,604186074354943536044874989709),(448,1013428127551529120),(450,140204712845519),(469,8117540287063193264261),(470,8560320698774204096645),(471,1031444175731146949),(472,70126147164368727669645445),(484,8302016736649750872224),(485,103916332499085),(486,38386973868998523199995908),(487,981902929958609095),(492,12544348973407935283220),(500,99135754595081671299113028),(503,257515709381291294091886379016),(507,130306759336135),(509,609136927743874817037295599753),(510,76472970774313938152071325),(511,1139527816062607517),(512,139103322153144),(513,110513871986848),(515,69218862422775455957721223),(519,12581143382363686453321),(520,19185152562984601204757975953637154198414487076280016450928644),(521,1139548158973976733),(522,224306412503116),(528,14021056788617746849869),(529,37480131907821365780660252),(530,114860939934234693262360653),(534,139102650900633),(535,129661279064764051601522700),(538,1148541614534811808),(545,59319334863195232578728241141538562068),(547,4686035998008136040513),(548,314465182133603519358027694100),(549,886471457437845056170932953120),(550,172884213632034436894852453088861484294169),(551,604186074354943536046754136232),(552,8302025744948584390816),(554,9372008966515296960686),(564,6490611260739975555614857920610321),(566,106389051217826614702506001),(568,871611341004838065631303827472),(569,240188780772654411993527296020),(570,8302007728900203085969),(573,9335065929974876971153),(580,70125999545369695016329352),(596,98966516178965),(600,15827752322189144653844),(602,1607818055877165076),(605,125359158239381),(607,990910679573102740),(610,9003024534998502449353),(611,9335115471769868869780),(613,2398360480549699772420),(614,139104798736604),(615,1261055728781828116),(617,27808430103891370167156756),(619,1062977068898582673),(620,122608969900183),(622,999917878962077846),(624,4612235510914549817373),(625,7969952822025367494789),(628,1031445275377049801),(630,1139528917520195737),(631,8302025743298578620569),(638,1139534415078359193),(643,1139534415481471191),(648,1711436584253612092),(650,20937876489859058136833809813831073800),(652,74357719601440902302081201),(653,257522661590296898781246423072),(654,9298230997419579277484),(662,1130522268155822230),(672,12839492374438441811996),(673,14020088513049668362285),(675,1044961022799421613),(677,83573018345605),(692,1135030266232471759),(693,1148557009710866622),(694,1135030266232471708),(697,14295834808),(701,250085952787434856848778534932),(708,123324527485177723525644364),(709,7748194943148349920961368431214636),(721,76473118411324070578266296),(725,7708157486396601479427820104515600),(731,1139538264443338916),(735,1139534413736353945),(738,68010268698602297355378833),(740,71939609694280514199535776),(748,869299194304897169),(749,4612100396326712680473),(751,1032535083926388641486963384340),(753,1139544860908855470),(755,1535797298432016409),(756,1071984270166769703),(757,13208364209366677250121),(758,127007486189734),(759,604185167070210948325499510932),(763,1062977070777794724),(764,127008962543780),(765,76473561142190688398115016),(766,886464203882927368394676707396),(769,14295572633),(770,63477573957288181621832027826392064082),(771,255046176163273530137538510873),(772,17114652898),(773,1139537714687418465),(774,1108013066782941337),(775,1139516820946329777),(776,31133160651856074234175506),(777,8412688192242479177875),(778,139103322218580),(779,15385147564608570695757),(780,980554901272057160655507292189),(786,232759023736076107085114449942),(788,1769943792292634630),(790,1148544913673625793),(791,37178453918299661143810121),(792,172884213672609161133811841452128656949270),(793,1139534415614607388),(794,240188780329932554224498057238),(797,3468379716618840866835),(803,42041784834258163292459862033897562281),(806,37783433323421443952320585),(808,4021840609816753848364),(809,4575283464424686755886),(816,12416524312),(817,9335097462319832858797),(818,12544222866021097775177),(824,7261414630130764430353781572075593),(831,134155922317481),(834,15385039450176544210949),(837,1148553160547639473),(838,2535558721303479567159450793091080),(846,77078097870501144549785769),(852,1945622115810689074),(873,139103590645928),(882,1139538262832316561),(884,8523409190731657134287),(885,117111478747305),(891,567642167764628043597491691458048284762148),(892,15571026104),(893,8322211925),(896,11363757328498919055401),(898,140204712984792),(903,124834577955048838641868832),(904,3936254411754287011489704428953441751494107168),(912,63144820480369490933441471402379542560),(917,28412966809682178847457300),(918,31133566511758590756855849),(919,14363033724),(923,255041945365640239257001074710),(926,74357498236005667501834387),(932,140203706269886),(933,1720444885033214014),(934,1008921229388414992),(935,1139548709937578153),(936,140202229801161),(937,218254266122244),(938,125357748035653),(939,21104029967045927035778136133412945952),(940,222652312633348),(941,224851335888900),(942,126034501659974905484714052),(943,15385147558008749203476),(944,12416524340),(945,15385147574503101579341),(946,27203930345656096844718084),(947,3547445),(948,1860039978257006617),(949,37782658519626953905217568),(951,37480131907821365579317276),(952,1585336894333091865),(955,3449113),(957,3514649),(958,3547417),(959,134155922579657),(960,3350811),(961,4686035995259021303868),(962,3514653),(963,3547421),(964,8264843959344669401113),(965,3547423),(967,70125962642880395925192856),(968,15053106167432971141196),(969,3350823),(972,1013428127954018461),(973,3481897),(975,3547433),(976,129757943038001),(977,217707194990636),(978,1819489987679600669),(979,224854020571180),(980,14093884498192760496175),(981,2361444477154332344336),(983,222657145061452),(984,59485062437019035182344139724971720708),(986,515042602433362833698198765704),(987,762601591975086493424551100422),(990,115154169283443240294711316),(991,8117535765863527415836),(992,1139531116745236680),(998,3547457),(999,7969822190145161552008),(1000,3579082729299831341076),(1001,3318085),(1003,14647975849153043628057),(1004,3318109),(1005,10330505479785952739345),(1008,117110136438937),(1009,3481929),(1010,1026937276696404133),(1012,37782510954693660795731988),(1013,1139548158973821085),(1014,217709342736460),(1015,126034501659974902867107860),(1016,16980279383),(1017,107598382910851808959569961),(1018,126034354072493372836585513),(1019,1040449725382860996),(1022,13208364209916567396390),(1023,9002839869819446468756),(1025,125732122554547016065908743),(1027,1134992872366907445),(1029,76473634987712128990503090),(1031,3514711),(1033,119302783664152),(1034,29319845655362828647956497),(1035,122113314269277611589206048),(1036,1139544860908699805),(1037,8449581680390435315848),(1041,3514721),(1042,1031448024021803144),(1045,16980295892),(1046,3449189),(1047,3481957),(1050,13134536697924534214661),(1052,1139534415213011092),(1053,3481959),(1054,8302025743848535466129),(1056,8265145769249046364316),(1057,37782510914153566225899545),(1058,4021840617514677665836),(1059,8301989711202689261700),(1060,11806479192864682352657),(1061,10330568516987066195975),(1062,139103053717710),(1063,4686035992508765798425),(1064,127008694010009),(1065,1860053722890649650),(1066,33551454954395203388096516),(1067,13490389145),(1068,8302007721203017785480),(1069,1139529467276009619),(1070,1148557009710751928),(1071,9408979023552426016954),(1073,29319919505397767626555414),(1074,309514329740751377404329721885),(1079,3137857),(1080,1013430876397346969),(1083,1909596069181636702),(1087,1013398437112283152),(1091,2109551357672841624852033526038545),(1095,9371594577066536345673),(1097,76774611528019490816663605),(1098,8301904132363334828189),(1109,810733703222796349),(1120,123709488038057),(1122,255041944922882352690147565590),(1124,37782141979249549630447638),(1125,9076811514592278274183),(1126,27808503967456346931142676),(1127,42041297754332823351920070234126581768),(1129,3726625148993387438105),(1131,68916630976875148285780100),(1132,140204712960188),(1133,12953526312),(1134,118760209195161),(1135,9297969744653746610197),(1136,12953526324),(1167,9076770979996205047879),(1168,13490462873),(1169,139652338819167),(1180,12618036868861838114889),(1181,56826586148181901351099326660969087020),(1182,2892057),(1183,106390084249001693230407705),(1184,1720444885033271358),(1185,28412966877232324765974536),(1186,38388006895682650913603616),(1187,140200686117036),(1188,123708548587689),(1189,3416421),(1190,218254736023556),(1191,28412966809682178847457288),(1192,436896997308571656),(1193,1148557007831867598),(1194,9408812373322977894601),(1195,3383639),(1196,6491064345282606308354490246627353),(1197,3416445),(1198,37783433305411993916112928),(1199,38388006945224996063715360),(1200,37783433323428041827393568),(1201,1531277205727518788),(1202,17046183999),(1203,255041945365640247503338283028),(1204,1026935627428962436),(1205,1540282755446104086),(1206,959353042293014660),(1207,140204713017564),(1208,626466576952128180762808254664),(1209,12544348973408069525524),(1210,9408839395470833500310),(1211,3383679),(1212,693272114071840245364245659673),(1213,38388007008273741445054524),(1214,9408852906269715611798),(1215,11363568183911840456729),(1216,126456656355462),(1217,8153884266779054907412),(1218,139101174472756),(1219,7121289991448763343008),(1220,13208364209916567396422),(1221,119302649348120),(1222,1387141674538803220),(1223,119303454654488),(1224,1148552060499304632),(1225,31133566511758590756855830),(1226,127558449701017),(1227,37783433323410446352719904),(1228,4095636601008770613294),(1229,1031441426616492230),(1230,4686035992508765642769),(1231,3579082729298825060374),(1232,3137889),(1233,1724931989905735712),(1234,31133049971391631775154196),(1235,135255501316309),(1236,3121461),(1237,69823878770936528099729609),(1239,126034354072506568654004260),(1240,3416405),(1241,250093207855174734044971270217),(1242,73753182891143743537709225),(1243,29319919527919614859722784),(1244,3579082731498989207584),(1245,1445708813008764960),(1246,19647332235247982129479712),(1247,8523368657784919367830),(1248,96725429056282854917668884),(1249,702645111263600673),(1250,7748727257969004527485739950465046),(1251,2892085),(1252,31133049971391630768676889),(1253,7084410015749225414812),(1254,118760746164393),(1255,4726336292130858920871719452713108),(1256,14497161400),(1257,1112492474403037332),(1258,102762089251001896586608646),(1259,6641530511650326749316),(1261,7969952819276588228756),(1262,127557644591257),(1263,1139544860909068476),(1264,16576921686),(1265,84122639433780),(1266,99135754491495030840303621),(1267,15503892681),(1268,2140029502323630850052),(1269,3320765255823988736044),(1270,134155519844536),(1271,9002983995453284728904),(1272,17114652901),(1273,15385147558008749203492),(1274,117110136283270),(1275,1139544860908699676),(1276,1139538263839088821),(1277,1139548161053532221),(1278,126035128835757662777286697),(1279,1013431976714764495),(1280,89464347903048400192700433),(1281,574472188460203541256836948137),(1282,121510330744989),(1283,1040455773166575784),(1284,105015844151461),(1285,3416373),(1286,139102986592444),(1287,139102986543292),(1288,139101979771037),(1289,25692699239116721896062996),(1290,25692699239112873404039188),(1291,15237474527328594444361),(1292,257522057164249056065618214932),(1293,29319845709414273399390228),(1294,128150748948012475185659933),(1295,3514709),(1296,140204109004984),(1297,9297843613625530097688),(1298,135255500955817),(1299,11806353092076122742801),(1300,257522056684620191652699734036),(1301,3383655),(1302,12987070831176427577376),(1303,1139541563179573456),(1304,9335052421375286984858),(1305,77077323026176458289152160),(1306,139103053660317),(1307,103669263303120226372460564),(1308,140204108873912),(1309,3468379739159299039239),(1310,1144045712428294318),(1311,9298230997419579539653),(1312,1589840494832894014),(1313,8302007725051375820960),(1314,1071984266475577509),(1315,7748194942240954539450896461865004),(1317,14563409992),(1318,120960709206164),(1319,2535603289261842429467074712936489),(1320,37783433305389451108974621),(1321,37783433282875301464145940),(1322,14020097521897922011165),(1323,53173907054535285133682388721201586236),(1325,12416393268),(1326,12415565848),(1327,1855518784765788192),(1328,38388006873149807692054560),(1329,1531274456545517588),(1330,1337602078234935316),(1331,16510525641),(1332,8560320698775009566884),(1333,1139528367697231896),(1334,122060556394709),(1335,15369773271),(1336,122113314269277611589181472),(1337,3449175),(1338,68725181423645),(1339,1724930340168548422),(1340,4706086069875033720009534223843460),(1341,1441221704109391897),(1342,1441221706257014832),(1343,3449161),(1344,257520848090832965900827885576),(1345,257520848017045989606123896840),(1346,257520848090832965900962103304),(1347,85768417288277),(1348,9408979023553902657756),(1349,604180935829842289425464361095),(1350,900803498021822473),(1351,3320765255821304053764),(1352,4612100396326377136148),(1353,139100905971886),(1354,37783433305410893599178784),(1355,1855551774141546556),(1356,12618144956902162448454),(1357,2793801),(1358,139100905914525),(1359,13134545706772720951337),(1360,38387896215219308503482400),(1361,1148541614803321039),(1362,9003074085041039228997),(1363,1873550777609060384),(1364,983009019209883096316450643986),(1365,123160269340877),(1366,130857454403665),(1367,139104127500494),(1368,1711437685778513980),(1369,107598124629397786098835497),(1370,1139536614034833592),(1371,2535603290470436149120139872378900),(1372,611612505554079163135789801636),(1373,29319919527907518889558048),(1374,37783433354935644281241632),(1375,2007092),(1376,309514328670786163637647212552),(1377,29319919527907518755242016),(1378,19647332235247982129446932),(1379,3579060206902842753046),(1380,9298230997419579539660),(1381,37781330218939061262123040),(1382,29319919527919614054105113),(1383,139101979713693),(1384,4686035998008135876640),(1385,15571017941),(1386,5132053813380117626610517177598140),(1387,572004987136352281),(1388,10330568534578782437383),(1389,15504023678),(1390,1108013065977798840),(1391,8560271153680745005192),(1392,1013431975841890457),(1393,1148538315932745878),(1394,3514697),(1395,9335083944373252595860),(1396,31133566403653505653219348),(1397,10330505466592283009046),(1398,40878426359450087458611458900663386260),(1399,106115557081140),(1400,12544240884268099321929),(1401,9500909246733405076534437672760215857644091539460),(1402,15385147560759206117436),(1403,40546159957512829663711936759556907028),(1404,8620336073575426348758247408238665),(1405,14430150840),(1406,250085952787394322802864758806),(1407,1062977070778040516),(1408,1873515038850056200),(1409,38386973855493776128655380),(1410,139103590686933),(1411,574473699433001609407595872390),(1412,12987079838376689000521),(1413,4685864846377076596744),(1414,851279296895164548),(1415,2924873),(1416,13171443665532405186568),(1417,990912329042010308),(1418,11363577184513824161817),(1419,574472188275700069523564789896),(1420,12102005421855090458692),(1422,29319845686869884097691656),(1423,139103322169528),(1424,9335178535358992711837),(1425,123709488275616),(1426,864776896871931929),(1427,10367642179909597126688),(1428,27808430166941764950343700),(1429,2629913),(1430,123709890928846),(1431,1148557009711120574),(1432,945824577910268267328631742508),(1433,1148545462288375953),(1434,1002816059321899812604786917382),(1435,10330415389651463372805),(1436,89464237222577360865640456),(1437,9003002018649833971859),(1438,15790975927630359339028),(1439,5172603779724764302148122281754800),(1440,89464237222577360865640473),(1441,7139717694815128776633433838682144),(1442,972894630655205523),(1443,1108013065977659545),(1444,1139534415213011077),(1445,9335025395928627650713),(1446,1112516666678870180),(1447,572025878662783005),(1448,1108013065977536665),(1449,31133418937806000879116353),(1450,1013428677710028960),(1451,1108013066178961561),(1452,945888953394594157173219557438),(1453,232759023736076107084845989908),(1454,135255501217945),(1455,9408708773486836031641),(1456,4612235505416387600413),(1457,1108013065977733273),(1458,130857454641328),(1459,127557778972856),(1461,89467041267314542250369062),(1462,13208364209916567248966),(1463,7121298997548305088657),(1464,11363757328497979400217),(1465,12544348967910376710164),(1466,1135030266232430748),(1467,12986944719391476154397),(1468,69823804974946434319433862),(1469,12544348966810663755796),(1470,2878034374362090676251),(1471,135255031455928),(1472,16376455352),(1473,127008962560166),(1474,12581147876616525348872),(1475,123709488111797),(1476,1607853794636169276),(1477,12987651859851130929184),(1478,9076811514592278274246),(1479,77077322904563873509220500),(1480,10330856742414945779720),(1481,3468402264857574031380),(1482,15348254072611921371201),(1483,106115557081245),(1484,70423729436210333773013033),(1485,1148524018590228532),(1486,8301904129064263073949),(1487,8486403073003550941265),(1488,15504023768),(1489,267426484283635815526437519368),(1490,38387490413869084560539692),(1491,124825428261900238379884582),(1492,8560302678878136598664),(1493,15101141176),(1494,15503917240),(1495,31133234447846165530722324),(1496,37783433354946641343717405),(1497,1139538264443191472),(1498,9076811514592278274198),(1499,8264704341708907126809),(1500,1585320401323089985),(1501,1908836),(1503,1013428677844263072),(1504,1013430876934693071),(1505,99135754586083817758990406),(1506,7221142000137944994869303342424100),(1507,11806488200064071442464),(1508,127557778710681),(1509,7969952822025031950489),(1510,1148545463832002657),(1512,9371905340287721914396),(1513,73752555643291296035217556),(1514,9408965512751396298927),(1515,1071982620496699568),(1516,5760432131981160568197341918691345),(1517,572024229395660865),(1518,99135754491495030840434705),(1519,10330361346456203501573),(1520,13208332683068834390054),(1521,1148553160883183793),(1522,841827035144207538489986850822),(1523,123708548513961),(1524,74659139314011080502747269),(1525,10330415394599735599109),(1526,1720444885033214017),(1527,138548934615101),(1528,572025878663102529),(1529,871548175553122928988525289504),(1530,11806208965891655467037),(1531,1842001386330562566),(1532,4706086068968265568331064403099785),(1533,3136320334185749331972),(1534,102762421323924269040902169),(1535,3579051200253008257049),(1536,27808430103891370167140360),(1537,3579051193653321211912),(1538,8458230325794783761826883509592132),(1539,31131979875570177766735876),(1540,9003056068993060839629),(1541,16980304073),(1542,8560262142083443753095),(1543,1585320401323122720),(1544,99135754586070623149301765),(1545,1540282755445891091),(1546,106113676836880),(1547,38388006895683750760792096),(1548,4685909893919564873760),(1549,12987070831177568526368),(1550,12987079838376621506589),(1551,12987079838376621940768),(1552,1148557008100319422),(1553,314474552489409746190603722784),(1554,4686035995257544867872),(1555,314466089898014508338383159316),(1556,1148540514956067020),(1557,1387137825576951828),(1558,73752592536779443454517405),(1559,1139532216055480524),(1560,1139528917520589001),(1561,1823973793681547270),(1562,99135643833552435346219033),(1563,12987070831176427241489),(1564,14130629332913497522198),(1565,12987070831176964505632),(1566,1711436584052072507),(1567,1720444884831576111),(1568,3320765255821773955076),(1569,968373434143703104),(1570,11843381705806361255968),(1571,1441187619047546897),(1572,309518561276412066017508425774),(1573,1040453574143418569),(1574,25390246441303524251942918),(1575,17114636504),(1576,4686022485558174384160),(1577,1013430876934185105),(1578,314474553005990651594350796861),(1579,29319956358351318570876972),(1580,1108019663248728217),(1581,74357940962360988441936040),(1582,38388006954232194848694304),(1583,13134568226422474448964),(1584,99135754595077822269685767),(1585,29319919473846178935898120),(1586,2515249074903823188992562502352900),(1587,2924897),(1588,138544975421525),(1589,7748194933777994114737284432904236),(1590,139104731275433),(1591,31133566520768538924982345),(1592,810733705035423879),(1593,99135754491495030974652441),(1594,115465402853049207104331808),(1595,14020088513049668231213),(1596,63478344428853673977732410748730720321),(1597,16980435128),(1598,1441220604597854240),(1599,881516070503235680685217357860),(1600,1040449725718405270),(1601,332153477494243710764112797055557597061252),(1602,869298094524833937),(1603,257506036793989633953746812936),(1604,115465402853036562720612384),(1605,76775497453693314849685697),(1606,12953460752),(1607,127008090103977),(1608,3763397025106856566790),(1609,1148557009711014095),(1610,130857387360353),(1611,309514329408709976929457143833),(1612,65288783476248604302254213),(1613,12953534641),(1614,140204108865737),(1615,9408979023550479794357),(1616,1819489987478298665),(1617,14610114072242869862441),(1618,38387896201692564689485856),(1619,15101001800),(1620,257511175503540295367743766536),(1621,1724914395572043808),(1622,108202698242201285109817351),(1623,12986944728737727979552),(1624,19647332235236435579551764),(1625,2398355975300804935697),(1627,38387453479834795660148768),(1628,314466089898014508338584485908),(1629,107598198429891477224464425),(1630,1148539965200146604),(1631,16510656728),(1632,107598235323386769858469929),(1633,140204108947657),(1634,623991906020791995925701984413),(1635,15504023736),(1636,869295894963937341),(1637,8523368657784785150088),(1638,119860794867913),(1639,14631444681),(1640,1071986468787331217),(1641,604183655912936430039030988932),(1642,1143983031338934325),(1643,139103590383803),(1644,334873742567327685716693612576679005519880),(1645,74357498236005667501834374),(1646,1144052852139499615),(1647,1607802660835196936),(1648,1108012515215138985),(1649,10330613570575056158737),(1650,74357129233564152391467154),(1651,139103724904649),(1652,574473094970082798742581878982),(1653,5152356029117629679898151360077993),(1654,134155519844553),(1655,29319919527918515347783700),(1656,1013431976446238880),(1657,3992279858284435089653980424195340234385465348),(1658,38387896273767753061204000),(1659,12544240881519320178708),(1660,9408974512256620175567),(1661,1148555360443285679),(1662,140204712829133),(1663,7859141737249454276765),(1664,140204109005016),(1665,89464237222577361335427080),(1666,574473095154568256077478568134),(1667,107599010100150317097787465),(1668,4990047236500344315688311944708230),(1669,1067478469435760772),(1670,1585320400450560032),(1671,4686035992510108016665),(1672,623993719446414923061595390160),(1673,257511175503508768520681955336),(1674,14020088513050138124341),(1675,1076486768202145926),(1676,14429888665),(1678,12986944728737324933137),(1679,1035950524204638342),(1680,972894631594852500),(1681,140204712960220),(1683,139105000005852),(1688,123709689569486),(1689,1148543814161858713),(1690,29319919527919614859411478),(1693,37782510954696409440813088),(1694,85770296369245),(1695,4990042280206309504225034221305990),(1696,8486475169636828758163),(1697,15369699512),(1698,139102718189752),(1699,33249260523574189116170278),(1700,140203303542985),(1701,7261914757906635710466344683380773),(1702,7969822190145161560199),(1707,129757876101316),(1708,9076770979996407218326),(1710,16510656696),(1711,17114636472),(1712,9408979022452310376605),(1716,4575283472122610548773),(1717,1842020078028251140),(1718,6936816844380297962602180143947780),(1719,74357498204473873174823064),(1720,7121289991448763277457),(1724,140203303379125),(1725,1062977069368598703),(1727,1049433282452955268),(1728,1139540463198052540),(1729,1062977070509400240),(1730,101166411939912),(1731,12544240884268099248148),(1732,29319919527921814218211350),(1733,4612122917624860639254),(1734,123709957939360),(1735,1013431976379097248),(1737,990910679573217413),(1738,3579051193653321211926),(1740,140202632265903),(1741,1013431976714756297),(1745,1139540462862344349),(1749,8449581680390569533588),(1753,26297162157915840696205332),(1754,9076770979996205965462),(1755,5756068766866458976280),(1756,122060220833942),(1757,846776247694598292),(1758,140204108873929),(1759,36875853429412795251048468),(1760,869298094323679380),(1761,134154848575641),(1764,1139534415078768788),(1765,9002984002601856114836),(1767,1148536116775346326),(1768,140202632405182),(1771,127558449897625),(1772,134155989352550),(1773,16376455384),(1775,10330568534581466963993),(1777,9076798002144061571207),(1779,139103791939799),(1780,134155989688535),(1783,1139541011276013700),(1785,8560262141533687939208),(1786,9408979022452780179613),(1787,139101979516989),(1788,1130525566757953671),(1789,1148541614467653792),(1790,1441221704109490201),(1792,8449599694788474871961),(1793,9408852908468806017232),(1795,1148547662922703056),(1796,1071986467646464175),(1797,68010047175511386971357332),(1801,14497022121),(1803,118210990375093),(1804,38387453493361538668937248),(1806,990910129816969369),(1807,135255501054133),(1809,127007888703641),(1812,1013431975908999321),(1813,11806353092076257116189),(1817,70126147096801536703266948),(1819,135254225911961),(1821,126035018141776923609833493),(1822,139104731594936),(1828,96718677692073663508422681),(1829,4706083596715148973401333604860080),(1831,2509127873361407464773122923824372545501708308),(1835,591805464962424588981524570308),(1841,1873550777474801729),(1842,12349063270),(1844,38388006954232195318456352),(1845,1842018980395655174),(1847,14020088513049064284205),(1848,115465033918169381509677135),(1849,31133566520765789206003734),(1851,3800466176181677662233),(1854,1441221704109490208),(1857,1148557009576632508),(1860,1148552060499321016),(1862,1044952223686361241),(1863,14093884496544365551703),(1864,14093884498193632993367),(1874,1013430876733251744),(1878,99135754568056224505733137),(1879,139101979811997),(1880,869295894964731965),(1882,140204712853688),(1883,15101280465),(1885,6247291662279304525052031646597136),(1887,89464348038143194538647559),(1889,139104731201705),(1899,28412966877236173258014740),(1903,139103322218702),(1904,1013431976714739913),(1909,12618036865013211799574),(1912,1139534415213011140),(1918,1585320401457225760),(1919,127555160875089),(1921,134155989352574),(1922,2023526),(1923,140204713033950),(1926,7121271971552024567961),(1931,11363649242107862130708),(1933,12953264200),(1934,954848886466486293),(1938,864795044384989340),(1942,1540300897388216345),(1946,11363649245956354154516),(1948,604186074354943536044875022504),(1949,15385134050510213890067),(1950,1013429226996031622),(1953,12348817480),(1955,1842007985816510510),(1956,124826276812127629019258942),(1957,31131795439656287464644612),(1958,4612122914324849532953),(1959,2109610781212689651809977171755033),(1960,14610393324560448962604),(1962,11806353092076257017881),(1963,1540353673946374169),(1966,89464347903039054343864345),(1968,8301994210404135673992),(1973,572025878662881333),(1978,12987079838376689066064),(1979,15384967400829514850329),(1982,309521886043794948981476966473),(1983,11363649245956354228265),(1984,12544240880419607224340),(1985,222852783928994738480156295172),(1986,7748194942240954539450896461807660),(1987,1387177408666705956),(1988,14093884496543895789647),(1989,89464348029149190027550728),(1992,1819524072808636460),(1994,58488607987598038720321357927275659296),(1995,13208422760010325221414),(1997,4706083583113257583045430704406660),(1998,10330568516986596392967),(2002,1013431426824650909),(2003,123709890871453),(2005,59485184133954048623229245442920431620),(2006,93091014645392451370721300),(2015,1013430875927584921),(2018,9335079443514820132892),(2019,9335047906772287815708),(2021,7121289988698641997972),(2023,99135754523020228232028167),(2024,1148557009711014109),(2030,9408979010356273127603),(2031,83568588398613),(2032,98966247743509),(2033,14020088505352482988085),(2035,1819489987679658030),(2036,8264952076524132671509),(2037,13134550211474074664996),(2038,810733705034899477),(2039,8412399899736201928725),(2045,9408965512753544028359),(2046,77078245480481431196590214),(2049,85772108210197),(2050,1071980419862626473),(2053,900803494196871191),(2054,2535531483601038758157806876155925),(2058,9372022476213258363054),(2059,140203101978793),(2069,1013430876934242449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2756144 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x82c212804f0589 0x21b42688c130932 0x255c429879b1046 0x1ecc3dc87bb0ece) (w 0x2a7c0908b10858b 0x130c29083910c62 0x3c5c7c380af0982 0x187c0e4857f058a)) (q (w 0x3aea090c6fd0ba2 0x1d9c0e7820f0e02 0x1342162c77d0f3e 0xcee408887b138a) (w 0x3e1c02780b3180d 0x1d9c1628f170e02 0x23c409081e90676 0xd940f988ad0826))) (q (q (w 0x48630f81c90afe 0x2204646864b09ad 0x1df44a581cf05f2 0x4844b588111012) (w 0x135a090c1c90afe 0x192c0d18881191a 0x174430f82f9001e 0x14c61587aa801f)) (q (w 0x19b41058209023e 0x25dc54c8e8f0c02 0x1d9c007882912ae 0x7241b2877d0f3e) (w 0x1a9c35081010c3e 0x1e6c5b541f3855a 0x1de433486010d26 0xbe40078e8f0c96)))) (q (q (q (w 0x2044419887b1532 0x72435086a703e6 0x1a120f9c1010c3e 0x10a43ba8765189a) (w 0xbe454f800f0932 0x17440e488330d52 0xa342368414858b 0x83c24c8521047a)) (q (w 0x208c260875b0f5a 0x474314811f10a6 0x20a441880af0182 0x1d9c0078f7f1e2e) (w 0xd94162877d0f3e 0x174430f81c9094e 0x3a08fc101020e 0x1ee43dd882f0ef6))) (q (q (w 0x47c4bb8268801f 0x23c422088290dfa 0xe44209841d153e 0x130c6e588ad0aa2) (w 0x3c5c05780bd0982 0x48408081f3001e 0x1ad427f86cf094e 0xce40e4857f0d72)) (q (w 0x190c6a48a6711e6 0x3c14143840305be 0x230c14382df14ce 0x1c62007c8e90806) (w 0x9ec80a411f8f7a 0x7ce1bd86930d36 0x9ee0d18053190d 0x7cc1c5827f191a))))) (q (q (q (q (w 0x2a44183811f0c96 0x72430f85310dfa 0x239c47688f1018a 0x31413d411f8e62) (w 0x72430f88e7191a 0x1a6a0f9c8ed04fe 0x1d1c2ce81f3199a 0x25543568cbf15a6)) (q (w 0x1b8c32186ef0d62 0xe7c57941f389ea 0x3140d180531802 0x72430f88e71102) (w 0x147c11c852111da 0x44420e80a9197a 0x11fc6f1897501fa 0x1a4c34d87410916))) (q (q (w 0x32fc56981f306f6 0x1bbc35889550d5a 0x2a627a86e30c86 0x31458a86a707b1) (w 0x239c4788767143e 0x72417c88331062 0x2a432588ed0347 0x2b4c605811f11e6)) (q (w 0x1bbc3578a07197e 0x9e4371864309ea 0x1abc50388ef0806 0x1b8c32184f50dde) (w 0x100c00788c30806 0x92a007c2871e36 0x3c47240a98d0e 0x322a007cf1b112e)))) (q (q (q (w 0xe45d4411f887a 0x7ce2438a431a3e 0x23943218d4911e5 0x16640f98d048473) (w 0x363431683750b9a 0x1b7c4758a4b090e 0x8e447288f30c86 0x260c2e64239801e)) (q (w 0xb5408f841c84f3 0x145c24386430702 0x3fb413c411f9b1a 0xae42aa855d11ce) (w 0x266c56442798b9a 0x62c14988e70c2a 0x117422c8699191a 0x47c4748279083a))) (q (q (w 0x36342e685750a2e 0x1cc44758a4b090e 0x3c6c44b86430472 0x2e4a007c287001e) (w 0x3c472411f818a 0x8e6253882a801f 0x15fc17c8c670b5d 0x72447588e911de)) (q (w 0x352447983391816 0x155c461864313ce 0x1c9c394864b0a42 0x15cc533837f0d6a) (w 0x1b2c60581811056 0x14c424988cc84f3 0x239c13dc181018a 0x23a41ba88eb14ce)))))) (q (q (q (q (q (w 0x190c37784f511e2 0x1b8c47442878d9a 0x3b5c2c788f2851b 0x239c0828181018a) (w 0x1ae419586df051a 0x9e415c82870d6e 0x22b2143c00f11ca 0x2ca40d9828d8a7e)) (q (w 0x124c13d810511d6 0x23c447488e7018a 0x3c47282790302 0x192c1178b7084f7) (w 0x7240d98d83115a 0xc0449e8c3a845f 0x1a6c231848b1102 0x8bc47581a30c96))) (q (q (w 0x239c47888ef018a 0xe0c321818111da 0x1abc50384f513a2 0x9ec37184f50dde) (w 0x3c47282790c86 0x4820d1c8c3050e 0x23a411788eb020a 0x13fc36788ed11de)) (q (w 0x23cc35c86b50706 0x2b4c4f38a671a92 0x23c446186430ae6 0x3c13c82870346) (w 0x3143f4412191ca 0x23a46c288e70afe 0x1fa20d1c2ef0302 0x1bac0d1422f8afe)))) (q (q (q (w 0x20aa0d1c2ef066e 0x23c417786eb066e 0x2394090800f0346 0x2784001891c8347) (w 0x1f4203bcec300ee 0xbbc0628d850a62 0x23c447488e7020a 0x1bac19b81a300ee)) (q (w 0x2394321812105de 0x370203bcf1b112e 0x8bc4a280af060e 0x1aec47881218a62) (w 0x2274535898f1152 0x27446bc8e1f113e 0x226c3218e170ae6 0x19a428e41a385ca))) (q (q (w 0x2bc2c78ed6845f 0x22da13cc18105b2 0x41413c83351192 0x2eac0c081a30242) (w 0x190c70f86bb0da2 0x15cc47382e511e2 0x190c6bc88f305ca 0x234417285731056)) (q (w 0x3c6c00788e50992 0x2bec124400f80ee 0x1b4448389ef170e 0x385c474412185ca) (w 0x2344172800f0242 0x1012007cf1b00ee 0xabc79d407787a6 0x68e21e86668243))))) (q (q (q (q (w 0x9262e585170b99 0xb1a13cc5931b35 0x14e445942438486 0x1da43d9427b8a62) (w 0x2e0c18b83bb058e 0x2344177821111c6 0x704169802303be 0x23ac6ab85f904aa)) (q (w 0x2b4c27d84b911d2 0x4ec44b8627015e 0x3dc0048b78850f 0x141404d80230422) (w 0xbbc4718f4d11d6 0x225c31385d30d9a 0x234414388e70276 0x116c1f983dc8527))) (q (q (w 0x2413b8aff19b6 0x77c07b823104aa 0x189c2e986e10046 0xfcc39e80f68013) (w 0x242fc809b004a 0x174c36686e10526 0x26143813b0c4e 0x12bc52589b11729)) (q (w 0x17e404d839107c6 0x2417282d311c6 0x1b3405784c90926 0xa1c47386270ba6) (w 0x30040c081708013 0x95457f83910766 0x230c0ef8b0d00b2 0x3d3405188e305de)))) (q (q (q (w 0x14c446880f501ee 0x26c47582d30046 0x23a427a84f111ca 0x225c14388e70012) (w 0x174c36680af0276 0x17ec03940098c4e 0x1b3437082cd1c3e 0x349a012c60b0c4e)) (q (w 0x1ce0ea874f0bf6 0x316a04dc4410839 0x189c36686e100e6 0x96305882b004a) (w 0x9451285fb0da5 0x189c36686e10c16 0x13fc27a882a804b 0x13ec278882a80e7))) (q (q (w 0x2e84039802511d6 0x23cc12288e2804b 0x23c42e986090147 0x13c44748493004a) (w 0x142444b84fb11ce 0x1a6207acba111d6 0x153445640f78a32 0x10f433a8bb1083a)) (q (w 0x16f422780f70c96 0x6cc0b7413b8ba6 0x1074456832902a6 0x196432b8bb1046e) (w 0x9c42341718c96 0x5c457f85f50d36 0x141433a86770152 0x387c470813b0012))))))) (q (q (q (q (q (q (w 0x174c30488f30dfa 0x13c447484931702 0x9447884fb11ce 0x1b8436686271742) (w 0x17242e080f68153 0x387c470813b0152 0x182447986fd01ea 0x174c36686e11702)) (q (w 0x124c01288f10c4e 0x13ec47384f111d2 0x28a054cba111d6 0x124c0548609059a) (w 0x13c4473889711d2 0x1b8447584fb0a12 0x944788ba10ba6 0x23447a688e28147))) (q (q (w 0x331c51282cd0cc2 0x9447886270dc2 0x3d3444b40a98146 0x2a605488e681eb) (w 0x3e0a07bc6e10599 0x5ec748413b8182 0x192c30488f30dfa 0x5c646888f111c6)) (q (w 0x1d9c5398361057d 0x2b6c748887b10ea 0x7041088b830776 0x234418b81710bea) (w 0x3dc4718cc7144a 0x1b8405484eb11d2 0x944788ba10d9a 0x174c05180ab0cd2)))) (q (q (q (w 0x2a6c25940a98c4e 0x239468e8c1481ef 0x12e41288175112e 0x3ce41bc850309fe) (w 0x192c4738aff0bea 0x1c7438d85210a62 0x113a0b8c8ad0d9a 0x3dd438c84630c96)) (q (w 0x256c43c88230dfa 0x23cc3348e9110e6 0x214181823683ab 0x30542ec817502de) (w 0x3c33b8d1d1102 0x225c18381d50a42 0x2a436682f102e2 0x21e4411857f0dfa))) (q (q (w 0x21cc4ad8a55115a 0x174c05586691d22 0x27c447988d10c4e 0x2e8466380090146) (w 0x239a004c02511e2 0xc5c5ae871d0a62 0x331c00488e305ea 0x1b84748887312b6)) (q (w 0x189c2e980ab0cd2 0x1bf405188d10152 0x9447889f111e6 0xecc218869a8013) (w 0x1b3457f824b004e 0x2143258ab6810b 0x14c47f08af70382 0x13d4275889711ce))))) (q (q (q (q (w 0x1bf400488e909ee 0x1b3446889f111e6 0x28c01288f11742 0x2605486270ba6) (w 0x2431386e11c3d 0x21442188e2810b 0x13ac44b88e511ce 0x23c45d084f709ea)) (q (w 0x2a446180a3004a 0x14341758cc6810b 0x2405185a71742 0x3174479416f810a) (w 0x142c44b81a50c12 0x23c45d088e702de 0x28c0558669004a 0x21447486270ba6))) (q (q (w 0x23cc2bf8cf482df 0x140c44b81a50c12 0x19a45d088e302de 0x189c2e980a30156) (w 0x2b6a042c08511d2 0x1b8470f80850dfa 0x24313802511e2 0x1ebc0008414810b)) (q (w 0x16cc096846501a2 0xacc6e088e3034a 0x342419f82370052 0x304c33a86770a8e) (w 0x1df43cf8a731046 0x21ec43a88790f9a 0x27c44798e910afe 0x225c47288e900b2)))) (q (q (q (w 0x140c27f84eb01da 0x149429a88e7115a 0x17fc04285310a72 0x944788ba10dc2) (w 0x174c05180ab0cd2 0xae405488c30c4e 0x3f9c53840018012 0x3dac4544009978e)) (q (w 0x16bc4f9881e804b 0x28e2788506810b 0x3cf2054c6a11a29 0xc5c42740d188b6) (w 0x239c09c88e882df 0x22b20b8cb5109ee 0x12ba0bacbb1173a 0x1eda0eacfe10eaa))) (q (q (w 0x304c554421195b2 0x92e24185cc848b 0x1ba426e86c3007d 0x1e9a13bc3db0b2e) (w 0x2a416042878636 0x287c3b3886b0153 0x23d2149c317100a 0xb1647e88f711a6)) (q (w 0xb360e48a0b0ded 0xb56166852113f9 0x14fc05f81991801 0x2584292814485bf) (w 0x15fc37e89451846 0x20bc2988c7e85d7 0xc063dd8a1f0f72 0xc0e45888d31171)))))) (q (q (q (q (q (w 0x3f431a891f07dd 0x24ba194c05919b2 0x26ec53e432b91a6 0x55c46843378b0e) (w 0x2ec3518a288673 0x105c23c8ac88177 0xc0c448433b9e7a 0xb16162889886bb)) (q (w 0x221a068c0d10675 0x26a4558433b86ae 0x234425483171f5a 0x1dfc00786d111c6) (w 0x14fc00088ed07c6 0x18ac4d388e7115a 0x12c455943618dc2 0x2874163882f0f76))) (q (q (w 0x14fc0e483230196 0x18346f4811486f3 0xdee00280070da2 0x376c6f481330229) (w 0x14003862b1702 0xbd4469800e822b 0xdfe46881fd112e 0x3e9a1c0c487162d)) (q (w 0x38a42e388ad08f2 0x23943aa84d906f2 0xdfc098812f0702 0x1abc66d80d10df2) (w 0x239c1bd88d1022a 0x18ac4d3800111da 0x1c4c0fe80050dc2 0x23c4365811481a3)))) (q (q (q (w 0x63465840d181a2 0x230c0a08110822b 0x346002800701a2 0x24409984f10225) (w 0x4ce2ff88f31cca 0xbbc172837f1185 0x4e42ee8a1286f7 0x75417a83170526)) (q (w 0x124c47688d11fc2 0x4520eac8e30eaa 0xdec471831712ca 0x1be44688fe111e2) (w 0x37a427886d10d96 0x1cc407e88970226 0x18ac4d388e70266 0x447686e111d6))) (q (q (w 0x342426c8ae08227 0x1040058381021a 0x4bc6ed86af007e 0x50428488510262) (w 0x34431586e10226 0x192c52b404191d6 0x21b45588d150a42 0x121c50587670f8a)) (q (w 0x76a068c3170dfa 0x39ac2c44113831a 0x5bc47441159ce2 0x238c47989bf11a2) (w 0x23c404886b10da2 0x339c282877f001e 0x4ce475804107c6 0x23a441581d511e1))))) (q (q (q (q (w 0x15d408941d591ce 0x23c426f831703b7 0x37a42788de70d62 0x238c4688fe103aa) (w 0x269c473811b06f6 0xc5c5ad41d591da 0x20ac08288f1031a 0x264278857511d2)) (q (w 0x238c0ea88f30122 0x46c7f0804106f6 0x239c46888d31186 0x1b84475862b134e) (w 0x4476813311ca 0xc5c1b682108133 0x75637e88d111c6 0x22b424681971101))) (q (q (w 0xe341c78cc504b2 0x14fc0af41978302 0x2e7428f88ad0292 0x16f42dd8119083a) (w 0x46615184790902 0x1a6c33b864b02e9 0x3ac408c41498d32 0xa8c0cb81490b82)) (q (w 0x1d9c3c3897703aa 0x20143fd87cd0efa 0x23a437e849319ee 0x230447886ad0d62) (w 0x31ec5d68b811cca 0x3f8446988c30132 0x447685ff11a2 0x239c09988e50236)))) (q (q (q (w 0x1b84475862b134e 0x4041de80168133 0x4a47c582cb186a 0x1f8c4358f9d0fb6) (w 0x200450f877d0f3e 0x188c67b8443100a 0x35a00bc05905be 0x1f8c57882cb1f9e)) (q (w 0x377c3ba87791362 0x23c400b80b50186 0x23a441586230926 0x28946f488e31186) (w 0x1d5404c86d11c3e 0x4476813311ca 0x23ac31589a711ce 0x200c08a40178dc2))) (q (q (w 0x1fd4326880910e6 0x7241cb86231452 0x21c204cc4930dfa 0x121c4d583611f4e) (w 0x1b8431589a70002 0x24447981411186 0x225c284827511e2 0x21c206bc8eb002e)) (q (w 0x2ed420e84810aba 0x26445688e904ee 0x35c472875506f2 0x238c47988f1062e) (w 0x230c048827511a2 0x504284860d1bae 0x23b44738017112e 0x17fc47589a70082)))))))) (q (q (q (q (q (q (q (w 0x5e31580010dc2 0x1a94433882d1565 0xc0418b82bf1562 0x234417881c911c6) (w 0x376c37c86d106fe 0x5c29886230c56 0x10600088ed072e 0x25dc34886691d1d)) (q (w 0x12ac7be87fb0c96 0x239c1cb85310926 0x234c19c40998dfa 0x23b447484f7112e) (w 0x26423189b281af 0x10406b84930afe 0x14c400088ed0c56 0x26ca020c01711ce))) (q (q (w 0x225a04cc4930afe 0x4564748bc902ae 0x200452e882f1565 0x124c28684ab0236) (w 0x182406b85cf0992 0x1044798e650122 0x17fc4738531072e 0x447680170b4e)) (q (w 0x17a457e404187c6 0x63c4a881050776 0x19cc281889700b2 0x23b431588f30122) (w 0x104208cc0170002 0x4844bb8ae5106a 0x1e543ce894b12b6 0x3ec0f38b390f2e)))) (q (q (q (w 0x17fc1dd83bd0786 0x48602c86fd0c46 0x3e1c68e8cc10f55 0x252c40e82ed1eba) (w 0x20244ab879f0ece 0x173c0908a991022 0x724311862b0156 0x4642bf800111da)) (q (w 0x3242090c0170082 0x2ce47c3802b18ee 0x256c53982ed1eba 0x21cc43a879f0ece) (w 0x1640e4862310f6 0x69434682ea8057 0x3a443348121062e 0x188c2ff80590056))) (q (q (w 0x5c00088ed0392 0xae02081190dfa 0x2cc40f382850411 0x20244398e710c0a) (w 0x238c18b82d50f2e 0xac44b850316c6 0x17fc08c86fd0afe 0x188c00b862b0dc2)) (q (w 0xae020800111da 0xac090cad311d1 0x2342015c0410c56 0x1c445f94129822a) (w 0x265c4b085250eae 0x1bf42bf844d1846 0x291428e4133834a 0x3d3c19f827f05ba))))) (q (q (q (q (w 0xeec07d81e704e6 0x23b431180ed12a2 0x5261a6867300b2 0x5244568bef10c9) (w 0x2f342ba86c5069a 0x4cc479827d0c12 0x23b43f08897034a 0x4a436781fd0e26)) (q (w 0x387c47180010082 0x1b84315802b11a2 0x2974711402b802e 0x25840a24133912e) (w 0x265c311857f1846 0x13840a488ac828b 0x18245e685750d8a 0x6940a288f304fa))) (q (q (w 0x1264471813300b2 0x1b8446881291c3e 0x23b438980170c56 0x1a7c02086cf0002) (w 0x30454741298056 0xb9c4b08a3b0026 0x15fc0c780590c46 0x5c08c849b0932)) (q (w 0xac34f86a70082 0x484094800111da 0x2f1208cc0410c56 0x384417886d01ba) (w 0x3dfc45687b90ece 0x238c479831714a2 0x225c2818b630122 0x1a7c09481c90232)))) (q (q (q (w 0x104367802b0d4e 0x5c31586e10c46 0xda2015c00111da 0x23a40b8809907ce) (w 0x3dac4688bc916ae 0x1065a888e70a62 0x23a47868b611159 0x325427b88d10cee)) (q (w 0x238c64782a31c3e 0x399447386fd0082 0x17fc44b866116a2 0x23b400b862b0dc2) (w 0x10601588c30002 0xe5c06285e70965 0x234447385310133 0xbbc70f86cf1cca))) (q (q (w 0x18ac37085ff0cfe 0xac461800111da 0x2d0a06ec0170082 0xd541a887b7138e) (w 0x392208cc3170892 0x1d6420a8f91188a 0x46406080b30eb6 0x15fc51d86fd12c2)) (q (w 0xc5c0d289450a4a 0x3a4463a89988233 0x218443589771046 0x149408c822d0a86) (w 0x23a42bf894512c2 0xc5c7a688e716ce 0x3122090c6fd034a 0x1ea438785af12c2)))))) (q (q (q (q (q (w 0x25dc37e857f1d22 0x4a6435882310c2 0x39940908a2511a1 0x10406e88e30dc2) (w 0x4476802b1186 0x4862ff862b002e 0x69408c81290a85 0x16cc2318e068233)) (q (w 0xc143e5864b1046 0x2f342ba834d1c92 0x17fc08c88f304fa 0x69400088ed0c56) (w 0x234418b80170082 0xac461812105d2 0x35b208cc0dd11c6 0x7444ab8823195e))) (q (q (w 0x2b2c3e187cb0a6a 0x15d41a68e491576 0x1bfc479827d179a 0x18ac08c86a10dfa) (w 0x1040d2800111da 0xba44688317002e 0x238c01588c30242 0x1384456411981ba)) (q (w 0x335206cc0d90253 0x46447484eb0122 0xba44688f4d11ce 0x10406e88e30242) (w 0xae00b802b1186 0x854461811505e9 0xe94098841d0bda 0x466787f71996)))) (q (q (q (w 0x2b7427a800f002e 0x239464086e10c56 0x1efc468404191d2 0x145c4b28f6b0592) (w 0x5c2538c4b0082 0x23cc37e800f11c6 0x239447484f50122 0x118c22340418056)) (q (w 0x14c41ea841919d2 0x26ac2d240dd91ce 0x18ac00080dd199e 0x3c47180170b4e) (w 0x23a427a809111e6 0x106020802b11ca 0x8466782151995 0x1bd436184a3007e))) (q (q (w 0x10426e816b09b6 0x1b8447484f507aa 0x8601588e50c56 0xda420e83a511cd) (w 0x103420583bb07a2 0x21ac7388c78807f 0x1fec50f895712ee 0x1bf429884930956)) (q (w 0xdc0fb40418afe 0x19d42f68461042a 0x239c56e83a5083a 0x17fc20283910082) (w 0xfc00088ed0dc2 0x8413e88f3199e 0xac472800f11c6 0x26da06ec62b002e))))) (q (q (q (q (w 0x128403085211386 0x130c25f89db0922 0x36400541158afe 0x239c36781150032) (w 0xf441fa8369083a 0xfc06e83bb0072 0x1bf400788e30c56 0x8413e88f30afe)) (q (w 0xac4728ccf002e 0x4040838854807f 0x69469a839f1cd2 0x14c424983690082) (w 0x13fc28588e7112e 0x15fc00788e311ca 0x255c4bb803081b3 0x33a42318f75103a))) (q (q (w 0xda402083bb073a 0x23b447385310926 0x2392018c57f11ca 0x1064018804193ce) (w 0x23cc06c803f0a1e 0x23b431585ff04fa 0xac00788e30002 0x10201fc021002e)) (q (w 0x26ac2d040418056 0x5c2d380010122 0x23cc3398d1081bb 0x17fc66780dd01b2) (w 0x447685a70c56 0x5c01588e50e26 0x10401f80210992 0x122c03f8880807f)))) (q (q (q (w 0x2894564834d1186 0x3d343398bcd11a2 0x142c06c889711e6 0x23b431586e10bfe) (w 0x238c47287130002 0x8400b802b001e 0xfc20c804111ce 0x24401888f280ff)) (q (w 0xfc287841900fe 0x3c47180210082 0x18ac00085ff0056 0xba40b34021802e) (w 0x1324415800d0a06 0x1b843158e3d0002 0x84478827500e6 0xb44fd8c268057))) (q (q (w 0x23cc018c9650b0e 0xfe38488e3034a 0x1b2c01f859d04f9 0x2344476837b112e) (w 0x35c46182e91fc2 0x400b807311ca 0x13dc370862b1c7a 0xac47484eb11ce)) (q (w 0xfe01088f104ea 0x3ec20e821316c9 0x9f4339859f09aa 0x239c06b88c31c7a) (w 0x239401588e909d6 0x84478827500e6 0x1b84000862b002e 0x148440a4041807e))))))) (q (q (q (q (q (q (w 0xa943a788810e4a 0x154631407f8536 0x1b9434d888108c6 0x2460d2865b00fe) (w 0x107433a82170061 0x6942ba84d50122 0x14844fb403191e6 0x139407e84d31b2a)) (q (w 0xf6c0558ce10d86 0xc40d283970cea 0x23447f0803f0082 0x238c06b88c305d2) (w 0x225c00088ed06f6 0x23a427588e709ee 0x9d403988e50056 0x23c436586e11c7a))) (q (q (w 0xc631580170042 0x10cc33b8bff13ed 0x1fc34d8b6508c6 0xfc018841d0cb6) (w 0x238c46182e91fc2 0x225c1cb837b01ae 0x23a427584f711ce 0x9d403988e50056)) (q (w 0x8447886cb1c7a 0x18ac00086e111da 0x72405d4001802e 0x250200bc3970c46) (w 0x229a010ce4910de 0x25cc478402b9ed6 0x157c41e40318006 0x1061f1800e807f)))) (q (q (q (w 0x16e09f805f00b5 0x1b3c24e84eb0979 0x2463688c5880ff 0x2ae75689af0fbd) (w 0x234205dc49f17a5 0xc1c57a40d79b76 0xcda06cc531180a 0x13d453540dd832a)) (q (w 0x6c412540fb8a16 0x46624185c4822b 0x23e2090c23911e1 0x3622098c8fb09e2) (w 0x3d52099c5770a4e 0x29042d7413f8f9a 0x5262ce8aae828b 0x23d20abc5751b71))) (q (q (w 0x2cc0244167801e 0xa947cd41718256 0x6f417e800700e2 0x1d1c7d381111302) (w 0x363c1eb897d1b36 0x1ac4356859902d6 0xee40028ffc8223 0x170c72b8d051406)) (q (w 0x28dc7ab84870d3a 0xc5c08888e90272 0x23b467c88f10d5a 0xdd43828d01018a) (w 0x239452588e711c6 0x269c4ca85a70002 0x3c36f8a2511a2 0x177a088c995112e))))) (q (q (q (q (w 0x31426787751416 0x241c4858139062e 0x23c44c7890511ea 0x384c7618be7202e) (w 0x169c00781111182 0x1b7c51288d1134e 0x5ac7fd82fe8223 0x5ae2cc81398d5a)) (q (w 0x3d82088c6450221 0x5946388d1f01e6 0x155c26087291d4a 0x2ea432d83b881e7) (w 0x1403187251a4e 0x11640f983e10b72 0x1adc35c80f30c8e 0x1b2c6f386ef0d6a))) (q (q (w 0x2eac32281410002 0x2af2079c505139a 0x238c47981758dfa 0x192c2f8822504fe) (w 0x273446880f311e2 0x216402186451752 0x3c088850500c6 0x1a6c10c85f4832f)) (q (w 0x121c5d583b9032e 0x2ea400286ef0d6e 0x65e322850500c6 0x28fc34d82711479) (w 0x21640cb83a70872 0x191400080631752 0x3c07984870a0a 0x44447941978222)))) (q (q (q (w 0x1bf40bd873483a3 0x2734468857503a2 0x141400780f311e2 0x360c334864b11c6) (w 0x347c42c8221200a 0x2eac0078001032e 0x5ee28286451bd2 0x33a442c822117ad)) (q (w 0x121c20b845908ba 0x924501841c832f 0x121c0bd81810b9a 0x19142828bab032e) (w 0x34141e781f282f7 0x121c2e682491406 0x8c43338d8283ab 0x2b2451e81e784e2))) (q (q (w 0xc120f9c48719d2 0xc5c47986fd12ca 0x44400780f311e2 0x7540c089cd11a2) (w 0x14145d5817b0d9a 0x192c47180010c8a 0x3c51e82711b06 0x75632280010222)) (q (w 0x1a6451f82211751 0x75472541f7890e 0x1b340fb868304e2 0x1914000819702f6) (w 0x3cc2438bab0a0a 0x1a0a0bdc111001e 0x18c41281f703ce 0x1ae468f8459098a)))))) (q (q (q (q (q (w 0x1b3c09e8ad319d6 0x14145d580f302f6 0x3c32281110002 0x6b42b840f391ca) (w 0x106c20b85c30b96 0x14143308e1282f7 0x1524589419791ca 0x23441748e1283ab)) (q (w 0x7cc50185c283cf 0x19240008e13090e 0x1f346fe41f78a0a 0x84636681f68413) (w 0x1adc29081c115ed 0x7dc1ba85c3058e 0xc5c108848701a2 0x3cc08888f10dfa))) (q (q (w 0x74447285050c92 0x20aa088c197018a 0x44436586ef0dc6 0x238c47285050c92) (w 0x14140f388e51292 0x1b2c377411191ca 0x44608888e6832f 0x238c0c088ab1849)) (q (w 0x3b844e685210ab2 0x14140e889491b1a 0x74607988e50222 0x74447885571dc1) (w 0x3ce47280f30222 0xe0018b7311e1 0x452088c6e31719 0x15941d541158aba)))) (q (q (q (w 0x79e19a88d083a3 0x4278816b01c5 0xb9419341f78dbe 0x1e003854a8423) (w 0x33d2109c7e111a1 0xa9c04342158d3e 0x166c5964087835e 0x28ca0d7c5cb0b9a)) (q (w 0x2d540d78479165a 0x85e2888720835f 0x392017c3c1005d 0x2342072c5010752) (w 0x3b446842218f32 0x8e67bb877481db 0x92633d8e090e89 0x2cda125c5251371))) (q (q (w 0x98449d42598092 0x39241b986a7055a 0x1f2c16089c10a4a 0x1dec505875f12ae) (w 0x69418b87750ee6 0x37e06f88d084e7 0x1dd413985350ebd 0x106c2ce80a484e7)) (q (w 0x9d615a88d0814b 0x26da13bc4ff0ea1 0x14944ae427d9a76 0x3d2452f42938dfe) (w 0xad64d88664855b 0xb240cf86a11589 0xb8c46842bf862a 0x74e0e988d08583))))) (q (q (q (q (w 0x2342164c2db11a1 0xccc46842d985b2 0x39e07388d085b7 0x3c216ec2dd11a1) (w 0x36c46840f18572 0xb4616888d081b7 0x2342077c0ef11a1 0x1b5c46842d385a6)) (q (w 0xb9636e88d085c7 0x2342173c6db11a1 0xacc46841d783ae 0xba619688d08567) (w 0x2342175c32f11a1 0xae417a41d983b2 0x77e15c81de85eb 0x7920f1c2b903c5))) (q (q (w 0xb3c46841e58572 0xbfe1a188d0859f 0x2342180c33f11a1 0x1ffc46843059796) (w 0xcb654988d0864f 0xd2a197cb6f11a1 0x301446843338572 0xcde62188d0866b)) (q (w 0x234219fcacf11a1 0x138c46843438c26 0xd864fa88d08697 0x23421b6ccff11a1) (w 0x38044684375993e 0xe066e088d086ff 0x38ca1c1cd1911a1 0xd0446843b38572)))) (q (q (q (w 0xee674688d08683 0x23421decc9911a1 0x35e4468421d843a 0x3e615c80f88787) (w 0x23421e8c2b91e49 0xae47f443d3971e 0xf5e7ee88d087ab 0x23421ecc2b91fd9)) (q (w 0x27e446843db93a6 0xf9e55c88d087bb 0x23421f7c3ff11a1 0x7d446843f38b7e) (w 0xeb61d688d083eb 0x272a119c23311a1 0x77446843f58572 0xffe15c89d683bb))) (q (q (w 0x2342201cfcb11a1 0x235c468440b9792 0x10664e788d08823 0x2342212cb8711a1) (w 0xae46414431968a 0x110e15c88de887b 0x31c2223c2b91515 0xae45fc444d8572)) (q (w 0x116670f88d0889f 0x23420e3c1c711a1 0xae453c44618c1e 0x24604888d088db) (w 0x234206cc0d911a1 0x8444684483985a 0x39615c80e48423 0x29215cc0011231))))))))) (q (q (q (q (q (q (q (q (w 0x3e46a6449989e6 0xe2e4a3838a81f3 0x1be224dc1c3058d 0xcc636586ef0662) (w 0x912143c30d050d 0x1f0c3e389570eee 0x38ac5fa8f90848b 0x67c3d787ed048a)) (q (w 0x91629b85270afe 0x212c3a98c330c75 0x2f7c1a88f910f46 0x2c9c7158bf5178e) (w 0x15fc0cf8245188a 0x2c6058863a848b 0x2a2254c69f09c1 0x33b2054ca0b12b6))) (q (q (w 0x109c1d044ab8d9e 0x12be37e858a8743 0x8ea258cabf19d9 0x6d45cd423b847e) (w 0x1c342ce8742847f 0x37bc77844b98dce 0x130e2558d811692 0x131635586bb0591)) (q (w 0x6fe50589b1037d 0xe9c32b86390be5 0x8c12a81de874f 0x1ae45a68aff1a42) (w 0x18e456f40238d6e 0x296c2628090899f 0x134e1cb8378898b 0x17ba26ac5091a85)))) (q (q (q (w 0x3faa26bc4c50d72 0x93434944d9905e 0x9ac15d424d965e 0x2f1c5fa809284d7) (w 0x23c2049c19f1c56 0x206a26ec8ad0646 0x137e06a80610a02 0xac2072c63901c9)) (q (w 0x127c26f82b18866 0xc8c29c875e89c3 0x39627080e489c7 0x19044da83f70811) (w 0x1b0c28083a90db2 0x137c06a8061093e 0xac41bf406181ca 0x18624f84df00c2))) (q (q (w 0xc1411380230ddd 0x18e428080610db2 0x86c37540618752 0x299a06ac63914d2) (w 0x6403a80d50d6e 0x11dc20e849f1b56 0x102420284330916 0x1d631c80610752)) (q (w 0x1ac00c844f1b55 0x18e456940198752 0x3cc0118a6681ab 0x8e31c83a907c6) (w 0x116c0118a2f16e9 0x458383e107f2 0x18e41d4807501aa 0xe9c412856e8047))))) (q (q (q (q (w 0x2b9c23686c300c6 0x1422684471b56 0x1841d486d90046 0xec407840238c72) (w 0x12f425f86c30942 0x1841d486d90046 0x37cc20e40238c72 0xecc00583a700c6)) (q (w 0x3ac59d86c3093e 0x18e41d486d9097a 0x11dc20340758046 0x128420e83b30016) (w 0x1da06ac6390752 0x36aa03bc41d08ee 0x154403b80d512da 0x18e401180750ac6))) (q (q (w 0x6426740d58752 0x8c03a855101aa 0x2a00cc6390752 0x8e1d480190862) (w 0x1d603b847f1819 0x1de1d686c30695 0x1dc1d480750045 0x23a2011c6390032)) (q (w 0x1adc3774077820a 0x15ca06ac6390db2 0x36ac06a8a6905a6 0x18e400c8023093e) (w 0x8e24f841c8033 0xcb200cc4ff0031 0x19f434a40d59af6 0x3ae141837281cb)))) (q (q (q (w 0x3ce1008f4b0585 0x32aa100c58706b1 0x3210dcbed06ae 0x1b7c544400d8c6e) (w 0x13f409a8dc8844f 0xac60c08c508507 0xf7a161c0c50fb5 0x1b8c27881111196)) (q (w 0x30fc12f8f968223 0x420d811084bf 0x111418b82168223 0x2bd42f089f2842f) (w 0x256c29883171fc6 0x28c40a9885e85a7 0x54e2a984a30b3a 0x2272182c55b141d))) (q (q (w 0x33ca1accf1d07b2 0x2ff47c080510a7a 0x28ac5728a1f025a 0x20cc41488310efa) (w 0x2fc1cb85d10c3a 0x1b542ab8ad4817f 0x187426c880086ff 0x221d3cd87072e)) (q (w 0x315a1d6cbeb0eb2 0x344a1d8cb431a1a 0x18741b543b380ae 0xfde299889086d7) (w 0x22f21fccc6911cd 0x239a120c27b0482 0x13cc23a4407950e 0x124c18b81088813)))))) (q (q (q (q (q (w 0x30402783468213 0x2e943fe83a2809f 0x80c3e9852f142a 0x125c1a88285040a) (w 0x2460f82af013e 0x13c1d6836f06e6 0x28ac1a38059008e 0x1f144118a1f0f66)) (q (w 0x1eec3bd81271416 0x2ad2004c1a5058e 0x33ba023c2bb059e 0xcc1f6404f842a) (w 0x27e61c87388067 0xb62101c22b1185 0x230a102c2e3130a 0x76446142158546))) (q (q (w 0x4de09b8b9a83b3 0xe3c1c482b31411 0x188c1cb80aa8457 0xa8e1c188e88157) (w 0xb3e35686c105b1 0x251c11b8bd5070d 0x2aac229848e8713 0x10721d1c7430d2e)) (q (w 0x19e4344851f087e 0x94c0aa83a30e82 0x2d7c1c3856d04aa 0x35741ba823f0fca) (w 0x190c34585030712 0xacc13a83c31472 0x132406b86b30d8e 0xb0416783db0546)))) (q (q (q (w 0x10620aac40307a6 0xb041ed8b630a06 0xe02119c2330d8e 0x8ae20182c10456) (w 0x1bf449182411541 0x23c447988eb047f 0x326c1c3834d0fe2 0x6ac1c082330566)) (q (w 0xa8c264822b0302 0x55649081550582 0x6e44c382b301ad 0x35e160840302aa) (w 0x51c262801b1afd 0xb6c1608dd70a12 0x131200dc1b901ae 0xb046eb8509043e))) (q (q (w 0x2bba00dc01b0372 0x199c59f4147852a 0x19ec67d8aab0e1a 0x51c36f8d5d1b32) (w 0x261415184c90582 0xb6c4a38aef0036 0x614444414781ae 0x8fa0aac193116e)) (q (w 0x1324459891d0312 0x23ac1a6806d0426 0xb04577832f056e 0x261447881e70546) (w 0x6d40a3801b01ae 0x14c4491897a80db 0x23cc47586fd0992 0xb04153838d069a))))) (q (q (q (q (w 0x35c4c288f1060e 0x1b40da81470036 0x34f44a2406d8546 0x261447881e7060e) (w 0x51c47588f30546 0x79c00d806d02aa 0xa345cc401b81ae 0x3c46e88c311ce)) (q (w 0xfcc6eb850911e2 0x6c07380df0546 0x35e4f1801a80db 0x2c0a09bc1371471) (w 0x42a0a3c6fb04f6 0x22dc00187fb12ae 0x39c06f80af028e 0x1b406b84930036))) (q (q (w 0xe1518f1b0782 0x6c16081371255 0xc2036cabf00da 0x2bc001806d081e) (w 0xa8c06b84930036 0x447740039e36 0x230a001c0030037 0x1a2c6eb40318c8a)) (q (w 0xbc46ae406d8dbe 0x56c45640d78dbe 0x35c476872d1186 0x32c2078b7a81af) (w 0x124c001853101ae 0x2c6206bcf1b0036 0x34cc714861b0eaa 0xbc447581b91bae)))) (q (q (q (w 0x1f8c49c857507c6 0x2dec3fd880112ae 0xf0424980030196 0x42e06b8f1b0036) (w 0x22b209bc1411185 0x23ac036814796be 0x1b617880d70216 0x2eec0a08cbb1185)) (q (w 0x163c49c88091296 0x23cc00088ef0926 0x375c036800311ca 0x194206bc8eb1242) (w 0x80438c8e6f0f52 0x203c4ad876310f2 0x23bc63789391012 0x15fc37e85310926))) (q (q (w 0x1b4000800311e6 0x1f3a036cf1b01ae 0x2aa06bc10d07f6 0x230c498810b8392) (w 0x13dc00188dd197e 0x3c6c03688e90dc6 0x1d545ee41418a62 0x5542d6882114fe)) (q (w 0x1a2c46e8b5f1186 0x1b3423785310b4e 0x4e42ba86f90c36 0x1b8c00082f11472) (w 0xf8c03688e909ee 0x4e644081411e36 0x23cc17882a7028d 0x115c04741418272))))))) (q (q (q (q (q (q (w 0x2c0328083012e 0xbec06b823704ae 0xe3c1c686b10666 0x3e41538dc30df2) (w 0x4e40da814102b2 0x129c00082f10006 0x23a437184f70e26 0xde445b406580da)) (q (w 0x1a2c4928b5f072e 0xf8c371800302d6 0x230c36686f91e36 0x1946e1800111ba) (w 0x1b447484f705e2 0x1574277406591e6 0x2efc1bc841d115a 0xe5c47581b90222))) (q (q (w 0x230c78d83e30006 0x1b447484f711ba 0x13dc17886f91776 0x1c72041c06d11d2) (w 0xe3c417830710d2 0x22046468cbb036a 0x2eec0e480ab11de 0x1be446180830a62)) (q (w 0xc00082f111ba 0x3c6c03688e909ee 0x3502032c0650dfa 0x1b627b8001021a) (w 0x23a4041c42d11e1 0x32032c0650df6 0x277404188e90c06 0x239c178857311e2)))) (q (q (q (w 0x194473400d80ca 0x23b403088e480cb 0x3845f48cd28107 0x1ae428186cf0356) (w 0x277431b82f11c6e 0x2d3c456409780ca 0xf8c04b800d0006 0x299468140ab9e36)) (q (w 0x334444040d78392 0x341c0f4864b17b2 0x20bc3c28be105f2 0x1ecc3dc87bb1456) (w 0x2eec2e881c9058e 0x110423c8e2908ba 0x12f40578521083a 0x2fa41da8cd303aa))) (q (q (w 0x22b447581b916aa 0x1b3c0558003001a 0x237446183e3012e 0x186c71b86b90a06) (w 0x2bec47489dd0c6e 0x3c6c00d806505e2 0x1c4c001809709ba 0x23cc78d83e3001a)) (q (w 0x19436785031472 0x12ec03a400d85e2 0xa143d340658a9e 0x3d1c1b7837306a2) (w 0xa7c12d4075978e 0x61c0c68890812f 0x6540c688a08157 0x270c3c488a081f3))))) (q (q (q (q (w 0x1b343a58f02821b 0x1d5431f82ef10f2 0x3bac4d288c3101e 0x23bc1a681050e6e) (w 0x31447884930002 0x225c474882b11ce 0x13c4525850509f6 0x269a09cc5a70a12)) (q (w 0x230a0a0c6370dbe 0xec047414798da 0xe00188968077 0x1bea047c4ff01f5) (w 0x6a402f40fb86d2 0x556172848280bf 0x462052c6e70149 0x142404841198aba))) (q (q (w 0x21e242808682b7 0x33ea0c2c6cb044d 0x306c37d418986be 0x6ae36f885c8327) (w 0x1bea0dac62305d9 0x1b9c24c406780ce 0x5de0bb86fa8373 0x282069c61d01a5)) (q (w 0x15f400940a1814e 0x29e373816a8027 0x2a20b5c26504bd 0x6a402d40a9862e) (w 0x35639180d480b7 0x1be40eac2f31185 0xdac38a8e3a8403 0x230c00a85d11326)))) (q (q (q (w 0x203441d87e31a96 0x20244a58feb134a 0x1bec30e84931dd6 0xa644614015872e) (w 0x87e14d88c28427 0x230a0e9c1d31185 0x18fc4614227851e 0x8ce32488c28457)) (q (w 0x230a11fc2a51185 0x1c446142418522 0x18e03188c280e3 0x230a0ebc1d71185) (w 0x1ac46141f183e2 0x86610c88c280d7 0x230a12ac7611185 0x89446142238446))) (q (q (w 0x7860fe81e0844b 0x78a0efc1fd03bd 0x7f415441e383fa 0x7f60fe82f484af) (w 0x303a12dc31704e5 0x3bfc1f8425f8a4a 0x80c417804506d6 0x684424881684cb)) (q (w 0xc446d8d6e84e7 0xa3e17282dc84f7 0x240447c8c0b11e9 0xcf45904291801e) (w 0x3447f42998e12 0x8da14dc001114a 0x82a10fc21f0482 0x1f7c3cb804b0066)))))) (q (q (q (q (q (w 0x82e2988fe28067 0x2efc6c781110839 0x2f0214fc4f119e2 0x313c49242a389e2) (w 0x61c5be815e854b 0xaa60188200854f 0x28e215bcd3f1ab1 0x236c57d42c191c2)) (q (w 0x39c26b86f8859f 0x792048ca5b0122 0x10c112809504a6 0x122c02e823f007a) (w 0x7f4018403d800a 0x1766f38d450087 0x3562129c49d056d 0x2d1a01ac0350072))) (q (q (w 0x61c0bb40398062 0xade2858c4e82ef 0x2632067c5fd019d 0x10ac32842db8622) (w 0xbb61198adc85bb 0x2882177c0311c79 0x3d2c3d842f18062 0x14a438a8dbf055e)) (q (w 0x287c17c84ad0c9e 0x1ee43dd8a2b105e 0xb1c1ce839f0f66 0x174430f81c91432) (w 0x1792179c6fb0926 0x193c5c4864f039a 0x10cc12442f58642 0x196c7418725065a)))) (q (q (q (w 0x54a124c2e30e0e 0x17f46b441538dce 0xbee2e8836b1fd6 0xdc11b81d30405) (w 0x12e420e41d383e2 0x2b412b8696865f 0x252c1b540ad8d06 0x9e01381de84af)) (q (w 0x6e47018aa31a61 0x11e40bd41df89e6 0xf3c33c801e82f7 0x366c2ae854d083a) (w 0xcac453401f8b32 0x74c111432b9236 0x120432f869683a7 0x37e468b84da8667))) (q (q (w 0x1b9c3a387490d7e 0xdd60d2889686d3 0x2aba1bccfd11511 0x5ec7d2415382a6) (w 0x166427981b903be 0x1b9c2cc837882f7 0x77e0c788a68373 0x6cc1c682271129)) (q (w 0x3d607a88ea844f 0xcbe1c28249065d 0x18e031806b0015 0x23b2035c0f912b1) (w 0xc47143799976 0xe141248c288007 0x19421c0c6e71842 0x82c57a8c3d0852))))) (q (q (q (q (w 0x82e18b895b0a62 0x10f21c4c34f0761 0x13b445b438d800e 0xe7e18b83151252) (w 0x5fc0be809d02a1 0x5461fb889c813b 0x5f643e88d31115 0x11ac2d480750829)) (q (w 0x7244d7417f8af2 0x2e941ad89ea8747 0xe140a9896e86b7 0x284404d89ea82a7) (w 0x270204dc3070626 0x26a1d8c7cd0ece 0x974183830913be 0x27204dc02d1032))) (q (q (w 0x32dc43d82630f16 0x276116866d06b6 0x160c232866b1c31 0x21ec644844a845b) (w 0x23ca131c827107e 0x26a0a9c36502a6 0x302420e435b8d96 0x1a6c34986bd0cfa)) (q (w 0x14bc1ad8152879f 0x239a0a9c5210a46 0xd6e0a9803115a6 0xe144b781490309) (w 0x6161ad84068293 0x2821adc0311bcd 0x13a4050c41d0baa 0x3c41298db51862)))) (q (q (q (w 0xf4e24e83ff089a 0x6160c284eb06b5 0x25320b8c1711961 0x1fb40b880ff04b2) (w 0x1f2c3bb88231a1a 0x69418b8e490f8e 0x1b3411586f082e3 0xfe40188ad284b3)) (q (w 0x2fac2654185830a 0x11942c2877d0c6a 0x6941c489eb104e 0x5c60b8834f06a6) (w 0x5c21c4c1c30d19 0x70e02c8ac10386 0xfb60e484b5153d 0x2942cf83af1216))) (q (q (w 0x3dac0e1890d1222 0xe442758001062e 0x29b403f8a4d015e 0x1641c481708387) (w 0x70c15c89050c42 0x61429885350a4a 0x327466a41718a42 0x1e8403d41c38d9e)) (q (w 0x239a03dc3910872 0x5c60b885310386 0x70e45d80e11149 0xe2645180e11171) (w 0x313c7b58bd11151 0x2bc0e183ed0712 0xc5c03f8a4d0722 0x5c440983f90002)))))))) (q (q (q (q (q (q (w 0x132438985310a72 0x3720b8c1850a42 0x151423287d91942 0x109c54040dd8ede) (w 0xeb206ec0dd0846 0x40c07f87cd0efa 0x144c14e809f10f6 0xc2411680dd0e06)) (q (w 0x1640d2802d06ae 0x1a204fc5870c42 0x13ac6c98ad30c6e 0x302c24e8a6d00fe) (w 0x26c45d40dd8292 0x1b2c29785230a66 0x42908149126a 0x148449980dd0572))) (q (q (w 0x26e00081710b4e 0x7a43b3826313d5 0x72c6438d4701e6 0x3765d2861f0392) (w 0xd8c3f788730e75 0xa04650865306ce 0xc4c1848ba501ba 0x187c0e481a50012)) (q (w 0x246c0a4891c8013 0x2bec07081fc81bb 0x239a079c0dd149a 0x3fe29080af149a) (w 0x1af42db80270be5 0xe8457440279a4e 0x2fac09682af00b2 0x3afc03a87d5075a)))) (q (q (q (w 0x1dd43e281c9034a 0x23c430f82290f2e 0x5c404d80f301fe 0x1d62908365030a) (w 0x3fe264881300b9 0x5c41b288f100ea 0x70e70e88e680eb 0x243a03ac52100ea)) (q (w 0x24bc4538019013e 0x2ad448b409f9236 0x302c02e81fd09d6 0x26c0798159013e) (w 0x14841b2818502e2 0x18dc6f3409f80ea 0x387448d89170397 0x148403a809f09ee))) (q (q (w 0x364c1e9407582e2 0x424e84eb149a 0x8da04fc6cb0dc6 0xf4435e870b0cc6) (w 0x245c15d86371a4e 0x94a14ecc0b013e 0x364c00c844d07fe 0x24bc24e84eb149a)) (q (w 0x1b8c000829d1236 0x13dc5dd8de6853b 0xe2631b8ad286cf 0xa741b3891b125e) (w 0x9bc1f6436786ca 0x1fc5268391015e 0x1d41b3836511ce 0x26c0b881850a42))))) (q (q (q (q (w 0x18dc32a802680eb 0x1a9c51440278d96 0x26e30f81c915d2 0x129c203815318d1) (w 0x594261407580ea 0x245c0a9c8391646 0x37dc1f64165924a 0x364c1c883b5015e)) (q (w 0x127403f84eb149a 0x206411880271816 0x68419d41718d96 0x3f9c278847b110a) (w 0x5c448a8905113a 0x1c4c1b280f30c3e 0x5940e4825d1816 0x1b2c40c8231004e))) (q (q (w 0x2b4c6f4891481e7 0x1b2c0e180f30062 0x15043ec800111de 0x56403a85210e26) (w 0xc5c08988a081e7 0x44c45141658aea 0x15d418b816514de 0x596152892a8227)) (q (w 0x59453785991261 0x2232089c4eb0226 0x243430d81b11402 0x33b46f48b230f36) (w 0xfb416389270f72 0xe4405781130392 0x29b403f8a4d0d9e 0x442089c3170002)))) (q (q (q (w 0x1f2453d418584f2 0x14c107891d0f36 0x454442828b1c06 0x187c0c2841d0902) (w 0x13c415189170392 0xae448a889d14de 0x61469840538226 0x245415188710227)) (q (w 0x37a447541a19c3a 0x239c0e1c0310d9e 0x24c2029c1a100a6 0x14c47841a187da) (w 0x1d429080f300a7 0x9e6469892481e7 0x8e409142a5804e 0xd5c4544123818a))) (q (q (w 0x228c43e81c9110e 0x14b407e81231136 0xe441db800507be 0x2a340c08169087e) (w 0x1c9418388710b9a 0x196c5088481022a 0x65c1ad841d0c36 0x29bc27882a30146)) (q (w 0x1b8c605814911d6 0x1600086cb094e 0x3ce07980750a42 0x23aa091c1fd1abd) (w 0x1bf4628416980ea 0x15d40c088f3062e 0x120470185c30b9a 0x13c41518185083a)))))) (q (q (w 0x148407988f102d2 0x10fc38583ca81e7 0xc141c8872507a2 0x10741f6865b0902) (w 0x28c36582a3053a 0xd9404f889d1e3a 0x5a604f88b3062a 0x36d427483a50141)) (q (w 0x11341ff80f104a6 0x13ac5268d930d9e 0x1b8c000849d00fe 0x198a078c8e70143) (w 0x249439286370d7a 0x242415288d30cba 0x11cc6cb1816 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,231),(1,4295393304),(2,626464158731288293322432978997),(3,10201784453),(4,11602052032729469454366541537785413738511498158100),(6,1581209),(7,1581128),(9,31435650370187261385113608),(10,3800484190580992712726),(11,3726625148993387438100),(12,15369674953),(13,102),(15,1148541614467653789),(16,314474552489441271389002047513),(17,117112150016204),(18,76772397918730644395302936),(19,9335083946569523175465),(21,76167935017930529062690840),(22,572010483352567861),(23,1022627332334852472087108984872),(24,1908776),(25,125732122491488924701327367),(26,9076770979996406718599),(28,1108002618670784552),(29,113262516691087),(30,4706083593994512175165444792426536),(31,9335065929974407209105),(32,1646785),(33,1049444278709977141),(35,9335083942173356630068),(36,1787969185918369801),(39,314470019017617731374547206164),(41,623988278652717532772567621685),(45,65287787225962336526418065),(46,9335025397026931277877),(47,7969700589106730508421),(48,125908377215129),(49,110510717607976),(50,5132024102819027185515281339555975),(51,53332153114649),(52,76775202269755489650253956),(53,53174799460728737301105959602655404057),(54,118210923012243),(56,110510650499112),(57,16980320457),(58,968327252440260661),(59,14361501719),(60,8458074321168365905515481684746257),(61,315816600588903050466575856467957514575904),(62,1207024624592855044),(63,120960709206212),(65,117108256833608),(66,309514329740872973494287368224),(67,923344037020311688),(68,71334187369106840803901585),(69,108313439338637),(71,139102785183768),(72,9002984002601184600116),(73,53171695937603870008635611007513075741),(75,8707732500884695056524),(76,314467298934514587410553544729),(77,31133566480222945857052692),(78,25760382595489226053896558349919545527977566797852),(79,76472675626408755846119477),(80,8117535783460545953845),(81,139103322202327),(82,9408875425917187055816),(83,77078060940980351418425544),(84,15385147566805177770004),(85,85772108046369),(86,345768926414258358594878222341092171448361),(88,3468379716619109343251),(93,9002997515050206601364),(95,883920321616241741971201433625),(103,2194779064678060968292247138592251662928572553714787729412),(104,6267839039716641829503339923513397),(105,33249260523596731722121289),(106,76473118375285377283366964),(107,250085953045702788528489005064),(108,8458220404439972827368554343465012),(109,117107988783156),(110,8117535782908776644692),(111,86321931657268),(113,1148552060969165015),(114,8707908152267560583343),(115,117108257234996),(116,2398355975300804952081),(117,53170945448830826788433921581571850272),(118,117108525670452),(119,117107988668468),(120,8117535752124195569717),(121,968360237789093941),(122,8264825960890420961333),(123,1481734860644581396),(124,123155503390753),(125,4685909891720541683777),(127,76472491055351687383785496),(132,38388006850642805409718325),(133,250093207781356225953725227025),(134,1008892088639037473),(136,123709756727496),(137,1013430876867535054),(138,1013428677172764817),(139,314474552969101674194794111049),(140,8302034751047588880529),(143,28413151353713248545480726),(144,14362312789),(145,9408870907469856415785),(148,5755947168027521040449),(152,977386678698819648),(153,3579078225696647258134),(155,15100747816),(156,1013429226123550773),(157,27203708975707365537128454),(158,135255501217993),(159,15975317252734615683097),(160,140203102314709),(161,572010483352510493),(162,38387453493361539474243616),(163,139104731275304),(164,140204712886487),(168,7822122132364113715224),(169,1139534415213011101),(170,8117540287063797243956),(171,118211795402847),(173,135255030964276),(177,1148557008301678808),(178,1008925072243327072),(179,13422362688),(180,2821350558302483660454593026072998041237233705),(181,115465624213968196416708655),(182,66498963579883003948712076),(183,4686035992508765741081),(184,5131994388328780008963101723893801),(185,85767611654165),(186,38388006945207401125904416),(187,31133049971391631574081565),(188,12986944727637142274071),(189,5172638440232512420829926620635289),(190,564546602408323900595048357904),(191,53171695937605381276599605333875662889),(194,123709823869143),(196,1148555360443310255),(201,12986944728738264948768),(203,139104731594968),(206,12986944728737324965905),(208,5152296578070402074505722565304340),(209,1135037413527888044),(213,140204712665272),(215,1148541614534860960),(218,89464237222577361268318233),(220,1148557009576796375),(221,1013430876934512785),(223,15384998935372755279892),(225,118211794960424),(226,2535558721303479567159450054754309),(227,574473397238435683150463270964),(229,139103590613207),(231,10330613552982870114321),(232,9335025395928023670917),(233,574460400068223070638363279400),(234,12416393256),(235,90718635196456),(236,125905154768936),(237,67402300209277263400869908),(238,8560320691626237272116),(239,1134990677303369761),(240,1026915284114505769),(241,1026911433608568873),(242,1026915284114505781),(243,106115556941876),(247,572025878663045185),(248,96218475716648),(249,42208100607864899061415723891162710217),(250,127556838957108),(251,1148545463429554376),(252,73752518749803148616515732),(253,126455515504777),(254,864792843481686057),(256,127557845590056),(257,8560118009300698333224),(258,9334921797192131969076),(259,38387195193896964582613017),(260,1950128462002356249),(261,8458074319959292453412463599534124),(264,140200685862964),(265,106114751766568),(266,12953460776),(267,7708107968795214563182757754085408),(268,101716705189928),(269,4686035992508765798432),(270,139102516387892),(271,12483698728),(272,1013428127953821748),(273,8560118009300832780328),(274,8560081975006121230376),(275,8301904132363334688808),(276,1032518465439133596883513319444),(277,15638241320),(278,38387195238936259928244256),(279,9298203973619302105199),(281,15638011944),(284,5132004293360325078770406127902745),(285,13134550210374361554989),(287,11879456808),(288,11879702568),(289,11363685274753373151252),(290,2576106208142118839890548996939801),(292,1148557009710850100),(293,4612122917624860950560),(294,77078356160950272977076413),(295,38388006895683748143300637),(298,12415565864),(299,15385071002865149583433),(300,135255299653672),(301,5699666614769359649473808560234516),(303,1585335794821455904),(305,130568674459805665699946528),(306,38824794879627280103624703397362798814687394299944),(308,1720444885033271343),(309,626466878703895633623031226421),(310,129757942767783),(311,105563585749045),(313,1000352270494192412866270928913),(314,12013690932),(315,17114505417),(316,564568361302189532844076113945),(317,74357203011525000496873512),(318,309514329740872988338835390496),(321,9335065928325274214553),(323,1842040971433844782),(326,85770296336469),(327,7859159749997756579892),(328,68175492874304),(329,4612122919274396745760),(332,1139544860841746589),(333,6845628440),(335,123709958054048),(336,12483698833),(337,123709823836367),(338,42041379171194787092726320732072910873),(339,47189460025189667559203125477257748500),(340,14496768040),(342,2576121063724821755389052287680544),(344,5940423615963669733436),(345,12550823988),(346,15385021453372368724041),(347,140203102118041),(348,14227914836),(349,1139536614034833596),(350,139102986444973),(351,37782510824075525559132180),(352,1148552059895160884),(353,84627943648315083336130577),(354,564564738362135384879714967593),(356,9002839868169239298100),(357,99135643779503741924089881),(358,8458309563629885174702225714749481),(359,118211795755048),(360,103916265185332),(361,126035128835760413234176053),(362,8458299659199629899992081759641641),(363,141574580437472461531079393268393857777689),(364,9002857885867223187508),(365,1387177408666705940),(366,4021840619162602684460),(367,37782068115730203068801032),(368,10367534088020646502422),(369,16980549684),(370,16443416628),(371,16443547700),(372,103916399468596),(373,139100906020916),(374,1108002619811889192),(375,139104731201576),(376,140204108611624),(377,255046176679849913798575333396),(378,37783433336941040000999469),(379,123708547784737),(380,13134568225872583925796),(381,3992318007128340062201930750295545948561547332),(382,12886466733),(383,139100905775156),(384,103915527053364),(385,564561109960881122918252380185),(386,139103322087612),(398,4612122911576070422557),(402,626466576952128180762137075897),(403,9002839868169843277876),(404,334873742567327671813788356026367459196953),(405,623990696393653794982947364905),(406,139100905914420),(407,9408979023553499947060),(408,76473118406817172348903624),(409,1071980420131061933),(410,8458230325791942949723785084305460),(411,968343197439230004),(412,8412152194057900466201),(415,139101979516980),(416,139102986281012),(417,8412688192242478899252),(418,255046176679795866753950859272),(419,18135842811238431282331656),(420,1135012671898640540),(421,7969952822025367101492),(428,954848893110493205),(429,139102718189608),(430,564561109961182881686277660700),(432,117107988676660),(433,1824027674583752780),(436,77077507502624395243356350),(437,13134568225872584286281),(438,7859141735599918260276),(442,83569393803297),(443,139104731439305),(444,107602810124917103867109417),(445,869296443109449813),(447,76472970819351584565690556),(448,1148557007630352436),(449,14429659188),(450,140204712845519),(452,15369691349),(453,9408708775685859410080),(454,40546078795684046724134849727413018677),(463,554662125221656728397125492789),(465,1032473428561973810413603037225),(467,31133566511757490439618580),(469,8117540287063193264261),(471,1031444175731146949),(472,15975173130948329078804),(473,257513593465923039463133675537),(476,1044952222545420340),(478,65288783381669163299807284),(481,140203303378996),(484,8302016736649750872224),(486,38386973868998523199995908),(487,621519652904165554192188309679),(488,864795044049289269),(490,8264825944947502260245),(491,9408979010356273111092),(492,702645110458195989),(493,1112492474402766900),(494,1139538263839088692),(499,611612505554079163135789662260),(500,99135754595081671299113028),(502,31133566403657354145243156),(503,1139527816062410804),(506,7084410015748688412725),(508,138552692973661),(510,76472970774313938152071325),(512,139103322153144),(516,8302003220899375030417),(517,127557778481204),(520,68916630976875146406559796),(521,1139548158973976733),(522,224306412503116),(528,14021056788617746849869),(530,123709488111668),(535,129661279064764051601522700),(538,1148541614534811808),(545,9297843628468399939605),(548,314465182133603519358027694100),(552,8302025744948584390816),(554,9372008966515296960686),(556,135255501054004),(560,1139516820946296884),(564,6490611260739975555614857920610321),(568,871611341004838065631303827472),(569,240188780772654411993527296020),(573,9335065929974876971153),(580,70125999545369695016329352),(589,11363464594522804396052),(596,4612122919273859915805),(597,123709488275657),(599,945824578020953225473837973548),(600,123709488177204),(607,990910679573102740),(609,1139534415213011132),(611,9335115471769868869780),(614,139104798736604),(617,37782658488106155097006109),(618,125909182382233),(625,15385147560757058314260),(638,1139534415078359193),(643,1139534415481471191),(650,20937876489859058136833809813831073800),(653,257522661590296898781246423072),(692,1135030266232471759),(693,1148557009710866622),(697,14295834808),(701,250085952787434856848778534932),(721,76473118411324070578266296),(725,7708157486396601479427820104515600),(731,1139538264443338916),(749,4612100396326712680473),(753,1139544860908855470),(757,13208364209366677250121),(763,1062977070777794724),(771,255046176163273530137538510873),(776,31133160651856074234175506),(779,15385147564608570695757),(780,980554901272057160655507292189),(786,232759023736076107085114449942),(788,1769943792292634630),(791,37178453918299661143810121),(793,1139534415614607388),(797,3468379716618840866835),(806,37783433323421443952320585),(808,4021840609816753848364),(824,7261414630130764430353781572075593),(837,1148553160547639473),(892,15571026104),(893,8322211925),(903,124834577955048838641868832),(917,28412966809682178847457300),(918,31133566511758590756855849),(919,14363033724),(934,1008921229388414992),(937,218254266122244),(938,125357748035653),(940,222652312633348),(942,126034501659974905484714052),(943,15385147558008749203476),(947,3547445),(949,37782658519626953905217568),(952,1585336894333091865),(955,3449113),(957,3514649),(958,3547417),(960,3350811),(961,4686035995259021303868),(962,3514653),(963,3547421),(967,70125962642880395925192856),(968,15053106167432971141196),(969,3350823),(973,3481897),(975,3547433),(977,217707194990636),(978,1819489987679600669),(983,222657145061452),(986,515042602433362833698198765704),(987,762601591975086493424551100422),(992,1139531116745236680),(998,3547457),(1003,14647975849153043628057),(1009,3481929),(1013,1139548158973821085),(1016,16980279383),(1017,107598382910851808959569961),(1018,126034354072493372836585513),(1027,1134992872366907445),(1029,76473634987712128990503090),(1031,3514711),(1033,119302783664152),(1036,1139544860908699805),(1041,3514721),(1045,16980295892),(1046,3449189),(1047,3481957),(1052,1139534415213011092),(1053,3481959),(1056,8265145769249046364316),(1057,37782510914153566225899545),(1058,4021840617514677665836),(1060,11806479192864682352657),(1062,139103053717710),(1063,4686035992508765798425),(1067,13490389145),(1069,1139529467276009619),(1073,29319919505397767626555414),(1080,1013430876397346969),(1083,1909596069181636702),(1087,1013398437112283152),(1091,2109551357672841624852033526038545),(1095,9371594577066536345673),(1097,76774611528019490816663605),(1122,255041944922882352690147565590),(1127,42041297754332823351920070234126581768),(1129,3726625148993387438105),(1132,140204712960188),(1133,12953526312),(1136,12953526324),(1180,12618036868861838114889),(1182,2892057),(1183,106390084249001693230407705),(1184,1720444885033271358),(1185,28412966877232324765974536),(1186,38388006895682650913603616),(1187,140200686117036),(1189,3416421),(1190,218254736023556),(1191,28412966809682178847457288),(1193,1148557007831867598),(1194,9408812373322977894601),(1195,3383639),(1197,3416445),(1198,37783433305411993916112928),(1199,38388006945224996063715360),(1200,37783433323428041827393568),(1201,1531277205727518788),(1203,255041945365640247503338283028),(1204,1026935627428962436),(1208,626466576952128180762808254664),(1211,3383679),(1212,693272114071840245364245659673),(1214,9408852906269715611798),(1215,11363568183911840456729),(1218,139101174472756),(1220,13208364209916567396422),(1221,119302649348120),(1224,1148552060499304632),(1227,37783433323410446352719904),(1230,4686035992508765642769),(1231,3579082729298825060374),(1232,3137889),(1233,1724931989905735712),(1235,135255501316309),(1240,3416405),(1243,29319919527919614859722784),(1246,19647332235247982129479712),(1248,96725429056282854917668884),(1252,31133049971391630768676889),(1258,102762089251001896586608646),(1261,7969952819276588228756),(1264,16576921686),(1266,99135754491495030840303621),(1268,2140029502323630850052),(1269,3320765255823988736044),(1270,134155519844536),(1273,15385147558008749203492),(1278,126035128835757662777286697),(1279,1013431976714764495),(1280,89464347903048400192700433),(1282,121510330744989),(1285,3416373),(1286,139102986592444),(1291,15237474527328594444361),(1293,29319845709414273399390228),(1295,3514709),(1296,140204109004984),(1297,9297843613625530097688),(1299,11806353092076122742801),(1301,3383655),(1302,12987070831176427577376),(1306,139103053660317),(1309,3468379739159299039239),(1311,9298230997419579539653),(1315,7748194942240954539450896461865004),(1317,14563409992),(1318,120960709206164),(1319,2535603289261842429467074712936489),(1321,37783433282875301464145940),(1325,12416393268),(1326,12415565848),(1328,38388006873149807692054560),(1329,1531274456545517588),(1331,16510525641),(1334,122060556394709),(1335,15369773271),(1338,68725181423645),(1339,1724930340168548422),(1343,3449161),(1345,257520848017045989606123896840),(1346,257520848090832965900962103304),(1348,9408979023553902657756),(1350,900803498021822473),(1354,37783433305410893599178784),(1355,1855551774141546556),(1358,139100905914525),(1359,13134545706772720951337),(1362,9003074085041039228997),(1363,1873550777609060384),(1364,983009019209883096316450643986),(1366,130857454403665),(1368,1711437685778513980),(1370,1139536614034833592),(1373,29319919527907518889558048),(1375,2007092),(1377,29319919527907518755242016),(1379,3579060206902842753046),(1382,29319919527919614054105113),(1384,4686035998008135876640),(1385,15571017941),(1387,572004987136352281),(1390,1108013065977798840),(1393,1148538315932745878),(1396,31133566403653505653219348),(1397,10330505466592283009046),(1398,40878426359450087458611458900663386260),(1399,106115557081140),(1400,12544240884268099321929),(1404,8620336073575426348758247408238665),(1405,14430150840),(1406,250085952787394322802864758806),(1408,1873515038850056200),(1410,139103590686933),(1412,12987079838376689000521),(1413,4685864846377076596744),(1415,2924873),(1422,29319845686869884097691656),(1423,139103322169528),(1425,123709488275616),(1426,864776896871931929),(1429,2629913),(1433,1148545462288375953),(1434,1002816059321899812604786917382),(1435,10330415389651463372805),(1437,9003002018649833971859),(1438,15790975927630359339028),(1440,89464237222577360865640473),(1443,1108013065977659545),(1444,1139534415213011077),(1445,9335025395928627650713),(1446,1112516666678870180),(1449,31133418937806000879116353),(1452,945888953394594157173219557438),(1453,232759023736076107084845989908),(1459,127557778972856),(1462,13208364209916567248966),(1464,11363757328497979400217),(1467,12986944719391476154397),(1470,2878034374362090676251),(1471,135255031455928),(1474,12581147876616525348872),(1477,12987651859851130929184),(1480,10330856742414945779720),(1483,106115557081245),(1486,8301904129064263073949),(1487,8486403073003550941265),(1489,267426484283635815526437519368),(1490,38387490413869084560539692),(1491,124825428261900238379884582),(1492,8560302678878136598664),(1493,15101141176),(1495,31133234447846165530722324),(1497,1139538264443191472),(1499,8264704341708907126809),(1500,1585320401323089985),(1501,1908836),(1504,1013430876934693071),(1505,99135754586083817758990406),(1517,572024229395660865),(1521,1148553160883183793),(1522,841827035144207538489986850822),(1526,1720444885033214017),(1527,138548934615101),(1528,572025878663102529),(1530,11806208965891655467037),(1531,1842001386330562566),(1533,3136320334185749331972),(1534,102762421323924269040902169),(1536,27808430103891370167140360),(1537,3579051193653321211912),(1539,31131979875570177766735876),(1541,16980304073),(1542,8560262142083443753095),(1544,99135754586070623149301765),(1547,38388006895683750760792096),(1548,4685909893919564873760),(1550,12987079838376621506589),(1551,12987079838376621940768),(1552,1148557008100319422),(1554,4686035995257544867872),(1559,1139532216055480524),(1562,99135643833552435346219033),(1563,12987070831176427241489),(1565,12987070831176964505632),(1568,3320765255821773955076),(1571,1441187619047546897),(1575,17114636504),(1576,4686022485558174384160),(1577,1013430876934185105),(1578,314474553005990651594350796861),(1583,13134568226422474448964),(1584,99135754595077822269685767),(1586,2515249074903823188992562502352900),(1589,7748194933777994114737284432904236),(1593,99135754491495030974652441),(1598,1441220604597854240),(1602,869298094524833937),(1603,257506036793989633953746812936),(1609,1148557009711014095),(1611,309514329408709976929457143833),(1614,140204108865737),(1616,1819489987478298665),(1617,14610114072242869862441),(1618,38387896201692564689485856),(1619,15101001800),(1620,257511175503540295367743766536),(1622,108202698242201285109817351),(1623,12986944728737727979552),(1625,2398355975300804935697),(1627,38387453479834795660148768),(1628,314466089898014508338584485908),(1629,107598198429891477224464425),(1631,16510656728),(1633,140204108947657),(1636,869295894963937341),(1641,604183655912936430039030988932),(1642,1143983031338934325),(1643,139103590383803),(1646,1144052852139499615),(1647,1607802660835196936),(1649,10330613570575056158737),(1650,74357129233564152391467154),(1662,140204712829133),(1664,140204109005016),(1669,1067478469435760772),(1671,4686035992510108016665),(1678,12986944728737324933137),(1681,140204712960220),(1683,139105000005852),(1697,15369699512),(1698,139102718189752),(1702,7969822190145161560199),(1710,16510656696),(1711,17114636472),(1712,9408979022452310376605),(1717,1842020078028251140),(1720,7121289991448763277457),(1729,1062977070509400240),(1731,12544240884268099248148),(1733,4612122917624860639254),(1737,990910679573217413),(1738,3579051193653321211926),(1745,1139540462862344349),(1753,26297162157915840696205332),(1754,9076770979996205965462),(1755,5756068766866458976280),(1756,122060220833942),(1758,140204108873929),(1764,1139534415078768788),(1767,1148536116775346326),(1768,140202632405182),(1772,134155989352550),(1775,10330568534581466963993),(1779,139103791939799),(1780,134155989688535),(1786,9408979022452780179613),(1789,1148541614467653792),(1797,68010047175511386971357332),(1831,2509127873361407464773122923824372545501708308),(1841,1873550777474801729),(1845,1842018980395655174),(1849,31133566520765789206003734),(1851,3800466176181677662233),(1854,1441221704109490208),(1860,1148552060499321016),(1878,99135754568056224505733137),(1879,139101979811997),(1882,140204712853688),(1883,15101280465),(1887,89464348038143194538647559),(1903,139103322218702),(1904,1013431976714739913),(1912,1139534415213011140),(1918,1585320401457225760),(1919,127555160875089),(1922,2023526),(1923,140204713033950),(1931,11363649242107862130708),(1934,954848886466486293),(1942,1540300897388216345),(1946,11363649245956354154516),(1953,12348817480),(1956,124826276812127629019258942),(1957,31131795439656287464644612),(1958,4612122914324849532953),(1960,14610393324560448962604),(1973,572025878662881333),(1986,7748194942240954539450896461807660),(1987,1387177408666705956),(1988,14093884496543895789647),(1992,1819524072808636460),(1994,58488607987598038720321357927275659296),(2003,123709890871453),(2005,59485184133954048623229245442920431620),(2006,93091014645392451370721300),(2015,1013430875927584921),(2018,9335079443514820132892),(2019,9335047906772287815708),(2031,83568588398613),(2035,1819489987679658030),(2037,13134550211474074664996),(2039,8412399899736201928725),(2049,85772108210197),(2053,900803494196871191),(2054,2535531483601038758157806876155925),(2069,1013430876934242449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2756144 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8dc34182a10665 0x1c941e880ad0e16 0x107432d8481060a 0x52436580010546) (w 0x148447880a38146 0x3cd2056c8eb06ca 0xc0c45c864301a2 0x14fc18b84f114de)) (q (w 0x170c4ff8112846f 0x22fa089c4f10b32 0x2b429f8891046e 0x1484475811307b2) (w 0x13c41ad88f0815b 0xa3405688eb046f 0x3cc03a852101e2 0xfb41c48924815b))) (q (q (w 0xe441cf8001124e 0x1b8c0ea803881e3 0x1fc52680af01e2 0xd940514039922a) (w 0x17342ba82b081e3 0x107424081d58b86 0x1bf427b82a3030a 0xe407888f1100e)) (q (w 0x2bc1d781a081e3 0x29342cb85930722 0x24d418a8a6d00fe 0x407888bf123a) (w 0xe409b80390226 0x18dc00b89248073 0x13dc6058de71212 0x23c41ad88f10196)))) (q (q (q (w 0x3c627b88b70a7e 0x201c24086fd03a9 0x614051841d11e2 0x13dc1b285210546) (w 0x3c408988f301e2 0xe407881370a42 0x1d429080f3015a 0x1741fe88e68073)) (q (w 0x1d66f386371816 0x148403a80a11165 0xb141bd88ec80eb 0x302c6a28075094e) (w 0x379c31b803906b6 0x14cc15288a080eb 0x28416282bd11ce 0xa4431b807502b2))) (q (q (w 0x1c4c605835b1bce 0x1d601c85210992 0x228c445846f0651 0xa6c5cf8328815b) (w 0x1b8c00080ad15d2 0xf8c03440ad87c6 0x364c4718cbf001e 0x1b8c290849d00fe)) (q (w 0x1a601c88e70e62 0x3c647d85311201 0x3ce01888db0df1 0xcac29882791141) (w 0x3c465f800f01e6 0xe403a8069094e 0x2c3c1f840698dc6 0x23b423783970fe6))))) (q (q (q (q (w 0x35c454688e702fa 0x117434c861b0dda 0xa64325841d08a6 0x13ac19e8da31d5e) (w 0x178c14a823509ea 0x1d615e80270d96 0x233a078c53306b9 0x2f402c86210336)) (q (w 0x204c15c89171166 0x13ac013807501e2 0xe4389829109ea 0x1d629082bd0992) (w 0x1d445082391229 0xe429088e3028e 0x1d603484eb0dc6 0x1d447584eb07f1))) (q (q (w 0xfe4475406980d2 0x349c32a83ce80eb 0x23b4469889681e3 0x239c0a382bd004e) (w 0x1324389829111c6 0x1a453686e30072 0x1a453680750a42 0x288c44e40698a42)) (q (w 0x5f6190849a80eb 0x234c06e8171013d 0x24d415e80271262 0x13240a482911206) (w 0xe429087130002 0x5240a3890281bb 0xe429080dd0dc6 0x37d4050815081bb)))) (q (q (q (w 0x1b2c06e88991152 0x337a06ec0390a42 0x2b20a8ca9f00b2 0x25c1c582ab0302) (w 0x19ec39f8b970d92 0x21c479868b0d2e 0x342c1da89690876 0x78c5698a670c36)) (q (w 0x465f800f0baa 0x1b8c01a807f0722 0x28459d8d930016 0x14845368a4d015e) (w 0x1fe24e84eb0d9e 0x21e1df83c50275 0xfe203fc07f07f1 0x374471807f059e))) (q (q (w 0x1a647580690072 0x3e2203fc70901e1 0x279204bc4651346 0x36dc44e40ad8732) (w 0x239c1bd8bba81bb 0x13c43718b1f032e 0xc8c0e4834681e3 0x60453788b3122e)) (q (w 0x3cc00783e3151a 0x23c406e8f1d0376 0x17340d980a101e2 0xa8c0c2841d0902) (w 0x5c6290806909e2 0x3740b8853f0605 0xf8c05080f111e2 0x29bc079800f0366)))))) (q (q (q (q (q (w 0x61420e84810b9a 0x1a427885210546 0x238a034c03911c6 0xe403480dd801a) (w 0x125c24a86108073 0xe640288c0280d3 0xc4419087a281e3 0x16bc10b85b482e3)) (q (w 0x1df44ad87cb104e 0x3c5a0c2c7750ef6 0x65e50589b114c6 0x28b44f581b51089) (w 0x209c0be82db0e32 0x1df4505895b0f36 0x15e42c187750ef2 0x1bf402c8473025a))) (q (q (w 0x253413481708343 0x20743be897715d6 0x161c3b88ad1104e 0x5fa0b8c18f0182) (w 0x257443684650f9a 0xc5c37e8ab1152a 0x12541c98844836b 0x256c25684b30e32)) (q (w 0x167c6e841bb9362 0xe6407b80ac83ab 0x2e940088faa815b 0x4654f861f0ba2) (w 0xc5c558820910d9 0x2fd42328b7c81ef 0x1f141a9815f0b62 0x138c15f87851046)))) (q (q (q (w 0x78e0cf8315167a 0x207c2358f9518bd 0x26c450d851b105e 0xe5c30e81cd1002) (w 0xfa20e6c3a71b0e 0x52c008420988ca 0x584123814f029a 0x20bc3c282f902be)) (q (w 0x1ee43dd839d1456 0x32c16383ed0f66 0x268458440118392 0x129402d414b9f12) (w 0xad44f5405b95da 0x8b434f881f0cda 0x16bc0a283130612 0xb41ab8bdb1832))) (q (q (w 0x13a0a6c1950b0e 0x6ea027c587031e 0x2a5440f83970642 0x8320a7cc3b1436) (w 0x5fa0afc1e902d6 0xf141e6416b9656 0x12b463985ad092e 0x1df44d887e3104e)) (q (w 0x4b41c987750ef2 0x2b605680591802 0x12b44ea86a31959 0x11944d88a2b02ff) (w 0x2b41f287750ee6 0x2b602c8c01025a 0x12b20ddcb850965 0x1dcc4d88a2b16da))))) (q (q (q (q (w 0x300409683e50eea 0x12b40348c7283d3 0x1dd43bc89b10fc6 0x962034c0590376) (w 0x7a4034420d91b6 0x3f40ab85ae83d3 0x49e3af8127103e 0x55e48a83d51b0d)) (q (w 0x85e48e85db1205 0x664116c1bf1601 0x4b211ac0c5062a 0x24720f4c05903d2) (w 0x1222123c9371e9a 0x307c004425380e2 0xc540084009903e 0x19b423586508023))) (q (q (w 0x53c4af83110642 0x63c5688587009e 0x13e37e80c50296 0x53e371820d11c5) (w 0x447f81471265 0xdac77f85ac84d3 0x20044d8882f103e 0x3146c381df19ba)) (q (w 0x225c5b3892f1236 0x1b8c46d8215028e 0xa4413488e30062 0x24620efc6e30992) (w 0x24b446d8b670132 0xa6c486893511fe 0x245a04cc0310002 0x13e4518931009e)))) (q (q (q (w 0x161c5688cc9182d 0x9e644b8269831e 0x20040e087e304c9 0x3141cb8d87074e) (w 0x187413c88a9123a 0x8540078b67009e 0x264471803111b6 0x13e01c814f03be)) (q (w 0x192c111826d08a9 0x20bc7f5836b0382 0x55c30e83971002 0x13c44928927122a) (w 0x854079800f16ce 0x238c018800111b6 0x13e01c814f009e 0x26611181fb0405))) (q (q (w 0x26406281c1074d 0x225c47788ed11ce 0x83451086ad0312 0x446d8215001e) (w 0x238c0188ad30dc6 0x2462027c039009e 0xa6c0a7c92d11a6 0x301c57e41578002)) (q (w 0xc3c18f82af01fa 0xd1c2bd8db50736 0x66c05e841d02a2 0x27c3e088ad0ac2) (w 0x23bc24e86e307fa 0x3c44b80590002 0x13c27588ed0392 0x5c40c781a0813f))))))) (q (q (q (q (q (q (w 0x23cc04f88f102e3 0x3c0278039112e 0x63c056409f8c6e 0x24c448b8fef015b) (w 0x1e6c5a041899146 0xe6c11e87791e96 0xd1c643812d0af6 0x54602c81c902a2)) (q (w 0x3c0c488d311cd 0x18dc04f8157112e 0x3c02780390c36 0x18847ef80ac813f) (w 0x225c47788f311ce 0x27c569800f0002 0x36e204fc04f0072 0x6cc05085b9071a))) (q (q (w 0x1b3c275849d1646 0x234c48a415791d6 0x234c4764189924a 0x55c00781a191ce) (w 0x23aa0d9c8970c6e 0x3c0d081df94de 0xdec45141fb95a6 0x22742788a6f0df2)) (q (w 0x6cc56981fb1142 0x240204fc04f013e 0x240c01c805d02e2 0x27c47a8899009e) (w 0x314056417189d6 0x226401c817111ee 0x240c47a804f0c42 0x2b6000809f11fe)))) (q (q (q (w 0x1eec6dc877b1721 0xb140fe8afa82e3 0x2b447d8a6f0367 0x254a04fc04f013e) (w 0x1c6e740ad870a 0x1b3c24e8cd303f2 0x1e00084eb014a 0x23bc476818f02a1)) (q (w 0x1c05788970002 0x13ac5698cbf0c36 0x3c04f804f0dc6 0x1a45f18aac800f) (w 0x1640f4812d0cd2 0x239c7ef818f0c42 0x1b8c000863711de 0x225c00781a1001e))) (q (q (w 0x27c0278039000e 0x5460ef8156800f 0xa7c1b4837d13d9 0x42788599014e) (w 0x22840a8818882af 0x3c00381df02ae 0x5fa003c09f009e 0x26c4515846507ca)) (q (w 0x4b43ba877300d2 0x23dc062818f1802 0x132462784eb0262 0x23fc310889900b2) (w 0x1c0d988f50002 0x1e01c804f013e 0x23cc027cf6b11e1 0x13ac1ad88eb00d3))))) (q (q (q (q (w 0x53449b409f94de 0xb447941319236 0x54604f82bb060e 0x5440988f6b042d) (w 0x54604f83650036 0x24147a6826b121d 0x27c0a881579222 0x5462ed88f0813f)) (q (w 0x27e537809f11d5 0x225a0bfc14d1139 0x5ac096409f813e 0x119402c81a508e6) (w 0x18dc0fe8b6682d7 0x23c20d9c365013e 0x5ac58e41e981ee 0x8b20b5c059034a))) (q (q (w 0xc1c135891d018a 0x27c02c81a50576 0x3140b541fb8366 0x5ae0d281b51236) (w 0x6cc04f81fb048e 0x1a420abc1b302ae 0x1dd433e82c30e9a 0x159c2a981bf083a)) (q (w 0x195411c8307153a 0x8d445b86370576 0x29bc48a890900b2 0x55c48a83d502a2) (w 0x27e04f8a6f0366 0x18dc2758de70055 0x22840bf8a6f1142 0x27c452889b1152)))) (q (q (q (w 0x262204fc00114de 0x1ccc30e8a2b010e 0x218423581270af2 0x29840c2895d11da) (w 0xc5c37e8ab1152a 0x447781a511e2 0xd6c47288f3010f 0x3f7c0e6412789d6)) (q (w 0x69447688e70036 0x27c09388e50e26 0x3d4478415191e6 0x15e44f540f591ce) (w 0xbd41a8835508d6 0x29840a58a9512ba 0x174430e83170dfa 0x24ba0a5c9171236))) (q (q (w 0x52c7a680c5039a 0x243a0a5c1a50036 0x91a0abc9051e9a 0x49c0a881570296) (w 0x13c44754127813e 0x239a0a5c12706b6 0x52c47881518bb6 0x49e44b81270386)) (q (w 0x176275836500b9 0xe4043414b800e 0x1e5c75f8758810f 0x27cc06080b31f22) (w 0xc5c37e8a5314c2 0x243c0e4861f0ed6 0x52c043890d1216 0xe4093809f0002)))))) (q (q (q (q (q (w 0x21e4798007034a 0xe4093809f0341 0x220a5c007010e 0x31404d8197073a) (w 0x52c486890b120a 0x49c04f80010e26 0x1c04381a50072 0x240b581568013)) (q (w 0x21c01c8007024e 0x247446989308013 0x21c004809b9222 0xe40038127013e) (w 0x54c2ab81688013 0x7f45bf88ea810f 0xe402e81e88297 0x129c389808680bb))) (q (q (w 0x17602e8006810f 0x14e253855900a5 0x16e405e817116e1 0x23c402980a1117e) (w 0x2c8c04381c90302 0x2444495893100b2 0x27c000805d126a 0x240038039024e)) (q (w 0x22e47e2800480bb 0x221a002c917046a 0x10741ab8305060e 0x11ec5e08885031a) (w 0xa9a050c8b30c66 0xa143dd84410f0a 0x3eb476f83950502 0x2f405183ed01ae)))) (q (q (q (w 0x234c0508159062a 0x186c0a780050392 0x62427881111bd2 0x27c1b2800100b2) (w 0x42002c6cb024e 0x123401f83030332 0x13c44858001121a 0x8a47d68fc68023)) (q (w 0xa2c10787971416 0x3140088a8d1106 0x242c48281c90c3e 0x4002890d1212) (w 0x26c0f48127013e 0x49c04f800900ba 0x3fa002c0070072 0x129c002800706ca))) (q (q (w 0x466da81f88013 0x1445480090055 0x201c6124009800e 0x21c0298181114e) (w 0x49c00488a11646 0x144548001114a 0x2292004c039000e 0xae44d889d029a)) (q (w 0xfe1ac8fad1121 0xfc08a81b10791 0xac45084f10222 0x1e7c3b38a0110fa) (w 0x2444e8cbb1066 0x22a445186210392 0x49c00288a51136 0x1c0008039013e))))) (q (q (q (q (w 0x2b4c0218afa800b 0xbf41fa400986ca 0x2ecc10c85f68057 0x30844208433086e) (w 0x93433d8a9d0056 0x1b8c0a482bb0caa 0xc400485a706ca 0x242d380f51abe)) (q (w 0x1db403e81608057 0x1541b5894d0f0e 0x3c405f8d95100a 0x1d541378d87046a) (w 0x23b44728a35115a 0x52447788e7018a 0x40d28365070a 0xfc2d380f4807f))) (q (q (w 0x48a015c0090056 0x239201fc02b06ca 0xfc01580090342 0xae01c8007000a) (w 0xfe01881f711d5 0x1bca021c1891211 0x10c27880a703fa 0x2401581df007e)) (q (w 0x1c1b286e30002 0x238a002c897000a 0x261f18007801e 0x190c37181fd15b9) (w 0x12015c3e3001e 0x302c478403f8012 0x337465c404399aa 0x69448d89370886)))) (q (q (q (w 0x14c7a6889280a7 0x23c40e1815080a7 0xac021cc0b0086 0x3092015cc0b00a6) (w 0xc5c255892b01f2 0x2452029cc0b11e2 0x9fc6c1405d8bb6 0xbe4022864b041e)) (q (w 0xe443cd882f1752 0x31416383ed0f72 0x24c448e81c90c3e 0x17453780f7126a) (w 0xac478831700a6 0x401c803f0086 0x1427a86431816 0x302c01288a68057))) (q (q (w 0x961f1800f1132 0xd5c61282f71281 0x21844bb80251142 0x229c37e83170e3a) (w 0xe401588991152 0x141f1800f1816 0x169c07a803e804b 0x143218ad31816)) (q (w 0x8fc3da82528057 0x7f401d82fd00e2 0x37ec4be8747037a 0x1b8c00f84870b32) (w 0x190c37c83e3001e 0x36f435889550d5a 0xac475401f89ea 0x160028025003e)))))))) (q (q (q (q (q (q (q (w 0x7e4998131121d 0x22b2012c4f70551 0x13dc5a588f30286 0xae06e8069093a) (w 0x161c0ca83a3154d 0xee4868919125a 0xec472814d11cd 0x379c30d863711e6)) (q (w 0x9406e84f70002 0x3dac00f40258056 0x9401580dd0002 0x4dc475401f91e6) (w 0x42015c01f004b 0x2c8c5bf812f026a 0x127427b86e30222 0x3b7a008c8eb0d9e))) (q (q (w 0x220462981b70812 0x32ec419879f1402 0x239447388ed0392 0x186c31b801b11d6) (w 0xde201dc4f71bce 0x6c47588e514de 0x2ac4433882d11ce 0x37401d88f1062e)) (q (w 0x23cc015801f0022 0x3840f188ac803f 0x7e42ba841f015e 0xd340ea8369083a) (w 0x65416a87c506de 0x23c447288ed062e 0x2b430d803101ba 0x313c24e86cf15a6)))) (q (q (q (w 0x427b801f014a 0x5b41c285688057 0x2c20f8081083a 0x8244b1810f082a) (w 0x1f7c50f8e6b00b6 0xe8c41880330352 0x72405781731102 0x42c3aa86211976)) (q (w 0x1b8c47288ed002e 0x169c00080a500da 0x13dc00f82a9189e 0xae01588e70036) (w 0x159c00b80cb116d 0x10744848165122a 0x1b2c1c281490372 0xaa400880a50e62))) (q (q (w 0x23b201dc00109ee 0x10e27b803f989e 0x2394269817b1159 0x23c402188e711d6) (w 0xaa401580110076 0x4627b8001003e 0x44605806901b9 0x12ba012c025003f)) (q (w 0x21cc7c38a4f06ae 0x107c0e4861f0ba2 0x7cc47680d113fa 0x23bc2558a6f0dfa) (w 0xc5c01288eb11e6 0x400f88f101ba 0x443218c0b09ee 0x103403d841c803f))))) (q (q (q (q (w 0x1d1c037848b0b3a 0xdbc513834d1102 0x187c4fe81950f8a 0x23bc47888ed062e) (w 0x37ec097897c804b 0x2554471802511d6 0x313c15486ad0d62 0x190c00f88571b7a)) (q (w 0x13dc00680111816 0xe400086e3000a 0x10545fb8b5a800b 0x1892008ca3b158e) (w 0x347200fc1a5062a 0x3e12012cce3127a 0x1d9c43c817d05b6 0x14ec2948811101e))) (q (q (w 0x1bf42c7811f1e5a 0xae0628493020a 0x282c4ab897f1271 0x3d2201cc7750ee6) (w 0x209c40e83b11f22 0x4b459a80490c32 0x2f40d2857f0072 0xe64628101020e)) (q (w 0x2fdc028825b166d 0x14d420a80111ad6 0x15fc4a280971476 0xee18b81a50dfa) (w 0x1f2c4e087b705b9 0x1dec505875f0152 0x10e18b812d0eea 0x3bf43878c1d01d5)))) (q (q (q (w 0x282c41187c50b66 0xd443db87b30f76 0x11618a844906aa 0x1f140ba8a0b0485) (w 0x1d643d182730512 0x12618b804d0ea6 0x2a12026ca770e69 0x11bc028c3c10c42)) (q (w 0x16e0d3805380ae 0x67c29c84a9136d 0xa140e4820a80bb 0x2b0c042881f04c2) (w 0xc5c29881931576 0x61c10d40698df6 0x1be290878280db 0x4f475a81fd0465))) (q (q (w 0x1b7c47888e700e6 0x1ce006889680e3 0x1ee29a846b1505 0x89a03ec083112d) (w 0x84c5ce408191b6 0x236c040894706be 0x21600288e88107 0x2d6a043c583012d)) (q (w 0x104c456819b00ee 0x238c0a3857f0d6a 0x21400288f111d6 0x51c35a84128137) (w 0x2f447888e3115a 0x1434079409b8136 0x1caa050c8f7013f 0x23ac2c080a380ee)))))) (q (q (q (q (q (w 0x214002801b0782 0x23c420988ac814b 0x1ad40c080a5017a 0x85446d827b071e) (w 0xc1c002811b07c6 0x2a9204dc8e30136 0x29fc47683eb0caa 0x67454288210c3a)) (q (w 0x1560cd805508de 0x1b3c46d82f111e5 0x28404d80a591c6 0x1c002811b07c6) (w 0x100446d88e28137 0x26e04d88f111ce 0x1cac6c585350275 0x63c1348a3b158e))) (q (q (w 0x23bc2c083c1020a 0x410a88db11d6 0x26c00388e3010a 0xf8c05280a08137) (w 0x28604d811b000a 0x23d447b82771205 0x26e04d80a1001e 0x238c07984fb11cd)) (q (w 0x204146409b8136 0x4142c78139023e 0x46c079850d0df6 0x3c1f18005094e) (w 0x2ebc4774081810a 0x28606286fb0a7e 0x28447980831159 0x14340408001020a)))) (q (q (q (w 0x1400780f307c6 0x238c04284a70236 0x5bc47840818136 0x349c35e85b68107) (w 0x69400280a28137 0x447783c10afe 0x286040808511d6 0x1f0c414823b06e5)) (q (w 0x28e2e8861d174e 0x28c476807f1a4d 0x3f9c0f682ad1f22 0x2cc31487590f1a) (w 0x97412080a10182 0xe445685651032 0x447780311476 0x15fc3678081034a))) (q (q (w 0x89201cc08511d6 0x8c412081f103ca 0x216c3f580630016 0x11203fc01903a2) (w 0x22b405e801f020e 0x299c47686b500fe 0xe447284ff0032 0x69404280310afe)) (q (w 0x30ba01cc08111d6 0x1b3c7838a890cf2 0x1faa022ccfd0dbe 0x22b444084631666) (w 0x41400f802510c6 0x23941e080450aea 0xe447980710e0e 0xd94018811b11e2))))) (q (q (q (q (w 0x69400088ef11ce 0x7e040808511d6 0x2204021863b0091 0x1304014803d015e) (w 0x2cec35c80630016 0x13fc00c8a670756 0xd541a8803b11ca 0x8414988ad0a42)) (q (w 0xc42bf824f128a 0x69400088ef010a 0x8604083170d9e 0x42012c5810109) (w 0x9413e853500ee 0x299c47283c10496 0xc5c01088f30dbe 0x239c47781a5003e))) (q (q (w 0x214040800511d6 0x76c77040118002 0x1ca40578331060e 0x2042ab8dc91a4e) (w 0x23cc4d386b90d6a 0xc427d86cf1a02 0x13ec68088f30106 0x21400888e70d9e)) (q (w 0x1bea008c0810062 0x7e0428081176e 0x141e080771b65 0x447780c50926) (w 0x393a010c0850022 0x23945258487020a 0x3d3406284930042 0x4400f86fb062e)))) (q (q (q (w 0x2040c680850102 0x7e15e80268023 0x44010ce770035 0x9e0038025810a) (w 0x10042ab801f0649 0x238c475882b09f6 0x7e1f18011000a 0x164014c58f129d)) (q (w 0x4400280770782 0x15648154039810a 0x60c0c588ad1102 0x239a01dc18109f6) (w 0x23ac01c803b0056 0x4400f88f10036 0x23ea015c027010a 0x3c47a81fd1756))) (q (q (w 0x4408d80270056 0x6c1e08b0a804f 0x9c042802b80b2 0x15cc47340398022) (w 0x6942bf806911ca 0xd940fe8039010a 0x3d0c00880270236 0x9c1b281fd0072)) (q (w 0x1452013c11b0022 0xf6476803980ee 0x23cc47581410076 0x10c4e488e68087) (w 0x9400f88f10036 0x1640138085000a 0x52c0d0401f8022 0x9447986df1abe))))))) (q (q (q (q (q (q (w 0x46c00f836503fa 0x1c00fc0270022 0x244400c8930804b 0x357c2b9890a8087) (w 0x190c51040438086 0x9c36788f311ca 0x4400f800f03fa 0x20ac07a40278236)) (q (w 0x9c012811b000a 0x7c00781fd194e 0xa2008c0110236 0x121420e401f820a) (w 0x19ac1e3804c804b 0x168c37c40278b1a 0x802014cd5d0d6e 0x44024c8970a06))) (q (q (w 0x4444b404d8062 0x2d2a034c0dd00c7 0x22b41838565141a 0xb62818143005a) (w 0x1a44738063009e 0x134473404f91e6 0x203429b8af8809b 0x13444cf8133158e)) (q (w 0x140c01f40718782 0x19c201fc04f00c6 0x334a03fc5770afa 0x3f424880e100be) (w 0x1742688939115a 0x289c4408bc300fe 0x1f143ef8809106e 0x18841f1831705aa)))) (q (q (q (w 0x23a428186cf0782 0x285c3e1405f800a 0x1fe4de836f0d4e 0x1fc1838d6104dd) (w 0x15d42b58195069a 0x33f402287c1083a 0xfc0e4805f11e2 0x1b3c0318503189e)) (q (w 0x1cc41f1800511d2 0x1a41b2804f0dbe 0xfe473801b009a 0x226c32181fd0df1) (w 0x23ca027c00f0022 0x13402788e3005a 0x4401f800f1316 0x3354003402d91e2))) (q (q (w 0x2392016c03f005a 0x262c367802d1b7a 0xb64738011007e 0x23ac01fc137112d) (w 0x39f2027c011009b 0x280443e902b0302 0x72416687c50f2e 0xdfc18380111146)) (q (w 0x155c58283310c36 0x221a02fc4fb07c6 0x23b40c083570392 0x17c62984fd1102) (w 0xc1c30d88e311e6 0x155c582837f0662 0xf8c27d88f100e6 0x220202fc01111d6))))) (q (q (q (q (w 0x267443f85212056 0x18c479806d0f06 0x17c03988e3062e 0x23ac02784fb11d2) (w 0x17e0028011005a 0x33f464981630839 0x31c03c89e880db 0xd4c1a781eb016e)) (q (w 0x221c1a280d70f2e 0x220402b828b1402 0x6040d681b7115a 0x72400288e9062e) (w 0x447788ed0ba2 0x1b44788063035e 0x340430d807311c6 0x13c02f86df189e))) (q (q (w 0xb447584fb0d9e 0xb54439404f8022 0x23ca02bc31717da 0xa0c47880571b7a) (w 0x23945d58a670d72 0x225c00d807d0c3e 0x13ec0278007007e 0xb447588e90d9e)) (q (w 0x1e47380050022 0x14c40348b530035 0x23a400384930df6 0x44026802d800a) (w 0x14242288870809b 0x1bec0848068809f 0x23cc00288e9000e 0x171c2ca804e80af)))) (q (q (q (w 0x10d47d381ad0a12 0x5dc45c804f835a 0x1c4748057189e 0x23ac031850900d2) (w 0xb600d8005005a 0x14ec3ef8837019d 0x2e406687f50066 0xe5c0e485d10e5a)) (q (w 0x6c310802d002e 0x1bec0268069062e 0x1400888e9000e 0x14c41698e628023) (w 0x357c48540178df6 0x335437d402d90ae 0xce003800511d2 0x13647282b711d9))) (q (q (w 0x23ac00880690066 0x1c475801700c6 0x5e034800511d2 0x3efa019c01111c9) (w 0xc5c53a88ad00de 0x23a400386fb00d2 0x18c00b8033000a 0x1424027403391e6)) (q (w 0x1340b982f2809f 0xc5c019801b009e 0x18c00b813700d2 0x23a400386fb0022) (w 0x30341f04005800a 0x32bc3d74007880a 0x67c5bb8c1d06c6 0x5e29a87908023)))))) (q (q (q (q (q (w 0x318200dc2710d05 0x1e9404940338096 0x141c140118022 0x1428180908097) (w 0x1403082e7009b 0x30745bb8010809f 0x1f2c413826302be 0x1df451589770f36)) (q (w 0x18843b987790ef6 0x23c427581ca8023 0x17e73b890e80af 0x1411582550051) (w 0x18dc52e802880c3 0x2132031c8f1000a 0x348c022824d08ba 0x1b7c32a863711b2))) (q (q (w 0xea45a682ec80d3 0x14115825503b2 0x18603088f080db 0x1be00282eb19ad) (w 0x220423182a10d35 0x23bc02c805300a2 0x239403788eb0afe 0x87447088e3021a)) (q (w 0x195400c86370052 0x1840028b050002 0x15c4748063009e 0x1a4479402991e2) (w 0x1412a8258809f 0x23c4014804e80af 0x9d406d82c88053 0xdc005404f800a)))) (q (q (q (w 0x854101822303ba 0xb9c0ec804f0456 0x161c6284037800a 0x1e0404e828680c3) (w 0x14d42928017061a 0x161c1ab8bdb00c2 0x15fc56640618dfa 0x18e29c819b0782)) (q (w 0x1412a822b0df1 0x1be1c488e880d3 0xc04174824103a5 0x223c18e4079800a) (w 0xd2404c827f047e 0x10c4958079117e 0xa438985d705e2 0x1a427d81c70002))) (q (q (w 0x764027800b06ca 0x95411581dd05ce 0x1e44564043800a 0x10c1e0857f00ba) (w 0x2c47788e511d6 0x13c0e381dd09f6 0x954115806d00d2 0x1bc01482e703b2)) (q (w 0x552014c0050002 0x350a021c0050ab2 0x1444b850314ba 0x32940e28f90809f) (w 0x1ebc20a8d6b050e 0x92c03d894f0cda 0x6942bf8117010e 0x1bf431083c100b2))))) (q (q (q (q (w 0x1a610388ee80bb 0x23cc0a08e7711d5 0x1bc00c88e50056 0x13c00088ef0052) (w 0xae27d8d428053 0x6401b8e7702cd 0x238c470800111de 0x14014800300de)) (q (w 0x6401588ea8033 0x1401488e311c2 0xa600280028033 0xae00281f51139) (w 0xac37d8de711d1 0x23c400c863d011e 0xac52e8ab48057 0xae002801911e2))) (q (q (w 0x23ca01bc01911cd 0xb4001804f97e2 0xdc29885d714b6 0x225c00283e30056) (w 0x23cc1e080fa8057 0xdc00188ef11ca 0x296c20588e91abe 0x1431b802b0002)) (q (w 0xef40054003912e 0x1406f81a91a9a 0x23c4605882a8017 0xe44600402b8032) (w 0x14848018b2500b2 0xbfc4c282550bee 0x2ad432a80470136 0x239c47288f10576)))) (q (q (q (w 0xc08d80190056 0x13a015c0050c6e 0x1c4c1fc82e7193a 0x3c01588e30032) (w 0x23a2016c00507c6 0x64473802d00ce 0x14e4030402d8006 0x1164371878e806f)) (q (w 0x13a023c00511c2 0xfe4173825505e2 0x18dc02388e30e26 0x210c00280190b4e) (w 0x11c47388e511c6 0x6431b802b005a 0xe001811b0b4e 0xb62015c0050591))) (q (q (w 0x14470402d800a 0x13e00280ec808f 0x3ba030c00505a1 0x1455f4067800a) (w 0x1be00282e280db 0xb9a03cc00505c9 0x14159407b800a 0x1fe002898480fb)) (q (w 0x2bba040c00514b9 0x141934083800a 0x21e002832c810b 0xcda047c0050669) (w 0x1419f4093800a 0x26e00283428133 0xce204ec0050695 0x141b640a1800a))))))))) (q (q (q (q (q (q (q (w 0x29600283408147 0x872053c0050771 0x141e140a9800a 0x2ce00283d6815b) (w 0xf7205bc00507b5 0x141f340b9800a 0x3060028220817b 0x1042062c0050815)) (q (w 0x1421240c7800a 0x33600283608197 0x1182067c00508b1 0x140aa40d1800a) (w 0x36e00283ee81af 0x56a06cc00501b1 0x1410840dd800a 0x3ae0028a5a81c3))) (q (q (w 0x39a06fc00501bd 0x140f340e7800a 0x3be00284b081db 0x95206ac00501a9) (w 0x140ec40f1800a 0x3de002820481eb 0xb0207dc00503ad 0x1404840ff800a)) (q (w 0x40600282488123 0xe02083c005051d 0x141974109800a 0x37636f80dc800b) (w 0x1352085c1910765 0x3c45d5410f81d6 0x3c405e8056822b 0x45411580f50032)))) (q (q (q (w 0x2f600181de80af 0xb207acd0f112d 0x250c45680af01da 0x1aec03b858f15ae) (w 0x11c00780cf00b2 0x15c44b80f511c6 0x23a44788637021e 0x239c03d80bd1056)) (q (w 0x1ee00188eb0032 0x23a403b82e11bbd 0x225c52588e30926 0x313c47780ad11d2) (w 0x18dc537810f00ae 0x23ac03d88f30002 0xe001801911ce 0xdc200cc03717e1))) (q (q (w 0x25e43eb8c7d1946 0x25423e8024806f 0x24fc2108470804b 0x1df44d8895b104e) (w 0x30dc23440578eea 0x1df4413893f04be 0x73a01bc849006e 0x1f2c3bb882302f2)) (q (w 0xd3c29880370f8e 0x1ac3fc8056806f 0x14c41b9831b050e 0x11142d540579086) (w 0x208c49f85af04be 0x1f143e589b112b6 0x210c1a9803700ae 0x3ec01540378a62))))) (q (q (q (q (w 0xbea015c07900ce 0x15e51587e30c3a 0x2264478807517e1 0xc407880c516ce) (w 0x16bc06c881e80cf 0x7bc497406b8c3a 0x1d600188fd122e 0x23943aa81a500d5)) (q (w 0xfe447888e711de 0x2d9c000807511c6 0x3c437186f509ea 0xc033806d0062) (w 0x95a033c8e90b0e 0x1ae65288730e2e 0xbba033c06711d5 0x3c403388e90dc6))) (q (q (w 0x1d601880ce80cf 0x19e47480670dc6 0x239a03cc0a1112d 0x1e4033407b83de) (w 0x15a033c0030096 0x1dcc3bc852b0a7a 0x19c47540579802 0xc476406791d2)) (q (w 0x239c018804880f3 0x20ec34f88768093 0x1a6433485eb01a6 0x1542318881047e) (w 0x239430e83c105ae 0x15cc47688ad0ba2 0x36c1778b251e0a 0x1b42bf803111e2)))) (q (q (q (w 0x19c00085d501e2 0x132409080490006 0x132409088e700ce 0x11dc072404980ce) (w 0x334c1208a050346 0x13c05180d7010a 0x1ae435d80030056 0x3c403684ff05da)) (q (w 0xae38981290062 0x29c35c80fb018d 0x15600180f1168e 0x225c02a802b11c5) (w 0x15601886fd0afe 0x90430e822f022d 0x28c04288ed11ca 0x3c403686bb1e0a))) (q (q (w 0xc02780310e26 0xbc3258a96810b 0x118c33487930d2a 0x25c16b8117002e) (w 0x23bc47285d10c3a 0x5e4a286fd0afe 0x28c0168241060e 0x3152016c079009e)) (q (w 0xf0400b81170496 0x23bc472821f0c3a 0x1e44b0802d00fa 0xc4078806d0002) (w 0x15fc37e802b034a 0x15437e857f0252 0x5e024806711c6 0x12400b807b11c5)))))) (q (q (q (q (q (w 0xae32e81e0802f 0xa1418c82451585 0x3d42016c1a50afe 0xbe55d81450616) (w 0x2e943d18281196d 0x14dc12285270616 0x15fc01781a50afe 0x15ca017c02d034a)) (q (w 0x194394404981d6 0x12444b405580c2 0x225c036804c8093 0xac08340498092) (w 0x213423b80d50e4e 0xae001809d0982 0x1aec01580550199 0xddc2b986b50d72))) (q (q (w 0x13fc036864311e2 0x17c499402b8006 0x3e44017404d8002 0xb40088b351552) (w 0x22b402c8a3b0162 0x6942bf88e511de 0xac02680010152 0x238c00b80670092)) (q (w 0x3ac05b8b468023 0x94404e81e08057 0x2d1c053802b0d72 0xc07380eb09fe) (w 0xae00b8643112e 0x23bc005805b1101 0x140c04d812911ca 0x20444b80030002)))) (q (q (q (w 0x5c033857f0056 0x62005c0110dfa 0x276c05d841d0882 0x1bf409488ef009e) (w 0x427f857f034a 0x23ba00cc06700da 0x2c00c88e500ba 0x44000801700ce)) (q (w 0x1324397400b91c6 0x19c005807b0023 0x12dc07b400b91c6 0x1aec47880470172) (w 0x5e03a80f30062 0x307473981eb18c9 0x4145c581251822 0x3d243b987dd103a))) (q (q (w 0x4c028834d08d6 0x63c1e088ad070e 0x23bc03f80db01a2 0x15fc264873111e2) (w 0x11c000862300b2 0x1cc007801700f2 0x2c264812111ce 0x18c456401380ce)) (q (w 0xf8c03a8f05010a 0x14a00bc073001e 0x3b46428881031e 0x15fc4778063115a) (w 0x5c00cc0470002 0x27a00bc00f00e6 0x132400783e3001a 0x3c00c80728057))))) (q (q (q (q (w 0x2c00980170056 0x1be2005c8eb00ce 0x382a009c0f10062 0xa8c20e401781be) (w 0x3bc088855f0132 0x23a402588968033 0x127404d8ce48057 0xa5c012402d8006)) (q (w 0x6f42668035011a 0x21c685843b019a 0x20e42ab8b2312e2 0x12742618b491de2) (w 0xbe27380030a0e 0xd609680bf00ad 0xd2026c2370015 0x22b480180590eaa))) (q (q (w 0x447788e511ce 0x1e400c80ab005e 0xd94077804d11e2 0x66001800b0236) (w 0xac00c80cb11c5 0x2f9200cc8e90016 0x30d2017c9b10c2e 0x29fc017803588ce)) (q (w 0x3a43e287c70206 0x31aa017c397188e 0x99c4bb8a7f006a 0x311c65b87c30f8e) (w 0xd5c03c828b0216 0x1bf40358a46806b 0x1644620404d8a52 0x3a465980350186)))) (q (q (q (w 0x32da01ac3570056 0x1e8c6508ca904ce 0xd5c081894d0eb2 0x26c44bb8b58809f) (w 0x13c09587750ee6 0x300405a80c306ae 0x15d408c8880809f 0xa8c0268035083a)) (q (w 0x44429085290a76 0x265c1ab800111de 0x32c471818d0dfa 0x239c00c801300f2) (w 0x3bc27888e50182 0xa7a01ac02b0016 0x220402781b10aea 0xd4530802f061a))) (q (q (w 0xd5c06088e7072e 0x238c0c686fd132e 0x16400c80790196 0x4c01580ef11ca) (w 0x239a01ac00b09e2 0x329429f8575005a 0xd45f788ad184a 0x3bc471818d06ae)) (q (w 0x2c37180cb09e2 0x1bf4389802b0236 0x1b46f440198032 0x23a400580190c36) (w 0xae01f800a8033 0x239c01ac01511c9 0x1e4082806d1bb2 0x4c27d811501e2))))))) (q (q (q (q (q (q (w 0x2c00c802b0062 0x2c0408baa8027 0xac04888968057 0xc6005806d09f6) (w 0x3f429f80171159 0x20428480150e5a 0x23c444b88e711de 0xc401588e51056)) (q (w 0x6426480790016 0x1ca2015c0130002 0x1b46e4855700c2 0x23c45f7884e8063) (w 0x1ad435c80430062 0xac00c8bab14ce 0x6f2018c00b09f6 0x22c22f801d004a))) (q (q (w 0x196c3478023076a 0x170c26384c1097e 0x29475b80610b9a 0x2a43e0837f0662) (w 0x13ec03684010aae 0x1a4472401d8006 0x4c00080190062 0x4400c40238056)) (q (w 0x6c6c140118046 0x105c0038439147e 0x44389800783e6 0x1cc428284870c86) (w 0x2c00080190992 0x4032008c0030046 0x1cb44b3864d004e 0x23bc3aa8493002a)))) (q (q (q (w 0x1cbc37e88e711ca 0x132403c80230022 0xac00980010032 0x2600480118006) (w 0xec47783c1003d 0x64004816700b2 0xac009800b0002 0x190c00340098022)) (q (w 0x43988505090e 0x52003c0030016 0x59c47388ef00ee 0x4400487f1000e) (w 0x6426480790056 0x2cc40540078002 0xe140808741083a 0x1b9c03780050212))) (q (q (w 0x2600388f2800b 0x2e078806d05e2 0x282008c06d1321 0x22009c00b0006) (w 0x6647388e504ee 0x23c4476851511dd 0x16405081050002 0x2c00180070032)) (q (w 0x6e08d80f911d6 0x23ba00fc0490152 0x15d447688ad00e2 0x2840828001008a) (w 0x2c00180070032 0x434004801b11d6 0xa4024811b003e 0x4c010800a8037))))) (q (q (q (q (w 0x239c00c801b11d6 0x2406e88968027 0x11c008401b8026 0x1664373802c8023) (w 0x46c474801f89ce 0xe4477402187c6 0x400e88f10076 0xf8c00f802111da)) (q (w 0x2c1b280590236 0x644738003000e 0x6600980090036 0x24473801111c5) (w 0x129c008c0190026 0x209c01b813e8027 0x1bec2988bb9192e 0x23aa00cc00b0022))) (q (q (w 0x132402588970142 0x220200dc0030016 0xb7c45681b1005e 0x204472875500b2) (w 0x38c30d852100f2 0xd34089829f1d12 0x40368c9d06d2 0x2c00884f10b32)) (q (w 0x175400288f10006 0xc004801b0002 0xdd400c400591c6 0x142c47588e9112e) (w 0x24002806d1b7a 0x23941fc872c8033 0x1c4c47688eb11d2 0x4400c80050242)))) (q (q (q (w 0x23bc00180130016 0x23a200cc8e30002 0x5c45f401b800a 0x5439680fd0a7e) (w 0x37428480eb11ca 0x1c00c80050242 0x330a00ac00b0022 0x1c479801900da)) (q (w 0x5c00a8896802f 0x3faa00cc01b00f2 0x1f344a5837303fe 0x1f9c3ef811d0e2e) (w 0xb2c4b386071746 0x1cb41e0839700b2 0x174430f80050242 0x2c00d801900f2))) (q (q (w 0x5c00a900b0022 0x5c01a801b00f2 0x23bc008801b00f2 0xd94002c8e30002) (w 0x360068004802b 0x5745fd846b085d 0x2bc46c3871f0192 0x287c43482090066)) (q (w 0x1d74418882f0fbe 0x188c1cb836b0c5e 0xa200bc00b0022 0x11c0024019802a) (w 0x3ab404787de8037 0x23ac476875507f2 0xf8c0768c851102 0x6c0d580ad0c36)))))) (q (q (q (w 0xc009800b0022 0x2244a3401d800a 0x20c5718387083a 0x19ec33c80fd0776) (w 0x1a5c44081250596 0x118c237877d0fc6 0x2014400864b0382 0x2ff400b83a70376)) (q (w 0x1d541fc88ad2006 0x23bc47588ed0126 0x3840d58181003a 0x24056861b0d16) (w 0x3c47483e300b2 0x6400d800513c2 0x4c00680110016 0x400380150006))) (q (q (w 0x143407f8008802b 0x1b400680150992 0x140208013000a 0x340658004801b) (w 0x340908010801b 0x60401e88ee8023 0x23a402c800901c2 0x640088007001e)) (w 0x140008003001a 0x16 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h44 h58 h59 h64 h91 h120 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u124 := (R (R (R Z4062 u27 27) u60 60) u91 91)
  have good : Claims4 f s2756144 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3712,(R u1 Z3 1),(R u1 Z3 1)⟩,Z992,Z1859,Z2613⟩,⟨⟨Z284,(R (R Z3902 u27 27) u91 91),Z284,Z284⟩,Z1187,(R u120 Z2051 120),Z2850⟩,⟨⟨Z516,Z4077,Z516,Z516⟩,(R u85 Z1484 85),Z2264,(R u57 Z3112 57)⟩,⟨Z777,Z1646,(R u15 Z2389 15),Z3449⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1032,(R u37 Z1906 37),Z2657⟩,⟨⟨(R u65 Z434 65),Z3931,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u120 Z1224 120),(R u121 Z2100 121),(R u57 Z2925 57)⟩,⟨⟨Z576,Z4126,Z576,Z576⟩,Z1518,Z2329,(R (R Z3184 u58 58) u64 64)⟩,⟨Z794,(R Z1734 u33 33),Z2429,Z3517⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3810,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1081 21),Z1958,Z2689⟩,⟨⟨Z473,Z4017,Z473,Z473⟩,(R (R Z1311 u28 28) u58 58),Z2166,(R u121 Z2941 121)⟩,⟨Z614,Z1544,Z2352,Z3257⟩,⟨Z883,Z1773,Z2479,Z3613⟩⟩,⟨⟨⟨Z176,Z3873,Z176,Z176⟩,(R u21 Z1131 21),Z2009,Z2796⟩,⟨⟨Z498,Z4049,Z498,Z498⟩,Z1431,Z2220,(R u124 (R u121 Z3027 121) 124)⟩,⟨Z697,(R (R Z1600 u79 79) u91 91),Z2372,Z3333⟩,⟨(R Z932 u81 81),(R Z1817 u97 97),Z2560,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1011 u28 28),Z1868,Z2630⟩,⟨⟨Z289,Z3909,Z289,Z289⟩,Z1196,Z2055,(R u120 Z2891 120)⟩,⟨⟨(R u15 Z525 15),Z4105,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1501,(R u124 Z2268 124),(R u121 Z3137 121)⟩,⟨(R u15 Z781 15),(R Z1655 u128 128),Z2394,Z3460⟩⟩,⟨⟨⟨Z88,Z3775,Z88,Z88⟩,Z1040,(R u37 Z1911 37),Z2677⟩,⟨⟨(R u65 Z443 65),Z3939,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1229,Z2135,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4139,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1529,Z2335,(R Z3207 u128 128)⟩,⟨Z814,Z1752,Z2444,Z3528⟩⟩,⟨⟨⟨Z150,Z3820,Z150,Z150⟩,Z1102,(R u37 Z1962 37),(R u124 Z2693 124)⟩,⟨⟨Z477,Z4025,Z477,Z477⟩,Z1315,Z2170,(R u121 Z2945 121)⟩,⟨Z618,Z1550,Z2356,(R Z3261 u128 128)⟩,⟨Z898,Z1785,(R Z2485 u128 128),Z3617⟩⟩,⟨⟨⟨Z182,Z3877,Z182,Z182⟩,(R u21 Z1144 21),Z2020,Z2806⟩,⟨⟨Z502,(R (R Z4055 u27 27) u91 91),Z502,Z502⟩,(R u124 Z1435 124),Z2251,(R u121 Z3039 121)⟩,⟨Z711,Z1609,Z2376,Z3341⟩,⟨Z943,(R Z1839 u44 44),(R Z2567 u58 58),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3724,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1017,(R u37 Z1875 37),Z2642⟩,⟨⟨Z400,Z3918,Z400,Z400⟩,(R u120 Z1215 120),Z2064,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R (R Z559 u79 79) u91 91),Z4113,(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,Z1507,(R u37 Z2278 37),(R Z3155 u117 117)⟩,⟨(R u15 Z785 15),Z1712,(R u15 Z2402 15),Z3505⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3782,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1060 85),(R u101 Z1932 101),(R u124 Z2681 124)⟩,⟨⟨Z460,Z3949,Z460,Z460⟩,(R (R Z1256 u17 17) u27 27),(R Z2142 u58 58),(R u121 Z2933 121)⟩,⟨⟨Z599,Z4147,Z599,Z599⟩,Z1536,Z2341,Z3211⟩,⟨Z818,Z1758,(R Z2459 u64 64),Z3559⟩⟩,⟨⟨⟨Z156,Z3830,Z156,Z156⟩,(R u85 Z1107 85),(R u101 Z1985 101),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z484,(R (R Z4034 u27 27) u91 91),Z484,Z484⟩,Z1326,(R (R Z2195 u44 44) u59 59),(R u124 (R u121 Z2976 121) 124)⟩,⟨(R Z643 u5 5),Z1557,Z2362,Z3319⟩,⟨Z903,Z1797,(R u57 Z2490 57),Z3632⟩⟩,⟨⟨⟨Z186,Z3881,Z186,Z186⟩,(R u85 Z1159 85),(R Z2034 u56 56),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨Z506,(R (R Z4063 u27 27) u91 91),Z506,Z506⟩,(R u124 Z1439 124),(R u124 Z2255 124),(R (R u124 Z3100 124) u128 128)⟩,⟨Z721,(R (R Z1631 u28 28) u64 64),Z2380,Z3417⟩,⟨Z968,(R Z1844 u44 44),Z2586,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3749,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1026,(R u101 Z1891 101),Z2646⟩,⟨⟨Z406,Z3925,Z406,Z406⟩,Z1219,(R u57 Z2076 57),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R (R Z564 u79 79) u91 91),Z4117,(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,Z1514,(R u101 Z2313 101),(R (R Z3179 u58 58) u64 64)⟩,⟨Z789,Z1727,Z2414,Z3510⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3787,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1076,(R u101 Z1937 101),(R u120 Z2685 120)⟩,⟨⟨Z469,Z3953,Z469,Z469⟩,Z1288,Z2158,(R u121 Z2937 121)⟩,⟨Z606,Z1540,Z2345,(R (R Z3234 u59 59) u64 64)⟩,⟨Z822,(R Z1763 u97 97),Z2465,Z3568⟩⟩,⟨⟨⟨Z161,Z3854,Z161,Z161⟩,(R u85 Z1111 85),(R u101 Z1995 101),(R u120 Z2792 120)⟩,⟨⟨Z492,Z4041,Z492,Z492⟩,Z1337,Z2214,(R u121 Z2980 121)⟩,⟨Z671,(R u15 Z1569 15),Z2368,Z3325⟩,⟨Z924,Z1801,Z2548,Z3645⟩⟩,⟨⟨⟨Z261,Z3885,Z261,Z261⟩,(R u85 Z1169 85),(R u120 Z2045 120),(R u120 Z2840 120)⟩,⟨⟨Z510,Z4069,Z510,Z510⟩,(R u21 Z1458 21),Z2260,(R (R u124 Z3104 124) u128 128)⟩,⟨(R u15 Z743 15),Z1635,Z2385,Z3436⟩,⟨(R (R Z986 u81 81) u91 91),Z1851,Z2591,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3713,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z995,Z1862,(R Z2615 u59 59)⟩,⟨⟨Z285,Z3906,Z285,Z285⟩,Z1190,Z2052,(R Z2858 u117 117)⟩,⟨⟨(R u15 Z517 15),Z4078,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u85 Z1487 85),(R u124 Z2265 124),(R u57 Z3117 57)⟩,⟨(R u15 Z778 15),Z1649,Z2390,Z3454⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1037,(R u37 Z1907 37),Z2663⟩,⟨⟨(R u65 Z437 65),Z3932,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u120 Z1226 120),(R u121 Z2102 121),(R u57 Z2926 57)⟩,⟨⟨(R Z586 u28 28),Z4132,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1519,Z2330,Z3204⟩,⟨Z795,(R Z1735 u33 33),(R Z2430 u79 79),Z3521⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1083 21),(R u37 Z1959 37),(R u124 (R u120 Z2690 120) 124)⟩,⟨⟨Z474,(R (R Z4018 u27 27) u91 91),Z474,Z474⟩,(R (R Z1312 u28 28) u58 58),Z2167,(R u121 Z2942 121)⟩,⟨Z615,Z1545,Z2353,(R Z3258 u128 128)⟩,⟨Z894,Z1774,(R Z2482 u128 128),Z3614⟩⟩,⟨⟨⟨Z177,Z3874,Z177,Z177⟩,(R u21 Z1132 21),Z2011,Z2797⟩,⟨⟨Z499,(R (R Z4050 u27 27) u91 91),Z499,Z499⟩,Z1432,Z2221,(R u124 (R u121 Z3028 121) 124)⟩,⟨Z700,(R (R Z1602 u79 79) u91 91),Z2373,Z3337⟩,⟨(R Z933 u81 81),Z1818,(R Z2562 u58 58),Z3656⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3719,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z1013 u28 28),Z1869,Z2636⟩,⟨⟨(R Z298 u69 69),Z3910,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1199,(R u120 Z2056 120),(R u120 Z2892 120)⟩,⟨⟨(R u15 Z530 15),Z4106,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1503,(R u124 Z2269 124),(R u121 Z3138 121)⟩,⟨(R u15 Z782 15),(R Z1656 u128 128),(R u15 Z2398 15),Z3467⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3776,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1041,(R u37 Z1913 37),(R u124 (R u120 Z2678 120) 124)⟩,⟨⟨(R u65 Z449 65),Z3944,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1235,(R (R Z2138 u44 44) u58 58),(R u121 Z2930 121)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4140,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1530,Z2336,(R Z3208 u128 128)⟩,⟨Z815,Z1753,(R (R Z2456 u44 44) u64 64),Z3545⟩⟩,⟨⟨⟨Z151,Z3821,Z151,Z151⟩,(R u85 Z1103 85),(R u37 Z1969 37),Z2753⟩,⟨⟨Z478,Z4026,Z478,Z478⟩,Z1316,(R (R Z2191 u44 44) u59 59),(R u124 (R u121 Z2973 121) 124)⟩,⟨(R u15 Z619 15),Z1551,Z2358,(R Z3262 u128 128)⟩,⟨Z899,(R Z1788 u33 33),(R Z2486 u128 128),Z3618⟩⟩,⟨⟨⟨Z183,Z3878,Z183,Z183⟩,(R u21 Z1145 21),Z2022,Z2823⟩,⟨⟨Z503,(R (R Z4056 u27 27) u91 91),Z503,Z503⟩,(R u124 Z1436 124),(R u124 Z2252 124),(R u124 Z3088 124)⟩,⟨Z714,(R Z1627 u28 28),Z2377,Z3373⟩,⟨Z946,(R Z1840 u44 44),Z2579,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3742,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1020,(R u37 Z1879 37),Z2643⟩,⟨⟨Z401,Z3922,Z401,Z401⟩,Z1216,(R u57 Z2067 57),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R (R Z561 u79 79) u91 91),Z4114,(R (R Z561 u79 79) u91 91),(R (R Z561 u79 79) u91 91)⟩,Z1511,(R u37 Z2285 37),Z3158⟩,⟨(R u15 Z786 15),Z1723,Z2409,Z3506⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3783,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1062 85),(R u101 Z1933 101),(R u124 Z2682 124)⟩,⟨⟨Z462,Z3950,Z462,Z462⟩,(R u121 Z1268 121),(R (R Z2143 u44 44) u58 58),(R u121 Z2934 121)⟩,⟨⟨Z601,Z4152,Z601,Z601⟩,Z1537,Z2342,Z3231⟩,⟨Z819,(R Z1760 u97 97),(R (R Z2460 u44 44) u64 64),Z3563⟩⟩,⟨⟨⟨Z158,Z3833,Z158,Z158⟩,(R u85 Z1108 85),(R u101 Z1986 101),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨Z488,Z4035,Z488,Z488⟩,Z1328,Z2198,(R u121 Z2977 121)⟩,⟨Z654,(R u15 Z1561 15),Z2365,Z3321⟩,⟨Z920,Z1798,(R u121 Z2516 121),Z3639⟩⟩,⟨⟨⟨Z187,Z3882,Z187,Z187⟩,(R u85 Z1166 85),(R Z2035 u56 56),(R u120 Z2837 120)⟩,⟨⟨Z507,(R (R Z4064 u27 27) u91 91),Z507,Z507⟩,(R u124 Z1440 124),Z2256,(R (R u124 Z3101 124) u128 128)⟩,⟨Z722,(R (R Z1632 u28 28) u64 64),Z2381,Z3432⟩,⟨Z969,Z1846,Z2588,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3756,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1029,(R u101 Z1895 101),Z2647⟩,⟨⟨(R u1 Z408 1),Z3928,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1221 120),(R u57 Z2080 57),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z565,Z4122,Z565,Z565⟩,Z1515,(R u101 Z2316 101),(R (R Z3180 u58 58) u64 64)⟩,⟨Z790,Z1728,Z2416,Z3512⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3789,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1077 21),(R u101 Z1938 101),(R u120 Z2686 120)⟩,⟨⟨Z470,Z3954,Z470,Z470⟩,Z1293,Z2161,(R u121 Z2938 121)⟩,⟨Z607,Z1541,Z2346,(R (R Z3236 u59 59) u64 64)⟩,⟨Z823,Z1765,Z2466,Z3569⟩⟩,⟨⟨⟨Z172,Z3861,Z172,Z172⟩,Z1128,(R u101 Z1996 101),(R u120 Z2793 120)⟩,⟨⟨Z495,Z4042,Z495,Z495⟩,Z1338,Z2217,(R u121 Z2981 121)⟩,⟨Z678,(R u15 Z1573 15),Z2369,Z3327⟩,⟨Z927,Z1808,Z2553,Z3651⟩⟩,⟨⟨⟨Z262,Z3886,Z262,Z262⟩,(R u85 Z1170 85),Z2046,(R u120 Z2841 120)⟩,⟨⟨Z511,Z4070,Z511,Z511⟩,(R u85 Z1475 85),(R u124 Z2261 124),Z3105⟩,⟨(R u15 Z747 15),Z1637,(R u15 Z2386 15),Z3437⟩,⟨(R (R Z988 u81 81) u91 91),Z1854,Z2592,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3715,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1008,Z1865,(R Z2616 u59 59)⟩,⟨⟨Z287,Z3907,Z287,Z287⟩,Z1193,(R u120 Z2053 120),(R u120 Z2886 120)⟩,⟨⟨(R u15 Z519 15),Z4103,(R u15 Z519 15),(R u15 Z519 15)⟩,(R u85 Z1488 85),(R u124 Z2266 124),(R u57 Z3118 57)⟩,⟨(R u15 Z779 15),Z1653,(R u15 Z2391 15),Z3456⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1038,(R u37 Z1908 37),(R u120 Z2674 120)⟩,⟨⟨(R u65 Z440 65),Z3933,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u120 Z1227 120),(R u121 Z2106 121),(R u57 Z2927 57)⟩,⟨⟨(R Z587 u44 44),Z4133,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1521,Z2332,(R Z3205 u128 128)⟩,⟨Z796,Z1749,(R Z2432 u79 79),Z3524⟩⟩,⟨⟨⟨Z141,Z3816,Z141,Z141⟩,(R u21 Z1085 21),(R u37 Z1960 37),(R u124 (R u120 Z2691 120) 124)⟩,⟨⟨Z475,Z4019,Z475,Z475⟩,(R Z1313 u58 58),Z2168,(R u121 Z2943 121)⟩,⟨Z616,Z1546,Z2354,(R Z3259 u128 128)⟩,⟨Z895,Z1775,Z2483,Z3615⟩⟩,⟨⟨⟨Z178,Z3875,Z178,Z178⟩,(R u21 Z1133 21),Z2016,Z2799⟩,⟨⟨Z500,(R (R Z4053 u27 27) u91 91),Z500,Z500⟩,(R u124 Z1433 124),Z2222,(R u121 Z3036 121)⟩,⟨Z709,Z1606,Z2374,Z3338⟩,⟨(R Z934 u81 81),Z1819,(R Z2563 u58 58),Z3658⟩⟩⟩,⟨⟨⟨⟨Z35,Z3721,Z35,Z35⟩,(R Z1014 u28 28),Z1870,Z2639⟩,⟨⟨Z332,Z3911,Z332,Z332⟩,(R Z1206 u56 56),(R u120 Z2057 120),(R u120 Z2897 120)⟩,⟨⟨Z542,Z4107,Z542,Z542⟩,Z1504,Z2271,(R u121 Z3143 121)⟩,⟨(R u15 Z783 15),(R Z1657 u128 128),Z2399,Z3500⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3778,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1044 21),(R u37 Z1915 37),(R u120 Z2679 120)⟩,⟨⟨Z455,(R (R Z3945 u27 27) u91 91),Z455,Z455⟩,(R u57 Z1242 57),(R (R Z2140 u44 44) u58 58),(R u121 Z2931 121)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4141,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1532,Z2339,Z3209⟩,⟨Z816,Z1754,(R Z2457 u44 44),Z3546⟩⟩,⟨⟨⟨Z152,Z3823,Z152,Z152⟩,(R u85 Z1104 85),(R u37 Z1970 37),Z2770⟩,⟨⟨Z479,Z4027,Z479,Z479⟩,Z1317,(R (R Z2193 u44 44) u59 59),(R u124 (R u121 Z2974 121) 124)⟩,⟨(R u15 Z621 15),Z1553,Z2359,Z3317⟩,⟨Z901,(R Z1791 u33 33),(R Z2487 u128 128),Z3619⟩⟩,⟨⟨⟨Z184,Z3879,Z184,Z184⟩,(R u85 Z1156 85),Z2026,Z2824⟩,⟨⟨Z504,(R (R Z4057 u27 27) u91 91),Z504,Z504⟩,Z1437,Z2253,(R u124 Z3098 124)⟩,⟨Z719,(R (R Z1628 u28 28) u64 64),Z2378,Z3375⟩,⟨(R (R Z957 u17 17) u27 27),(R Z1842 u44 44),Z2580,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3746,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1023,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2644⟩,⟨⟨Z402,Z3923,Z402,Z402⟩,(R u120 Z1217 120),(R u57 Z2070 57),(R u120 Z2908 120)⟩,⟨⟨(R Z562 u91 91),Z4115,(R Z562 u91 91),(R Z562 u91 91)⟩,Z1512,(R u37 Z2287 37),Z3166⟩,⟨(R u15 Z787 15),Z1724,Z2411,Z3508⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3784,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1066 85),(R u101 Z1934 101),Z2683⟩,⟨⟨Z463,Z3951,Z463,Z463⟩,(R u121 Z1271 121),Z2154,(R u121 Z2935 121)⟩,⟨⟨Z603,Z4153,Z603,Z603⟩,Z1538,Z2343,(R (R Z3232 u59 59) u64 64)⟩,⟨Z820,(R Z1761 u97 97),(R (R Z2461 u44 44) u64 64),Z3564⟩⟩,⟨⟨⟨Z159,Z3835,Z159,Z159⟩,(R u85 Z1109 85),(R u101 Z1987 101),(R u120 Z2790 120)⟩,⟨⟨Z489,Z4038,Z489,Z489⟩,Z1335,Z2201,(R u121 Z2978 121)⟩,⟨(R (R Z665 u69 69) u79 79),Z1562,Z2366,Z3322⟩,⟨Z922,Z1799,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3641⟩⟩,⟨⟨⟨Z188,Z3883,Z188,Z188⟩,(R u85 Z1167 85),Z2042,(R u120 Z2838 120)⟩,⟨⟨Z508,Z4067,Z508,Z508⟩,(R Z1441 u91 91),(R u124 Z2257 124),(R u124 Z3102 124)⟩,⟨Z723,Z1633,Z2382,Z3433⟩,⟨Z972,Z1848,Z2589,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3758,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1030,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2650⟩,⟨⟨(R u1 Z417 1),Z3929,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1222,(R u121 Z2093 121),(R u57 Z2923 57)⟩,⟨⟨Z566,Z4123,Z566,Z566⟩,Z1516,(R u101 Z2322 101),(R (R Z3181 u58 58) u64 64)⟩,⟨Z792,Z1729,Z2420,Z3514⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3791,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1078 21),(R u101 Z1939 101),(R u124 Z2687 124)⟩,⟨⟨Z471,Z3959,Z471,Z471⟩,Z1296,Z2164,(R u121 Z2939 121)⟩,⟨Z612,Z1542,Z2347,(R Z3237 u59 59)⟩,⟨(R Z824 u79 79),Z1770,Z2472,Z3570⟩⟩,⟨⟨⟨Z174,Z3866,Z174,Z174⟩,Z1129,(R u101 Z1998 101),(R u120 Z2794 120)⟩,⟨⟨Z496,Z4043,Z496,Z496⟩,Z1339,Z2218,(R u121 Z2982 121)⟩,⟨Z688,Z1583,Z2370,Z3328⟩,⟨Z929,(R Z1813 u97 97),Z2554,Z3652⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3895,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1180,(R u120 Z2047 120),(R u120 Z2842 120)⟩,⟨⟨Z512,Z4071,Z512,Z512⟩,(R u85 Z1478 85),Z2262,(R u57 Z3106 57)⟩,⟨(R u15 Z748 15),Z1638,Z2387,Z3439⟩,⟨Z989,Z1855,Z2593,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1010 u28 28),Z1867,(R Z2618 u59 59)⟩,⟨⟨Z288,Z3908,Z288,Z288⟩,Z1194,(R u120 Z2054 120),(R u120 Z2889 120)⟩,⟨⟨Z521,Z4104,Z521,Z521⟩,Z1500,Z2267,(R u121 Z3132 121)⟩,⟨(R u15 Z780 15),(R Z1654 u128 128),(R u15 Z2392 15),Z3458⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3764,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1039,(R u37 Z1910 37),(R u124 Z2675 124)⟩,⟨⟨(R u65 Z441 65),Z3938,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u120 Z1228 120),Z2117,(R u57 Z2928 57)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4134,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1527,Z2333,(R Z3206 u128 128)⟩,⟨Z797,Z1750,Z2435,Z3525⟩⟩,⟨⟨⟨Z149,Z3817,Z149,Z149⟩,(R u21 Z1086 21),(R u37 Z1961 37),(R u120 Z2692 120)⟩,⟨⟨Z476,Z4022,Z476,Z476⟩,(R (R Z1314 u28 28) u58 58),Z2169,(R u121 Z2944 121)⟩,⟨Z617,Z1547,Z2355,(R Z3260 u128 128)⟩,⟨Z896,Z1782,(R Z2484 u128 128),Z3616⟩⟩,⟨⟨⟨Z181,Z3876,Z181,Z181⟩,(R u21 Z1142 21),Z2018,(R Z2804 u117 117)⟩,⟨⟨Z501,(R (R Z4054 u27 27) u91 91),Z501,Z501⟩,Z1434,Z2250,(R u121 Z3037 121)⟩,⟨Z710,Z1608,Z2375,Z3339⟩,⟨Z936,Z1824,(R Z2565 u58 58),Z3660⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3722,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1015 u28 28),(R u37 Z1873 37),Z2641⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3917,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1213,Z2059,(R u120 Z2898 120)⟩,⟨⟨Z547,Z4112,Z547,Z547⟩,Z1506,Z2276,(R u121 Z3144 121)⟩,⟨(R u15 Z784 15),(R Z1658 u128 128),(R u15 Z2401 15),Z3501⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3780,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1931,(R u120 Z2680 120)⟩,⟨⟨Z459,Z3946,Z459,Z459⟩,(R u57 Z1245 57),(R (R Z2141 u44 44) u58 58),(R u121 Z2932 121)⟩,⟨⟨Z597,Z4146,Z597,Z597⟩,Z1533,Z2340,(R Z3210 u128 128)⟩,⟨Z817,Z1755,(R (R Z2458 u44 44) u64 64),Z3557⟩⟩,⟨⟨⟨Z155,Z3825,Z155,Z155⟩,(R u85 Z1106 85),(R u37 Z1972 37),Z2771⟩,⟨⟨Z481,Z4033,Z481,Z481⟩,Z1325,(R (R Z2194 u44 44) u59 59),(R u124 (R u121 Z2975 121) 124)⟩,⟨(R u15 Z622 15),(R u15 Z1556 15),Z2361,Z3318⟩,⟨Z902,Z1796,Z2488,Z3620⟩⟩,⟨⟨⟨Z185,Z3880,Z185,Z185⟩,(R u85 Z1157 85),Z2029,(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z505,(R (R Z4058 u27 27) u91 91),Z505,Z505⟩,(R u124 Z1438 124),Z2254,(R (R u124 Z3099 124) u128 128)⟩,⟨Z720,(R (R Z1629 u28 28) u64 64),Z2379,Z3412⟩,⟨(R (R Z962 u17 17) u27 27),(R Z1843 u44 44),Z2583,Z3666⟩⟩⟩,⟨⟨⟨⟨Z61,Z3747,Z61,Z61⟩,Z1024,(R u101 Z1889 101),Z2645⟩,⟨⟨Z405,(R (R Z3924 u27 27) u91 91),Z405,Z405⟩,(R u120 Z1218 120),(R u57 Z2074 57),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R (R Z563 u79 79) u91 91),Z4116,(R (R Z563 u79 79) u91 91),(R (R Z563 u79 79) u91 91)⟩,Z1513,(R u101 Z2304 101),Z3178⟩,⟨Z788,Z1726,Z2413,Z3509⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3786,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1936 101),(R u124 (R u120 Z2684 120) 124)⟩,⟨⟨Z465,Z3952,Z465,Z465⟩,(R (R Z1282 u81 81) u91 91),Z2156,(R u121 Z2936 121)⟩,⟨⟨Z604,Z4167,Z604,Z604⟩,Z1539,Z2344,(R (R Z3233 u59 59) u64 64)⟩,⟨Z821,(R Z1762 u97 97),Z2462,Z3566⟩⟩,⟨⟨⟨Z160,Z3841,Z160,Z160⟩,(R u85 Z1110 85),(R u101 Z1988 101),(R u120 Z2791 120)⟩,⟨⟨Z491,Z4040,Z491,Z491⟩,Z1336,Z2205,(R u121 Z2979 121)⟩,⟨(R (R Z670 u69 69) u79 79),(R u15 Z1563 15),Z2367,Z3323⟩,⟨Z923,Z1800,Z2541,Z3644⟩⟩,⟨⟨⟨Z258,Z3884,Z258,Z258⟩,(R u85 Z1168 85),(R u120 Z2043 120),(R u120 Z2839 120)⟩,⟨⟨Z509,Z4068,Z509,Z509⟩,(R u21 Z1449 21),(R u124 Z2259 124),(R (R u124 Z3103 124) u128 128)⟩,⟨(R u15 Z737 15),Z1634,Z2383,Z3434⟩,⟨(R (R Z983 u81 81) u91 91),Z1849,Z2590,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3759,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1031,Z1905,Z2651⟩,⟨⟨(R u1 Z421 1),Z3930,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u120 Z1223 120),(R u121 Z2096 121),(R u57 Z2924 57)⟩,⟨⟨Z567,Z4125,Z567,Z567⟩,Z1517,Z2325,(R Z3183 u58 58)⟩,⟨Z793,Z1732,Z2425,Z3515⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3792,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1080 21),Z1957,(R u124 Z2688 124)⟩,⟨⟨Z472,Z3960,Z472,Z472⟩,(R (R Z1310 u28 28) u58 58),Z2165,(R u121 Z2940 121)⟩,⟨Z613,Z1543,Z2348,Z3251⟩,⟨(R Z825 u79 79),Z1771,Z2474,Z3598⟩⟩,⟨⟨⟨Z175,Z3868,Z175,Z175⟩,(R u21 Z1130 21),(R u101 Z1999 101),(R u120 Z2795 120)⟩,⟨⟨Z497,Z4048,Z497,Z497⟩,Z1340,Z2219,(R u124 (R u121 Z3026 121) 124)⟩,⟨Z694,Z1588,Z2371,Z3331⟩,⟨(R Z930 u81 81),(R Z1814 u97 97),Z2557,Z3653⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3896,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1182,(R u120 Z2049 120),Z2849⟩,⟨⟨(R u15 Z513 15),Z4072,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u85 Z1481 85),(R u124 Z2263 124),(R u57 Z3111 57)⟩,⟨(R u15 Z749 15),Z1644,Z2388,Z3446⟩,⟨Z990,Z1858,Z2594,Z3710⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
