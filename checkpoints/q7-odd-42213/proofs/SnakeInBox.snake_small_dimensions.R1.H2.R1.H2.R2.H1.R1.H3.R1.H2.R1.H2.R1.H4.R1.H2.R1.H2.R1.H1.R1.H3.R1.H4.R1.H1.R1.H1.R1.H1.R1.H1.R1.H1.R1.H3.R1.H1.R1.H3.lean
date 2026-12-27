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
private def s2756144 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326229) (lf 57349) (lf 57349)) (lf 4362346525) (lf 105565935583406) (lf 123709890978005)) (node (node (lf 79791760605869319544422404) (lf 3178845) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 1384489) (lf 1035945575865450695) (lf 1013430876934635680)) (node (node (lf 10403111059) (lf 125354795368476) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 1712209) (lf 17114718439)) (node (node (lf 101715631349911) (lf 139652339056726) (lf 101715631349911) (lf 101715631349911)) (lf 4228358203) (lf 9076798002144061571270) (lf 16980598971))) (node (node (node (lf 2508919334607006007301) (lf 3309863) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 53330676293657) (lf 106115691421857) (lf 8265136760400524181660)) (node (node (lf 9887797121270329483268) (lf 3162479) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 483373) (lf 647245) (lf 15369543845)) (node (node (lf 29139004465157) (lf 109963242962996) (lf 29139004465157) (lf 29139004465157)) (lf 11879686313) (lf 114912724066449) (lf 130857723101360)) (node (lf 6107144219) (lf 35738222026781) (lf 123709622493385) (lf 1139548161054703804))) (node (node (node (lf 1543626759) (lf 3178813) (lf 1543626759) (lf 1543626759)) (lf 29140078370853) (lf 55531042021381) (lf 69825364418639)) (node (node (lf 113811198697607) (lf 1179664) (lf 113811198697607) (lf 113811198697607)) (lf 11879686309) (lf 6241755149) (lf 1892553)) (node (node (lf 117108257235077) (lf 2031736) (lf 117108257235077) (lf 117108257235077)) (lf 1482805) (lf 14430150867) (lf 2056403)) (node (lf 3394471143134332141580) (lf 95509714830349899919622172) (lf 6241869851) (lf 1148555360443547838))) (node (node (node (lf 22541129293831) (lf 3227975) (lf 22541129293831) (lf 22541129293831)) (lf 1026915284316102788) (lf 56630151028807) (lf 53332690051105)) (node (node (lf 7674638247921714299016) (lf 116558433779736) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4228243495) (lf 6375989319) (lf 16980484325)) (node (node (lf 5838659591) (lf 126457259802696) (lf 5838659591) (lf 5838659591)) (lf 9002857885867424759956) (lf 121510599237781) (lf 16712130775)) (node (lf 4228128791) (lf 139100905971869) (lf 53332555816989) (lf 3227913)))) (node (node (node (node (lf 1106053) (lf 3293467) (lf 1106053) (lf 1106053)) (lf 6509830169) (lf 35738356260913) (lf 121510733455517)) (node (node (lf 110511187370119) (lf 3293533) (lf 110511187370119) (lf 110511187370119)) (lf 26940786647049) (lf 44535120453701) (lf 15436906723)) (node (node (lf 15944596496403) (lf 98967321215016) (lf 15944596496403) (lf 15944596496403)) (lf 35737416605737) (lf 53331750395921) (lf 140203773452495)) (node (node (lf 101715631349909) (lf 138553498501216) (lf 101715631349909) (lf 101715631349909)) (lf 4228341811) (lf 9076798002144061472918) (lf 2072701))) (node (node (node (lf 13221568645) (lf 3244331) (lf 13221568645) (lf 13221568645)) (lf 106113677893785) (lf 869299194305118384) (lf 53332690034775)) (node (node (lf 112709673787525) (lf 3309935) (lf 112709673787525) (lf 112709673787525)) (lf 1532077) (lf 1695949) (lf 61029808365639)) (node (node (lf 83417800140907063963435012) (lf 125356405981236) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 106114751733905) (lf 15101206729) (lf 811091)) (node (lf 102265051635858) (lf 68723570860061) (lf 119311307448473) (lf 1139544861982818492))) (node (node (node (lf 4764917767) (lf 3326269) (lf 4764917767) (lf 4764917767)) (lf 55528088969221) (lf 117111747322053) (lf 123710025195735)) (node (node (lf 26939175854089) (lf 117657408552976) (lf 26939175854089) (lf 26939175854089)) (lf 12684992677) (lf 14832738501) (lf 1876169)) (node (node (lf 117110136348821) (lf 116561118134336) (lf 117110136348821) (lf 117110136348821)) (lf 33538661720085) (lf 14430134419) (lf 1728691)) (node (lf 103914654638229) (lf 139101174472891) (lf 8255135771) (lf 3162371))) (node (node (node (lf 13745036271621) (lf 3195211) (lf 13745036271621) (lf 13745036271621)) (lf 25841275035655) (lf 56630687948871) (lf 436900847076114464)) (node (node (lf 1204243) (lf 126454038577176) (lf 1204243) (lf 1204243)) (lf 7449468943) (lf 7449731087) (lf 16980484269)) (node (node (lf 83573018345606) (lf 117661971955796) (lf 83573018345606) (lf 83573018345606)) (lf 106115288703145) (lf 9003002018649834406036) (lf 2039929)) (node (lf 1812127759) (lf 9298023808194401632412) (lf 68725987057749) (lf 3260685)))) (node (node (node (node (lf 1409359877) (lf 3178789) (lf 1409359877) (lf 1409359877)) (lf 18143888220177) (lf 292768064666468384) (lf 123709890928797)) (node (node (lf 110511187370117) (lf 3228003) (lf 110511187370117) (lf 110511187370117)) (lf 26391030824968) (lf 43985364631620) (lf 55531981545509)) (node (node (lf 46731190509587) (lf 116559507521576) (lf 46731190509587) (lf 46731190509587)) (lf 11215841098488869093392) (lf 12396644407632502292496) (lf 1144045712428351662)) (node (node (lf 6789122479188201341064) (lf 139653278580836) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4501284810151336230938) (lf 136903762043093) (lf 68726792364093))) (node (node (node (lf 13221666949) (lf 3178801) (lf 13221666949) (lf 13221666949)) (lf 123708011454621) (lf 869298094524989600) (lf 69825498701911)) (node (node (lf 918828891648401540) (lf 3219847) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288703013) (lf 1679437) (lf 60480052543526)) (node (node (lf 99516071190675) (lf 139650057355316) (lf 99516071190675) (lf 99516071190675)) (lf 7084346957107568115856) (lf 8265082710607389065360) (lf 2023669)) (node (lf 33537051025429) (lf 35738221912093) (lf 136903761928345) (lf 69827176546366))) (node (node (node (lf 13355786375) (lf 3178821) (lf 13355786375) (lf 13355786375)) (lf 10773348923201055662084) (lf 117111747289221) (lf 140202833862863)) (node (node (lf 44533509529617) (lf 138548129792016) (lf 44533509529617) (lf 44533509529617)) (lf 15906349229) (lf 14832738445) (lf 2039977)) (node (node (lf 7822230220957683957892) (lf 126456722931776) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 32988905898004) (lf 51132995624981) (lf 16712114357)) (node (lf 8117288054694580748428) (lf 106115557138605) (lf 14832853147) (lf 3252619))) (node (node (node (lf 40134925950981) (lf 3342667) (lf 40134925950981) (lf 40134925950981)) (lf 1324114368627269638) (lf 12027736550504854511622) (lf 53332488618016)) (node (node (lf 5570207763) (lf 92369446043676) (lf 5570207763) (lf 5570207763)) (lf 11879702671) (lf 16040730831) (lf 130307497500845)) (node (node (lf 13745439023113) (lf 136353669906516) (lf 13745439023113) (lf 13745439023113)) (lf 136901614280857) (lf 1761367) (lf 8389615707)) (node (lf 279240770828025870) (lf 4362592303) (lf 68725987057693) (lf 3260687)))) (node (node (node (node (lf 4630618117) (lf 3326245) (lf 4630618117) (lf 4630618117)) (lf 53328528777233) (lf 35738289045536) (lf 139103053717709)) (node (node (lf 7379382255801213173892) (lf 3195245) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879653513) (lf 119310502125765) (lf 55531914428452)) (node (node (lf 46731190542357) (lf 138549740404776) (lf 46731190542357) (lf 46731190542357)) (lf 106114751783057) (lf 123709085573265) (lf 1958065)) (node (node (lf 7969822190145161576584) (lf 139654889193596) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16845856923) (lf 123709622509721) (lf 563017030879117372))) (node (node (node (lf 1006706695) (lf 3326257) (lf 1006706695) (lf 1006706695)) (lf 123708011454609) (lf 55531042054213) (lf 8523620447)) (node (node (lf 5301739535) (lf 83572547584016) (lf 5301739535) (lf 5301739535)) (lf 3020201997) (lf 6241755205) (lf 9076870067985174806694)) (node (node (lf 86321931657349) (lf 1753174) (lf 86321931657349) (lf 86321931657349)) (lf 3959840787) (lf 5704933395) (lf 2056439)) (node (lf 51131384602653) (lf 68723570810925) (lf 1794139) (lf 140204578824415))) (node (node (node (lf 13355901063) (lf 3293509) (lf 13355901063) (lf 13355901063)) (lf 125906229469349) (lf 1026937276696404100) (lf 1144037465621479630)) (node (node (lf 2951695242168969052168) (lf 98966247473176) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 3288719399) (lf 5436465223) (lf 68726792429645)) (node (node (lf 1677910023) (lf 116561655005256) (lf 1677910023) (lf 1677910023)) (lf 103915996881045) (lf 50583239802900) (lf 16443547861)) (node (lf 2214813719) (lf 139101174472877) (lf 9224371956933029675162) (lf 3326211))) (node (node (node (lf 40134926082057) (lf 3293521) (lf 40134926082057) (lf 40134926082057)) (lf 95668787273862) (lf 127008023109831) (lf 8302034753247350751392)) (node (node (lf 10134659219) (lf 109961632350236) (lf 10134659219) (lf 10134659219)) (lf 12819226767) (lf 13893165199) (lf 69826438291503)) (node (node (lf 13745371906056) (lf 125358687682646) (lf 13745371906056) (lf 13745371906056)) (lf 864792845361676440) (lf 47834259308566) (lf 8255135803)) (node (lf 423372451980951566) (lf 8523341871) (lf 68725718491165) (lf 3195157))))) (node (node (node (node (node (lf 155653) (lf 3227927) (lf 155653) (lf 155653)) (lf 6509830173) (lf 139650863194298) (lf 139103322218715)) (node (node (lf 84122371432583) (lf 3195229) (lf 84122371432583) (lf 84122371432583)) (lf 26940786663461) (lf 1035941177416278150) (lf 6913040483)) (node (node (lf 14161207443) (lf 126454307012636) (lf 14161207443) (lf 14161207443)) (lf 35737416622121) (lf 53331750412361) (lf 17114718415)) (node (node (lf 119307817394327) (lf 125359358771296) (lf 119307817394327) (lf 119307817394327)) (lf 4094124083) (lf 8191327264458147414166) (lf 17114816731))) (node (node (node (lf 9463472261) (lf 3326247) (lf 9463472261) (lf 9463472261)) (lf 53330676293649) (lf 106115691389089) (lf 9298167940976811278492)) (node (node (lf 9887797121271134789636) (lf 3211631) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 483375) (lf 745549) (lf 130307497435301)) (node (node (lf 46731190509573) (lf 116560312827956) (lf 46731190509573) (lf 46731190509573)) (lf 106114751766673) (lf 15101206733) (lf 1007715)) (node (lf 10404369013426366930962) (lf 68723839311931) (lf 136904298930389) (lf 1139548161054572732))) (node (node (node (lf 2617368583) (lf 3195197) (lf 2617368583) (lf 2617368583)) (lf 55528357437477) (lf 11953868503918762827780) (lf 6376054863)) (node (node (lf 113261375783055) (lf 105562780467216) (lf 113261375783055) (lf 113261375783055)) (lf 12685025453) (lf 14027432133) (lf 1892521)) (node (node (lf 117110136316053) (lf 2064508) (lf 117110136316053) (lf 117110136316053)) (lf 33538661834789) (lf 14698586323) (lf 2056371)) (node (lf 88521223397525) (lf 95509714816837451367415836) (lf 6376087635) (lf 1148555359906676926))) (node (node (node (lf 22541666164743) (lf 3293511) (lf 22541666164743) (lf 22541666164743)) (lf 1026919682362613892) (lf 56630687899719) (lf 53332689952801)) (node (node (lf 7674638256168252850316) (lf 117657945423896) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3154436111) (lf 7449731143) (lf 15906676941)) (node (node (lf 10256777027746147745798) (lf 136352864600136) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 9002839869819446395028) (lf 121510330671253) (lf 17114783975)) (node (lf 6375612439) (lf 139100905906333) (lf 68725718605909) (lf 3293449)))) (node (node (node (node (lf 1204357) (lf 3326235) (lf 1204357) (lf 1204357)) (lf 4362346513) (lf 35738356260897) (lf 139103053766813)) (node (node (lf 84122371432581) (lf 3342685) (lf 84122371432581) (lf 84122371432581)) (lf 26391030841380) (lf 40136939708425) (lf 1876069)) (node (node (lf 29138736029715) (lf 1376296) (lf 29138736029715) (lf 29138736029715)) (lf 26941055115281) (lf 53331750363153) (lf 140203773452463)) (node (node (lf 119307817394325) (lf 139653010145376) (lf 119307817394325) (lf 119307817394325)) (lf 8254906427) (lf 9076798001593970114710) (lf 68727732019293))) (node (node (node (lf 11074117765) (lf 3260715) (lf 11074117765) (lf 11074117765)) (lf 123705863938201) (lf 869299194305118368) (lf 69825498701915)) (node (node (lf 95118293082253) (lf 3342703) (lf 95118293082253) (lf 95118293082253)) (lf 1532079) (lf 1794253) (lf 56631493189671)) (node (node (lf 83418980732527781374738436) (lf 126455917625396) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12953460905) (lf 123709085524113) (lf 811059)) (node (lf 119859250954395) (lf 35738221977645) (lf 136903762026649) (lf 2089087))) (node (node (node (lf 4765048839) (lf 3244351) (lf 4765048839) (lf 4765048839)) (lf 55528894341157) (lf 125908377215173) (lf 140202833862875)) (node (node (lf 44533509398543) (lf 123154966773776) (lf 44533509398543) (lf 44533509398543)) (lf 11611185293) (lf 15906480325) (lf 1876137)) (node (node (lf 117110136283269) (lf 117660629778496) (lf 117110136283269) (lf 117110136283269)) (lf 32988906012708) (lf 14698569875) (lf 9224480056518695862450)) (node (lf 103914654638221) (lf 103916399665309) (lf 4501428942933745877018) (lf 3187075))) (node (node (node (lf 22541129293829) (lf 3244363) (lf 22541129293829) (lf 22541129293829)) (lf 56628003282983) (lf 56630687883271) (lf 53332622934048)) (node (node (lf 1543675923) (lf 136349643374616) (lf 1543675923) (lf 1543675923)) (lf 4058562945784431820814) (lf 4058707078566841466894) (lf 15906480301)) (node (node (lf 117657878806662) (lf 123159530176596) (lf 117657878806662) (lf 117657878806662)) (lf 106115288703129) (lf 9002984002601856041108) (lf 1121531563521802424)) (node (lf 4228079639) (lf 1564735) (lf 53332555767837) (lf 3326221)))) (node (node (node (node (lf 2483101701) (lf 3227941) (lf 2483101701) (lf 2483101701)) (lf 35736342732825) (lf 35738289143856) (lf 139103322218701)) (node (node (lf 92919001391241) (lf 3309923) (lf 92919001391241) (lf 92919001391241)) (lf 97318121808009) (lf 40136872591368) (lf 59930162274341)) (node (node (lf 46732801122323) (lf 117659019165736) (lf 46732801122323) (lf 46732801122323)) (lf 11215908654132681342992) (lf 123709085573321) (lf 1958125)) (node (node (lf 7969714099905612644488) (lf 138553901154406) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819341499) (lf 119311441764505) (lf 68727664902236))) (node (node (node (lf 13221798021) (lf 3211569) (lf 13221798021) (lf 13221798021)) (lf 106113677861009) (lf 1613893) (lf 6510338135)) (node (node (lf 918828892453732493) (lf 3277179) (lf 918828892453732493) (lf 918828892453732493)) (lf 4094042157) (lf 5436448837) (lf 56631426072614)) (node (node (lf 117108257235091) (lf 1572928) (lf 117108257235091) (lf 117108257235091)) (lf 1466419) (lf 1728595) (lf 2056437)) (node (lf 51129237069845) (lf 68723839311917) (lf 9150593986187843240136) (lf 69827176415294))) (node (node (node (lf 10134610055) (lf 3195205) (lf 10134610055) (lf 10134610055)) (lf 10773348927599370608644) (lf 125908377182341) (lf 140202699612375)) (node (node (lf 2951623176328392572936) (lf 139647641436176) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 15906218125) (lf 15906480269) (lf 1646761)) (node (node (lf 1237015) (lf 136352327729216) (lf 1237015) (lf 1237015)) (lf 103916265447603) (lf 46734814781461) (lf 16980549861)) (node (lf 8117414157133615939732) (lf 106115557138589) (lf 14967070931) (lf 3260675))) (node (node (node (lf 22541666230281) (lf 3178833) (lf 22541666230281) (lf 22541666230281)) (lf 96218610196615) (lf 118211393167559) (lf 123710025212065)) (node (node (lf 3422740499) (lf 98966515908636) (lf 3422740499) (lf 3422740499)) (lf 16040468655) (lf 14027448463) (lf 1135037413527748780)) (node (node (lf 18143619751945) (lf 138552693194836) (lf 18143619751945) (lf 18143619751945)) (lf 106115288604825) (lf 52232641372183) (lf 8389615675)) (node (lf 423355958903881742) (lf 69823350956079) (lf 68725718556749) (lf 3293455)))) (node (node (node (node (lf 2483200005) (lf 3162407) (lf 2483200005) (lf 2483200005)) (lf 53330676293661) (lf 35738154827808) (lf 121510330736797)) (node (node (lf 7379454313395251101828) (lf 3244397) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12416524425) (lf 13490512069) (lf 59380406452260)) (node (node (lf 29138736029701) (lf 139649252048936) (lf 29138736029701) (lf 29138736029701)) (lf 12953460911) (lf 14027448465) (lf 1941713)) (node (lf 7969822190145161560200) (lf 9224227824150620029082) (lf 136903762043081) (lf 68726725247036))) (node (node (node (lf 1543577607) (lf 3162419) (lf 1543577607) (lf 1543577607)) (lf 864779649611399312) (lf 46734143692805) (lf 69825364451415)) (node (node (lf 3154239495) (lf 85771570872336) (lf 3154239495) (lf 3154239495)) (lf 7315234853) (lf 7315497029) (lf 1892581)) (node (node (lf 99516339658901) (lf 1835104) (lf 99516339658901) (lf 99516339658901)) (lf 1378133375302656018) (lf 6107619411) (lf 2023635)) (node (lf 51129237020685) (lf 68723570810909) (lf 6376104027) (lf 140203773386943))) (node (node (node (lf 13356032135) (lf 3342661) (lf 13356032135) (lf 13356032135)) (lf 99517413499013) (lf 1026937276964839556) (lf 1144036915530088654)) (node (node (lf 2951695242168969035784) (lf 1245208) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 4228259887) (lf 6376005711) (lf 68726792429613)) (node (node (lf 5838675991) (lf 117661166649416) (lf 5838675991) (lf 5838675991)) (lf 134702859460773) (lf 46734747664404) (lf 16443547829)) (node (lf 4228128795) (lf 139101174472861) (lf 1810525) (lf 3350935))) (node (node (node (lf 79790579942186610048679940) (lf 3342673) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 126455515512999) (lf 118211393151111) (lf 1013431976714764448)) (node (node (lf 10403094675) (lf 116558702215196) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 16040845519) (lf 1648386740300070990)) (node (node (lf 17593863946248) (lf 126458199326806) (lf 17593863946248) (lf 17593863946248)) (lf 1116998273120764072) (lf 51682885550102) (lf 13946306041455445753914)) (node (lf 1318945) (lf 11732696719620923932718) (lf 105180088500219139439820828) (lf 3227925))))) (node (node (node (node (node (lf 155655) (lf 3244315) (lf 155655) (lf 155655)) (lf 2214797329) (lf 139650796044462) (lf 123709890977949)) (node (node (lf 92918464454791) (lf 3244381) (lf 92918464454791) (lf 92918464454791)) (lf 22542605918217) (lf 1035945575462789254) (lf 194620404039779)) (node (node (lf 7748434236364146507923) (lf 138548935098396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 26941189333009) (lf 53331750412305) (lf 17114718383)) (node (node (lf 119309428007063) (lf 126458870415456) (lf 119309428007063) (lf 119309428007063)) (lf 4094124059) (lf 9076798002144061571222) (lf 17114816699))) (node (node (node (lf 10000343173) (lf 3162411) (lf 10000343173) (lf 10000343173)) (lf 87046201075363972785569808) (lf 106115557105825) (lf 9298154428528259072156)) (node (node (lf 86321394720901) (lf 3244399) (lf 86321394720901) (lf 86321394720901)) (lf 163831125229612) (lf 745551) (lf 9003074083391570215076)) (node (node (lf 46732801187861) (lf 117659824472116) (lf 46732801187861) (lf 46732801187861)) (lf 12953460909) (lf 123709085556881) (lf 1007699)) (node (lf 120407060603027) (lf 33539064504349) (lf 123709622493337) (lf 1139548160517701820))) (node (node (node (lf 4764852231) (lf 3244349) (lf 4764852231) (lf 4764852231)) (lf 29139809902597) (lf 11953940561512800755716) (lf 8523604055)) (node (node (lf 113261375774854) (lf 109960827043856) (lf 113261375774854) (lf 113261375774854)) (lf 11879686285) (lf 14832771277) (lf 15503794345)) (node (node (lf 99516339626117) (lf 2080894) (lf 99516339626117) (lf 99516339626117)) (lf 33538661834773) (lf 14295916691) (lf 1859795)) (node (lf 103914654638235) (lf 106115557187765) (lf 8255168603) (lf 1148553160883421374))) (node (node (node (lf 40133852209159) (lf 3342663) (lf 40133852209159) (lf 40133852209159)) (lf 1026919682631049348) (lf 47833655336967) (lf 53332555735073)) (node (node (lf 7674638256168252850312) (lf 123155503644696) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7449468967) (lf 5302181903) (lf 15906676909)) (node (node (lf 118207768879251) (lf 138551887888456) (lf 118207768879251) (lf 118207768879251)) (lf 9002857884217955877012) (lf 9003002018649834406084) (lf 17114783959)) (node (lf 6375612431) (lf 7084401006900703232156) (lf 51133398294557) (lf 3326217)))) (node (node (node (node (lf 1204359) (lf 3244321) (lf 1204359) (lf 1204359)) (lf 6509830161) (lf 35738356162593) (lf 123709890928845)) (node (node (lf 110510650499205) (lf 3318163) (lf 110510650499205) (lf 110510650499205)) (lf 22542538801160) (lf 44535120453641) (lf 59930162520133)) (node (node (lf 46730922074131) (lf 105564391079976) (lf 46730922074131) (lf 46730922074131)) (lf 35737416605713) (lf 12396644407632502292552) (lf 131407143362735)) (node (node (lf 119307817394313) (lf 126459138850916) (lf 119307817394313) (lf 119307817394313)) (lf 3959840795) (lf 123709622509781) (lf 68727732019261))) (node (node (node (lf 13221601413) (lf 3309867) (lf 13221601413) (lf 13221601413)) (lf 106113677893777) (lf 869299194305052832) (lf 6510338139)) (node (node (lf 112710479126669) (lf 3252619) (lf 112710479126669) (lf 112710479126669)) (lf 12483674284) (lf 1794255) (lf 61029808136231)) (node (node (lf 83418980840616371454885892) (lf 136351522422836) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11879653521) (lf 14027399313) (lf 679987)) (node (lf 119859250946194) (lf 35738221977629) (lf 123709622395033) (lf 69826438225983))) (node (node (node (lf 9597689991) (lf 3277119) (lf 9597689991) (lf 9597689991)) (lf 55528894275589) (lf 117111478853765) (lf 123710025162959)) (node (node (lf 44533509398541) (lf 125353990062096) (lf 44533509398541) (lf 44533509398541)) (lf 15906218149) (lf 13758931085) (lf 15369576617)) (node (node (lf 6641530511650192507012) (lf 123158187999296) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 32988906012692) (lf 1744981) (lf 16980582645)) (node (lf 121508719763613) (lf 139100906021045) (lf 14967087323) (lf 3195139))) (node (node (node (lf 22541666164741) (lf 3260747) (lf 22541666164741) (lf 22541666164741)) (lf 56627600613383) (lf 12027664488512367419398) (lf 436900847076114464)) (node (node (lf 1812111379) (lf 138548666662936) (lf 1812111379) (lf 1812111379)) (lf 11879702695) (lf 14027448519) (lf 139104127590605)) (node (node (lf 1253401) (lf 125358553464916) (lf 1253401) (lf 1253401)) (lf 136902151184565) (lf 9003002017000365523092) (lf 2056315)) (node (lf 4228046863) (lf 4362592315) (lf 68725987057741) (lf 3162383)))) (node (node (node (node (lf 4630585349) (lf 3260709) (lf 4630585349) (lf 4630585349)) (lf 53328528777241) (lf 35738289143840) (lf 123709890863261)) (node (node (lf 110511187435657) (lf 3342691) (lf 110511187435657) (lf 110511187435657)) (lf 12416524453) (lf 43985364631560) (lf 59380406698052)) (node (node (lf 15944596496389) (lf 123156577386536) (lf 15944596496389) (lf 15944596496389)) (lf 106114751783081) (lf 14027448521) (lf 16040960209)) (node (node (lf 7969822190145161576596) (lf 139653412798566) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12685107355) (lf 123709622509769) (lf 68727664902204))) (node (node (node (lf 7231862348606289805445) (lf 3244337) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 123705863905425) (lf 46734412161093) (lf 69825498701903)) (node (node (lf 918828892453707908) (lf 3309947) (lf 918828892453707908) (lf 918828892453707908)) (lf 7315267629) (lf 6241787981) (lf 60480052314150)) (node (node (lf 117108525670547) (lf 1638472) (lf 117108525670547) (lf 117108525670547)) (lf 3959857203) (lf 5839167571) (lf 2007251)) (node (lf 33537319477269) (lf 68723839311901) (lf 9150593986187843141784) (lf 69826371108926))) (node (node (node (lf 13355835527) (lf 3227973) (lf 13355835527) (lf 13355835527)) (lf 99517413531813) (lf 954875284611965060) (lf 140202699579599)) (node (node (lf 2951695233922430500872) (lf 85772107743256) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 8707709976289488437388) (lf 8707854109071898083468) (lf 1117019166727536808)) (node (node (lf 1677910035) (lf 138551351017536) (lf 1677910035) (lf 1677910035)) (lf 101716973740181) (lf 51132995510293) (lf 16980549845)) (node (lf 8117414155484147122316) (lf 139101174472885) (lf 16846151899) (lf 3285391))) (node (node (node (lf 40133852274697) (lf 3211601) (lf 40133852274697) (lf 40133852274697)) (lf 127005338443943) (lf 127008023060679) (lf 123710025179297)) (node (node (lf 5570224147) (lf 1277980) (lf 5570224147) (lf 5570224147)) (lf 12819226791) (lf 14966972615) (lf 1957999)) (node (node (lf 144128933447761928) (lf 139652204838996) (lf 144128933447761928) (lf 144128933447761928)) (lf 136902151184553) (lf 51682885648454) (lf 8523833435)) (node (lf 423372451980984342) (lf 8523358271) (lf 51132995575837) (lf 3326223)))) (node (node (node (node (lf 4630683653) (lf 3211559) (lf 4630683653) (lf 4630683653)) (lf 35736342700049) (lf 106115691421881) (lf 139103053717661)) (node (node (lf 7379454317793297612932) (lf 3309933) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 6789194545579406164104) (lf 14564335817) (lf 15906676933)) (node (node (lf 46730922074117) (lf 1474612) (lf 46730922074117) (lf 46730922074117)) (lf 11879702673) (lf 123709085556937) (lf 1941681)) (node (lf 1946378259) (lf 1548349) (lf 119311441666201) (lf 139104127525053))) (node (node (node (lf 2617319431) (lf 3227955) (lf 2617319431) (lf 2617319431)) (lf 1008894837687255184) (lf 55530236715013) (lf 6376087639)) (node (node (lf 9961593105863934074886) (lf 92368640737296) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7315365933) (lf 5167947789) (lf 15504023721)) (node (node (lf 117108525703317) (lf 1867876) (lf 117108525703317) (lf 117108525703317)) (lf 12550840499) (lf 5839151123) (lf 2023603)) (node (lf 51131384569877) (lf 68723570745373) (lf 6241869907) (lf 1148555360443678942))) (node (node (node (lf 7305658333200028598407) (lf 3162439) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 125906229502117) (lf 1630279) (lf 1843297)) (node (node (lf 6493974569610265067656) (lf 105563317338136) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288719375) (lf 7449747535) (lf 1639370194458083372)) (node (node (lf 47830433718279) (lf 123158724870216) (lf 47830433718279) (lf 47830433718279)) (lf 6936804533563976614036) (lf 50583239688212) (lf 16443416757)) (node (lf 6375612443) (lf 103915996946589) (lf 53332555817045) (lf 3178761))) (node (node (node (lf 79791760533807327459983364) (lf 3162451) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 126455112851590) (lf 127007486173319) (lf 1013431976714698912)) (node (node (lf 12013707411) (lf 117658213859356) (lf 12013707411) (lf 12013707411)) (lf 16040452239) (lf 14966972559) (lf 1648378493358686254)) (node (node (lf 17593863929864) (lf 136353804124246) (lf 17593863929864) (lf 17593863929864)) (lf 1116994424494424216) (lf 122609976533143) (lf 17114833147)) (node (lf 2214830105) (lf 140200686117051) (lf 105181121531399715726917660) (lf 3277077))))) (node (node (node (node (node (lf 141838207991812) (lf 3277083) (lf 141838207991812) (lf 141838207991812)) (lf 4362346521) (lf 1581121) (lf 139103053766869)) (node (node (lf 92919001325703) (lf 3277149) (lf 92919001325703) (lf 92919001325703)) (lf 26940786663433) (lf 1646665) (lf 15504023779)) (node (node (lf 1220629) (lf 139648446742556) (lf 1220629) (lf 1220629)) (lf 35737416622097) (lf 53331750395977) (lf 16040714415)) (node (node (lf 88520954912905) (lf 136354475212896) (lf 88520954912905) (lf 88520954912905)) (lf 8254890043) (lf 9076770979996205891734) (lf 16846119099))) (node (node (node (lf 11074084997) (lf 3195179) (lf 11074084997) (lf 11074084997)) (lf 88521223381137) (lf 7121298999747529801888) (lf 1826911)) (node (node (lf 95117487743109) (lf 3285391) (lf 95117487743109) (lf 95117487743109)) (lf 1433773) (lf 181425459019852) (lf 1892455)) (node (node (lf 46732801122309) (lf 123157382692916) (lf 46732801122309) (lf 46732801122309)) (lf 11879686289) (lf 14027432081) (lf 1007667)) (node (lf 120409073885339) (lf 68723570860085) (lf 136903762026697) (lf 9335178535360133824700))) (node (node (node (lf 2617434119) (lf 3277117) (lf 2617434119) (lf 2617434119)) (lf 55528894308389) (lf 11953940565911115702276) (lf 8523604047)) (node (node (lf 1187857) (lf 116557896908816) (lf 1187857) (lf 1187857)) (lf 15906250925) (lf 15906513101) (lf 2040037)) (node (node (lf 117108525670533) (lf 109964048269376) (lf 117108525670533) (lf 117108525670533)) (lf 29140480991253) (lf 14698602707) (lf 1859763)) (node (lf 86322065875085) (lf 106115557187741) (lf 6376087579) (lf 9408965512754617893054))) (node (node (node (lf 40134925950983) (lf 3162443) (lf 40134925950983) (lf 40134925950983)) (lf 1368103) (lf 56629748359175) (lf 53332622934096)) (node (node (lf 7674638256168252833928) (lf 125354526933016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449600047) (lf 7449862223) (lf 16980484301)) (node (node (lf 118207768879239) (lf 139651399532616) (lf 118207768879239) (lf 118207768879239)) (lf 9002857885867424645268) (lf 8117540287063797563540) (lf 16577781975)) (node (lf 6375858209) (lf 9298023808194401697964) (lf 53332555767885) (lf 3244301)))) (node (node (node (node (lf 9798992004) (lf 3326241) (lf 9798992004) (lf 9798992004)) (lf 6510092321) (lf 35738221944865) (lf 139103322218709)) (node (node (lf 92919001325701) (lf 3162467) (lf 92919001325701) (lf 92919001325701)) (lf 26391030841352) (lf 44535120437257) (lf 59930162520101)) (node (node (lf 29139004465171) (lf 109962437656616) (lf 29139004465171) (lf 29139004465171)) (lf 35737416572945) (lf 12396576851988690042896) (lf 140203773255855)) (node (node (lf 119309428072601) (lf 138553766936676) (lf 119309428072601) (lf 119309428072601)) (lf 8254873627) (lf 119311441764553) (lf 68727731888189))) (node (node (node (lf 11074183301) (lf 3326251) (lf 11074183301) (lf 11074183301)) (lf 123705863938193) (lf 869299194036617376) (lf 53332690001999)) (node (node (lf 112711552966797) (lf 3187075) (lf 112711552966797) (lf 112711552966797)) (lf 1417261) (lf 14631420108) (lf 60480052543558)) (node (node (lf 86321931657363) (lf 138550545711156) (lf 86321931657363) (lf 86321931657363)) (lf 12953460881) (lf 15101206673) (lf 67076786634802)) (node (lf 1286173) (lf 68723839311925) (lf 136904298930329) (lf 69827176546398))) (node (node (node (lf 10134560903) (lf 3350935) (lf 10134560903) (lf 10134560903)) (lf 10773132750418941878276) (lf 125908377247941) (lf 140202833862871)) (node (node (lf 26940249612297) (lf 126453501706256) (lf 26940249612297) (lf 26940249612297)) (lf 12684992653) (lf 15906611405) (lf 2040009)) (node (node (lf 7822122132367603810436) (lf 125357211287616) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 29140413874196) (lf 51132995625029) (lf 16712114389)) (node (lf 103914386137229) (lf 139100906021021) (lf 16846135515) (lf 3227907))) (node (node (node (lf 40133852209157) (lf 3293515) (lf 40133852209157) (lf 40133852209157)) (lf 1324083581899038726) (lf 12027736546106405347334) (lf 53332622835744)) (node (node (lf 3422724115) (lf 139648178307096) (lf 3422724115) (lf 3422724115)) (lf 12819243183) (lf 14966989007) (lf 139104127590573)) (node (node (lf 18143619768341) (lf 126458065109076) (lf 18143619768341) (lf 18143619768341)) (lf 101716973658265) (lf 9003002018649834291348) (lf 8523849851)) (node (lf 6375858199) (lf 69823350956091) (lf 53332555702301) (lf 3244303)))) (node (node (node (node (lf 1409392645) (lf 3309861) (lf 1409392645) (lf 1409392645)) (lf 35736342732817) (lf 292768064666468384) (lf 139103322218653)) (node (node (lf 110512261243017) (lf 3178861) (lf 110512261243017) (lf 110512261243017)) (lf 11342749833) (lf 43985364615176) (lf 59380406698020)) (node (node (lf 29139004497941) (lf 125355600674856) (lf 29139004497941) (lf 29139004497941)) (lf 11879702697) (lf 15101206735) (lf 16040960177)) (node (node (lf 7969822186296669536392) (lf 139654620758136) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12819325083) (lf 136904298930391) (lf 68727664771132))) (node (node (node (lf 1105927) (lf 3260721) (lf 1105927) (lf 1105927)) (lf 123708011454617) (lf 55530505183301) (lf 6510338127)) (node (node (lf 3154255887) (lf 3342715) (lf 3154255887) (lf 3154255887)) (lf 4094009381) (lf 7315529805) (lf 16040911047)) (node (node (lf 117110136283283) (lf 1736788) (lf 117110136283283) (lf 117110136283283)) (lf 3557187603) (lf 6107603027) (lf 2007219)) (node (lf 51129505521685) (lf 33538661785629) (lf 9150593986187708924056) (lf 572024230268092478))) (node (node (node (lf 11208417415) (lf 3260741) (lf 11208417415) (lf 11208417415)) (lf 99517145063557) (lf 1026932878649892996) (lf 1008928926708973774)) (node (node (lf 2951695242168969052172) (lf 92369177608216) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 1433647) (lf 1695823) (lf 1941613)) (node (node (lf 47830433718291) (lf 139650862661696) (lf 47830433718291) (lf 47830433718291)) (lf 103916265447573) (lf 50583239802948) (lf 16980549813)) (node (lf 8117414157133615890572) (lf 106115557073053) (lf 14967070875) (lf 3293443))) (node (node (node (lf 40134926016521) (lf 3244369) (lf 40134926016521) (lf 40134926016521)) (lf 127005338427527) (lf 118210990497927) (lf 1013431976714764496)) (node (node (lf 3025491222364862709779) (lf 105563585773596) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 16040452263) (lf 16040714439) (lf 69826438291535)) (node (node (lf 17593863946260) (lf 123159664394326) (lf 17593863946260) (lf 17593863946260)) (lf 136902151184537) (lf 51682885648406) (lf 8523833403)) (node (lf 423372451980984334) (lf 8523341883) (lf 68725718556701) (lf 3178773)))) (node (node (node (node (lf 4630814725) (lf 3227943) (lf 4630814725) (lf 4630814725)) (lf 53328528744465) (lf 106115691421873) (lf 139103053652125)) (node (node (lf 24740957921293) (lf 3342701) (lf 24740957921293) (lf 24740957921293)) (lf 385069) (lf 7969930299079227113608) (lf 15906676901)) (node (node (lf 46732801155093) (lf 105565196386356) (lf 46732801155093) (lf 46732801155093)) (lf 106114751766697) (lf 14027432137) (lf 1712305)) (node (lf 3959660571) (lf 35738222026805) (lf 136903762043033) (lf 1139548161054703836))) (node (node (node (lf 4764803079) (lf 3309875) (lf 4764803079) (lf 4764803079)) (lf 1351717) (lf 55531042086981) (lf 8523604059)) (node (node (lf 113809185431687) (lf 98965710602256) (lf 113809185431687) (lf 113809185431687)) (lf 3984766962290204639244) (lf 7315628109) (lf 2040039)) (node (node (lf 99516071190661) (lf 1884262) (lf 99516071190661) (lf 99516071190661)) (lf 12148170899) (lf 12470404365078758055954) (lf 2056419)) (node (lf 2213753419977885646860) (lf 95507501207548606221221916) (lf 8255152219) (lf 1148555360443678910))) (node (node (node (lf 1122313) (lf 3211591) (lf 1122313) (lf 1122313)) (lf 810742502202318980) (lf 47834058006599) (lf 53332690051153)) (node (node (lf 7674566190327676371080) (lf 109961363914776) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7449485359) (lf 5436465167) (lf 1639378441399271468)) (node (node (lf 5838659603) (lf 125357748158536) (lf 5838659603) (lf 5838659603)) (lf 9002857885867424759972) (lf 121510599237829) (lf 17114800375)) (node (lf 2214780943) (lf 139100905971885) (lf 68725987057755) (lf 3211529))) (node (node (node (lf 79791760605864921497911300) (lf 3277139) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 126455515504774) (lf 127008023044231) (lf 1013431976446263456)) (node (node (lf 14161191059) (lf 123155772080156) (lf 14161191059) (lf 14161191059)) (lf 8781505959783715618958) (lf 8781650092566125265038) (lf 1648386740299874350)) (node (node (lf 88520954929301) (lf 138552827412566) (lf 88520954929301) (lf 88520954929301)) (lf 1116998273120665752) (lf 135804653068439) (lf 16980599003)) (node (lf 2214830097) (lf 140200686117039) (lf 105181121517887267174711324) (lf 3293461))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15d24cdc4630ae9 0xd9a4cec4690c5e 0x1eca1aec35d0e6e 0x14d42bb499f8ede) (w 0x1e4c39285569343 0xff41ff82ac9347 0x269e39287b2934b 0x1e924d4c4cd0161)) (q (w 0x15ea3d2c7a90e66 0x47c1a647a98c66 0x26b61b583609357 0x19542c049af87a6) (w 0x13240ea49b18eca 0x2fc07049b3899a 0x1ef24dac4af016a 0x115a4dbc73b0e82))) (q (q (w 0x15942b486e10062 0x150c3aa877f0f3e 0x70c07d81a89373 0x75c1ca81ac8387) (w 0x1cb42bb49bb83a2 0x26fe09a800e937b 0x159e2b787350acd 0x1d543cf87410ad1)) (q (w 0x27063be879e8adf 0x14d42ac49c38eaa 0x271e3b28584938b 0x2726098813f001d) (w 0x16224e5c76f0f2d 0x11cc2c1c5830e76 0x11342b545898c9a 0xd324e7c14b139b)))) (q (q (q (w 0x56c3d449d1822e 0x9fe17a827e8f53 0x24a24e0c74d1381 0x1e7a4e9c92f0dc2) (w 0xdac48649d58e72 0x1a0c35749d786de 0x16ac2d8895893b3 0x258c2d489708b63)) (q (w 0x169c47045b18b62 0x16c62d888eb11be 0x15a24b1c77d0f45 0x1b844e149db8286) (w 0x25544ab894f13bb 0x277448b49df9292 0x2446488891b1232 0x19da4eec8b110d1))) (q (q (w 0x1d5c4b149e18a52 0x25aa4f2c3d513c7 0x25624f3c95d0b52 0x279e4f385ad0b4a) (w 0x1a624f4c47700b9 0xdcc48549eb8e52 0x236c4f7c93313db 0x27ce3a6876a93e3)) (q (w 0x15d44fac7250f5d 0x27e6224856493ef 0x27ee4a385ad1299 0x27f64b385ad1315) (w 0x276a4ffc77d0f41 0x16a449b49db8eba 0x1f543f84a01926a 0x23cc0a188fa8fab))))) (q (q (q (q (w 0x280e39e83608fe3 0x23c2502c31f0559 0x159a503c8f706e6 0xcac2184a098892) (w 0x283629486809417 0x283e47c85ad11fd 0x28464ac81431241 0x284e48e8143126d)) (q (w 0x24b6496814312e1 0x1e9250ac7230d31 0x1d0c3d04a178dc2 0xdcc4844a198e6e) (w 0x25d24ebc9d7123e 0x21ba50dc9310286 0xa94253882d111a 0x287e3b0876a943b))) (q (q (w 0x288609b833f06c1 0x27da511c137001d 0x10a2274c4e509d2 0x11dc00749f78656) (w 0x1d5c1ea87a2944b 0xa943ed882e944f 0x28a62a08568905f 0x1e8a515c72b0d31)) (q (w 0xab2516c3e10eae 0x22b44014a2f8f02 0x4ec09e89229007 0x1d542b447f18fe2) (w 0x186c25749238c3a 0xdbc4854a318c12 0xb041564a33923a 0x28de39a87a2946b)))) (q (q (q (w 0x187c51cc6e70f49 0x186c09a85669477 0x1df45164a3d8892 0x247a520c61d147f) (w 0x2532521c927046e 0x1e92522c22b0452 0x1dd43d94a478dae 0x292e3bf85d89493)) (q (w 0x12ba526c6130ced 0x1cb42ad4a4f8c16 0x20b641682a494a3 0x28b2529c75f0ed5) (w 0x13242574a558c2e 0x152c0d285d894af 0x29664d38576834b 0x59c52dc165001d))) (q (q (w 0x8a409d819a94bb 0x8a41ed843094bf 0x288e0a58a2294c3 0x1d2a531c5f10f2d) (w 0x186c50445cf8b9e 0x299e099800e94cb 0x2540c94a698282 0x29b62ed879694d7)) (q (w 0x236c537c3711239 0x29ce09c819a94e3 0xd323c3c7870e95 0x3e40074a758e5a) (w 0x29e6107866a94ef 0x277625389dd1145 0xfd420c4a7b8dfa 0x1ef253fc20f14fb)))))) (q (q (q (q (q (w 0x1dc45c4a818efa 0x2a1645687ce9507 0xab2543c0071052 0x21aa544c3cd07be) (w 0x2a162538007150a 0x1a5a545c8ad10d5 0x18c42ba4a8d8e46 0xf3c1f182ac951f)) (q (w 0xf8e30f8a4e879f 0x1f62527c2470d31 0xcfc08247d98fb6 0x2a4639486948fb7) (w 0x1db43d94a938aae 0xa2a54bc3eb152b 0x1dfc3a54a99848e 0x17ac09285589537))) (q (q (w 0x2a7e37384ae953b 0x251a550c7511239 0x1572551c94f0872 0x24f449a8aa58872) (w 0x2aa61ce842c954f 0x106a555c7850559 0x56c0bd4aad875e 0x5ea558c209155f)) (q (w 0x10e42ab4ab382a6 0x2ade08c88f2956b 0x1e4a55cc76f0f25 0xebc3cb4abb8dae) (w 0x1f443e78006957b 0x1f4639685588f9f 0xbb617a82ed0851 0x2afe480843911f1)))) (q (q (q (w 0x19aa560c7d1069d 0x10e42494ac38c72 0x2b1e1ce8796958b 0x1e1a564c07302f5) (w 0x1e424947878a8e 0x248421c89289597 0x2b3e41788aa959b 0x24d2568c15302ed)) (q (w 0x1e4a569c93d0872 0x47c48e4ad58976 0x110421d895e95af 0x2a1e54382a495b3) (w 0xebc08f87270699 0x20a41524abd957a 0x156439287929053 0x2b76391869495b7))) (q (q (w 0xab2435c86b094d 0xf2c1564adf878a 0x1c943cb43cb87ba 0x1002571c55715c3) (w 0x29441a74ae58552 0xb26164836095cf 0x2ada574c11f069d 0x4642ae4ab7823e)) (q (w 0x88410a88f695d7 0x2bbe39387b295db 0x1a578c5e70aad 0x5da3e4c7cb0f92) (w 0x17ac33547cb82b6 0x2bd63be87be95e7 0x1f2a57bc5eb11e9 0xfbc5674af983f6))))) (q (q (q (q (w 0x1ebc3d982e70dfa 0x2bf6037817c95f7 0x5ea57fc545001d 0x46c0be4b0180f2) (w 0x2c16123828c9607 0xd34583c7270f2d 0x2c2e31389c69613 0x2c12586c32701c5)) (q (w 0x18c448d4b0580f2 0x22c06f49139226 0x2c4630e8568961f 0x19aa589c1250699) (w 0x2b3c37e4b158406 0x2c5e26e82e7159f 0x29e258cc5410b09 0x2945874b1b8c66))) (q (q (w 0xf9e1ca83e6961f 0x106a58ec0970335 0xeec47b4b1f861e 0x2b7e1e88ade9643) (w 0x2c8e2ed81fb0cf9 0x159a592c64f1275 0x15042b54b278866 0xed4109841a9653)) (q (w 0x19141fa87b29657 0x2cbe3958696965b 0x17dc4e24b31869e 0x118c322857a9667) (w 0x15e439486ae966b 0x10ac18c8ade966f 0x46447a4b39885e 0x1e8434f835e9677)))) (q (q (q (w 0x1d443b587390e7a 0x10c419189a4967b 0x165c50f4b3f8856 0x1d0c160835e943f) (w 0x10ba5a0c2c70f42 0x17dc2ac4b438636 0x67c0d08a1c968b 0x1d3c2d1876a968f)) (q (w 0x2d2e05581d69693 0x16025a6c751143d 0x19242c04b4f8c9a 0xb041ae4b518a8e) (w 0x1cc4624b538862 0xf5c1564b5580f2 0xc9421843c7878e 0x214e458885296af))) (q (q (w 0x9841af4b5990ea 0x10c25adc2a9067a 0x1b3c49a4b5d8462 0x1bdc37c8a1c96bf) (w 0x2d8e39486b296c3 0x1a025abc3d116ad 0x2d9e3098b658a3a 0x1e825b4c6db0f31)) (q (w 0x1b1c49e4b6b8dae 0x2dbe28b867e96db 0x19fa5b4c3bd16d1 0x19ea5b8c5170c9a) (w 0x1ae25b9c6490c0a 0x1d0c1b04b7588ba 0x176c08387a316ef 0x1a6a5bcc5570ab6))))))) (q (q (q (q (q (q (w 0xd8411f874316d6 0x118c2bd4b6b86ce 0x2df62fb89ca96f7 0x1a6258cc58d1631) (w 0x9c1ae4b7f8866 0x1b843d04b81804a 0x2e16322899e9707 0x28d25c3c4630af1)) (q (w 0xd9c19e8a3585de 0x15aa1b3c43106c2 0x26945a14b898286 0x2e2e38087bc9687) (w 0x2e363ae85411711 0x1a5c7c4c70d01 0x19242c147d98fb2 0x10bc17d87209723))) (q (q (w 0x1dc24b4b938636 0x26945c28944972b 0x17dc3cb4b9787d6 0x2e6e34186b09733) (w 0x271a164c2c906c5 0x240b549c78c9e 0x14bc0734b9d8016 0x2e8601581d6973f)) (q (w 0x118c5d1c6830d65 0x2e9e3b78b2c974b 0x9825d4caab0f7d 0x2eae1b1856b0896) (w 0x53e0068009029d 0xab25d6c60f0ad1 0x2d125d7c3d90792 0xa42b54bb1824a)))) (q (q (q (w 0x1cc40a0819b1767 0x1dbc3d84bb58e76 0x250c1da88f4976f 0x1f043828aaa9773) (w 0xed447c4bbb8f8a 0x2a2c42a4bbd92ca 0x1a92545c445094e 0x2f063cf8bbf8e7e)) (q (w 0xd9e1ea83670855 0x1f0e3e187390f89 0x1f164b28439131d 0x9825e1c33f02d5) (w 0x26a25e2c02b0596 0x16542c449a9805a 0x2e362c98b8c8b13 0x297a4d7c13b135d))) (q (q (w 0x89c5874a5f86d6 0x2e263ae8b88961f 0x2f025e3c15b1669 0xf7c5a04bc18ea6) (w 0x13a632084e89683 0x2de25e4c5f11629 0x1d5c5b54b798eae 0x1f5e3eb800696d7)) (q (w 0x1a3e6c7cd000d 0x209415240078fa6 0x209641382a48fa7 0xcea152c82b0549) (w 0x20fc19d4827907a 0xcee41d833a9057 0x129a41dc867094d 0x21b4253483d90d2))))) (q (q (q (q (w 0x219e43784a6907f 0x14fa253c871094d 0x21f429f486990fe 0x21b644886848a7f) (w 0x1a12437c8950d09 0x223c34248719126 0x21f6459877a8d0b 0x1dea43fc8b70ef5)) (q (w 0x22bc3f6477b916a 0x206e457881a8fdb 0x228242ec8af10b9 0x22bc3e9488f915e) (w 0xcee457833a8fa7 0x14fa41dc8af1075 0x22bc342453f915e 0x1fe645887f88d0b))) (q (q (w 0x220a421c8b11085 0x22c444c48839162 0x1f3645887cc9123 0x20f2412c8b11049) (w 0x22b43f0483d9162 0x1fee45687fa8fc3 0x207a409c8ad1025 0x22b442a481f915a)) (q (w 0x2186456886090ab 0x21b2413c8ad104d 0x229c40a486d915a 0x215e4538856902b) (w 0x20da3f4c8a70fd1 0x229c0034837914e 0xa9645382a4800f 0x1f8a41fc8a7107d)))) (q (q (q (w 0x22343f947e3911a 0x1ffe44687fe8fe7 0x2162404c88d1011 0x22344314859911a) (w 0x21e6446887890c7 0x1f5a444c88d1111 0x223443347d7911a 0x1fd642787f490cf)) (q (w 0x202a40cc84f1031 0x213c411480b909e 0x1f9642787e49047 0x2122400c84f1001) (w 0x213c3f54849909e 0x203e427880e8fd7 0x2d0241cc84f1071 0x12ac4dc484f8eae))) (q (q (w 0x224e00489b4911b 0x12ba44ac2471661 0x1a6a44cc9b70e06 0x28ac1a548a1848e) (w 0x194425748a7848e 0x150c3738899115b 0x1d5430785690ade 0x22be226800e9133)) (q (w 0x22c61d683af1209 0x22ce19b8335150d 0x22d61a8834d048a 0xd8c164802704c1) (w 0x26d632588ac916f 0xd824dcc2d10f45 0x1d0c3c282c907d2 0x96419f836287d3)))))) (q (q (q (q (q (w 0x2d061fa84149663 0x3a5e5c3ad0835 0xeb45a04bcd8282 0xad425d8a1c979f) (w 0x24aa5e8c6970d32 0x10025e9c92108c6 0x1df454087c105f6 0x2f5e23287ce97ab)) (q (w 0x2f662bb857b0a7a 0x2f6e321863d10cd 0x2f764c8843912cd 0xd8a5efc3f51289) (w 0x1ccc1f44be184ae 0x2f8e28b867687d3 0x2bfc4ed4be58ca2 0x2fa61ff842e97cf))) (q (q (w 0xd7a5f5c4330ad9 0x2d6c19e8bed805e 0x213c17782ad16b7 0x213e1b384310856) (w 0x2fbe1ae8bc503ad 0x2fc634b87230f25 0x2fce29c85371509 0x5f25fac5eb15d5)) (q (w 0x8fc34c4bf78232 0x155c083872906ba 0x18c5f94bf98aba 0x2ff6313858a97f7) (w 0x28ba5ffca510699 0xb1e3d287a3058e 0x1d843a785910ed5 0x9ac1368a86945f)))) (q (q (q (w 0x300e3be87c09803 0x213e1ea8757109d 0xd8401782cd04c1 0x1e943d1874306be) (w 0xcf45ad8360980b 0xc8c18c82ac96b7 0x301e1f584268633 0x161a524c62b1491)) (q (w 0x4540be4c098e82 0x3036316866a9817 0x303e37a86270f79 0x5f42ac806d17f5) (w 0x23d25fdc5eb0232 0x2b42608c8c1045a 0x17742ab4ad183f6 0x3056315866a9827))) (q (q (w 0x9c41454c178bba 0x306e3b28c029833 0x303260ec5db148d 0x5540bb4c1f8bba) (w 0x12ba611c10d1843 0x1a343974c258ca6 0x41c11f8364984f 0x30ae3c087a29853)) (q (w 0xf0c616c2a5108d 0x30c600387fc985f 0x98260ac5e11829 0x133405a42c18582) (w 0x1a5c12484429867 0xcc22b4c358d2a 0x5242b44c378996 0x30ee23989b09873))))) (q (q (q (q (w 0x1f5a61ec61913f1 0x10e424b4c3f8212 0x39a621c0791883 0x1eca046c0a5011a) (w 0x11040104c4587ee 0x86124806d023a 0x311e031815902f5 0x312647c84751205)) (q (w 0x1df4344833f0e95 0x11d423b899502d2 0x1d5c2c785810b0a 0x21041df4c4b8a82) (w 0x313e3418270989b 0x3146266802d08ad 0x1d740a481d70ada 0x31562c7856898a7))) (q (q (w 0xa4434d806d0885 0x31663b9879698af 0x1d744e74c5b8752 0xb6c16f87b0939f) (w 0xb6c16f87b498bb 0xa3402387c898bf 0x474086869302f6 0x143c2ac855700e6)) (q (w 0x227441d88790a6e 0x12dc26d86df112e 0x824630c6710cd6 0x1c82631c487056a) (w 0x307c41d4c658dea 0x2a12633c50f10e6 0x31ae60f8c6982b2 0x27fc37489a51835)))) (q (q (q (w 0x31ae0868c6a98db 0x319c039817d02f6 0x31be26d8441087e 0xd72638c83d10e9) (w 0x11c1464c7386fe 0x31ba63ac06302f6 0x19ac6318a93090e 0x1b7a631c2090ce2)) (q (w 0x12dc63bc83b112e 0x10e46374c79856a 0x31be33586711526 0x14dc60b8bdd0aad) (w 0x136c36b8c7913fe 0xf5463786710cd6 0x14dc55a4c6f8eae 0x136c15a8c7918c2))) (q (q (w 0x319a630c6710cd6 0x10fc6378aa3061e 0x10e4338866b09b6 0x2a4c3e28c611526) (w 0x3186631820918c2 0x31da631c06d0519 0x1bf43d74c67856a 0x2f44391868318df)) (q (w 0x228c18982a10562 0x20c25e8c83d1066 0x1a6a63dc3130fa6 0x31c42874c7d803a) (w 0x1d9c23a858098ff 0x320615a86de88eb 0x121c26d862d18fd 0x1cf462589369907)))))))) (q (q (q (q (q (q (q (w 0xa240be810706ca 0x1a5434d8683047e 0x18e464184b3096e 0xf543ab862702da) (w 0x321623984ae9897 0x30f42b485830c0e 0x1d5c49b85410b1e 0x110c3ec885a990f)) (q (w 0x321a645c01d1913 0x5f40bd810702a6 0x19ac3138c4b00e6 0x163c2c24c4b8ce2) (w 0x1c045404c878a82 0x1a0c49f89450ece 0x320c25984b70d2a 0x740be4c838c4e))) (q (q (w 0x54c3b28c86991b 0xc3c0bd894912ae 0x312c31c8c8300e6 0x19ac313867118c2) (w 0x31b44a24c4b8412 0xf543ab862718c3 0x251a636c66b0c72 0x18b463b4c838a16)) (q (w 0x10f45424c8f856a 0xe74639823f0d36 0x5b40f78159082a 0x3ac64789330c5a) (w 0x141c0be817b020e 0x136c140893500f2 0x19c43358c4b18da 0x1bf43d84c4b8412)))) (q (q (q (w 0x312e625894298db 0x1b6c647c2b30f35 0x1b6421f8a929923 0x10e41df8ae29927) (w 0x21cc189850f0546 0x307c41d88311082 0x19c426d8c9117f6 0xe8c62c4bfb9926)) (q (w 0x136c60f8a1c992b 0x2fec1818c950ce2 0x31aa5fdcc931922 0x3340be817b0042) (w 0x136c6498bfb00e6 0x18b441e40218ce2 0x20cc3b987930db2 0x136c648831318f6))) (q (q (w 0x9243e740cd8ce2 0x5ec146815502b2 0x21ac439850f00f2 0x19c426d862d1076) (w 0x12cc56e879297f7 0xb645fd4c6b8db2 0x8243388c6b019a 0x2fee3168a1c819b)) (q (w 0x32543388c6b09b6 0x2d665ac850e992f 0x32440668303192d 0x1a3c39740cd8412) (w 0x30c6618812c9923 0x9241468c4f0d31 0x322c4338c691042 0x5ec075862d02b2))))) (q (q (q (q (w 0x1cc285830502fa 0x136c0108c6b019a 0x312c1a082090ce2 0x33611f8c728043) (w 0x84625c2090cd5 0x313e02486b28043 0x325e16f82d91735 0x3266036811d02f9)) (q (w 0x2fca64dc6830d2d 0x32762ac855d087e 0x138464fc4e70d5d 0x32360368c8c9943) (w 0x5f40bd80eb0fb1 0x2412651c2890492 0x313a652c3d507a6 0x12cc2214c4f808e))) (q (q (w 0x32a625b8c80994f 0x226c42d8ca70d36 0x1a52655c7cf0fb2 0x68c0fb4cad8d06) (w 0x31f61248c7c995f 0x227c3e48ca318c5 0x140c4354c63912e 0x32ce0aa87cc9963)) (q (w 0x2f2651cc471945 0xa841fd81f909be 0x212c3f788350626 0xc4c15083fa83f3) (w 0x1fb43ea8831109a 0x7d40f984df017a 0x1b40fc87cf01da 0x7d6623817b02ee)))) (q (q (q (w 0x17342678655095d 0xf544b189ff18c2 0x250c49989450eae 0x12e425f869a83f3) (w 0x43408485fe8fab 0x20fc3e788870fdb 0x3c429f4c6190d6 0x31522a8c5510b7a)) (q (w 0x155434a45bd8a82 0x17846084c35986a 0xfac26e842d17a2 0x1e8c3b687b30f5e) (w 0x250c499875707aa 0x12d462f85db0602 0x1d0c3d14bd18cde 0x1d5c1ea8c5586ca))) (q (q (w 0x5f408389431266 0x15546554cb580e6 0x1f4a655cc7d0d36 0x31e444b8a4907ee) (w 0x8fc63a8cab1952 0x142c18585db196a 0x5ec0be80eb0a0a 0x317c3378bd100e6)) (q (w 0x2f4610480210c72 0x31b2654c4bf18cd 0x287441e83ef1146 0x1f5434b8c9b0e46) (w 0x32ae417889e98db 0x17840964cb59902 0x1c8c3d74cb78bba 0x140c26e8c351973)))))) (q (q (q (q (q (w 0x1ff442d8cb7143a 0xfbc65a82a5105e 0x3ac639839d082a 0x9240bd817d020e) (w 0xd040b6823f0512 0xc2418184070502 0x30d6110866f096a 0x32d465483ef1491)) (q (w 0x326c3918afa9977 0x1a5a65dccbb0d2e 0x1ebc1f78723196a 0x12d465d84dd0f6a) (w 0x8431c866f186a 0x2f4418483030442 0xfbc3bb87b297a3 0x32ee0ac8c30986b))) (q (q (w 0x32f607585e70bde 0x16ec6548c7d18d1 0x15546454cbf81d6 0x318461087d89983) (w 0x1a52661c5bb094e 0x1d5c62a4cc5897e 0x331e38087c298ab 0x17fa664c75d12e5)) (q (w 0x110c0848855110a 0x16f2665c5551982 0x2f440fc45bd8eba 0x5ec65f817c97a3) (w 0x33363418c4e997f 0xa240108637197d 0x20f265fcbd10442 0x143c43a87f9196e)))) (q (q (q (w 0x333e2a0856c8ff3 0x1c3fe8cb7094d 0x9241a08c471946 0xa240bd817d01d6) (w 0xe140fb4ca38442 0x1f3c41483ed082a 0x328c26f8cb7988e 0xc0c0108cbf0cde)) (q (w 0x5f407582490612 0x2f44110828902f6 0x9240bd817d197a 0x88401083410512) (w 0x1f546614ca397a2 0x110c640869a997b 0x43443a88531122 0x32f433787f90a1e))) (q (q (w 0x1e40bb87d518ea 0x1fb23fcc17b00da 0x320444e8c631112 0x1fe42528ccb0d36) (w 0x5dc03c806d050e 0xa1e3ea8c7502f6 0x1a6c65385dd1079 0x21d442988911902)) (q (w 0x9c23f6c7d50a1e 0x227c40e8c811936 0x5f407587d90f9a 0x1fb433747f9851a) (w 0xe840df47ed997a 0x318e1ce841490a7 0x137c65ec155196d 0x1e43f686370cde))))) (q (q (q (q (w 0x1f5463a83090ff2 0x8841878303050e 0x206c13842878682 0x320434187ed912e) (w 0x3234146869b0d32 0x31d43ea828700da 0xc0c11080211946 0x3d40bc428797a2)) (q (w 0x1a3c397853f0aa2 0x31ec1c483810f2a 0x1984189899f1062 0x31742ef85e9043e) (w 0x31ba2a8c2b10ede 0xc4c069865f0a0a 0x223c3f488370146 0x10466687f70ffa))) (q (q (w 0x5f40758c31025a 0xa24124855102f6 0x17c42f685e90562 0x12522a8c76f18ba) (w 0xfdc4cf468f80f2 0x207441e88250c6a 0x1a6415a868304e2 0x3ac6188c8d18fa)) (q (w 0x3174146817b02fa 0x1a6a3fccc750ede 0x214418984430db6 0x13743d7488f9062) (w 0x1e525e8c6350cde 0x1fe2637c6db0566 0x20ec418831300e6 0xd042a8820917a2)))) (q (q (q (w 0x17c42ef85ed0bd2 0x15463b78c6f18ba 0x4b43fcc83b0fed 0x9240bd817d01d6) (w 0xfbc20a4ca38512 0x31b450e8791197f 0x15441108bd11946 0x177c2f685e90682)) (q (w 0x1dbc6378c5d0be2 0x34c282883a8aa3 0x32463c58c9098db 0x3244651cadd0f29) (w 0x140c24a4cc38886 0x20ec19d83bf1986 0x28c63683130546 0x215c3f48837108a))) (q (q (w 0x1fec02480410a7e 0x4b461887f70ffa 0x8240bd817d01d6 0x17c42ef85ed0682) (w 0x92414482b10bd2 0x5f40758cba8083 0x924020822102f6 0x17a42f883410512)) (q (w 0x4b60758c308083 0x32dc29fc4df0cdd 0x8843ec84a70c6e 0x20de019800e8fd3) (w 0x1fa2636c6830e5d 0x31d42ef85ed02aa 0xfb441247e98442 0x1e441388415103a))))))) (q (q (q (q (q (q (w 0xa3434c869b0d06 0x5f265bc06d191a 0x32dc3f44cbb80f2 0x24d23f4c22118ea) (w 0x10522dec9370b7a 0x7ca65bc3a307da 0x287431b866f09be 0x30c40768cc3996e)) (q (w 0x1fa40bd817700da 0x17c42ef85ed0682 0xc241108c750bd2 0x8414380410606) (w 0xb6c16e8cae8fd3 0x129c44786370546 0x1c3ec87c9100e 0x4b40be807902aa))) (q (q (w 0x207c41a48078682 0x1a0c15a82710626 0xa3434c869b05b2 0x201e403806d191a) (w 0x20f428280b901a5 0x1a643418271103a 0x3ac6188017191a 0x1cc182828d02fa)) (q (w 0x19ba00bc341100e 0x223c41d863703ea 0x5ec039806d00f2 0xb6c16e81f08173) (w 0x30c407680b903eb 0x5c0bd817700da 0x5e1a0820918ea 0x31ba05cc50b092d)))) (q (q (q (w 0x5a403c6db151a 0x17c42a880410fd2 0xa1c2f485ed0bbe 0x98200bc93d0042) (w 0x30a40be40218dd2 0xa32020c06318ea 0x3d42ac42878036 0xad46474551821a)) (q (w 0x315c1248cbc8fd3 0x7bc337850309be 0xe0450e87d310a2 0x10641f8841b0832) (w 0x3b41f88cc289bf 0x5dc03680631862 0x10641a084df02f6 0x17c43c8841b0766))) (q (q (w 0x137e20d85ed0bbe 0x315c138882310b5 0x9240368290911f 0xf0c0848c209853) (w 0x1f4c41688410fae 0x326c03c888e9843 0xaf414582910faa 0xe046238c210486)) (q (w 0x223e614841b0832 0x223c610c3f10831 0x207226fc34109be 0x5dc63a82711966) (w 0xa2c34d8c9b0aaa 0xe046178243057a 0xd042f585e91852 0x137c20d841907e2))))) (q (q (q (q (w 0x11c09644df802e 0x223e147817b02fa 0x23d449b81490b79 0x315e31c899e985f) (w 0x30a44478079185d 0x31be2ed83410be2 0x223a63ac7571991 0x30bc03c83411852)) (q (w 0x1dfc4494c2f8bb6 0x1e943d1800f0dd2 0xf540a58137187a 0xcbc29685410b1e) (w 0x24dc4a189350b7a 0x16f663a89331182 0x16f2646c10702ed 0x16f602f807900e6))) (q (q (w 0x5f46148bd118c1 0x1e8c3a1876d0082 0x24cc4a181f907aa 0x6bc2f085ef0b7a) (w 0x31bc63a85db185e 0x16f611f82908083 0x102617c6390f65 0x332020c4df002e)) (q (w 0x3360be8291020e 0x39421682f90559 0x14b419787810dd2 0x23046088a2d0f4a) (w 0x32944a188f5126a 0x14b602f807900e6 0x16f46528c551285 0x176c296817d020e)))) (q (q (q (w 0x17a426f80171266 0x6b2020c0410bd6 0x9840eac1d50016 0x82402044df978a) (w 0xa040b680cc8083 0x171c05081c0819b 0x1f3c3ec84a70fce 0x90c28385030a16)) (q (w 0x19c4335804701d6 0x5f46148291051e 0x1a6a050c07902f6 0x18e44ba452d847e) (w 0x4343e788768b7b 0x18c0398c9d0a1e 0x1e5c3b88c688b8f 0x5f40bd839d01d6))) (q (q (w 0x326464985c7019a 0x12dc5494c6f89b6 0xf844aa4a938966 0x3341ce841b11ee) (w 0x143a63acc990b8e 0x18c03987cf10ee 0x4642ac817d0a72 0x136c6378a9318ea)) (q (w 0x21de64c86710cd6 0x155c2e286930f25 0x11c3e78bf310d6 0x5ec148828f0aa2) (w 0x154626d8c990b8e 0xa3c2ab804717e5 0x125c549850302f6 0x1e421c817d023a)))))) (q (q (q (q (q (w 0x31be19788c08b8f 0x2d6263ac8a50df9 0x9c25accca70966 0x20a43418c8f903e) (w 0x1064145869905c2 0x31cc11f869b057a 0x5dc039810716b2 0xfb41ce81ef019a)) (q (w 0xa040b6841b0832 0x24cc62384db1852 0x1043358671002e 0x223c1ce80a096b3) (w 0xd045ac8079019a 0x28600b8c290082 0x31a2066c07318fd 0x3340bd888f82aa))) (q (q (w 0x136c6148c6b0c5a 0x1ec2066c6710cd6 0x18e40fc4b598eee 0x336203866b019a) (w 0x3ac3ec862d094d 0x5ec0be828f008e 0x28406680790a0e 0x30a4338866b09b6)) (q (w 0x188a050c041002e 0x2a02066c56b0992 0x171c43b4c698e06 0xf7c37489fe90ef) (w 0x5c43b4c6b8eae 0x7e243bc0a10082 0x2a4c2a88639080e 0x5c2e386710cd6)))) (q (q (q (w 0x82443b80a10082 0x12cc25b89a2802f 0x219c44e86dc8083 0x2822a8c2bd0143) (w 0x176c56145c7896e 0x5e00b893c90ef 0x32646238c23150d 0xc241818cb71347)) (q (w 0x329e2f4866a98e7 0x2a22657c6270cd5 0x278c659ca810e0a 0x32fe1d18cbe997b) (w 0x330e18183091059 0x272a00bc0171271 0xb245d54cc9873a 0x273c3ae833f026e))) (q (q (w 0x332e2a0858a9757 0x172a668cc351439 0x14dc2ab4cd38362 0x335e4d28bba99ab) (w 0xc9418d89a51751 0x336621e84929753 0x11d2632c6d718c9 0x160a23ac58f0a82)) (q (w 0x340624cdb88ba 0x15ac264845699bb 0x2c09b8cdf8ad2 0x338e3c087a099c3) (w 0x160402c8ce102d1 0x1d442a085910b0a 0x1e449a4ce58ec2 0x33a626d866a99cf))))) (q (q (q (q (w 0xab454486e90f41 0x160402c816899d7 0x219a677c58519db 0x125c31686370a0e) (w 0x250c1578ca7105a 0xfb41f88c1b1776 0x1062678c3eb17be 0x187c2574c7398e6)) (q (w 0x32f438183e299e7 0x23d463989431502 0x5c3b08cf117ee 0x308c64c87ce98e7) (w 0x29244358c47988e 0x32f633785030a0e 0x33c463989450c72 0x5b4672893715a6))) (q (q (w 0x5c67389350ec2 0x3396219849298e7 0x19aa639cc731265 0x12ba678c5650bb6) (w 0x19aa4d9c1491366 0x33de47a8cf58be2 0x1d2c3c281ad1366 0x26cc4ff89429367)) (q (w 0x13242b4835506ae 0x1a2467884af0996 0x194c32a8a2f0d7e 0x164467086270ec2) (w 0x250a4d9c7510a82 0x5a42c34cf999ee 0x196422b84f50012 0x5242b485cd0992)))) (q (q (q (w 0x189c32e8cf119f2 0x2a52678c54119c2 0x9f417f4a958c4e 0x115c257800909fa) (w 0x1b9c38e87130b9a 0xd543d087a30ad6 0x100c6758a2f06a6 0x1a2454a874b067a)) (q (w 0x25145ef8cf10d7e 0x1d843a8816d1366 0x9f62c885411266 0xd4e2b48a570ad5) (w 0x194c32a8cf313c5 0x2f7c65e435587c2 0x329c4a18355128a 0x24dc5fb88f50c4e))) (q (q (w 0x24d4639893304fa 0x9f667380170502 0xd5631a862b10cd 0x15a2201c5371825) (w 0x2b2a389c5410b22 0x7bc0bd49b388ba 0x2a56284867094af 0x304e1b68a2f126d)) (q (w 0x31ce192831b0559 0x18e465ec50b0cdd 0x2d6c63984311822 0x2fdc14088f507a6) (w 0x304c1b6875100f2 0x339e28588c69827 0x101c0fc85e917f1 0xf4c47a4cf18872))))))))) (q (q (q (q (q (q (q (q (w 0x24f403c8bf719e2 0x2fde1b68a2f126e 0xd8a635cc6b1349 0x2fdc49a4cf18e86) (w 0x24d25fbc01704fa 0x5c13e8bf71826 0x54c22e858a84fb 0x304e2f4894297ef)) (q (w 0x33ce5fc839d15c5 0x9f267cc32f0861 0x15044e7427d8412 0x33f609b856a99f7) (w 0x127a5f6cbed06c1 0x28b447a4cff809e 0x9f2680c5db0bd6 0x1eba00bc0170d9e))) (q (q (w 0x2b40eb427d8ede 0x341638287be9a07 0x341e37386191385 0xd9200bc0171271) (w 0x158c1b24d09867e 0x34361f58c569a17 0x1e845f6802106bd 0x2b1a010c7390e7a)) (q (w 0xc1c6104d0f8eda 0x2d1608c8b449843 0x327a688cc970831 0x1b6434a4d1388c2) (w 0x11742c04d15886e 0x346626584569a2f 0x346e28186370cdd 0x11b2650cca10cdd)))) (q (q (q (w 0x216444e4d1d8096 0x19c268fc6dd088a 0x13643574ce999d2 0x32866508d2189ba) (w 0x1602691c8a30dfd 0xaec1274d258ca6 0x110408e855c849f 0x1f1c37a86b09a4f)) (q (w 0x34a63cb876d0e46 0x120a695c3af0f29 0x167c3b54d2d89ee 0x87c65e4d2f8ec2) (w 0x39401180b4997b 0x86c5794d3181c6 0x34d6289867e9a67 0x3a69bc74f0ad5))) (q (q (w 0x6640988d398112 0x4fc0cd4d3b832a 0xf445a94d3d8122 0x1d5c1b34b53934a) (w 0x34fe370879e86cf 0x1e8416686e104c1 0x350e30785669a83 0x2ea26a2c7531a7d)) (q (w 0x29b26a3c7630e02 0x118c5624a6d873a 0x352e29184ae9a93 0x2ebc214871713fd) (w 0x2f226a6caf50e0a 0x1ba43d24d4f8c72 0x354e045819a9aa3 0x117c4354d558272))))) (q (q (q (q (w 0x161427a84829aaf 0x356e3b089f29ab3 0x2d5c6aec9a50855 0xcc35082609abf) (w 0x654027819a9ac3 0x1f2442884449ac7 0x359e16482609acb 0x266a6b4c75d06c1)) (q (w 0x18cc3374b6396c6 0x140c3fc4d6b841e 0x35b62a085868ff3 0x1c826b7cc6b1a99) (w 0x10e45754d718a02 0x35ce30e896295d7 0x1c742144d7587b6 0x35e615d8c769aef))) (q (q (w 0x35ee0ab815d0fb1 0x35f643584a717b2 0x21aa274c4e909d5 0x2e0407044eb9026) (w 0x15926bfc2f904c2 0xb246b04d818a82 0x360e21c86989ac3 0x36162d0844b0ac9)) (q (w 0x9826c3c58d1451 0x183c3d24d898d8e 0x177c314866a9b17 0xecc3f4841a9b1b) (w 0x3646294867e9b1f 0x170c2ac4d938b2a 0xda45054d958b76 0x10ac1cb8a349417)))) (q (q (q (w 0x1a1c3a54d978862 0x159401885688d0f 0x5a26cdc74f1b33 0x8543384d9d8202) (w 0xd8419f88369b3f 0x45c0bb483786ba 0x368e3188d329b43 0x276a6d2c7050f85)) (q (w 0x165433b4da78b4a 0x11342b34da98a52 0x1cc42b44dab828e 0x14bc33e4dad8b0a) (w 0xdbc12c835c9b5f 0x2e2e3b18b8a9b63 0x1f0a6d9c5010cf1 0x36de3818db58ca2))) (q (q (w 0x2cc25c1c7531705 0x1d9c2c34b318eb6 0x36ee1ed87a49b73 0x1e8a6dec32b14c1) (w 0x37063a98dbf87b6 0xd726cbcd9706b9 0x15b26e1c25906d2 0x112c2b546a38d46)) (q (w 0x1df41ec87a09b8b 0x2952377c6ef0ea6 0x1d545d64dc78efa 0x372e37687a69b93) (w 0x4e40eb80230325 0x373628c867e8047 0x373e2c284f50b0d 0x37463b085910b09)))))) (q (q (q (q (q (w 0x19626e9c37106c1 0x13d62c2858709ea 0x34ba6eac36d06c1 0x13242b54dd786ee) (w 0x3342b44dd98ad2 0x376e23c89b0819b 0x10626eec6551ba1 0x1d446e94ddf861e)) (q (w 0x378637a86ae9ba7 0xe661cc83970f81 0x159a6f1c2310cf9 0x81c0bd4de58c1a) (w 0x160402c85849bcf 0x11ee23d858280b3 0x1626f4c20f0831 0x37ae3b085410b22))) (q (q (w 0x115a6f6c5230d01 0x5ea6f7c6e10dce 0x1d446ea4df180ea 0x37163ac8dc49bab) (w 0x15042c787551879 0x1d5409e8b10987b 0x37ce2a085931623 0x19aa51bc741146d)) (q (w 0x37de2ed8df583f6 0x1626fcc7410f45 0x1e926fdc7390e82 0x8dc33d4b8f971e) (w 0x64c1b581509bfb 0x193c6c941518332 0x380610384149bff 0x282a701c3d5142d)))) (q (q (q (w 0x112c2b34e0587aa 0xcfc2a481049c0f 0x19da082c1650262 0x15142b44e098c9e) (w 0x338e3708ce29c17 0x11ea706c2ef0e41 0x383e326847b82ce 0x292a708c1070325)) (q (w 0x1d546ba4e138c92 0x192c3c185d89aeb 0x13bc27887c29c2b 0x38662a18e149c2f) (w 0x16270dc2370cfd 0x4f43894e1d8a8e 0x2b40734e1f8e9e 0x285a711c5271c43))) (q (q (w 0xf845c14e2587c2 0xa0436a4e278efa 0x38ae10d84149c53 0x160c04484ef093d) (w 0x18cc3354e2d82ce 0x1602718c2031c5f 0x12b42e68e338906 0x1c8271acdd90c46)) (q (w 0x4ec0e94e379c2e 0x17a42ab4e398452 0x50c2c98a289c77 0x36062258d809453) (w 0x65271ec5470b09 0x88c20d4e3f8456 0x1d4c3be8d3e9c83 0x391617286fe9c87))))) (q (q (q (q (w 0x391e3a785ab0ed5 0x392630787550ac9 0xd8a725c60f1385 0x1962726c1430eba) (w 0x8045e74e4f8956 0x9640988362979f 0x25c0cc4e518eb6 0x19446344e538b5a)) (q (w 0x39561c5841298d3 0x395e28888791041 0x281272cc3af0829 0x14d42bc4a05862a) (w 0x12fc2dd84a69cb7 0x397e1f088f69cbb 0x1abc35982e504dd 0x44c09387d89cc3))) (q (q (w 0x2b8e2f48ae29cc7 0x1f6e2a281370fb5 0x384e30185471c25 0x1e7c16883930559) (w 0x7f46d04e658f46 0x22ce459834c9ccf 0x34926c0c7591b01 0x298a692c7650a8e)) (q (w 0x39a63b78a638776 0x66a735c3b90f2d 0x19ba736c0970b52 0x1a92737c50b041a) (w 0x18344fc46f18de2 0xd2c15d879a93f3 0x13642374e718772 0x19141fa8a589ce7)))) (q (q (q (w 0x39de29a8b869ceb 0x272a558c0791561 0x52c5f04e798bb6 0x80420a4be18eba) (w 0x33ea73ec3b51cf7 0xe745a04cfb8b1e 0x3a060ad8e749cff 0x1a5a741c5a9139d)) (q (w 0x27d42bb4e858dae 0x3a1e039817c93eb 0x28a2744c6e713fd 0xd8a745c7570c1e) (w 0x163c6e24e8d8e92 0x1d8c57a4dc58a82 0x1242748c7011d1f 0x20fc4344e938976))) (q (q (w 0x3a5e00484569d2b 0x34be3a883711a5d 0x391a74cc59714a5 0x18c43d74e9b86e2) (w 0x17a44e24e9d8ede 0x3a8636e87949d3f 0x19c2679c43919e5 0x50c7364ea38a16)) (q (w 0x15145d54e6d846e 0x3a96108817c9757 0x2b7a753c4890ccd 0x2d0e6af8b571686) (w 0x168430882310d01 0x8247174d5f8a52 0x28362d68a0c9d53 0x2c72755c39d148d))))))) (q (q (q (q (q (q (w 0x25c2d94b1d8b5a 0x211a756c1950322 0x211e1e0844510ae 0x2c9a757c7410ad9) (w 0x1c145d74b27820e 0x3ace04b81929d63 0x16943078df91759 0x13bc3404df98eaa)) (q (w 0x17fe25a85fe9d6b 0x3ade29485a10d01 0x2a3a75cc2090cdd 0x3aee5e884d90e4a) (w 0x66a75ec37713e5 0x307275fc373011e 0x184c5c74c1d873a 0x8d4297867e971f))) (q (q (w 0x1d542c68bac9d83 0xf6c51d4bad8a82 0x159c3ac8c509d87 0x27fa628c56903ae) (w 0x1d3c3894ec58e9a 0x37462a08dd08e27 0x28a26c0c58f1b01 0x15046ee4a298eba)) (q (w 0x36163ac8d849bbb 0x38e2671c75319c5 0xdbc7284e3987a6 0x2236303888c9ca3) (w 0x33821f4c77d07d1 0x17cc6494ce18eba 0x30861058c209927 0x82763c5171a95)))) (q (q (q (w 0x1d5c60240218e62 0x33ae3ab8cea980b 0x3942403c2b1100d 0x15146704e51867e) (w 0x2a4e25a8a9299c3 0x35ba020c5f30081 0x179c2534d6f8eae 0x1a0c5274ec98bba)) (q (w 0x30fe08a8c3e949f 0x1a8a712c6171c49 0x1e8c3d28c550e82 0x1a8e0a483e10c3a) (w 0xd84019829504c1 0x1d043a182cd0ada 0xf845168c550f4a 0xa563aa861d0292))) (q (q (w 0x2a0e5aa8a8311bd 0x229c55a8c1d1141 0x1c2432887bc96ab 0x1bfa765c7330e62) (w 0x9341a74ecd914a 0x9b4031828c9d9f 0x3b4e30b88f69da3 0x3b563bf860b1459)) (q (w 0x393276bc5351569 0x1cec39e8b891ac2 0x16ac1b881430ed6 0x3b6629586809ac3) (w 0x2ad42ad8e631d91 0x14f40ab85789db7 0x1a8422b4edd88c6 0x3b7e6ec86a18066))))) (q (q (q (q (w 0x3b860a1875d1712 0x1a0c771c4630d5d 0x12442998bea9dcb 0xf7c3d24ee78aea) (w 0x184c25743df8dd2 0x19da775c6031dd3 0x3b02776c5290b42 0x1562777c64f0b32)) (q (w 0x55c2bb4ef18e52 0x3bd62348a849de7 0x3bde4d0857502ae 0x288c2b684990ad1) (w 0x129c2f185568933 0x3bee3ec8d651df3 0x3bf62f98ad50aad 0x3bfe3e487f70251))) (q (q (w 0x94a780c36f1d59 0x4fc6a94f038562 0x59409881949aa7 0x1d746b38e4c9e0b) (w 0x164c71a4d678286 0x3c1e0a1875d1452 0x26147838ba512ed 0x281414e826704ea)) (q (w 0x23c4c1895d15be 0xf4c1ea833d0e7a 0x3a0c0a1825706ba 0x3c1e1b58be10e92) (w 0x3c262d282370335 0xa7456f82751c69 0x36640cb8425173a 0x23c004875d0336)))) (q (q (q (w 0xd741e983d50e7a 0x1d24741814304ae 0x2ca71ac36b17c2 0xd62af803509a2) (w 0x2604059c5f11585 0x1242268c8fd12fe 0x2cc4b3455f88c6 0x2652785c96511f2)) (q (w 0x157c48189930166 0x1c8428084d11e16 0x2b7c13a82f70f7e 0x10cc22984510de6) (w 0x109414e80350ada 0x1d740fd82330842 0xf443a1873d011e 0x95c1ae83d307aa))) (q (q (w 0x2f843a48e830286 0x19c201ac59306d6 0x9d62f8850b0432 0x3c1c01a8b9d0321) (w 0x23c71a85930d96 0xd61b581430012 0x15b217bc6230ad9 0x18cc4c044d188ae)) (q (w 0x80c785455f8c72 0xf4c1ea88f91686 0x3c1e5a1855e9c6b 0x23f45bd86c31205) (w 0x38d47838bc907a6 0x264c7838b7a9793 0x38d43618bc912fe 0xf542c985a906d6)))))) (q (q (q (q (q (w 0x2b7a5e4c18302a6 0x644212829d04e6 0x394412c800f010e 0x2f2401a836b0286) (w 0x38d62f888f4884b 0xf544a183d319ed 0x3c2e3df8f078abe 0x17435b84f70901)) (q (w 0x3c1398f0b05fa 0x17235bc73b0e82 0xbf617e87070902 0x195c25585cd09a1) (w 0x3c2c3e18f069e17 0x1d7417e82ff0182 0x1adc00786c304e6 0x281456f85930b52))) (q (q (w 0x7ec21283c5006a 0x2f241b581910842 0x174426840c18286 0x15143ed81ab0956) (w 0x50c3ae80c105fb 0xf4c1e285a9006a 0xbf2060c4251792 0x115c17b42fd8eba)) (q (w 0x22ec2f888d085ef 0x21c17e800e85ff 0xf4c5e484250182 0x16a401a8143078a) (w 0x12a425682f68183 0x176007805d0902 0x176c17bc55f0cd5 0xbe4361805d144e)))) (q (q (q (w 0x8a40c1818d134a 0x282c21482ed03f6 0xcf412a832b055a 0xd743a18749067e) (w 0x1d740608dc306c2 0x16a401a836b0286 0xa7202ec93b0b26 0x21c50282ad04e6)) (q (w 0xf441e2833f001e 0x50c3ae835d06c6 0x115a060c03506d6 0x1d246ec856b0da6) (w 0xdac0a1875d06c2 0x30412c805d006a 0x189c3e0855e8307 0x25fa176c7410e76))) (q (q (w 0xbb42bb88fd19ea 0x59c3698ee10a66 0x7ec1ea83d31276 0x65c0a9819b0842) (w 0x50c0608183052e 0x33820c1c05d06d6 0x9640c1800f0da6 0xd601a805d0182)) (q (w 0x176101820d1175 0x162a060ceb50cf5 0x19f20c1c7650c9e 0x3922176c5230c2a) (w 0x194433e42fd8b1a 0x47c44a44258a26 0x144e2e188688903 0x1ade02b805b0b05))))) (q (q (q (q (w 0x1f6e02780510b05 0x21a63ba863b0f5d 0x2f260ad864513e9 0x370e0ad863d0aed) (w 0x287275ac86508dd 0x26aa770c63b0c82 0x146425749ab866a 0x56c6f34f078a4a)) (q (w 0x19bc25a866a9bcf 0x3c362e686569e17 0x3802787c5031439 0x164c4be4e0187ea) (w 0x16ac471497d91d6 0x23824bec97d0b22 0x221a788c9690b3e 0x1962789c5ff107e))) (q (q (w 0x20841374f158b9a 0x3c5e0758c4f0fae 0x287278cc4670d65 0x19bc7858c7f061a) (w 0x3c7605e81f69e37 0x3c463b4897d1e21 0xfd478fc20f0829 0x1a5c25d86de9e43)) (q (w 0x3c8e1238683149e 0x205a792c7c90fb9 0x9ba793c2510fae 0x2a02137c829103e) (w 0x19043da4f298ebe 0x3cb62cb89f29e57 0x1ed2797c6310cd5 0x21f6397887d0c62)))) (q (q (q (w 0x2a12798c0870331 0x86c67a4f3389b2 0x2d761e38b5c9e6b 0x188279bc22d0859) (w 0x3ce63d087a50efe 0x2bd279dc247069d 0x1cc43cf4eb19d62 0x23ea79ec77d15ea)) (q (w 0x1a0279fc11f022e 0x75a7a0c2370b32 0x64a169c2d305a2 0x27a27a1c1670fb6) (w 0x3d160b386b70fb6 0x17ee41d88810bf5 0xd2c1a6801b1e4d 0xc6405380dc9e4f))) (q (q (w 0xdac69e4f478116 0x190422f85749a7b 0x1194731886e9e93 0x81c3e54f4b88c6) (w 0xa9c15583e49e9b 0x3d460ac87ce9e9f 0x21aa7a9c0eb1dfd 0x1bf27aac62f0c52)) (q (w 0x4945844f5785be 0xeb45894f598bee 0x3d6e21a8a849627 0x159a7aec5e914f1) (w 0x3d7e22681410b52 0x15da5bac26716e9 0xa427b0c64502b6 0x1d245c44f63848e)))))))) (q (q (q (q (q (q (q (w 0x50c6b18361106e 0x21842374f658eba 0x18fc5b04f6790d6 0x5ea7b4c7b1133e) (w 0x47c0bc4f6b840a 0x3dbe12383509edb 0x359a7b8c3a71059 0x5047844d679d06)) (q (w 0x39b673680349ee7 0x1efa7bac2390d01 0x1f6475a4f778ec6 0x3de609c81909d6b) (w 0x3dee0b28133032d 0xc601880fb001d 0x379a07dc20714f9 0x184433e4f7d80f2))) (q (q (w 0xbf62a082fc9eff 0x183c3aa85411b31 0x2dfe5bf856c9f03 0x1a5a7c1c15f0fb1) (w 0x20ba7c2c2b7057a 0x30027c3c39f0756 0x2af27c4c335066e 0x88420c4abd8bd2)) (q (w 0x3e3602c8e329f17 0x293a7c7c3b31439 0x9141484f918872 0x2d8e2318b629f27) (w 0x106a792cf2500f9 0x178c3c94f95856e 0x56c4d04f978ee2 0x15640a98e109f33)))) (q (q (q (w 0xa42708c5351342 0x30041454f9b80f2 0x16e02d84829f3b 0x1e527cfc3490835) (w 0xebc7904fa18ede 0x39843eb88209f47 0x3e9e2ef8b609f4b 0x3b8a7d4c23f06a1)) (q (w 0x2ffa7d5c99b0e52 0x1cb44cd4fad823e 0x3ec609e81949f5f 0xd2a7d9c0830331) (w 0x1542414fb5848e 0x3ede21c855a80ab 0x33ca017c02f04bd 0x93c34a4fb98bd2))) (q (q (w 0x42c542424f8d32 0x3ef619a834a9f77 0x3efe31a86f70f5d 0x3f0608f843917fd) (w 0x33527e1c3af1c01 0x15d266ac4390bc6 0x3f16231853b0c76 0xa427e3c6ad0519)) (q (w 0x14427e4c2430612 0x4340bc4c7198e2 0x110434c4fcb82ae 0x11ac5d14fcd8492) (w 0xe747004fcf84da 0x3f4e1f78b589fa3 0x3f560be806d0fad 0x1e4a7ebc079092d))))) (q (q (q (q (w 0x1e527ecc7710b76 0x1e927edc773074e 0x88472c4fdd873a 0x3f7e2f386709cb3) (w 0x3f861f983ef1059 0x159a7f1c5351df9 0x138c2534fe58052 0x3fa630b8dba9fcf)) (q (w 0xc241818f0b1e1d 0x29fc1078d6b1492 0x4ec7804feb87ea 0x3fb621c88a69e03) (w 0x28727f7c7230d61 0x1dc24a4ff189ba 0x2a562f68a949fe7 0x3fd617082e70d61))) (q (q (w 0x2bca78cc26d1e31 0x141450e4ff78406 0x8a47d84ff99842 0x27ae21c89ea9f63) (w 0x2a727fdc2231bbd 0x1f3a7fecb130e5a 0x5740bc4fff824e 0x12c147500180c6)) (q (w 0x4016237803f2007 0x129c42f8d7b0af2 0xec47f05007907a 0x1247a950098836) (w 0x14d44d085752017 0x40140758e5aa01b 0x21ac40088610252 0x924148500f894e)))) (q (q (q (w 0x6d420950118022 0xadc41650138832 0xa443eb82e10702 0x57420c841b051e) (w 0x94a80ac16f02e2 0xa3c14581731f2a 0x1f6423585789f2b 0xec72d50179af6)) (q (w 0x396e136846b051e 0x2a2c42c8fe11e55 0xe0c2095019888a 0x1a5280dc82b0712) (w 0x21ac21f85571cba 0x26842bc84e10b8a 0x43408e8535202a 0x1f5c3e7901b0e5e))) (q (q (w 0x43408e8535202e 0x172a72dc6831cb6 0x33142ab501d871a 0x138c37f4cc5887e) (w 0x326c1418b9b1746 0x325c44f88ab1902 0x129c31d8c34a03f 0xa0c5cd86f7105a)) (q (w 0x227c80f8c811936 0xc0c18490170fae 0x43408e90219f9e 0x408e29a8683198a) (w 0x3bdc14184e71735 0x15542f1869910d6 0xc2429a882d192a 0x1f3c3eb86830606)))))) (q (q (q (q (q (w 0x408c812c10d023a 0x14d43418fcf198a 0x216c2228ef8a047 0x409e37f86b09df3) (w 0x327e77b8469193d 0x2e6c145824316c1 0x40a6271827c9def 0x14d43e78c9f10d5)) (q (w 0x20fc44385fc993f 0x365444585fca057 0x12e42bc85751af6 0x40b629a85590ab6) (w 0x40be38087631501 0x3d32818c4a50bf9 0x3522819c3411cb6 0x408c8194d4980f2))) (q (q (w 0x18c80150239e9a 0x400e6bd87d90af2 0xa8c17083c30821 0x5c47e4828f04e2) (w 0x1384237503382de 0x138480250358af2 0x405429a89a10af2 0x47429a900310ca)) (q (w 0x40cc4d05015821a 0x211440e85e30b76 0x117c3e787cd094e 0x2ad45498acb08ca) (w 0x400c80a8c430872 0x47408c83410a6a 0x56c81a5015821a 0x14d43ec88651f32)))) (q (q (q (w 0x379a819c10d023a 0x1e5a819d03300c6 0x144281ac5e30ee2 0x119422f87d910f6) (w 0x310c21c8a931596 0xc3c086811d2066 0x16ec6305015a02a 0x310c55a84651526)) (q (w 0x40ce270811d0a6a 0x40567a690232029 0x396c66290252041 0x47429a86831f9e) (w 0x17744354e5b821a 0x15d4785866b09b2 0x19c2810c5350cde 0x3d54811cec91526))) (q (q (w 0x35ec3e790210c5e 0x3ad2812c22102ba 0x5ec317806300f2 0x14d481289a10af2) (w 0xd0480a8e5b0442 0x396e7a6810d023a 0x15e42348dc3094d 0x1a0c80b8cc502b6)) (q (w 0x335423750158a6a 0x246a81bc865094e 0xf8430b89631d02 0x1f6481b50398eae) (w 0x40f636d8794a077 0x324c81d803f1bcd 0x15e427090391232 0x245480a815b1342))))) (q (q (q (q (w 0x23c4086811d0a6a 0x246672d8f4d0232 0x3b24253843f0aad 0xfc31786290fb2) (w 0x40940bd89a10af2 0x47408689190442 0x40ea48cc5351e9a 0x3ad462190331526)) (q (w 0x396e086811d09c2 0x20aa72fc3d51cbd 0x20aa80ac727203a 0xb64138501d8712) (w 0x12ba812c28d0522 0x40e630290338c2a 0x24ec81dc52b0cf9 0x189c81fc9351182))) (q (q (w 0x1cc33081fb0bb6 0x327c0ab8fcb02ee 0x3f3c7cc85591b2a 0x1a0c6628fcd1a92) (w 0x370c64f4fcb8a6a 0x3f346628fcb021a 0x327e29a86831f9e 0x40b444084e11075)) (q (w 0x156c25c8d950bfa 0x5e2662c5350ab2 0x3f2e6bd87d900c6 0x217c2bc800508dd) (w 0x129c41e8d7b1f96 0x156425c8d950c86 0x14d42ad84410872 0x4106025828ca05b)))) (q (q (q (w 0x410e0ae80630af2 0x15e440e81712049 0x14d48218e5b0f9a 0x313272dc10d023a) (w 0x1e6439783830676 0x17142ab86930d22 0x32443ca433b8b76 0x1bf45ac901d0702)) (q (w 0x90c3b78c5d105a 0x411e48c8932a08b 0x2954824c6331275 0x397c47a83650e86) (w 0x41142fe504b8eae 0x219c80188811146 0x1904253883b107a 0x47408c85350c76))) (q (q (w 0x2ae2822ce5b021a 0x14d482285570d26 0x40fa822cc931cb6 0x11940bd820503f6) (w 0x400c3ec85790512 0x40fe31384a71af6 0x47429a85db0c86 0x3b2c1b2504d821a)) (q (w 0x234007833f095e 0x14ac1e986150c0a 0x23d449d8945126a 0x8140fd88c1127e) (w 0xc04144803702f6 0x129c8038d7b0fb2 0x2ad4321823f207e 0x324c08e9045209a))))))) (q (q (q (q (q (q (w 0x8fc82589430676 0x43472d8243020e 0x14d41a0902d0232 0x1e4c3b983be811b) (w 0x129c34988490f36 0x2342f4862f0aae 0x412c4a18c930676 0x396c11f8243208e)) (q (w 0x40b40838119021a 0xd0429a8f99193e 0xf54602408d9232 0x236046890a8677) (w 0x20aa295c8810bf9 0x1eba48cc2530542 0x262a3d3c7a70eda 0x251264fc9911c4a))) (q (q (w 0x396e49e88f51c4e 0x225c765c7731d41 0x401e2f1883b143a 0x9c2816c7730f29) (w 0x3c0c129828f053e 0x208c812503fa04a 0x1ab427184a7208b 0x1a3c26d84a6a08f)) (q (w 0x15cc0ab8d7b1aca 0x20ec803852a8ae7 0x1e40368a8aa097 0x56c2bc817909c2) (w 0x15642ad8d950972 0x41367cc808d0a6a 0x410a765c3a31d95 0x206480187d91e06)))) (q (q (q (w 0x410e1c1872ea007 0x255c3ad83e112c5 0x413e4a788f712aa 0x35141f0877d120d) (w 0xe140f85051942e 0x330c05e83ed082a 0x1dec39750538606 0x406c1c086ab20ab)) (q (w 0x414c20d84191f2a 0x1fbc3eb8eb5102e 0x379c623806300e6 0x12d47eb904f040e) (w 0x15e408c84a70be6 0xd0408e810d2006 0x19142aa85db0a6a 0x3e642bc84e10b76))) (q (q (w 0x14d4046904d02b6 0x207440b903ea09f 0x251a82bc7cd0fae 0x129c21a90598d92) (w 0x155c1a09003129e 0x241a82dc5351b86 0x21fa64fc999193e 0x1aac600872f1b1e)) (q (w 0x10647ca901b0702 0x1cc6e190530836 0x400c1038c470fde 0x18c75a87d7102e) (w 0x43408e85350af2 0x416c6f380790682 0x474046904f0c8a 0x15e4270904d021a))))) (q (q (q (q (w 0x3e567cc853502b6 0x413e4a189e51289 0xd0480184a70be6 0x4742ed85351b86) (w 0x3c0c147505b821a 0x1b2449a505d851a 0x129a830c93d20bf 0x155c8309063886a)) (q (w 0x13843228dc320b6 0x47408690030af2 0x250a801c5350682 0x400c7ca505b9cb6) (w 0x2347cc904d02b6 0x542458d64811b 0x542458a8a9f2b 0x400e2bc817909c2))) (q (q (w 0x156c25c89a11b2a 0x242a826c5350ab2 0x1e441a8408d811a 0xa3a832c481048e) (w 0x402420c506785ca 0x41a661a90099986 0x91c835c3ad06a1 0x30b661683c0a0db)) (q (w 0x1b7a837c6ad0f69 0x41ce1a89071857a 0x41d613e84e31439 0x1f2a83bc4691439) (w 0x91c1a88cc50372 0x247a83cc5350ab2 0x41e683c907b9e9a 0x15ce80085732005)))) (q (q (q (w 0x156c25c8d9520f2 0x41ea801c5350ab2 0x400c29a855920ca 0x15ca801c08d1f32) (w 0x15642ad84b91b2a 0x40ec45f45738a6a 0x5dc03981fb2077 0x249c566815b02f2)) (q (w 0x15642ad85db0c4e 0x41e62b9868b0a6a 0x3e147e5889f0dbd 0x1a345748351066e) (w 0x12e483c8481048e 0x15cc29a85590ab6 0x5e4039903a8903 0x249c566823102b6))) (q (q (w 0x1204599906511e6 0x176c2b9868b2006 0x23429a85590ab6 0x20aa240cf990c4e) (w 0x23456b45738fae 0x1abc812408d8902 0x287441284e7103a 0x1206146829105b2)) (q (w 0x1b464c81e302f1 0x2367cc808d023a 0x23604686331f31 0x2b5e1d5824b06a1) (w 0x1ecc3da85bf1fcd 0x3f9e3eb8fcb9fc2 0x9f44cf82e720e9 0x40ee046890aa007)))))) (q (q (q (q (q (w 0x3a832cb2d11b9 0x75c0448bc51a12 0x1d5c72f80230326 0x25544fd822b0276) (w 0x34264a6894711ee 0x178c8328b2d123e 0x54c81d85bf0bca 0x10e434585db1342)) (q (w 0x104c7e48fe0a0cb 0x41a410b81b900fa 0x129c43387e51986 0xecc81e5075986a) (w 0x20ec83a852aa07b 0x9c4121828a8a57 0x30d44108fcb1986 0x138c1fa8f2a9f97))) (q (q (w 0x12e481d89330a56 0x268429a85750092 0x11ba295c4390882 0x1f6443080f318da) (w 0x1dbc27184a710d6 0x14ac83ac04904fa 0x15d42ac84b920ca 0x156c21c84411342)) (q (w 0x371c476452b8a6a 0x236447288ef11aa 0x1f6480f901a9b8f 0x1a0c39780f30fae) (w 0xb841e18412a037 0xa2c13882a3053e 0x1a44812807d061e 0x1cbc42188230fca)))) (q (q (q (w 0x11bc079885f10ca 0x210e024901b1d6a 0x54c68484b90aea 0x34266e3868b0bb6) (w 0x8ac0608b67095d 0x2b3449788f30b5a 0x178c6e38d09124e 0x12942dc85bf0bca)) (q (w 0x176c4d0903b0a6a 0x342621c84410d16 0x236a6e3cf83094d 0xa0c5cd501ba076) (w 0x419663386ff1936 0x1242ac84b91b8d 0x41e629a855b0882 0x2b4c83dc6c1127d))) (q (q (w 0x41e4234868b20fb 0x14ac2ac855b1a12 0x14ae29a85751342 0x1f142d68d3d1a75) (w 0x34261b582370676 0xdac684833b1311 0x342634589a102a6 0x2b3469dca431419)) (q (w 0x40ec46d8d09124e 0x2fba684c4070d16 0xdac5f7c13b07a6 0x8dc83cc8f51a7b) (w 0x23fc5228beea0ff 0x2fbe203836b20fe 0x147483fc64b095d 0x16b421286810cf6))))) (q (q (q (q (w 0x249c5668a431262 0x178c83a88db17de 0x14ac2038d091666 0x176c2ba89a12076) (w 0x110434585590972 0x14ae29a855b0872 0x11bc5f7c6a90e5d 0x342625285bf10d2)) (q (w 0x41a481f821700f9 0x342454585fd08d2 0x217440c87e5110a 0x216c42c88551036) (w 0x359422280f310a2 0x21762ba80490972 0x21ac408881f207d 0x1ab413848859076))) (q (q (w 0x57c6b250758516 0x420e411903ea103 0x117c24584631109 0x122c231903ea10b) (w 0x129c41188191516 0x7c7e38f66a10f 0x138c843843b002a 0x420a7e3c5e304fa)) (q (w 0x420e342886f1022 0x2cb42df908510b9 0x24cc2ba80490972 0x41da42ec5351342) (w 0x20a441382711a12 0x330c4318825103a 0xb644998c350612 0x5400f8291051a)))) (q (q (q (w 0x12e442e80030876 0x268429a85750092 0x15d402484b91f8e 0x4202413c9a10a6a) (w 0x221242ec0490972 0x3cc841872f0b7e 0x122c2318885a0ae 0x14d442ec85d08be)) (q (w 0x24a2684c0490972 0x3f1e49789311c86 0x7da82dc5e520b5 0x2f41008b4707da) (w 0x287444087f50bfa 0x21ba83bc83b094e 0x411614686ab208a 0x8041f6819f03ed))) (q (q (w 0x207444188250bfa 0x41dc2728469204a 0xa3416c804920b6 0x3f1c1488309061e) (w 0x342400a801f1266 0x15d425c85db1342 0x412a413c8270a6a 0x34262f18a1d0746)) (q (w 0x2092825c3a32059 0x409440e88911d96 0xb641848d0908d2 0x5400f8291051a) (w 0x14d4499885d0972 0x2a1242ec0490972 0x2172448c43b08be 0x15642ad88271666)))))))))) (q (q (q (q (w 0x14ac4d085350aea 0x1aac82e4827a076 0x16fc42d872f1032 0x3594545844501e6) (w 0x250a42ec0490972 0xdac11b843107aa 0x260c70189889d97 0x34ec4904ecb9d96)) (q (w 0xa441808ecb124e 0x176c42e8d3b803e 0x11a423184071342 0x21a242ec5350aea) (w 0x3cc2df872f0d52 0x217400a8f951516 0x12425c846308d2 0x21764d085350aea))) (q (q (w 0x216c40d8819207d 0x101c69d844510a2 0x10ec22f88849037 0x12e42ed85351036) (w 0x57c7ca481b8092 0x12425c885d1036 0x206e4d085350aea 0x176c42ed04f1239)) (q (w 0xf4c6cb481b9036 0x23d4522813b1c72 0x21a648e840706d6 0x209c40d8b330bb6) (w 0x15642ad903b11b6 0x3f9a295c52b0a6a 0x1034795481b8fb2 0x287426c84e30cde)))) (q (q (q (w 0x2872206cc350606 0x20a2413c46904d6 0x3cac1f98c8f991e 0xa3c4138f6709c6) (w 0x24cc61a8fc9081a 0x268429a85750092 0xc242064d3b8bba 0x3e14720807c881b)) (q (w 0x3bdc76488270fca 0x365e2ee868308d2 0x1f43f287e31f95 0x19bc795822307e6) (w 0x365c7b384d909c6 0x1244998c35081a 0x17744d085350aea 0x10e422084b91a76))) (q (w 0x3d9c45490648fc7 0x35aa3f2c30310ce 0x1f963f28d3b89b2 0x210c3bd83871ca9) (w 0x24cc3f28d3b10ce 0x77b8092 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(11,8412530502476195242009),(16,76473671809121789301661864),(17,544758906216522944908151144581),(23,810742502202318997),(24,108312298430598),(26,8265100717857529208985),(32,68725181653069),(42,1035941177416278159),(44,9076798002144061571207),(45,1035941177416278183),(46,85771571437601),(70,756652571858640921),(80,4021840617514677665836),(89,572025878662610973),(92,436889300592893960),(96,1013430876934627488),(102,5111771402567281864138860839272596),(125,69823350833177),(130,968373436022988947),(150,25389360799404313821626372),(167,954848893111279751),(168,35893456234921920675547322936431018116),(193,9408852905719624155286),(210,9224371956933029240979),(225,102265387180181),(234,544759510679549845812714504325),(250,220702222412103702),(252,968373434143703104),(295,88255311515560969450618884),(311,2140029502325107515398),(314,563003284634443793),(318,69827377872990),(319,126456656355462),(323,184668476852469765),(330,1139536064345972893),(338,220455974060076),(352,1026918033095172228),(355,9335151500565008490670),(356,9002839869819446468756),(361,8744747577974843482260),(374,1013431975707672733),(379,1144031959606591520),(382,1139534415213011140),(383,9297861653862831333392),(396,106115355779217),(413,76472970796820940098805928),(425,73752518749803148616515732),(426,1824027674583752780),(430,846777897163456660),(435,9334921797192333394068),(460,1148553159809392795),(483,106115557081245),(485,103915996954781),(487,139100905914525),(495,139102986346669),(497,139103053660317),(499,9298023808193998979227),(500,77078282130749907755303060),(513,53332421550148),(518,21103462059577025121047662236958859305),(530,9408852908468201922720),(570,1040453574143418569),(573,8191327264457945718919),(576,133406474241062875926597158528618124607494),(588,604181237950603220591672991878),(595,224306412503116),(616,4949472510447701054496573549084804),(623,37887460549781589250162963966414004372),(628,38387453479846891496267846),(629,161084493905996),(634,628947897160002727845331353750),(649,14757823148216879308818),(661,415976870887938269224009801748),(662,90716957876292),(671,436900846203305999),(680,4021840617514677665853),(687,139652338819167),(691,990910679573102740),(695,9335115471769868869780),(697,2140056527769685770244),(705,999917878962077846),(708,1013428127551529110),(728,977347095474798616),(734,1144030860094988372),(739,4021840617514879008812),(743,74357940935342691024781490),(765,29017651170518961356374044),(767,105181121517887267174752284),(834,213861857525859),(835,75566940623003906559590578),(839,360328107062009881),(848,112163609419941),(849,9335151505514488570013),(859,999917878961823879),(887,1148557008569901229),(888,73752924623204367514050724),(905,1121517267924459668),(957,647090559632675095356672613747591812870515220534880895534319441993732),(963,74357940935341591244529842),(978,139104060407996),(979,626471413061253009550160543838),(980,53332152991769),(993,140203706269886),(994,9298185943824139460677),(996,213856219611140),(997,47830903496724),(998,216055242866692),(999,218254266122244),(1000,50583239548948),(1001,213858904293420),(1002,55531578957860),(1003,222652312633348),(1004,224851335888900),(1005,999917878961578119),(1008,3252489),(1009,261357961338477384228982370238079785312280),(1012,68725651152941),(1013,3350797),(1014,1643869942170574854),(1016,689132662241525788),(1017,3318031),(1018,3350799),(1020,10219933115482406223945),(1021,3252501),(1023,3318037),(1024,3350805),(1025,3252503),(1027,68726255132717),(1028,3318043),(1029,3350811),(1031,3350817),(1033,3252517),(1034,3285285),(1036,3350821),(1037,21103401209868102256751613842127110148),(1039,3252519),(1041,3350823),(1042,216057927548972),(1043,2089311044680134223620899460161575),(1044,217707194990636),(1045,1819486138784964626),(1046,222105241501740),(1047,224854020571180),(1051,73751743860435318383739014),(1052,3350833),(1053,213861052039244),(1054,216060075294796),(1055,220458121805900),(1059,168796670884374203425760996199241254928388),(1060,3350845),(1063,76472970675218802156044448),(1065,19647221428669554555518988),(1066,3252549),(1067,3285317),(1068,3318085),(1070,990898029350322228),(1072,3252551),(1073,3318087),(1075,222657145061452),(1076,8117436671279367618588),(1077,217709342736460),(1078,218259904036963),(1079,224307217989731),(1080,222108194734179),(1083,121504558489632),(1084,3318097),(1086,544472392338743929706584993514618278592562),(1087,15053110685878018850874),(1089,3219805),(1090,1137474133525768957332471078967604628473036804),(1092,3318109),(1094,1139531116745236680),(1095,3320765255821773955076),(1096,1825632291587963895034968969199622),(1097,4422080338314117699579800034803847),(1098,486444288650321940),(1100,9408979012007151444116),(1104,486444289657053225),(1107,454900949786730537),(1110,1148541615004664012),(1111,959377234770149510),(1112,1134992872366907445),(1113,18135842856281024290144260),(1114,18135842856281025699545094),(1115,604183654732200676539210301577),(1160,66497118752335100499361832),(1161,9371909852130196578344),(1164,1000343807017002160010809196548),(1169,9335025395928627650708),(1174,9150274193224595308596),(1201,1148557009576755388),(1214,977398225181523992),(1229,463922444504809545),(1230,463924093772251215),(1231,69827377741886),(1232,51682885672982),(1233,25691813696313195137073177),(1234,140200686117036),(1235,69825297276990),(1236,108313439240333),(1237,382838957635182617),(1238,73751596286481079238598804),(1239,9002880402216092672153),(1240,9408812373322977894598),(1241,896256462584881177),(1242,140202833862860),(1243,140203706269907),(1244,9335178535360200933549),(1245,66498963579883003948712076),(1246,51682885394454),(1247,959353042293014660),(1248,1148557009912430812),(1249,1148557009039884501),(1250,50583374045204),(1251,9408852906269715611798),(1252,99516071190662),(1253,69827377725500),(1254,73752444949314405024301189),(1255,7969952822025367494789),(1256,270245118056046617),(1257,1067452076055625780),(1258,1139546511787262172),(1259,833250047998459944),(1260,60480052568134),(1261,8117540287063797440665),(1262,201766424133708),(1263,66498004196050638557839424),(1264,1013431976714764489),(1265,1148557007965880501),(1266,1148557007965921461),(1267,977365238222061640),(1268,64987179143083960426365063),(1269,454910297179234340),(1270,106115288473640),(1271,101715093749800),(1272,101709120864280),(1273,1139547611432943800),(1274,572017632124526614),(1275,869299194305118377),(1276,73752777004220180550230217),(1277,8006751703237483102272),(1278,9371923354684687646792),(1279,1148557009576886460),(1280,119307279958088),(1281,9113790554088039424148),(1282,106115355779241),(1283,6825997952931338715164),(1284,8117540287063462060180),(1285,869298094323605664),(1286,1013430875927609497),(1287,8006589573650897764380),(1288,7379386762146062336052),(1289,84122639433780),(1290,67626743660580),(1291,139103590645948),(1292,139104060145843),(1293,9371635122109512581172),(1294,3320765255823988736044),(1295,1121530462735098040),(1296,9002970478057333629075),(1297,117110136283270),(1298,968384434159108228),(1299,1139548159443738805),(1300,990910129817165977),(1301,55529901023268),(1302,1139548159443640477),(1303,136903627808952),(1304,121510330744989),(1305,101715093651496),(1306,105015844151461),(1307,139102986592444),(1308,139102986543292),(1309,139101979771037),(1310,7969952819276588228755),(1311,1148557007965823133),(1312,1148557007496061085),(1313,6641553030194527731764),(1314,725165861937872960),(1315,139102986403949),(1316,69825498669118),(1317,9335052421375286984858),(1318,9335065933273479381197),(1319,463926291520200745),(1320,46733808001044),(1321,1148554810553467064),(1322,1139548159779184797),(1323,427876601364160520),(1324,572008835561537558),(1325,968358042658717828),(1326,118207768879236),(1327,7969862734086948462728),(1328,9334921797191997825177),(1329,563017030140600349),(1330,7969952819276588228756),(1331,959350843269759108),(1332,117108257235078),(1333,65289410570967669760229521),(1334,121508719468666),(1335,136901614051380),(1336,136901613223960),(1337,65288783381671362859958405),(1338,45633759518740),(1339,83023128215684),(1340,53332622934081),(1341,4095636601008770613294),(1342,69823350833184),(1343,69825498456112),(1344,1148557009711120606),(1345,900803498021822473),(1346,3320765255821304053764),(1347,2140029502323630850052),(1348,139100905971886),(1349,30226466255621554296102916),(1350,67627213692964),(1351,572010484829143110),(1352,59380406575172),(1353,55531042119757),(1354,563003284902903825),(1355,138001528119390),(1356,454892702644117542),(1357,76473634987712128990462130),(1358,436895898602479645),(1359,139104127500494),(1360,16712114228),(1361,8412616123095850721344),(1362,454914145604149268),(1363,1026930672377962516),(1364,869299193499615293),(1365,140204578291884),(1366,562985691106377760),(1367,47830903496712),(1368,436896997510029337),(1369,83015275585544),(1370,454914145604223049),(1371,810733700538114069),(1372,69827377856604),(1373,130300517498972),(1374,4612122914324849532953),(1375,8412616103304641421340),(1376,414377898519330836),(1377,69825498677280),(1378,454910296508121096),(1379,103912238432348),(1380,184665178586136593),(1381,328801260268757017),(1382,8412616116498780954676),(1383,4095636594410358423596),(1384,88520819679252),(1385,125357748035653),(1386,563017029805252677),(1387,454899300049461268),(1388,1026930671908069381),(1389,563009333223923732),(1390,67627213692996),(1391,106115557138606),(1392,68725651431484),(1393,563003285440069692),(1394,105565935485101),(1395,382843355278901268),(1396,382835108740366361),(1397,3726656680789190877209),(1398,864776896871931929),(1399,69825297104947),(1400,436895898602676292),(1401,436900846605959197),(1402,1148557009711120574),(1403,85768417288277),(1404,88516524711956),(1405,38387896237737305700835372),(1406,328780366661976069),(1407,117112149426308),(1408,328785314934104086),(1409,238708374114467845),(1410,3726571094801937383449),(1411,68725651243059),(1412,563000534983155732),(1413,9408812373322977427551),(1414,7674624745369370738828),(1415,7674552683927042113669),(1416,9335025395928627650713),(1417,382841706011574301),(1418,53332622934045),(1419,4095636596059961507884),(1420,9076811516241478590614),(1421,53332488675393),(1422,68009493773195773224362132),(1423,292766963879641105),(1424,7084252354570109820981),(1425,1013431975908450337),(1426,140202699579488),(1427,990910679572062229),(1428,9002984003701568995476),(1429,562985690770677785),(1430,69827176357953),(1431,59380406312996),(1432,8449437547607555735699),(1433,562997787881611284),(1434,572013783363952662),(1435,495452589698629654),(1436,7121298997548305088657),(1437,85767611424789),(1438,76473745600617077198487733),(1439,9408708775686396182673),(1440,69823350931488),(1441,1148524020201070752),(1442,562996688168656921),(1443,2878034374362090676251),(1444,1121531562246709432),(1445,66497856833787026402869393),(1446,1121520016703291573),(1447,74357239914028594649227462),(1448,9076811514592278274246),(1449,77076142303933757819977876),(1450,626428188391663516322424594473),(1451,869295895300382880),(1452,69826370846779),(1453,73752887558569537844977832),(1454,8301904129064263073949),(1455,2039880),(1456,38387490413869084560539692),(1457,463922444504735782),(1458,8302025743848334500000),(1459,9335065929974206242976),(1460,4612235513113438691357),(1461,76471494895158857262997572),(1462,2039908),(1463,1013431976446255264),(1464,1013428677844263072),(1465,8302021240249377882269),(1466,9076870067985173766183),(1467,9261364506677715837076),(1468,76471494895158853034983492),(1469,463922444504735766),(1470,572025877857533981),(1471,604181237950603191448037507108),(1472,846777897163235461),(1473,139105000005820),(1474,69827377684542),(1475,463918595878494230),(1476,7969952822025031950489),(1477,140204511650014),(1478,968391031027835033),(1479,9335065929974206136480),(1480,8302021240249378193558),(1481,8707800057628622971040),(1482,360328106927792145),(1483,869299742986707031),(1484,563017029335351325),(1485,60480052568102),(1486,14362534021),(1487,8301827554674377588872),(1488,66497856797758229383905413),(1489,56631627399206),(1490,463926292795432998),(1491,69827377684545),(1492,1148553160883183793),(1493,65289853477490068022427795),(1494,1139534415213011092),(1495,139101174472878),(1496,562996688168853533),(1497,73752444949314401467441285),(1498,74659139314011080502747269),(1499,69827377872958),(1500,138548934615101),(1501,1148553159809417388),(1502,9298059818841827450941),(1503,9261364533069014925476),(1504,9335115476717939490980),(1505,963869838073323654),(1506,125355601207437),(1507,572013783363952665),(1508,69826371051545),(1509,292763116058705949),(1510,959350843269857414),(1511,69823350874141),(1512,572024229395554336),(1513,8486403092793753395252),(1514,9408979023552426016954),(1515,14647106647829904506884),(1516,14647138180724011745284),(1517,222657480679500),(1518,9371972920119111884869),(1519,17046183999),(1520,7859141737249454235781),(1521,1013431976714764495),(1522,1148541614803321039),(1523,66498890031610683836121220),(1524,9408708773486836179104),(1525,9003002017000365129797),(1526,9002857885867424759941),(1527,4501505510174121058354),(1528,563009333827960868),(1529,3136320334185749331972),(1530,436895897662758937),(1531,9076798001593969074199),(1532,56826302738913760392159300),(1533,29319956358351318570876972),(1534,9076766473646993752159),(1535,382843355748802580),(1536,31131979875570177766735876),(1537,1148557009710989502),(1538,76472970796818191319736488),(1539,7121289990348714803263),(1540,9261373529272213880982),(1541,144131132672245765),(1542,53332488708128),(1543,1148555360442638431),(1544,106113676836880),(1545,138544975421525),(1546,572010485097168925),(1547,572010485097603104),(1548,88859811093664354722414598),(1549,1148557008100319422),(1550,139095536541757),(1551,53332421550112),(1552,4362461201),(1553,46731391868947),(1554,1148540514956067020),(1555,4501496501875354673202),(1556,454889953395154949),(1557,1139544860908814523),(1558,37479061866046405432672284),(1559,69827176439870),(1560,25389360799403214108672004),(1561,887303695062114436),(1562,69825297129531),(1563,1067478469435760805),(1564,73752592536779443454517405),(1565,9408812373322977894601),(1566,1139528917520589001),(1567,1823973793681547270),(1568,454910296977907720),(1569,3726625152843020312601),(1570,69827176415291),(1571,1787975784061992985),(1572,7932996253789706584092),(1573,53332622934041),(1574,117268165960611931365933084),(1575,56631425687559),(1576,4462664967283387205360403575185556),(1577,4624934147632914851794182187778205),(1578,9335043396581295685780),(1579,69827377766462),(1580,68725651243067),(1581,68725651234845),(1582,69827176046639),(1583,69825296998447),(1584,2515249074903823188992562502352900),(1585,103908211408928),(1586,114361021358189),(1587,4575283472122610548785),(1588,1148557009711014095),(1589,1148557006153965749),(1590,549495786166698034),(1591,12953460752),(1592,3542180230654153293840),(1593,12953534641),(1594,1783486482179801134),(1595,4575283472122610548780),(1596,4575283472122811891761),(1597,2361444477154332344336),(1598,486444287844851717),(1599,3320778767723590647824),(1600,1639378441399271473),(1601,7379562373944026071057),(1602,981902929958609095),(1603,9076798001594171465878),(1604,25390246441303524050518020),(1605,25390246441303524251942918),(1606,81915763957782),(1607,3763397025106856566790),(1608,37782953708079925550268453),(1609,68726255427661),(1610,68725651284027),(1611,56631627227183),(1612,382828510462550021),(1613,59380540940324),(1614,30528771529027799841030148),(1615,76773467834405364932804636),(1616,463924644199129120),(1617,563009333827764284),(1618,869298644079050780),(1619,563003286044188704),(1620,4575283473772683313201),(1621,200664764760108),(1622,59380540940356),(1623,122602056810528),(1624,14610258205025279508553),(1625,9408979023552425992373),(1626,37480722140567033904218156),(1627,68723839295520),(1628,69826371149918),(1629,328785314934104084),(1630,436900845800595473),(1631,572025876515348512),(1632,28110329535436439895031814),(1633,1819489987478298665),(1634,2515256504055548257719871319736324),(1635,140203236507838),(1636,103912372674652),(1637,9076798001594171441302),(1638,56631627014151),(1639,9003002018100078477460),(1640,314465183056012789434441646124),(1641,302085782737004513073710735381),(1642,563005484866117705),(1643,1148553159809441964),(1644,454903699236519941),(1645,999917878961684551),(1646,113261375807631),(1647,604183655912936430039030988932),(1648,8412688192242479177875),(1649,139103590383803),(1650,108306794856456),(1651,7822068058931142991945),(1652,53332488609824),(1653,1139548157161939118),(1654,609133602681357536390898966674),(1655,74357129233564152391467154),(1656,9261364504478491115668),(1657,55617265986633109827395657),(1658,563003286043754525),(1659,702630267856863264),(1660,869298094524858513),(1661,968391031363379333),(1662,73752444949314404689027219),(1663,65289669010057028514799751),(1664,9335178500716188377173),(1665,66498484090639526938181777),(1666,1148555360443285679),(1667,140204712829133),(1668,170157800757758147670517743929882518585372),(1669,604181540181999570305777287332),(1670,105011884302433),(1671,138001393885276),(1672,3800484178484821090336),(1673,463924644064911433),(1674,563005485335814217),(1675,9076798002144061571143),(1676,1067478469435760772),(1677,53331616145440),(1678,12027664488512367419431),(1679,32946918275626545650696196),(1680,56631426162767),(1681,1765480330611507246),(1682,1148538315999994054),(1683,454914145603756037),(1684,5172623582532897679568312717508646),(1685,563017030878896181),(1686,1076486768202145926),(1687,136903627546777),(1688,515044718053547161499015979150),(1689,436900846606229533),(1690,8302034751047723458720),(1691,9187451443338951557268),(1692,905307647540011140),(1693,436896997912928321),(1694,564567155955470666312765907097),(1695,1139548161054646492),(1696,76473782561643824523026564),(1697,9335065929974743072916),(1698,139105000005852),(1699,140203236270257),(1700,31133566489239492302807065),(1701,123709689569486),(1702,77078356160953568625934520),(1703,69827377766429),(1704,139102986404013),(1705,65288783476248604302254213),(1706,65288783381671362860032133),(1707,14610226678178284904519),(1708,4990042280206309504225034221305990),(1709,1139547609419669688),(1710,9408708775686396280992),(1711,1013427027637182621),(1712,9187577544126571544729),(1713,7969822190145161560199),(1714,30225949719762040749342724),(1715,4624916815565338378304592417194137),(1716,7859159753297432559764),(1717,53332153073729),(1718,9076770979996407218326),(1719,9408979023550479794357),(1720,130857722839121),(1721,9408979022452310376605),(1722,1148557007496159389),(1723,1067459227311112376),(1724,4575283472122610548773),(1725,1842020078028251140),(1726,232759931426677612220204130308),(1727,20828717869472982687118714755260691850276870693004),(1728,1031445275377049801),(1729,454917444139032612),(1730,8449622216635707965641),(1731,9003024538847128756372),(1732,1121490876490883204),(1733,1139540463198052540),(1734,563003285842878496),(1735,563000535318634528),(1736,1013431976446206112),(1737,1013431976379097248),(1738,52232909922324),(1740,9003002018649834406021),(1741,9187469459386929922181),(1742,85222352937094),(1743,436899746758762521),(1744,238708374383042582),(1745,4685909891720541642781),(1746,140202632265903),(1747,8302025742199402438809),(1748,1013431976714756297),(1749,8117540287063193264261),(1750,549711876332749477534313398420),(1751,1013431976714305681),(1752,8449455562006065258644),(1753,8302034753247350358097),(1754,1148548761964372158),(1755,140202833731774),(1756,8523368657784919343254),(1757,1139540462862344349),(1758,9334921797191528063129),(1759,9335178535359059861661),(1760,9335178527112722653341),(1761,50033618206745),(1762,1031442526463664276),(1763,27204041026120535813177348),(1764,9335065929974743187604),(1765,76473782561666368001384636),(1766,8302034751047723122833),(1767,9076770979996205965462),(1768,1121518367436087446),(1769,9187325324955051303060),(1770,9187347846801680384148),(1771,1121530462063829145),(1772,9002984002601856114836),(1773,9408879927867479834831),(1774,9408960992110882447510),(1775,292768063391268881),(1776,131398552535110),(1777,8302034753246813757597),(1778,8302007727800557535380),(1779,47833118089224),(1780,53330676531248),(1781,1121518367436087431),(1782,1013430876934611104),(1783,1139541011276013700),(1784,328780366661992465),(1785,1139528917520195737),(1786,88517196365916),(1787,121506840191070),(1788,9335065928323797557396),(1789,1130525566757953671),(1790,8302034753247350628505),(1791,1148541614467653792),(1792,69823350931481),(1793,1139536614571647157),(1794,1139516820744904864),(1795,8449599696438547783828),(1796,9408852908468806017232),(1797,9003002018649833898131),(1798,1071986467646464175),(1799,8302007728900203028615),(1800,534838459649385091711076327509),(1801,1139534415481462938),(1802,9408852908469007302810),(1803,140201759989950),(1804,9408852908469007327386),(1805,8302034751047790502041),(1806,9076798003793396162695),(1807,9187469458837173674137),(1808,62871706577752443885592712),(1809,7563957791726800871560),(1810,1139536614907093149),(1811,1148557008569802909),(1812,1117019166727536681),(1813,436884902144081949),(1814,534855084371945943980223701127),(1815,53332488675360),(1816,53332488675357),(1817,4990042282019735149658621567631494),(1818,85770296369245),(1819,9408911464059450671280),(1821,563003285440184388),(1822,9076798003793396162710),(1823,68010047175511386971357332),(1825,140204712960220),(1826,1648386740299874343),(1827,1121531561441165465),(1828,9335065929974743187652),(1829,1148557009039925461),(1830,7859141737249454194841),(1831,1144037465621381325),(1832,1031423831812808851),(1833,68009493773195773224362134),(1835,10884011393588319059984),(1836,4612122903329531928601),(1837,1139510219983585308),(1838,1837528577726980174),(1839,1139514621720789020),(1840,10847149439983603220486),(1841,1842018980395655174),(1842,9335178535359059845294),(1843,29139004497942),(1844,572025878662783005),(1845,563017029805056045),(1846,64382716354892530093203609),(1847,53332622778385),(1848,563000534513369133),(1849,12027736547755672788998),(1850,69824827367446),(1851,463918596079820822),(1852,121504558719036),(1853,35738289143837),(1854,68723839320093),(1855,103912372183072),(1856,69824827367449),(1857,7859258841835083341957),(1858,130298906689572),(1859,184665178586120209),(1860,1148557009576632508),(1861,9335065929424987136153),(1862,9002961468658854166676),(1863,1148557009174192318),(1864,140204712976574),(1865,490936345016475718),(1866,27204004159657838140555282),(1867,1026932878649892999),(1868,9408961008054606422200),(1869,1121531561441140889),(1870,572025879535558743),(1871,563003285574426644),(1872,110016861820443817507520556),(1873,436899746289025041),(1874,130618134431408136),(1875,3579091739247060246597),(1876,53332488675353),(1877,139102985756733),(1878,41210611658986026705938331489403060372),(1879,9261364524271848161428),(1880,9408979023550479843517),(1881,65289410611503914898604180),(1882,30830486416546749686530052),(1883,1013430876733251744),(1884,53332622835737),(1885,4685909891720273322016),(1886,9335174032858675683481),(1887,65289115463598735545761925),(1888,1013431976445812881),(1889,139101979811997),(1890,1148557009912430780),(1891,15101280465),(1892,1837521980522930254),(1894,1783494729120989230),(1895,454892702778163205),(1896,463893304023654407),(1897,9335065932722111774748),(1898,139102919237789),(1899,454914145738465353),(1900,8302025743848065728657),(1901,2048763556029139360751868812107782),(1902,463918595274121235),(1903,604180029024783605412608123028),(1904,38386900045993434027507756),(1905,495452590436966473),(1906,495452590638293065),(1907,4949452701289053704875105606770758),(1908,1139534415615705294),(1909,139103322218702),(1910,1013431976714739913),(1911,1148541614467260561),(1912,54432000286740),(1913,423386199231766547),(1914,255042852133805447216663412740),(1916,8275532633525984684235518795907076),(1917,20771215885574268217015515326938398724),(1918,563017029335531597),(1919,15717068780756244143063044),(1920,41210611658986026595257867047414210710),(1921,10773348927599706152964),(1922,65289927187903518518485139),(1923,123709689569425),(1924,68009936535594184767340680),(1925,53332622811168),(1926,1008928926910300366),(1927,240187571441019956135555612716),(1928,1121515609998917656),(1929,307037240588872628475169177628),(1930,1144037465621504206),(1931,255045268472649515252393877508),(1932,463924642588205063),(1933,16118796218247631997453358877349625888),(1934,5476483349289677751891024563798022),(1935,53330676531260),(1936,69825498456124),(1937,110016824841387825380556841),(1938,21761550277852453192908804),(1939,247606143699950350403966746630),(1940,1148557009912447198),(1942,9335174032859279843512),(1943,572010485164728352),(1944,65288783422205408773849223),(1945,27203819656181702929203204),(1946,563003286044024861),(1947,7121298999746992775313),(1948,626471413061271037147977580700),(1949,454892702778335252),(1950,9408979019155319259326),(1951,954848886466486293),(1952,8302025743298779947161),(1953,67103352950413652806238343),(1954,67103352950436192794558599),(1955,477901076598062975933941399685),(1956,572004986935435337),(1957,247617931981227831982626873365),(1958,47833118089236),(1959,864795044384989340),(1960,1787942797505085444),(1961,15717068780757343856017412),(1962,1783478785128718412),(1963,1648378493358686257),(1964,562996686692458525),(1965,222854899623056136557652131844),(1966,563003286044188737),(1967,990909029500002437),(1968,69824827506713),(1969,454892702644117512),(1970,65289853418943272866545817),(1971,30830929165428868883472390),(1972,314474553411819013518439956524),(1973,13745371881480),(1974,382835107062530056),(1975,454896551270359060),(1976,14905532195049400811564),(1977,68009936535594184767242373),(1978,8302025743848535761041),(1979,1148555359906750654),(1980,55616491367525793297137797),(1981,65289927318509556509859976),(1982,391853304118059033),(1983,8302034749398522790045),(1984,9335065929974877429893),(1985,1842020077893894148),(1986,55531914371117),(1987,1842007985816510510),(1988,31131795439656287464644612),(1989,436884902143983641),(1990,609136020754362200886062203080),(1991,309512213530320782689804173358),(1992,3800484189480675614761),(1993,238717171281231877),(1994,30225949715258441121996806),(1995,68726725238869),(1996,51682885672985),(1997,328789163828871193),(1998,255033179288258360754378522628),(1999,2398315446753254703125),(2000,69827377856572),(2001,572025878662881333),(2002,31133455732189113677299716),(2003,2576175538225075449395465706487852),(2004,90713736257556),(2005,495452590168531017),(2006,382843355748802585),(2007,463922444504735795),(2008,65289853441461269392728214),(2009,65288783381669163635449991),(2010,454896551270432809),(2011,454910297112125460),(2012,55617265986633110162939977),(2013,222852783928994738480156295172),(2014,32989308690468),(2015,572024229798355023),(2016,3726625148993857298457),(2017,572025876515299353),(2018,572013783632502857),(2019,8117378109642684268596),(2022,454917444138770437),(2023,463926292795170823),(2024,103912372183065),(2025,69826370871355),(2026,122405252013124181435760646),(2027,360328106927792153),(2028,68726725271643),(2029,68726724976693),(2030,139104060407869),(2031,436895898468458528),(2032,1819524072808636460),(2033,563017029469773901),(2034,8117540287059636330629),(2036,1139540463197888669),(2037,314466089897991983743378079785),(2038,3726625148993857298473),(2039,67627347927078),(2040,33551012273072582468943916),(2041,360328107062009873),(2042,56631426015279),(2043,53332622876701),(2044,240187571441019951737509085201),(2045,436884902143926289),(2046,436895897461628957),(2047,14647097629632178044934),(2048,391835709247488007),(2049,314474552378742798596153229356),(2050,98531217785703672605704233),(2051,2535548816574977482903601574953004),(2052,122106193546838133239447581),(2053,21460351885657318893985796),(2054,232759024658408804971605827588),(2055,76333683424877185431533958477231237323410161635860484),(2056,454889953395122181),(2057,292768063861006357),(2058,1000283964893958988116212998162),(2059,123616465476733266517180420),(2060,172881721309242597901825944781123163095044),(2061,92369177993301),(2062,1819488887564034066),(2063,1010197157795444621708714450985),(2064,14610258207224705490976),(2065,123314160279890963483697184),(2066,10847144905045612494854),(2067,110621361538169787216412710),(2068,572025878461669447),(2069,37480242601799905253621788),(2070,68726724984891),(2071,140204712976606),(2072,105181121531399714988720156),(2073,1013431426824650909),(2074,68725584339004),(2075,8275532634131037903363990971015174),(2076,123709890871453),(2077,92364815900697),(2078,563017030409134125),(2079,5963751411287831749918539980521476),(2080,319778115947659271),(2081,549493036112388155),(2082,30226798265470439806533638),(2083,2251570318184616980513075425771526),(2084,15033163863),(2085,68726725025851),(2086,3689740674640413638676),(2087,990898033041326204),(2088,9335083946570127753244),(2089,67131490230869530513710367312277798918),(2090,1000293637481139055464473378866),(2091,252569993078353982955446124548),(2092,125906966872128),(2094,88255274414892394825711620),(2095,1876040),(2096,819272),(2097,15052948534847936733253),(2099,499925950071644168),(2100,122106193677446370723889181),(2101,292763115253374996),(2102,3726535066004918345748),(2103,4685936917165657014311),(2104,1639378441399271485),(2105,110016824868395679249367060),(2106,727942293410951764140672450566),(2108,564567155955470666312765874204),(2109,1646694),(2110,125351171366981),(2111,1148541615004565708),(2112,247614304797882069476091936772)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2756144,get4 s2756144 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2756144 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dea3f2c3870e5d 0x268429a85750972 0x11042f585e90bba 0x1dee81d87e30872) (w 0x10ec22f848b1109 0x12425c85351336 0x17742068a7e8fc7 0x24cc29a85750972)) (q (w 0x23dc7138956881b 0x210e48f894f12aa 0x35ac148830f0a1d 0x2a2c4398015003e) (w 0x22162ee84b91076 0x1f8c20688431a76 0x268429a85750ef6 0x3b22206c5eb0bd2))) (q (q (w 0x41e23bdc0491f06 0x1dec26c866f03f6 0x17ac2ed85350aea 0x40ec46d891d0d16) (w 0x8a469e477b9342 0x1034220877a9087 0x15d402490808ef7 0x34ee11488f494ff)) (q (w 0x1ab47b34d3d884e 0x34f41f587b509c6 0x7c148828d0602 0x32941b58a7f002a) (w 0x24742ba804911b6 0x17a42ed904e94ff 0x23cc3be8dc09a7b 0x34f449789311252)))) (q (q (q (w 0x10343bd87e314fe 0x14d42ba89a12076 0x17a42ee84b90bb6 0x15642ad852b0bd6) (w 0x2a5c215440d8a6a 0x1b5c296452b8f46 0x2a12296c7a518aa 0x1dee09185e50bea)) (q (w 0xa42143c011050d 0x24f23f1c0110036 0xfd483748f3942e 0xc24414881f204a) (w 0x6c3f1828d0606 0x2d02494c0490022 0x24a47a981b7037a 0x103481d8933186a))) (q (q (w 0x268429a85750092 0x24ec52a88f4925f 0x34f64a28a7f8efa 0x365e22f8c71092d) (w 0x23d41158a0d126a 0x250c2f985e31276 0x1f8c1878d3d11b6 0x15542ed900d0022)) (q (w 0x1f269ec5350aea 0x9c4661828f01ae 0x11a40fb83f107da 0x1dec26c84e508be) (w 0x1f343eb87df103a 0x48c0db81bb0366 0x15d402480eb1a7a 0x24cc0d9c9a10a6a))))) (q (q (q (q (w 0x6ee206903b125e 0x136463c8c7d1cb5 0x2982497c9431ad6 0x31e646d88f506d6) (w 0xf54701852d11cd 0x370640e90249a7b 0x17cc2f1904704f9 0x6c14680491286)) (q (w 0xd04206900d0022 0x40ec4d085350aea 0x40343f1830118f2 0xd040dd840d2076) (w 0x34f41b58b7898f3 0x15542ed810707aa 0x16b44b24d3d8a6a 0xdac3bd819508be))) (q (q (w 0x34f44c488ed046e 0x15d40248c790bee 0x26840dd815301d6 0x1034083903b0a6a) (w 0x80483441bb8682 0x1243eb893318f3 0x27ec7084d3d8aea 0x15d42ab805f0916)) (q (w 0x3ac69e49fb8a6a 0x6ec2ab801d1ea6 0x268429a85750092 0x34f681d8341081a) (w 0xef4701c2e71051 0x2df413e899f18b6 0xdac11b83669c23 0x20a2713c8db1276)))) (q (q (q (w 0x40ec7134e39860a 0x34f41a0840d020e 0x395670888ec9c83 0x118c356827d12c9) (w 0x1f12765c283204a 0x417434586931572 0x16b402f8ecb051a 0x54c11b81950322)) (q (w 0x14d42ba80490aae 0x1fa470147c59342 0x262413e899f18b6 0x2df44a147c58f8a) (w 0xa4411f835d073a 0x54c11b819100be 0x38444c44e0386d6 0x20741a087c51c06))) (q (q (w 0xdac3eb88170f9a 0x15d402487cf1caa 0x34f472089a10a6a 0x15d400e80491ea6) (w 0x14d44d080eb0aae 0xd0420681072076 0xeac1a841bb8376 0x102457747c58482)) (q (w 0x7c1a783510522 0x285c4734d3d802a 0xd341238e03873a 0x34f440d8337069e) (w 0x1242ad84b90f8a 0x23644d085350aea 0xb944144e118bb6 0x1ed41a483ab0516)))))) (q (q (q (q (q (w 0x1f5c66183f50826 0x390609381130f9e 0x1247208e110ab1 0x23644d085350aea) (w 0x34f440d4e11986a 0x206e2ad87c50972 0x6ec81d8e1111b9 0x3d4c3eb8c789a7b)) (q (w 0x30d407580491252 0x6ec81d840d123e 0x24a64d085350aea 0x31e612082b306a1) (w 0x20a2622c7771889 0x129a708cc7918be 0x1ed43d984e30eea 0x1cac7c28f949cab))) (q (q (w 0x9041a783510522 0x384472a83f91052 0xad41484e11988a 0x156c25c8e109d97) (w 0x1243ec87cf0ab2 0x38464d085350aea 0x395277bca17129d 0x3cae1818409105e)) (q (w 0x1ed43ba84e32055 0x9c41474f838f66 0x207c222848b08c6 0xfcc7f0882910b2) (w 0x30d45898f2b1f06 0x9041ce8ef71e57 0xcdc1a7834d048e 0x26842ba80491c22)))) (q (q (q (w 0x156c25c85db0f12 0x285a77bc5350ab2 0xd444a78fc9873a 0xc12284411036) (w 0x15642ad85db1dee 0x268429a85750092 0xb5c1e78a169def 0x91c120894f1052)) (q (w 0xaf41e04fcb8c2e 0x2bba7f3c69b114e 0xf04414834b07f2 0x1b843905047908a) (w 0xc0418588c30a5e 0x416e14f86f520ea 0x1ebc3938fc90695 0x3f9c4a7904720b6))) (q (q (w 0x1242aa8c451f96 0x1e244d085350aea 0x49447b8617108a 0x118c50689469f93) (w 0x27ec6228fcb204a 0x23dc52286171f92 0x268429a85750092 0x30d472049fb824a)) (q (w 0x20743e789fb1c83 0x15d402481130f9a 0x3bdc09389a10a6a 0x3d2c3ba872e93f7) (w 0x14d421c84351122 0x39044a64fc98226 0x34f44948ef713f6 0x268429a85750092))))) (q (q (q (q (w 0x7421c90569253 0x6ee0dd891c93f7 0x34f612390731129 0x22441ed85e511a9) (w 0x34f44738445142e 0x1243ec885b113e 0x176c3c489a10aea 0x14d42ac855b0972)) (q (w 0x110470183509c83 0x26840af8e41048a 0x14d42ac85db0ab6 0x237c36088e89c07) (w 0x15541238ab51936 0x285c47382470d36 0x3fa436b861707b6 0x40ec701812511aa))) (q (q (w 0xb7c8334e038a6a 0xcd441483f90f6e 0x21bc2df82410e5e 0x3e542318891204a) (w 0x156c25c8d3d1aca 0x1f6444f87cf0ab2 0x15d402487cd103a 0x23ca3dbc9a10a6a)) (q (w 0xd34123886f873a 0x1e243db8337069e 0x390629a85590bb6 0x914220886f06a1) (w 0x15642ed855b1c82 0x16b4569486f8a6a 0x326a720c2370326 0x17c81282911902)))) (q (q (q (w 0x1a2c44f843f1c82 0x228460e88a69def 0x91c77b8c1d8aae 0x23e277bc7890a6a) (w 0x185c4794fcb8d92 0x3f2e49e8fcb07b6 0x23d2823c1251f92 0x155c2ed88f307b6)) (q (w 0x4941a3904711e7 0x49c3e6881d1dee 0x1240838e630226 0x26840a985350aea) (w 0x122c2319024a08f 0x3bdc0928fcb20af 0x44c09387cd103a 0x15d402481071cc6))) (q (q (w 0x23cc4d081530a6a 0x41c0a98ef7208e 0x1f3440e8e63024a 0x14d42ba8049024e) (w 0x21be43781131342 0x2d52479c0d71e49 0x21bc7014b558872 0x1eda437c1bb1252)) (q (w 0x91c220834f066e 0x24ea3dbc5350ab6 0x3cac4aa486f90de 0x12e44d085750092) (w 0xd3429a85590ab6 0x178c1d390029253 0x384419b834d1252 0x15d412282470482))))))) (q (q (q (q (q (q (w 0x14d42ac855b0972 0x178c1dc90029253 0xcdc19a881b12aa 0x124494834f06a2) (w 0x156c25c89a10aea 0x2682494c5350ab2 0x17941e04e0382be 0x4094356882704fa)) (q (w 0x20a43e9881f1082 0xa4419a82d918f2 0x541a78351051a 0x26842ba8049048a) (w 0x14d42ac855b0972 0x3bdc7018e109def 0x172a494c929080e 0x7ac271886b0bc6))) (q (q (w 0x1dbc4cf827d1dfa 0x49c08987cf1286 0x14d42ba80491252 0x6ee43781bb1342) (w 0x1ebc80e84e310cd 0x4092437c72715de 0xa344148827103e 0x380e0f0866e9253)) (q (w 0x266c3568c7f0f6a 0x13647014f2b933a 0x208c41e8e039caa 0xc2c7959025103a) (w 0x317c2f38c451252 0x1f8c14685570806 0x4034008801d0036 0x14d42ba80491fee)))) (q (q (q (w 0x6ec81d840d1342 0x26744cd8a8a9e57 0x1ddc1c087b29f97 0x3f8417287b4a007) (w 0x122c62f83c1051e 0x3d9c4338a1d1092 0x17a42f385dd1d92 0x4064423501da006)) (q (w 0x400c80e84e308be 0x384419b834d1f96 0x15d402482450482 0x17742ad8a9d1342) (w 0x15642f487b70bce 0x3bdc70847b78a6a 0x1edc1a783371036 0x14d42ba80490ab2))) (q (q (w 0x380c76447b79342 0x12cc72a481b8bce 0x155c335866703c2 0x1243db8e631036) (w 0x3cac4d085350aea 0x390c56941bb8376 0xfc420947b7928a 0xcd41a188291986)) (q (w 0x224443885bf0e5e 0x1f3c3eb8d6508c6 0x12e429a8245048e 0x3c94148481b8092) (w 0x20746618c2120ae 0x1f3c3e687d71052 0x170478e48478092 0x103c49487f3094a))))) (q (q (q (q (w 0xb64661830f0812 0x211c00a828d0522 0x206c1a78351066a 0x1fce02484b90f8a) (w 0x22442f187b71285 0x9141238d65090e 0x1b7a40dc4b90bb6 0x359444a8f850f22)) (q (w 0x1f3444f881d20ae 0x15642ad84b90fb2 0x268429a85750092 0x380e1a7872b06a2) (w 0x21042f285e30781 0x31e416c87d31252 0x380c00a828d0522 0x206c1a78351066a))) (q (q (w 0x15642ad84b90fe6 0x268429a85750092 0x215c22f84449037 0x17f444088871076) (w 0x219c43848818972 0x1a12701c45f08c6 0x1114545885108d2 0x22043c7872f1c06)) (q (w 0x219c82a48818972 0x206a708c45f1c06 0x40ec20689a102be 0x82c208481b8376) (w 0x20a414783f11e4a 0x3bde3eb87cf1986 0x1aac77b83ed0721 0x17043978f4b10e2)))) (q (q (q (w 0x44c3eb85350b7e 0xd1c1208247024e 0x300477b4f2b8692 0x239c506895e9def) (w 0x239c480822b1306 0x8ac06050199306 0x262c48384af13fa 0x3514721877f11de)) (q (w 0x16fc43f49fda032 0x40661a5872f073e 0x24ca80ed071114d 0x21aa823c8f507b6) (w 0x38e282ac5f30bc6 0x185c480430b8616 0x185c47c4e399306 0xafc77b505b92ba))) (q (q (w 0x1f5c19a83451986 0x239c720894ea0cb 0x3b4c4a650679306 0x41a61128f1c9da7) (w 0x236c49d8e411265 0xb64792828c9c83 0x41be3e788290616 0x9c27dec3a71f79)) (q (w 0x31b6151838718da 0x20a2838cf252049 0xa3a839c3ed07e2 0x7dc05b82e31e4a) (w 0x10441d081b11052 0x41d63e790730402 0x24f282cd059129d 0x122c4fd50778d92)))))) (q (q (q (q (q (w 0x217449949fb88c6 0xef41d48828a0f3 0x7fc06b81e90382 0xa441458f2504d6) (w 0x1b044a843a98f9e 0xa2424b5081928e 0x41cc2fe8413096a 0x49412083491e56)) (q (w 0x420e2aa8e631116 0xa2c20983f104e1 0x421619a83451986 0x398c29a90832032) (w 0xe4280ccf4b08c6 0x3ad4841c6ff1fde 0xa0c1818cc303b2 0x17f420984150942))) (q (q (w 0xd1c1a48f2b20e6 0x49c3eb87cf0482 0x398c44588ab01d6 0x40c2795c1250092) (w 0xd1420d50318942 0x3c94355820b0e5e 0xe42843c2910516 0x330c839839f066a)) (q (w 0x16fc2e090870612 0x3e72844c7d70f9e 0xd2c1d5839f1986 0x17f426084bf20ca) (w 0x40c475a87d72112 0x49429a90191e56 0x398c44587d70f9e 0x12409387cd103a)))) (q (q (q (w 0x40b466144c181d6 0x3cae83986dd0826 0x3cac12090850695 0x40d42f984a708d2) (w 0x1f5c3e784c1075e 0x1f3440e8e63113e 0x13060758049024e 0x1f541d783ab0dbd)) (q (w 0x130412388a1114e 0x124731889f0aaa 0x1de466184128983 0xd24397889120e6) (w 0x10d482b8241068e 0x1f5c3e785351e96 0x3cae09387cd103a 0xa8c14181d92105))) (q (q (w 0x41cc77b8413082a 0x1f3c12083470692 0xe7c4234ef781d6 0x41941a588478756) (w 0x12ec25e8eb51dee 0x49c7958d650942 0x12473188ab01d6 0x421466190869def)) (q (w 0x211c1a58727066a 0x155c77b8247156a 0x20743eb85350982 0x3ac02481270f9a) (w 0x125c03b90688983 0x17f4151838b096a 0x222c2df887f071e 0xb8417181f68b7f))))) (q (q (q (q (w 0xb7416d81f6908f 0x3c7277bc8470516 0x68a78ecef707f6 0x1dc1128f1d0b82) (w 0x1cbc19a8347204a 0x118c7a590550b7e 0x398c29a857508be 0x203440287ef1096)) (q (w 0x49c3e6881d0f9e 0x7da2dfc555024a 0xc2c16e82db044a 0xbac0f080d685bb) (w 0xb741478f25016e 0x20a40d1872f0d52 0x2034402887f1802 0xa3a05bc0490f9e))) (q (q (w 0x1aac0f481d911e6 0x23ce024872f0722 0x35611281df01a9 0x3540fb80db0179) (w 0x1c8c1c786b1050a 0x1f3c40687ef11e6 0x36e15180491d6a 0x1cbc79286ab051d)) (q (w 0x7840f6838b01ae 0x12475a86ff01b6 0xa8c81340db8546 0x7840ec839083bf) (w 0x7b40f4839083b3 0x1c8c18981d901a6 0x36c141828903be 0xa2a05bc0b70546)))) (q (q (q (w 0x3c72069cc0120de 0x34c15f830b044a 0x212c19a83450346 0x1f3c40688050fde) (w 0x1cbc355828a81b7 0x7661e0887f0566 0x33e06780c903ed 0x41143558f250516)) (q (w 0xe1c1c083850e5e 0x35606a884683bf 0x12407585bf20c1 0x268429a85750982) (w 0xb7406a828e83db 0x1cbc2e487791052 0x224412083470146 0x12247a5843520ae))) (q (q (w 0x1f9c09285350916 0x1f3440e87cf101a 0x3560758049024e 0xd1c1a4879b016d) (w 0x1f3c41a88ab0482 0x2de07580491d6a 0x211406983b903b1 0x36c1a581df0f9e)) (q (w 0x12ec25e8eb5016e 0x359425084a30966 0x398c0f6855701aa 0x13040758049024e) (w 0x4944d085350aea 0xa8c1c09068816f 0x17f47f380770b82 0x3fb482a90250faa)))))))) (q (q (q (q (q (q (q (w 0x117c2318439156a 0x211440687ef0a6a 0x1e4481840d5848e 0x228452788a71d6a) (w 0x222c09381250aaa 0x17c72040db9cc6 0x91c345902503b3 0x36c2ab810702a6)) (q (w 0x1f3440e84c101aa 0x49c3e78e631116 0x1240dd80b7024a 0x206c4d080eb0aea) (w 0xa420efc5352076 0x326c06982b503b2 0x41c0a982470d16 0x130406a80db0aae))) (q (q (w 0x398c44587cd103a 0x2dc09281270f9e 0x3ac2ba80490376 0x14d481d881b1342) (w 0x33c79240db83be 0xe041c28a99051a 0x36c19a834b18da 0x130405b824701aa)) (q (w 0x1f3c3e6888b103a 0x40ec09281271cc6 0x12440d80eb0376 0x2de4d085350aea) (w 0x409418784b51cad 0x4400d87e3092e 0x27ec2ab877b201a 0x33e29a845f08c6)))) (q (q (q (w 0x41cc66183a10829 0x8043eb87cf20ea 0xc241d8841a81ab 0x403410080d501b7) (w 0x14d42ba804901d6 0x8d453540d59342 0x236449088bf0b5a 0x155c18781b3124e)) (q (w 0x33c06a801d0fc6 0x54c08381bb2076 0x15d4024881b01d6 0x33e05b89a10a6a) (w 0x117c4fd877b0aad 0x17dc42e40d58a6a 0x6ce80685db1266 0x7fc06b81e90381))) (q (q (w 0x1cbc355828f1e4a 0x20ac3cd8eb510fe 0xae425084a30966 0x359415082b70576) (w 0x1f5c40b87d904a6 0x7fc0fb41d98092 0x2e6c79282e705d2 0x68475a8c01051e)) (q (w 0x77e3e78829094a 0x1cba0f6c46920f9 0x40540ef82b98ef2 0x1a4421f81ed094e) (w 0x1f640ec868b0486 0x76629a80490fae 0x1d4c1ce89d313fd 0x7a44a181c11c4e))))) (q (q (q (q (w 0x12f475a80d70752 0x359483384a10966 0xa4479281ff00be 0x54c4a289330092) (w 0x7a43458e4083d3 0x54c0ec829100be 0x405415c882883b3 0x1f6475a84a7192e)) (q (w 0x7b40f4c7d70f9e 0x3c0c3458691087e 0x1f5c40b85350562 0x21fc822872e83db) (w 0x41bc18587e91e4a 0x1f5c3e787d91056 0x1f3c41a83128573 0x1cbc0649044857f))) (q (q (w 0xe041c1838703ee 0x67c15f81ff0382 0x12f415c82a10546 0x41f2064cd650946) (w 0x1f648378807203e 0x7a20cfc43f0d16 0xa8483e84690d06 0x324345843f033e)) (q (w 0x6cc2ab81d903da 0x3ac083900d01aa 0x268429a85750092 0x129c41182708193) (w 0x236a06ac45f08c6 0x176c499819f90d2 0x324091801d0aae 0x14d440d81bb2076)))) (q (q (q (w 0x359205bc0cf016e 0x3262ac855b0972 0x1e6a067d0630aad 0x1dc466941b38976) (w 0x7662fb8535206a 0xd320f4cea70aad 0x224419b8e110fca 0x156c0f6c5351c06)) (q (w 0x17742f38ec91cc6 0x7a415cc45f0a6a 0x14d44d085750092 0xafc2f481e8857f) (w 0x21f20f4c5350aea 0x215c1cf840b0d0a 0x11141a6866f10a2 0xcdc4ce84d909c6))) (q (q (w 0x15d43f988850006 0x179c2ee89a10a6a 0x3e4a15fc1e90aaa 0x21c216ecd651f2a) (w 0xf041c3872f1f96 0x216c42c82411092 0xcdc222834d069e 0xb6449443858006)) (q (w 0x31e41a7828d066a 0x35947ca82dd048a 0x2a742aa82bf070a 0x268429a85750092) (w 0xafe2f385dd03d2 0xb763e7820f2041 0x15d402480eb024e 0x156c4d083858a6a)))))) (q (q (q (q (q (w 0x9c21c3c535057e 0xd1c0d1828b1dee 0xe2c0fb43a9866a 0xea4397887f071e) (w 0xd1c151887c8753 0x3c94147829104e2 0x1c1d481e1041a 0x1f3440e87cf100a)) (q (w 0x138c272887101d6 0x12407587d7133a 0xc2c83843a98aea 0x20743e78335068e) (w 0x834189430b8f9a 0xe2c15082a303ee 0xc2c397887f071e 0x1f5c43887cf106a))) (q (q (w 0x267427283a901d6 0x49c73183871d92 0x2a742ee82bf0ab6 0x268429a85750092) (w 0x12cc33342bf83d2 0x155c07581271aca 0x15d402482bf0ab2 0x2dc0f489a10a6a)) (q (w 0x3be215fd03b0376 0x49c73184d90966 0x17a42ac85570cce 0x15d402481e9057e) (w 0x2dc0dd85351342 0x15d44978fc683d3 0x4034008801b0522 0x176c0dd903b0a6a)))) (q (q (q (w 0x2dc2f585e90bba 0x241215fc1e9081a 0xdac2188b790452 0x3f1c4998ca511b6) (w 0x6c14883010a6a 0x155481d900d0022 0x176c15f81e9081a 0x6ec05b85eb0bd2)) (q (w 0x80c2598668857f 0x7407589fb1aca 0x15d400e900d0092 0x40ec29a89a10aae) (w 0xafc0f4840d016e 0x15d400e900a83d3 0xafe29a89a10aae 0xcdc3ec889f1a79))) (q (q (w 0x179c2f4830b8882 0x91c2ac855b069e 0x15d402482dc870f 0x228216ec9a10a6a) (w 0x227c2f38555203a 0x268402483871cc6 0x40921c5c5350aea 0x1efa1c7c291203e)) (q (w 0x1cc425789a50e06 0x23d48238ec30f42 0x24cc4a289430efa 0x3c8c2dc86d7055e) (w 0x136473984a71936 0xe3c792820d0cd2 0x207444f8865048e 0x2a740dd80490f9a))))) (q (q (q (q (w 0x49c08982dd1cc6 0x15d44d08049070e 0xe2c2ab843f156a 0x7a429a903b016e) (w 0x129c1d3903485bb 0x1b6c26c8e7301a6 0x324c5f88ab50cce 0x44c43282dd0bd2)) (q (w 0x1241c381271cc6 0x14d412389a10aea 0xb760f480b72076 0xb6402487ed1901) (w 0x3f3463e828d0d06 0x4034008801b2022 0x2dc81d85e70bd6 0x268416e840d03d2))) (q (q (w 0x7021c3c5350aea 0x1de40ef809f1f0a 0x407c80a81a10e5e 0x39cc253850f0d06) (w 0x1f5c101866909b2 0x1243ec887b10ca 0x6861b5835c813f 0x2dc55a81bb013d)) (q (w 0x155c220900d087e 0x14d42ba81e9070e 0x10344d080eb2076 0x764799409f85ba) (w 0x155c15f86670882 0x12404f85e91926 0x14d44d080eb0aea 0x10340f480b72076)))) (q (q (q (w 0x41ac2fe409f85ba 0x20fc3ec8887048a 0x190c0af8161094e 0x25942808ff2816f) (w 0x36bc506867d11a2 0x706721893c8377 0x11940f641d98bb6 0x263c36481df92ca)) (q (w 0x365405b857903b2 0x14d42ad85590972 0x3ea45e040b78c66 0x7a63708a17073a) (w 0x10cc05b89991322 0x14d42ac855b0bb6 0x7b6364905a816f 0x5843ec84a7086a))) (q (q (w 0x190c0928113024e 0x119444842dd8c7a 0xb742bc8387886a 0x416c08985350c7a) (w 0x24f472181250d92 0x14d40ec85570c66 0x15e40b08e6283b3 0x14d421a8387094e)) (q (w 0x16b46c842dd8226 0x190c31e82dc8717 0x23442808b9485bb 0x155c2ed8daf0cfa) (w 0x8ac1c5896505ba 0x49448286270a6a 0xe3c3198988871f 0x2dc0ec83a991da))))))) (q (q (q (q (q (q (w 0x12ba0ecd03b013e 0x1e7c28b840d8efe 0x185c11582ed0cfa 0x12942af898a894b) (w 0x264448387530dc2 0x4940ec88ef1332 0x189c81d8571016e 0x222481840b7813e)) (q (w 0x31dc1d6889d0c5e 0x1f141a887d50dbe 0x14d42ac88951b2a 0xfc82041d9848e) (w 0x398c252c1610af2 0x14d4321863d094e 0x3074123843f0983 0x7641d4c3a90a6a))) (q (q (w 0x2de05b903b013e 0x2de05b8645013d 0x6ea0ecc1e91279 0x262411b838b03be) (w 0x10cc0ec895511da 0x36542ed84b90c66 0x189c29a85590ab6 0x27f40f68e388377)) (q (w 0x18f416e8a8b0962 0x76609281270c86 0x77e476838f1311 0x7040ef41d983b2) (w 0x14d40ec85570bb6 0x19140dd8633128a 0xd3c3ea830a8377 0xea412385590ab6)))) (q (q (q (w 0x2dc0dd8247094a 0x2de29a903b013e 0x12520ddc1610af1 0xedc1a841d980ce) (w 0xcdc3ec41df8482 0xd3c2208e5d03db 0x91c2ac855b112a 0x3dda185c5350c86)) (q (w 0x190c253438f8e02 0x16fe19b87d90753 0xbae144828505d5 0x22042bc86431b8d) (w 0x17a45d885bf069a 0x156c6ca85590be6 0xc1428845bf8a6a 0x21d41348495051e))) (q (q (w 0x20f450e846500ce 0x227475045c19516 0xec24a844510b2 0x170427084db0af2) (w 0x90439383350686 0x21644384343894a 0x11c24a86b5088a 0x15e426d84e70076)) (q (w 0x1e3c44085c10e5e 0x9041a1834d074e 0x17a45d885bf094a 0x156c6ca85590be6) (w 0x24a424043438a6a 0x1cac19a83b905b2 0xd3c1a8828d0522 0xd0c0008245002a))))) (q (q (q (q (w 0x15642ad8d950be6 0x12ec26043438a6a 0xd1439385550f32 0x17cc2604481868e) (w 0xd1c24085570b7f 0x1b721a3c3430a6a 0x17063cd84818976 0x35a2e4c3490f35)) (q (w 0x1f42bc82e303c6 0x41bc812846f0516 0xe9c1dc882d01a6 0x1f743eb85c90696) (w 0x12f43e6881d0f92 0x111425084b30976 0x398c42d886505ba 0x14d41a38113024e))) (q (q (w 0x2a2a069c3430aaa 0x1e6a16ec12705ba 0x111442c889d0dba 0x136c2bc803b092a) (w 0x155409382dd09c2 0x14d425283490482 0x12941a490350366 0xd0c29a855501a6)) (q (w 0x34e81d809f016e 0x124a16ece630751 0x401a1d4c46500ce 0x106a237c5f30606) (w 0x11bc250c41303ce 0x7c225ec64308df 0x68c18282db044a 0x21b43978773143a)))) (q (q (q (w 0x12c2358045051e 0x202c0b08579007e 0x14d482a84a7101e 0x190c2f985bb0bd2) (w 0x9041a482dd097a 0x155c2dd85f30b7e 0xd0c089834701a6 0x2dc5d8809f2076)) (q (w 0x130418540458a6a 0x1141238c93094a 0x11605b809f0a6a 0x40fa05bc64320a9) (w 0x34e2bc8b870916 0xc1622287d901e6 0x804185c64520f1 0x221c2ed85fd037e))) (q (q (w 0xe341c18633107e 0xc1400180191056 0x129c40b882110a2 0x12e46ca88671076) (w 0x190c29a85590ab6 0xd0e40b8918837f 0x111427084db03b1 0x12941a1885910ce)) (q (w 0x12e40df80050002 0x14d42ac855b1b2a 0x3da0dfc045013e 0x214a0cec19d02be) (w 0x9ac1848cc3168e 0x64812828d0522 0x6743ec801f002a 0x129c81588210402)))))) (q (q (q (q (q (w 0x6fc32184b910ce 0x15642ad809f1b2a 0x11940dd40198a6a 0x205a0cec0011516) (w 0x125482e844510b2 0x136c2bc803b008e 0x15e20ddc00109c2 0x1194033905d008e)) (q (w 0x6ec4338a8b102e 0x176c18541bb8002 0x156425c81bb0032 0x27c022855b1b2a) (w 0x6604f86330a6a 0x40120dfc5db1f8d 0x584781857908d6 0x48c3bd84a50752))) (q (q (w 0x40ac40b885f0222 0x155429a8867107a 0x7060e08c9e83b3 0x176c0e085f503b1) (w 0x6fe0df86430b76 0x18f432181bb1509 0x205c41080d28383 0x2f6c0dd8a8b01d6)) (q (w 0x18f4321801d0382 0x34c21a906081a7 0x6fc2ab853503b3 0x24d20dfc5351286) (w 0x4443bd430b8716 0x27c32281be8687 0x27c3198019008a 0x1d8c3858a808033)))) (q (q (q (w 0xd1e0088496837f 0xdac11b8b530855 0x6f40db84148707 0xd1e25a8346837b) (w 0xe361408633013d 0x15e4023803b20b9 0x6c40da81f08753 0x122e1b588da8363)) (q (w 0x20ec40a84e10751 0x409487f70ffa 0xaf436e43a9800a 0x10bc1798ade897b) (w 0xbce1b582370706 0x236c49d82370615 0x11406984351266 0xa0404f8627011a))) (q (q (w 0x14d42fb8557071a 0x8a411b88fe8617 0x2d4c17987c28983 0x251449d88db0982) (w 0x191448e89330916 0x189c022808d0616 0xe340838281013e 0x23d2179c2810032)) (q (w 0x176c0cf430b8276 0x23429a85591666 0x3a7c4998281008a 0x67e140801905e6) (w 0x34a179c75b135d 0xed42ab879b0976 0x11404f85350bee 0x3d4a069c19f0502))))) (q (q (q (q (w 0x76404f45bf82c2 0x14d41408557008a 0x11bc18484a083b3 0xa2c355887088df) (w 0x1e3c66182530e5e 0x204c23783a30766 0x15e4270905510ce 0x14d477f8f5301de)) (q (w 0x16ec0cf808d008a 0x94e2f98281013e 0xc0c18486431a11 0xea412987e30943) (w 0x14d40ec85bb0be6 0xa040468045013e 0x34e069838d033e 0x215418288810af1))) (q (q (w 0x129c40b882102be 0x190c5ed81c110d6 0x190c23741bb8376 0x36542ad80450376) (w 0x17cc5998e9f013e 0x67c29a80d30ab2 0x128414841bb8502 0x2ccc74f801f002a)) (q (w 0x34c2ac85f30ab6 0x14d4140809f033e 0x6614080190376 0x34e147803b0af1) (w 0x6c42bc82db2009 0x1f3c05d8fcf02c2 0x2ee4358a1d10c2 0x1a3425285730e5d)))) (q (q (q (w 0x67e2e28fd90d26 0x90c34980bb0f35 0x316c43587cf094a 0x27c022819f0c86) (w 0x324c09181110502 0x14d42ab8019156a 0x290c1c540bb98b6 0xefa0cfc8d9159a)) (q (w 0x325c14541b19f0a 0x7064138a1d0377 0x3d9a0ddc8270375 0x3d4c2bc84e10382) (w 0x1dcc34986db094a 0x27c81a87970f36 0x324c140808d008a 0x14d42ab8441156a))) (q (q (w 0x1dcc0d841c18032 0x3bc7b386830e5e 0x21242bc8129000a 0x21ac25385bf0ff6) (w 0x1cbc0778efe83b3 0x3f64349868d094a 0x190c0ec42538b8a 0x11404681c104a6)) (q (w 0x324c05d8281013e 0x14d42ab8441156a 0x2ee29a85590032 0x249c4a6884311fd) (w 0xb840f841d991ca 0x7d60fa828b05c6 0x8940fa83131831 0x1a0c8128f6700ee))))))))) (q (q (q (q (q (q (q (q (w 0x3bc076872f1922 0x20e42bc8129000a 0x16fc3fd881f101e 0x1e2c2dd886b094e) (w 0x20820fac6430db6 0x3f34341902517b6 0x7d400080110036 0x17cc04f85351946)) (q (w 0x11400c85e90bee 0x2ec2aa8281011a 0x89405e81f083eb 0x32c06881f0817b) (w 0x2f45ca8077051e 0xefc151838118da 0x1fd44118849101e 0x15e427090371ece))) (q (q (w 0x14d400280eb01da 0x1cac2f9809f0b76 0x1a6c12186950d06 0x17a42fb85550f22) (w 0xa0404680450176 0x190c41d40bd8032 0x31f405e81290fee 0x27c2dd81f50f22)) (q (w 0x11400c85f70be6 0x2f605d8281011a 0x6c7e686832049 0x34609480010022) (w 0x1cbc19c81bb1059 0x1a0c34b878b0db6 0x3dc0ee80d68377 0x1f417487270a1a)))) (q (q (q (w 0x6c41478b9b0f2a 0x141518c9704d6 0x410c81640d78d06 0x28c06b8a1d0ee6) (w 0x1a0c0dd82430d26 0x1fac43985791ece 0x20ec0af87e11092 0x16ec43584a710ce)) (q (w 0x1e2c61340a3800a 0x3de3e98c4c81af 0x17cc04f86430145 0x2f42ad84390882) (w 0x2ec2f485f70a6a 0x64140808d008a 0xe2c42188f88147 0x42040cf88db0982))) (q (q (w 0x3f3c21c868b03b2 0x27c313886b0f9e 0x1104140808d008a 0x16ec05186430032) (w 0x2f42ad85f3013e 0x176c2f485f70a6a 0x1f2051c2810176 0x2e6c14782e71ff6)) (q (w 0x403c417800504d6 0x1fec66183b30252 0x325422081c10fc2 0x3d542538867156a) (w 0x18a42f48e3b1d3e 0x11404f85350c5e 0xa0400c8c93011a 0x308403e828e8177))))) (q (q (q (q (w 0x219c50e87e11986 0x1f67b3882710d6 0x14075857909c2 0x138413480d2817b) (w 0x1ffc41d87d31986 0x2f40948eff0fee 0x70422083b304a6 0x271455a8557192a)) (q (w 0x11404f808d0a6a 0x2f614080191926 0x90c349904b00f9 0x57c2bc8f670376) (w 0x190c00285bb10ce 0x324c04f808d0a6a 0x110405180bd0502 0x330a03ec0190872))) (q (q (w 0x15e434990052096 0x1f3c0b08fcf094a 0x190c435886710c2 0x14d4220843900fa) (w 0x2f42dd80191926 0x1f6140809f0146 0x1a0c0dd8c910d29 0x104c17080d481a7)) (q (w 0x79c1c8419f8516 0x1dc0cf90531986 0x1a6c812878b0f22 0x1fd4435881f10ce) (w 0x16ec2708f67094e 0x365c37d82ea833f 0xfc4610841903ca 0x328c1d18a1d1986)))) (q (q (q (w 0x3d9c0cf82431922 0x138443388a901a6 0x3ac07780ed0af2 0x342069c5bb000a) (w 0x34c05b87fb103e 0x11429a807d0ab6 0x2ec00c8c93011a 0xa0404f80a3017a)) (q (w 0x1f6140809f0c8a 0x404c14582e11051 0x1b6c252906f0f9e 0x1e6c08881230d26) (w 0x316c5998ab50aae 0x14d403e85f7076a 0xa040518019011a 0x28e393879480fb))) (q (q (w 0x24cc4a18e271239 0x14d42ac81070c66 0xa0404f808d008a 0x176c83c40b780fa) (w 0xa04022807d016e 0x2de140809f0c8a 0x250a05dc3430ab5 0x40bc49f407d80fa)) (q (w 0x29fc08887cf1f9e 0x11042ac838d0c4e 0x155c21f864310d6 0x27c31e80190a6a) (w 0x247403e89450502 0x27c3228281008a 0xfb466140bd8502 0x2b4c2d689e081a3)))))) (q (q (q (q (q (w 0x1d8c49f86830d2a 0x1e7c1e686d717aa 0x189c4a2877d12c6 0x1d5c2ed84070d16) (w 0x2dc00c807d1276 0x27c1c680bd11b6 0x11448e8281011a 0x36bc46040198502)) (q (w 0x27c3228018808b 0x1c1456f40198502 0x23630284ae80fb 0x259a04fc11f0ab1) (w 0x1f421440b7956a 0x2f61e889a480fb 0x3572069c42f0862 0x34c18a831f15be))) (q (q (w 0x3b600c890a81a7 0x10bc21883d71349 0xc7c4d2419f8656 0x12520d8c42b0862) (w 0x31ac4fb41bb8076 0x281421741c187aa 0x6c41ec83c9134a 0x1cf419e8bd483b3)) (q (w 0x1cc438a8a8083cb 0x19f43be87a30f4a 0x7d63988a0283e3 0x2474112c11f11b5) (w 0x32546c7882c8487 0x9a66278e6084a7 0x1052151c69304a1 0x94e129841b05b6)))) (q (q (q (w 0x15e2171c3af0f35 0xd2a174c7d9007e 0xba46f342eb8e4e 0xba629a810d02b6) (w 0x2312182c6d315a5 0x1b3448543398126 0xea635e893e871b 0x20b21dfc5ad1d65)) (q (w 0x129a237c39f0756 0xbac3cb42e985d2 0x27647228ba28943 0x1a2c18280ec8a1b) (w 0x16fe34186988ae7 0x15ce29a85730aad 0x9643ab81e506c5 0x242c365893c8b8b))) (q (q (w 0x15ce2b980190b93 0x2adc46a812511b1 0x3d3408e82e88bfb 0xba632185730b76) (w 0x24cc1b4823101a5 0x406c46d893b05d2 0x250c47a85730be6 0x18f60fe81768c5f)) (q (w 0x15cc31785f71285 0x24cc2fa82e88c5f 0x18bc4f288db14fe 0x156a174c5730bb6) (w 0x18cc174462f8882 0x1a16361893e85d3 0x24d429a8153170e 0x64485813b163a))))) (q (q (q (q (w 0x140433e468d8456 0x3c7288ad3092e 0x64402f808f010e 0x8ac58e89350d1a) (w 0x242c51988f50276 0x176c31385f70032 0x1a3682482e90ae6 0xa7425782ef1c2d)) (q (w 0x131e70a8273098e 0xd640e1800f0cee 0x4c409f81870316 0x1a4611f85be8387) (w 0x17141b1893d060a 0x24fc0f280191216 0x258c1e68bd50ec6 0x189c2b985db0eae))) (q (q (w 0x19f404384c6860b 0xd640e1800f0352 0x1cec1828131027e 0x1e7c1e68a8917aa) (w 0x1d5c53f8963035e 0x28cc4a1904f0efa 0x176c31380191216 0x412417486330ae6)) (q (w 0x41c7a641c38d1a 0x25c2d6819685d3 0x7c61e781f0860b 0x1fa0e1c1c31239) (w 0x81421c8441007e 0x5dc826857902f2 0x156c82a87e102b6 0x1a4c0ce44c78a6a)))) (q (q (q (w 0xc5c19082ac833b 0x1a360ad8e668b8b 0xcd415883f11439 0x2c4c1a8841b082a) (w 0x1af610083ad024a 0x4134263862f1989 0x6429a811f02b6 0x412432e81c30ae6)) (q (w 0x18f2263c8db0c86 0x49446d862f82b6 0x24ca263c1c3098e 0x291448588f5033e) (w 0x67e4f7865d11ea 0x1b3611b822b11ed 0x41240cfc019033d 0x8ac47a46fb898e))) (q (q (w 0x24d4362893e8e2b 0x5842bc846508d6 0x1f6216ec53505ba 0xcdc00f8795033a) (w 0x156c1a683510e4e 0xebc32184a705ba 0x1bec2dd85350be6 0x6448585730386)) (q (w 0x250c2ed87b6833b 0x7c40df893e85bb 0x24d416e849108c6 0x19ec33e85ad0a02) (w 0x176c313819d1286 0x15cc82484c70e2a 0x8dc499419d91ea 0x7c62639049037f))))))) (q (q (q (q (q (q (w 0x7c416ec6430d79 0x6742fa81c30b76 0x7644a141f18ae6 0x27bc48585799266) (w 0x6742fb84c70032 0x17d416e81f10ae6 0x70c2b985bb033a 0x70e3418e60833b)) (q (w 0x236a0cec19d1289 0xb760ce81f19f32 0xafa263c4390571 0x14d42ac866b0436) (w 0x190e40e81c28ae7 0x3ab235ec4f70f79 0x41c33586c583f6 0x1da42b8854d138a))) (q (q (w 0x13ec32b46fb8cba 0x3b23bccc0315ea 0x27c44d081530df6 0x7623bdc16d0032) (w 0x5b44f889431a76 0x17ac49980191216 0x67416e877b0bd2 0x26840a986fa8ef7)) (q (w 0x117c2638eda8df7 0x1c1439042b98572 0x13141e68a890b8a 0x1df4373879f0f42) (w 0x14d415c44c78eae 0x21ec28742b98bd2 0x398c25984d90912 0x199c2ab85730446)))) (q (q (q (w 0x15d4024866b138a 0x24722b9c9a10a6a 0x176c4a188f5147e 0x1dec2b985eb0bd2) (w 0x1e2e0ce82dd02da 0xae43c7c6d31269 0x14d42ba89a10092 0x6743bd85730f16)) (q (w 0xae607682dd02da 0x34a3bdcb3b11b5 0x24ec499891d046e 0xb7400c89d701da) (w 0x325c20b478b8572 0x1ede3b885ca8f33 0x48c3eb820104a5 0x14d42ac83b501d6))) (q (q (w 0x1240b68559057e 0x94e4d085350aea 0xafe49a84630d09 0x28cc083890b060a) (w 0xea2342c1530032 0x24d41d4cad308c6 0xc2c00c890b060a 0x14d451986850ab6)) (q (w 0xc2e2fb81530032 0x23c4668e51001d 0x24ea342c0870126 0x268429a85750616) (w 0x41fa129c91d04a6 0x24fc3b18b8b18d2 0x24d43be8463098e 0x14d42ba86d31286))))) (q (q (q (q (w 0x1e2c129893b01da 0x94e16e819d0572 0x14d422f83870175 0x94c48e40bb8bca) (w 0x1e5434980c884a7 0x1c9c19b801f070e 0x14d41a683510ab6 0xae449d430ba06a)) (q (w 0x14d45d8819e8573 0x67e16e82b904a6 0x27bc48581bf0af1 0xb7415c819f0032) (w 0xe1c82a8556833f 0x41ca263c53508be 0x82c20d8415061a 0x8ac2d68a6a8af3))) (q (q (w 0x1e2e478890f117a 0x1f7611582351175 0x1e2c3ee83bf1269 0x131c08381530af2) (w 0xc2c08981270f9e 0x14d45d883af206a 0x15e2185c0490032 0xafa263cc2108de)) (q (w 0x644858715077e 0x15d4092810702a6 0xb740ce89a10a6a 0x36215fc2530572) (w 0x1364272882d060e 0x1f7c4358ad70102 0x1f343eb87cf0192 0x2ec19a8351003e)))) (q (q (q (w 0x57c58983ad0bca 0x12e402488f1117a 0x20629a855b0ab2 0x24140f486d3157d) (w 0x156c21985590bb6 0x231206cc22b0a6a 0x104418384e58da6 0x32456b882d20e6)) (q (w 0xe1c00f87d70f9e 0x179419b833506a2 0x20406c8b13075a 0x640fd822b046a) (w 0x1564185804902da 0x41fa040c5350ab6 0x16b4212867b16ce 0x15642ed8943126a))) (q (q (w 0x121c1d440d98a6a 0x3b429a855b01b2 0x26842ba830b0102 0xafc15c82dd033a) (w 0x206129819f0a6a 0x241a06cc5e90df5 0x2044a2419d8bd6 0x129a0cfc6450103)) (q (w 0x305c7858d7b09b2 0x18c40b7811d0cde 0xae60ad88de84a7 0x21c215fc19f03e1) (w 0xe2406b872f0d52 0x1dbc3d79003205a 0x1cbc3548f6681af 0x1240af886f070e)))))) (q (q (q (q (q (w 0x14d42ba87af09c6 0x26842f985e30ab6 0x20429a876f138a 0xf545bb8a2685bb) (w 0x1f6406743078eae 0x380c39740cf8686 0x48c08880ce8617 0x8a457b86fa819f)) (q (w 0x275c07682371276 0x4460cf82bf0032 0x3c0448287570a55 0x176c2f58153194a) (w 0x197437d80d91342 0x2043b485710a9a 0xd74149842681b3 0x178c2318a7a8247))) (q (q (w 0xf4c5be89cb141e 0x138c1738123073a 0x6440ca857504fa 0x26841f581531fc6) (w 0x20429a876f133e 0x275c0cf811101b2 0x36607682bf0032 0x364091ce051285)) (q (w 0xa7206cc0ed0222 0x48a139c273010e 0x44406c810705ba 0x2474499819f01da) (w 0x44621d8f5a81b3 0x48e086811d0fb1 0x1bf2149cba70101 0x12d424b42bf85ce)))) (q (q (q (w 0x3d4c1a38f8285bb 0x1dd408880cf0aae 0x15d40248b2d07ea 0x3d244d080eb0526) (w 0x67c0b680810a6a 0x285434240cf81b2 0x6c337850b165a 0x3d4c2aa819703f6)) (q (w 0x368c2b985b31d5a 0x15c42a680cf0cba 0x15d402481530ed2 0xdbc0b6819f1342) (w 0x36429a848701da 0x178c18540cf8102 0x3e0a149c5350ede 0x2e9c1fa815f0176))) (q (q (w 0x1b14337430b8092 0x12e4244830b0cba 0x153406789c50ab6 0x14d42ba87690ae2) (w 0x3640cf89a102a6 0x33e076836f0102 0x12e44d0830b0ae9 0x41c4e285350ab6)) (q (w 0x156c2448d6b0102 0x67c2ba80cf020e 0x24d2067c0d90a6a 0xc2e1b7893b060a) (w 0x2684067815301da 0x36c449e4343833e 0x32c1a3c417073a 0x143c39181f70d32))))) (q (q (q (q (w 0x21d459683f50346 0x1364764883d1016 0x15540fd801b0cde 0x179c2ee8ead1ea6) (w 0xd0c32e8da30ae6 0x1da42b8854d01d6 0x15d40248153186a 0x3640cf89a10a6a)) (q (w 0x3b41b7816d0102 0x54c18540cb819e 0x3c6c7c284168617 0x1a0c3da86f916c2) (w 0x1be478d83468687 0x3d9c1fa87b50686 0x3ab40fd866f09b2 0x12e4185865d0bba))) (q (q (w 0x153406589c50ab6 0x54c61a87690ae2 0x268429a85750092 0xdbc04080d9033e) (w 0x24d2065c0cf01da 0x1d5c69f430b9ca6 0x6642d6894312be 0x8d4272434386de)) (q (w 0xc3449d86850686 0x11045b083b1082e 0x138c10087d91ece 0x1dd43da8f831caa) (w 0x2cb41fa815f0eda 0x1240a98c35174e 0x2044d085350aea 0x23d2186c4b90bb6)))) (q (q (q (w 0x27142ad830d1b46 0x33c06581070276 0x36429a819f01da 0x3a0446d40cb8102) (w 0x247406580d90102 0x33e15d834a8197 0x3663d88f570825 0x19f2076c2430ab5)) (q (w 0x3174209430d8a2e 0xe1c19b82928687 0x7c15142938872 0xebc3ca83510576) (w 0x49c3e790548547 0xd1e2ad85570226 0x236c260830b1275 0x1e544f886db20b2))) (q (q (w 0xa8c41683b902b6 0x219c149881301ae 0x15542f190550bd2 0x2ec43b78fe302a6) (w 0x9f4271834705ce 0x35e29a85750092 0x400c0898127150d 0x35c4e585591cd6)) (q (w 0x15d413e804905ce 0x14d43b7899f1342 0x67c06580810032 0x64424b833881af) (w 0x395403d87dd096a 0xc140b683f5098e 0x134c16980b08527 0x24cc8238fe903ae)))))))) (q (q (q (q (w 0x644149808f0126 0xa4e47a822b0bb6 0x131c72a807b05b9 0x24d414989ef07ea) (w 0x1f6411587df077e 0x23d43e687d70f9e 0x44c09281270092 0x54c2ad8575020e)) (q (w 0x20400c85351342 0x250c0b6819f0196 0x8a4756407b81ae 0xe1408389f11266) (w 0x268447a81530ab6 0x5b403d893b0bd6 0x1da429a85710a9a 0x3b40cf80cb0032))) (q (q (w 0x1ee06583410a6a 0x12e45e783f51f05 0x67c29a85750102 0x15d42448d6b0196) (w 0x2cb2076c19f0a6a 0x36f447c42938eea 0x411a151c94712ca 0x14ac0af81610176)) (q (w 0x27bc49982370aea 0x6429a89a101da 0x1d4c2ed819f0102 0x250c03d848715a6) (w 0x3cc400740bb81ae 0x411c07482290046 0x17ac2ba838711ea 0x24cc49d85b30bba)))) (q (q (w 0x3b405d815313de 0x15c42a684871342 0x67c00c87690a6a 0x35c4a1807b0bb6) (w 0x8e0cf81f10f1e 0x395439381eb0b95 0x10d47a48fc90222 0x12473181130aae)) (q (w 0x1ee29a85590aea 0x232c3e787d7098d 0x15d41138a450092 0x4940938ead11fe) (w 0x1bec0a981070226 0x15c42a689a1138a 0x2ee29a80cb0ed2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(11,8412530502476195242009),(12,5839167529),(16,76473671809121789301661864),(17,761174863720931413),(23,810742502202318997),(24,108312298430598),(26,8265100717857529208985),(32,68725181653069),(34,1013431976714305552),(42,1035941177416278159),(44,9076798002144061571207),(45,1035941177416278183),(46,85771571437601),(61,314465183129840303074265440279),(62,77077839413399037089849520),(64,69277353435221),(70,1013431426019328157),(79,414377900465627161),(80,4021840617514677665836),(81,68726724984883),(89,572025878662610973),(91,76774168810667520975085650),(92,436889300592893960),(93,4543715364235192322297223052976213),(94,1148524020670898357),(96,1013430876934627488),(100,247613700556333164107648778244),(101,66526292647988),(102,5111771402567281864138860839272596),(103,490925348289396781),(104,1819489987813842985),(105,9408708773487171674272),(106,222855504012178968678792224774),(108,906210496653136089734894305340),(109,292758717542432797),(123,19345063877848428137775132),(125,69823350833177),(130,968373436022988947),(136,27203967239142594794635270),(145,1842018978516606982),(150,25389360799404313821626372),(167,954848893111279751),(168,35893456234921920675547322936431018116),(193,9408852905719624155286),(206,9371648620262064889941),(207,66526829535317),(208,7121289988698641997972),(210,9224371956933029240979),(216,9408708775686396256416),(217,563000536124137532),(221,360328107061862407),(222,418870503634346005),(223,123705863905344),(224,9408978994412817653929),(225,10847149441632870662150),(234,544759510679549845812714504325),(236,9408978994412817555616),(239,238715522013962260),(242,9408979010356273127603),(244,9335083946571133788180),(246,1842001388075270148),(250,1112492474403037332),(252,968373434143703104),(274,83568588398613),(289,98966247743509),(295,88255311515560969450618884),(297,314466089639728558409993347093),(308,10847149439983603220503),(311,2140029502325107515398),(313,55617081744409742328144007),(314,563003284634443793),(318,69827377872990),(319,126456656355462),(323,22542538678277),(329,69825095983169),(330,1139536064345972893),(337,495231632537542998733055590428),(338,220455974060076),(348,900803494196871191),(351,1648378493358686271),(352,1026918033095172228),(355,9335151500565008490670),(356,9002839869819446468756),(366,418877101442629640),(369,563009333223759925),(372,81919455272985),(373,67623992074276),(374,1013431975707672733),(377,8449478080004806123673),(379,1144031959606591520),(382,1139534415213011140),(383,9297861653862831333392),(387,9335043399330276221076),(390,1013431976714690720),(396,106115355779217),(413,76472970796820940098805928),(417,4686022469615054454831),(425,73752518749803148616515732),(426,1824027674583752780),(430,846777897163456660),(435,9334921797192333394068),(449,77077322904563873509220500),(453,1013431975439237273),(454,15369576488),(455,140204511649982),(460,1148553159809392795),(479,68009493705636830541693076),(483,106115557081245),(485,103915996954781),(487,139100905914525),(495,139102986346669),(497,139103053660317),(499,9298023808193998979227),(500,77078282130749907755303060),(513,53332421550148),(518,139105066926284),(567,1819489987679658030),(570,1040453574143418569),(573,8191327264457945718919),(576,1639370194458026028),(581,106115288703000),(588,604181237950603220591672991878),(592,563000534983155748),(594,391858250309730311),(595,224306412503116),(606,1639370194458083389),(616,4949472510447701054496573549084804),(623,37887460549781589250162963966414004372),(628,38387453479846891496267846),(629,161084493905996),(634,628947897160002727845331353750),(646,13503584172140067930182),(649,14757823148216879308818),(662,76472675504793973183782980),(671,436900846203305999),(680,4021840617514677665853),(687,139652338819167),(691,990910679573102740),(695,9335115471769868869780),(705,999917878962077846),(708,1013428127551529110),(728,977347095474798616),(734,1144030860094988372),(735,56631627382820),(736,110016861721360227189096492),(738,12483698857),(739,4021840617514879008812),(740,819240),(743,74357940935342691024781490),(765,29017651170518961356374044),(766,810733705034899477),(767,105181121517887267174752284),(791,47830702170132),(798,15944596504596),(801,14462711280079942778886),(835,75566940623003906559590578),(838,47832312815641),(839,360328107062009881),(840,90716622331972),(848,112163609419941),(849,9335151505514488570013),(859,999917878961823879),(862,9408965512753544028359),(870,1013398437112578076),(887,1148557008569901229),(888,73752924623204367514050724),(905,1121517267924459668),(906,123705863905308),(956,77078356160942575187574974),(957,85772108210197),(963,74357940935341591244529842),(967,1384520),(972,31133566390147655244570656),(978,139104060407996),(979,626471413061253009550160543838),(980,53332152991769),(987,4612109407376003186714),(993,140203706269886),(994,292763115857453076),(996,213856219611140),(997,47830903496724),(998,216055242866692),(999,218254266122244),(1000,50583239548948),(1001,213858904293420),(1002,55531578957860),(1003,222652312633348),(1004,224851335888900),(1005,999917878961578119),(1006,1013398437112283152),(1009,26391030702085),(1012,68725651152941),(1016,689132662241525788),(1020,10219933115482406223945),(1024,3350805),(1025,3252503),(1027,68726255132717),(1028,3318043),(1033,3252517),(1036,3350821),(1039,3252519),(1042,216057927548972),(1044,217707194990636),(1046,222105241501740),(1047,224854020571180),(1051,73751743860435318383739014),(1052,3350833),(1053,213861052039244),(1054,216060075294796),(1060,3350845),(1063,76472970675218802156044448),(1066,3252549),(1068,3318085),(1072,3252551),(1073,3318087),(1075,222657145061452),(1077,217709342736460),(1083,121504558489632),(1084,3318097),(1089,3219805),(1092,3318109),(1094,1139531116745236680),(1095,3320765255821773955076),(1097,4422080338314117699579800034803847),(1098,486444288650321940),(1100,9408979012007151444116),(1104,486444289657053225),(1107,454900949786730537),(1110,1148541615004664012),(1111,959377234770149510),(1112,1134992872366907445),(1113,18135842856281024290144260),(1114,18135842856281025699545094),(1115,604183654732200676539210301577),(1160,66497118752335100499361832),(1161,9371909852130196578344),(1169,9335025395928627650708),(1174,9150274193224595308596),(1201,1148557009576755388),(1214,977398225181523992),(1229,463922444504809545),(1231,69827377741886),(1232,51682885672982),(1233,25691813696313195137073177),(1234,140200686117036),(1235,69825297276990),(1236,108313439240333),(1237,382838957635182617),(1238,73751596286481079238598804),(1240,9408812373322977894598),(1241,896256462584881177),(1242,140202833862860),(1243,140203706269907),(1244,9335178535360200933549),(1245,66498963579883003948712076),(1246,51682885394454),(1247,959353042293014660),(1248,1148557009912430812),(1249,1148557009039884501),(1250,50583374045204),(1251,9408852906269715611798),(1252,99516071190662),(1253,69827377725500),(1254,73752444949314405024301189),(1255,7969952822025367494789),(1256,270245118056046617),(1258,1139546511787262172),(1260,60480052568134),(1261,8117540287063797440665),(1262,201766424133708),(1263,66498004196050638557839424),(1264,1013431976714764489),(1265,1148557007965880501),(1267,977365238222061640),(1268,64987179143083960426365063),(1269,454910297179234340),(1270,106115288473640),(1271,101715093749800),(1272,101709120864280),(1273,1139547611432943800),(1274,572017632124526614),(1276,73752777004220180550230217),(1279,1148557009576886460),(1280,119307279958088),(1282,106115355779241),(1283,6825997952931338715164),(1284,8117540287063462060180),(1285,869298094323605664),(1286,1013430875927609497),(1288,7379386762146062336052),(1289,84122639433780),(1291,139103590645948),(1292,139104060145843),(1293,9371635122109512581172),(1294,3320765255823988736044),(1295,1121530462735098040),(1296,9002970478057333629075),(1297,117110136283270),(1298,968384434159108228),(1299,1139548159443738805),(1300,990910129817165977),(1301,55529901023268),(1302,1139548159443640477),(1303,136903627808952),(1304,121510330744989),(1305,101715093651496),(1306,105015844151461),(1307,139102986592444),(1308,139102986543292),(1309,139101979771037),(1310,7969952819276588228755),(1312,1148557007496061085),(1313,6641553030194527731764),(1315,139102986403949),(1316,69825498669118),(1317,9335052421375286984858),(1318,9335065933273479381197),(1319,463926291520200745),(1320,46733808001044),(1321,1148554810553467064),(1322,1139548159779184797),(1323,427876601364160520),(1324,572008835561537558),(1325,968358042658717828),(1326,118207768879236),(1327,7969862734086948462728),(1328,9334921797191997825177),(1329,563017030140600349),(1330,7969952819276588228756),(1331,959350843269759108),(1332,117108257235078),(1334,121508719468666),(1335,136901614051380),(1336,136901613223960),(1337,65288783381671362859958405),(1338,45633759518740),(1339,83023128215684),(1340,53332622934081),(1341,4095636601008770613294),(1342,69823350833184),(1344,1148557009711120606),(1345,900803498021822473),(1347,2140029502323630850052),(1348,139100905971886),(1349,30226466255621554296102916),(1350,67627213692964),(1351,572010484829143110),(1352,59380406575172),(1353,55531042119757),(1354,563003284902903825),(1355,138001528119390),(1356,454892702644117542),(1357,76473634987712128990462130),(1359,139104127500494),(1360,16712114228),(1361,8412616123095850721344),(1362,454914145604149268),(1363,1026930672377962516),(1364,869299193499615293),(1365,140204578291884),(1366,562985691106377760),(1367,47830903496712),(1368,436896997510029337),(1369,83015275585544),(1370,454914145604223049),(1372,69827377856604),(1373,130300517498972),(1374,4612122914324849532953),(1376,414377898519330836),(1377,69825498677280),(1378,454910296508121096),(1379,103912238432348),(1380,184665178586136593),(1381,328801260268757017),(1383,4095636594410358423596),(1384,88520819679252),(1385,125357748035653),(1386,563017029805252677),(1387,454899300049461268),(1388,1026930671908069381),(1389,563009333223923732),(1390,67627213692996),(1391,106115557138606),(1392,68725651431484),(1393,563003285440069692),(1394,105565935485101),(1395,382843355278901268),(1396,382835108740366361),(1397,3726656680789190877209),(1398,864776896871931929),(1399,69825297104947),(1400,436895898602676292),(1401,436900846605959197),(1402,1148557009711120574),(1403,85768417288277),(1404,88516524711956),(1405,38387896237737305700835372),(1406,328780366661976069),(1407,117112149426308),(1408,328785314934104086),(1409,238708374114467845),(1410,3726571094801937383449),(1411,68725651243059),(1412,563000534983155732),(1413,9408812373322977427551),(1414,7674624745369370738828),(1415,7674552683927042113669),(1416,9335025395928627650713),(1418,53332622934045),(1419,4095636596059961507884),(1420,9076811516241478590614),(1421,53332488675393),(1422,68009493773195773224362132),(1423,292766963879641105),(1424,7084252354570109820981),(1425,1013431975908450337),(1426,140202699579488),(1427,990910679572062229),(1428,9002984003701568995476),(1429,562985690770677785),(1430,69827176357953),(1431,59380406312996),(1432,8449437547607555735699),(1433,562997787881611284),(1434,572013783363952662),(1435,495452589698629654),(1436,7121298997548305088657),(1438,76473745600617077198487733),(1439,9408708775686396182673),(1440,69823350931488),(1441,1148524020201070752),(1442,562996688168656921),(1444,1121531562246709432),(1445,66497856833787026402869393),(1446,1121520016703291573),(1447,74357239914028594649227462),(1448,9076811514592278274246),(1449,77076142303933757819977876),(1450,76468284715779237832204329),(1451,869295895300382880),(1452,69826370846779),(1453,73752887558569537844977832),(1454,8301904129064263073949),(1455,2039880),(1456,38387490413869084560539692),(1457,463922444504735782),(1458,8302025743848334500000),(1459,9335065929974206242976),(1460,4612235513113438691357),(1461,76471494895158857262997572),(1462,2039908),(1463,1013431976446255264),(1464,1013428677844263072),(1465,8302021240249377882269),(1466,9076870067985173766183),(1469,463922444504735766),(1470,572025877857533981),(1471,604181237950603191448037507108),(1472,846777897163235461),(1473,139105000005820),(1474,69827377684542),(1475,463918595878494230),(1476,7969952822025031950489),(1477,140204511650014),(1478,968391031027835033),(1479,9335065929974206136480),(1480,8302021240249378193558),(1481,8707800057628622971040),(1482,360328106927792145),(1483,869299742986707031),(1484,563017029335351325),(1485,60480052568102),(1486,14362534021),(1487,8301827554674377588872),(1488,66497856797758229383905413),(1489,56631627399206),(1490,463926292795432998),(1491,69827377684545),(1492,1148553160883183793),(1493,65289853477490068022427795),(1494,1139534415213011092),(1495,139101174472878),(1497,73752444949314401467441285),(1498,74659139314011080502747269),(1499,69827377872958),(1500,138548934615101),(1501,1148553159809417388),(1502,9298059818841827450941),(1503,9261364533069014925476),(1504,9335115476717939490980),(1505,963869838073323654),(1506,125355601207437),(1507,572013783363952665),(1508,69826371051545),(1509,292763116058705949),(1510,959350843269857414),(1511,69823350874141),(1512,572024229395554336),(1513,8486403092793753395252),(1514,9408979023552426016954),(1515,14647106647829904506884),(1516,14647138180724011745284),(1517,222657480679500),(1518,9371972920119111884869),(1519,17046183999),(1520,7859141737249454235781),(1521,1013431976714764495),(1522,1148541614803321039),(1523,66498890031610683836121220),(1524,9408708773486836179104),(1525,9003002017000365129797),(1526,9002857885867424759941),(1527,4501505510174121058354),(1528,563009333827960868),(1529,3136320334185749331972),(1530,436895897662758937),(1531,9076798001593969074199),(1532,56826302738913760392159300),(1533,29319956358351318570876972),(1534,9076766473646993752159),(1535,382843355748802580),(1536,31131979875570177766735876),(1537,1148557009710989502),(1538,76472970796818191319736488),(1539,7121289990348714803263),(1540,9261373529272213880982),(1541,144131132672245765),(1542,53332488708128),(1543,1148555360442638431),(1544,106113676836880),(1545,138544975421525),(1546,572010485097168925),(1547,572010485097603104),(1549,1148557008100319422),(1551,53332421550112),(1553,46731391868947),(1554,1148540514956067020),(1556,454889953395154949),(1557,1139544860908814523),(1558,37479061866046405432672284),(1559,69827176439870),(1560,25389360799403214108672004),(1561,887303695062114436),(1562,69825297129531),(1563,1067478469435760805),(1564,73752592536779443454517405),(1565,9408812373322977894601),(1566,1139528917520589001),(1567,1823973793681547270),(1568,454910296977907720),(1569,3726625152843020312601),(1570,8523595835),(1571,1787975784061992985),(1572,7932996253789706584092),(1573,53332622934041),(1575,56631425687559),(1576,4462664967283387205360403575185556),(1577,4624934147632914851794182187778205),(1578,9335043396581295685780),(1579,69827377766462),(1580,68725651243067),(1581,68725651234845),(1582,69827176046639),(1583,69825296998447),(1584,2515249074903823188992562502352900),(1585,103908211408928),(1586,114361021358189),(1587,4575283472122610548785),(1588,1148557009711014095),(1591,12953460752),(1592,3542180230654153293840),(1593,12953534641),(1594,1783486482179801134),(1595,4575283472122610548780),(1597,2361444477154332344336),(1599,3320778767723590647824),(1601,7379562373944026071057),(1602,981902929958609095),(1603,9076798001594171465878),(1604,25390246441303524050518020),(1605,25390246441303524251942918),(1606,81915763957782),(1607,3763397025106856566790),(1608,37782953708079925550268453),(1609,68726255427661),(1610,68725651284027),(1611,56631627227183),(1612,382828510462550021),(1613,59380540940324),(1614,30528771529027799841030148),(1616,463924644199129120),(1619,563003286044188704),(1620,4575283473772683313201),(1621,200664764760108),(1622,59380540940356),(1623,122602056810528),(1624,14610258205025279508553),(1625,9408979023552425992373),(1626,37480722140567033904218156),(1627,68723839295520),(1628,69826371149918),(1629,328785314934104084),(1630,436900845800595473),(1631,572025876515348512),(1632,28110329535436439895031814),(1633,1819489987478298665),(1635,140203236507838),(1636,103912372674652),(1637,9076798001594171441302),(1638,56631627014151),(1639,9003002018100078477460),(1640,314465183056012789434441646124),(1642,563005484866117705),(1643,1148553159809441964),(1644,454903699236519941),(1645,999917878961684551),(1646,113261375807631),(1647,604183655912936430039030988932),(1648,8412688192242479177875),(1649,139103590383803),(1650,108306794856456),(1651,7822068058931142991945),(1652,53332488609824),(1653,1139548157161939118),(1654,609133602681357536390898966674),(1655,74357129233564152391467154),(1656,9261364504478491115668),(1657,55617265986633109827395657),(1658,563003286043754525),(1659,702630267856863264),(1660,869298094524858513),(1661,968391031363379333),(1662,73752444949314404689027219),(1663,65289669010057028514799751),(1664,9335178500716188377173),(1665,66498484090639526938181777),(1666,1148555360443285679),(1667,140204712829133),(1669,604181540181999570305777287332),(1670,105011884302433),(1671,138001393885276),(1672,3800484178484821090336),(1673,463924644064911433),(1674,563005485335814217),(1675,9076798002144061571143),(1676,1067478469435760772),(1677,53331616145440),(1678,12027664488512367419431),(1679,32946918275626545650696196),(1680,56631426162767),(1681,1765480330611507246),(1682,1148538315999994054),(1683,454914145603756037),(1684,5172623582532897679568312717508646),(1685,563017030878896181),(1686,1076486768202145926),(1687,136903627546777),(1688,515044718053547161499015979150),(1689,436900846606229533),(1690,8302034751047723458720),(1691,9187451443338951557268),(1692,905307647540011140),(1696,76473782561643824523026564),(1697,9335065929974743072916),(1698,139105000005852),(1699,140203236270257),(1700,31133566489239492302807065),(1701,123709689569486),(1702,77078356160953568625934520),(1703,69827377766429),(1704,139102986404013),(1705,65288783476248604302254213),(1706,65288783381671362860032133),(1707,14610226678178284904519),(1708,4990042280206309504225034221305990),(1709,1139547609419669688),(1710,9408708775686396280992),(1711,1013427027637182621),(1712,9187577544126571544729),(1713,7969822190145161560199),(1714,30225949719762040749342724),(1715,4624916815565338378304592417194137),(1716,7859159753297432559764),(1717,53332153073729),(1718,9076770979996407218326),(1719,9408979023550479794357),(1720,130857722839121),(1721,9408979022452310376605),(1722,1148557007496159389),(1723,1067459227311112376),(1724,4575283472122610548773),(1725,1842020078028251140),(1726,232759931426677612220204130308),(1727,20828717869472982687118714755260691850276870693004),(1728,1031445275377049801),(1729,454917444139032612),(1730,8449622216635707965641),(1731,9003024538847128756372),(1732,1121490876490883204),(1733,1139540463198052540),(1734,563003285842878496),(1735,563000535318634528),(1737,1013431976379097248),(1740,9003002018649834406021),(1741,9187469459386929922181),(1742,85222352937094),(1743,436899746758762521),(1744,238708374383042582),(1746,140202632265903),(1747,8302025742199402438809),(1748,1013431976714756297),(1749,8117540287063193264261),(1750,549711876332749477534313398420),(1751,1013431976714305681),(1753,8302034753247350358097),(1754,1148548761964372158),(1755,140202833731774),(1756,8523368657784919343254),(1757,1139540462862344349),(1759,9335178535359059861661),(1760,14462706743492684611590),(1761,50033618206745),(1762,1031442526463664276),(1764,9335065929974743187604),(1765,76473782561666368001384636),(1766,8302034751047723122833),(1767,9076770979996205965462),(1768,1121518367436087446),(1769,9187325324955051303060),(1770,9187347846801680384148),(1771,1121530462063829145),(1772,9002984002601856114836),(1773,9408879927867479834831),(1774,9408960992110882447510),(1775,292768063391268881),(1776,131398552535110),(1777,8302034753246813757597),(1778,8302007727800557535380),(1779,47833118089224),(1780,53330676531248),(1781,1121518367436087431),(1782,1013430876934611104),(1783,1139541011276013700),(1784,328780366661992465),(1785,1139528917520195737),(1786,88517196365916),(1787,121506840191070),(1788,9335065928323797557396),(1789,1130525566757953671),(1790,8302034753247350628505),(1791,1148541614467653792),(1792,69823350931481),(1794,1139516820744904864),(1795,8449599696438547783828),(1796,9408852908468806017232),(1797,9003002018649833898131),(1798,1071986467646464175),(1799,8302007728900203028615),(1801,1139534415481462938),(1802,9408852908469007302810),(1803,140201759989950),(1804,9408852908469007327386),(1805,8302034751047790502041),(1806,9076798003793396162695),(1807,9187469458837173674137),(1808,62871706577752443885592712),(1809,7563957791726800871560),(1810,1139536614907093149),(1812,1117019166727536681),(1813,436884902144081949),(1814,534855084371945943980223701127),(1815,53332488675360),(1816,53332488675357),(1817,4990042282019735149658621567631494),(1818,85770296369245),(1819,9408911464059450671280),(1822,9076798003793396162710),(1823,68010047175511386971357332),(1825,140204712960220),(1827,1121531561441165465),(1828,9335065929974743187652),(1829,1148557009039925461),(1830,7859141737249454194841),(1831,1144037465621381325),(1836,4612122903329531928601),(1837,1139510219983585308),(1839,1139514621720789020),(1840,10847149439983603220486),(1841,1842018980395655174),(1842,9335178535359059845294),(1844,572025878662783005),(1845,563017029805056045),(1846,64382716354892530093203609),(1847,53332622778385),(1848,563000534513369133),(1850,69824827367446),(1851,463918596079820822),(1852,121504558719036),(1853,35738289143837),(1854,68723839320093),(1855,103912372183072),(1856,69824827367449),(1857,7859258841835083341957),(1858,130298906689572),(1859,184665178586120209),(1860,1148557009576632508),(1861,9335065929424987136153),(1862,9002961468658854166676),(1863,1148557009174192318),(1864,140204712976574),(1865,490936345016475718),(1866,27204004159657838140555282),(1867,1026932878649892999),(1868,9408961008054606422200),(1869,1121531561441140889),(1870,572025879535558743),(1873,436899746289025041),(1874,130618134431408136),(1876,53332488675353),(1877,139102985756733),(1879,9261364524271848161428),(1880,9408979023550479843517),(1882,30830486416546749686530052),(1883,1013430876733251744),(1884,53332622835737),(1885,4685909891720273322016),(1886,9335174032858675683481),(1887,65289115463598735545761925),(1888,1013431976445812881),(1889,139101979811997),(1890,1148557009912430780),(1891,15101280465),(1893,490917101146767368),(1894,1783494729120989230),(1895,454892702778163205),(1896,463893304023654407),(1897,9335047902374241239068),(1898,139102919237789),(1899,454914145738465353),(1900,8302025743848065728657),(1902,463918595274121235),(1903,604180029024783605412608123028),(1904,38386900045993434027507756),(1905,495452590436966473),(1906,495452590638293065),(1907,4949452701289053704875105606770758),(1908,1139534415615705294),(1909,139103322218702),(1910,1013431976714739913),(1911,1148541614467260561),(1912,54432000286740),(1913,423386199231766547),(1914,255042852133805447216663412740),(1917,20771215885574268217015515326938398724),(1918,563017029335531597),(1919,15717068780756244143063044),(1922,65289927187903518518485139),(1923,123709689569425),(1924,68009936535594184767340680),(1925,53332622811168),(1926,1008928926910300366),(1927,240187571441019956135555612716),(1928,1121515609998917656),(1929,307037240588872628475169177628),(1930,1144037465621504206),(1931,255045268472649515252393877508),(1932,463924642588205063),(1935,53330676531260),(1936,69825498456124),(1939,247606143699950350403966746630),(1940,1148557009912447198),(1942,9335174032859279843512),(1943,572010485164728352),(1946,563003286044024861),(1947,7121298999746992775313),(1948,626471413061271037147977580700),(1949,454892702778335252),(1950,9408979019155319259326),(1951,954848886466486293),(1952,8302025743298779947161),(1953,67103352950413652806238343),(1954,67103352950436192794558599),(1955,477901076598062975933941399685),(1956,572004986935435337),(1958,47833118089236),(1959,864795044384989340),(1960,1787942797505085444),(1962,1783478785128718412),(1964,562996686692458525),(1966,563003286044188737),(1967,990909029500002437),(1968,69824827506713),(1969,454892702644117512),(1970,65289853418943272866545817),(1972,314474553411819013518439956524),(1973,13745371881480),(1974,382835107062530056),(1975,454896551270359060),(1976,14905532195049400811564),(1977,68009936535594184767242373),(1978,8302025743848535761041),(1979,1148555359906750654),(1980,55616491367525793297137797),(1981,65289927318509556509859976),(1982,391853304118059033),(1983,8302034749398522790045),(1984,9335065929974877429893),(1986,55531914371117),(1987,1842007985816510510),(1988,31131795439656287464644612),(1989,436884902143983641),(1990,609136020754362200886062203080),(1991,309512213530320782689804173358),(1992,3800484189480675614761),(1994,30225949715258441121996806),(1995,68726725238869),(1997,328789163828871193),(1999,2398315446753254703125),(2000,69827377856572),(2001,572025878662881333),(2002,31133455732189113677299716),(2003,2576175538225075449395465706487852),(2005,495452590168531017),(2006,382843355748802585),(2007,463922444504735795),(2008,65289853441461269392728214),(2009,65288783381669163635449991),(2010,454896551270432809),(2011,454910297112125460),(2012,55617265986633110162939977),(2013,222852783928994738480156295172),(2014,68723436593188),(2015,572024229798355023),(2016,3726625148993857298457),(2017,572025876515299353),(2018,572013783632502857),(2019,8117378109642684268596),(2022,454917444138770437),(2023,463926292795170823),(2024,103912372183065),(2025,69826370871355),(2026,122405252013124181435760646),(2027,360328106927792153),(2028,68726725271643),(2029,68726724976693),(2030,139104060407869),(2031,436895898468458528),(2032,1819524072808636460),(2034,8117540287059636330629),(2037,314466089897991983743378079785),(2038,3726625148993857298473),(2039,67627347927078),(2040,33551012273072582468943916),(2042,56631426015279),(2043,53332622876701),(2044,240187571441019951737509085201),(2046,436895897461628957),(2047,14647097629632178044934),(2048,391835709247488007),(2049,69825297096763),(2052,122106193546838133239447581),(2059,123616465476733266517180420),(2065,123314160279890963483697184),(2066,10847144905045612494854),(2068,572025878461669447),(2072,12839492374438441771036),(2073,1013431426824650909),(2074,68725584339004),(2076,123709890871453),(2078,563017030409134125),(2083,139100905013276),(2085,68726725025851),(2088,9335083946570127753244),(2090,1783494178157273166),(2092,105559827742784),(2094,88255274414892394825711620),(2095,1876040),(2096,819272),(2102,3726535066004918345748),(2105,217707664891948),(2107,1646692),(2109,1646694),(2111,1148541615004565708)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2756144 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27ba06bc22b077d 0x35c49d80bb14f2 0x49447a807b126a 0x26844e28153020e) (w 0x236c0cf80810032 0x14d40658023013e 0x94200cc0191216 0x1242011c34d056e)) (q (w 0xa5c0cd407b896a 0x268412985748103 0xaf407b409f8a6a 0x17a42ac40bb85ce) (w 0x35e1118ea28197 0x1f6195807d0f85 0x1c82076c52f0d01 0x644a040f78e0e))) (q (q (w 0x7ae11b8e04833f 0xd720f8c22d084d 0x94e1b1873d1966 0x3eda169c6d1033d) (w 0xf845b543058a6a 0xce61178dae8617 0xc2a1a3c6e91d89 0x1734310430b8276)) (q (w 0xd0e1f98342870b 0x143a1c3c01f17fd 0x272c4a243898446 0x124c01e86b28753) (w 0x17cc2f18a1c877f 0x105e1ce8c068823 0x41ca212ccab0db9 0x2e9c49944c18f9e)))) (q (q (q (w 0xf1c0d844c7928a 0x134e2fb88d48363 0x139611483c70861 0x10ba0d8c2290361) (w 0x6c60d883ff062a 0x18c429a899b127d 0x15ce10481768a57 0x3bd20d8c2290361)) (q (w 0xeac128457988d6 0x12422e5c34d069e 0x1ba415646858a02 0x1b1600983508d53) (w 0xb1a15bc2b71859 0xb1e218842b05de 0x1bee3d286d71141 0x2e523bac6bf127d))) (q (q (w 0x26943bc478b8a16 0x1bbe37789a48fc3 0x2ea23f2c3db12c5 0x13ec60147198e32) (w 0x247227dc77d0f7e 0x87c56447e787aa 0x15ce0ad85728fd7 0x24d23f6c21f1d0d)) (q (w 0x823f7c93d1f6e 0x22d23f9c36d07aa 0x56c5c347f583be 0x1ff61b6891c8ff7) (w 0x1ffe1a88eab1129 0x16bc0f58b3d109d 0x7ae1ea836d046e 0x1e8a402c6e91349))))) (q (q (q (q (w 0xdd4485480b8efe 0x3a4440289fe901b 0x20560488f78901f 0xdf2385c70b1d1d) (w 0x1c2a40dc3410502 0x1c2e5d783d9134a 0x3220e0c3690381 0x145c2574823866e)) (q (w 0x20ae16b87f4904f 0x1e8a41acce318e5 0x2d7c4a0483f8c16 0x26447c889949087) (w 0x211e76b8900908b 0x2ad442285db12c5 0x21163a6893d0a6a 0x212e1ce8fed1279))) (q (q (w 0x211642586bf1089 0x247442286bf0a55 0x2a0c249452b9086 0x176c30b8846908b) (w 0x1c6c38a8680908f 0x236c2d788470f4a 0x3edc092811f1276 0xe7445347158a6a)) (q (w 0x14ac21c8715108f 0x1b1c48e893d1086 0x2cb2295c9411216 0x187c3cf47158eda) (w 0x18c0bd461f8dda 0x16bc11586808ddb 0x214e1c983e49097 0xd2a42bd07f0cf5)))) (q (q (q (w 0x175c0d6485d8482 0x175e033828e835b 0x3cb2434c02d1865 0x16347c0486d8ec2) (w 0x21c625c8cc090df 0x39b2351c75b0d45 0x16747a2487386d6 0x21f62c98f7a90f7)) (q (w 0x32d230fc7530c3d 0x14ec6e1487f856a 0x22163a78d609103 0x6c2069c36901a5) (w 0x1d7424c41b186e6 0x1f61b4807c8933 0x3bea06ac46501a9 0x1b3c22b446597e6))) (q (q (w 0x1594265869d1b36 0x183c3cf85a30e76 0x1a763a68b490e72 0x3e5214ac6a30529) (w 0x8cc7a346a3807e 0x222e1dd8f58910f 0x2db229ac5350ff5 0x8840be47fb9dae)) (q (w 0x22f6109817c9123 0x2db245fc6311335 0x1aa2182cb5f060a 0x1aa63d187a50f02) (w 0x28ec20648c5879e 0x3bac721440d8f46 0x246649e88f398d2 0x874494c07502f9)))))) (q (q (q (q (q (w 0x25143af8ebc925f 0xc144a0499d9266 0x2686122834e860b 0x236c4a28631013d) (w 0x2bda04fc3051276 0x24f45698ed70616 0x24ec1b886c7126a 0x250404f86cf0a56)) (q (w 0x24d46808ed6813f 0x14ac367877d16da 0xf345ad409f813e 0x27c4a0430b8eae) (w 0x26be0458192813f 0x137a04fc09f1275 0x1e9462a8781059a 0x185c52a83e11daa))) (q (q (w 0x41c04f852b0ef6 0x2e7413042cd860a 0x22dc1b182c9032e 0xdc42d789f30e7a) (w 0x41c2b882cd0e9a 0x1b1c295809f060a 0xb3609288f4813f 0xc1647c81251241)) (q (w 0x27e169809f1281 0x3592169c3f50f69 0x6404f44df8966 0x14ae2ed8b1a813f) (w 0x1d5c5448c2b0559 0x274e1d68f20916f 0x22424ebc48d0cdd 0x91c3ff489180f2)))) (q (q (q (w 0x55e0ab81768fff 0x27963d1861d11f1 0x2792138c03d04e1 0x33924f2c39d075a) (w 0x186425749ef88ba 0x151449149f38c0e 0x18746dd49f7826a 0x27f635f894093f7)) (q (w 0x1d543be89b91385 0x411c4158bae9373 0xe7c661482b873a 0x283e2718eb49407) (w 0x236a50ac20311a9 0x91481245738ae6 0x27c7a68948947f 0x29562d08ed8948b))) (q (q (w 0x25344a388c31da6 0x29140fd8f4d03fa 0x1cc03c87cb0ae6 0x2432522c15b02f2) (w 0x1a62522ca451e9a 0x20aa535c72b0886 0x2be4163482b880e 0x40043aa860f1056)) (q (w 0x247449b837d1276 0x1da404f8a451216 0x15ce46d857313fa 0x23ea415c87f0d2d) (w 0x20b24fec60f0c2e 0x20b21d8c3a10762 0x28aa522c3a5076e 0x9361268ecf087a))))) (q (q (q (q (w 0x15ca515c4c308ad 0x1c9c59645738d86 0x29fe19a834c94f3 0xeac1a882b10835) (w 0x1c2e385880e950b 0xa42407c5a11c0d 0x113c2574a9d861e 0x2afe7408932956f)) (q (w 0x31d2564c2210829 0x15ec4fa8bd909c6 0x2be6032817a959b 0x1874163c231058d) (w 0x23d449d904706fa 0x2cee3e68dc09627 0x15cc08b86c31625 0x2c4e3aa8abf080e))) (q (q (w 0x1d0449186c10b69 0x23d41ed861d0f46 0x15c43aa8b130cba 0x2afc2b98117020e) (w 0x125a491c09f126e 0x14cc2bb4abf82e6 0x2d1e42884469627 0x283a5b5c4b30925)) (q (w 0x15ec4fa807900c6 0x5743764a0f82f6 0x2be60ae8af896ef 0x27d4271853b18fd) (w 0x18c42bd87eb0aee 0x15dc17389a68fd7 0x24724facacd13ea 0xf6c16349239246)))) (q (q (q (w 0x2b367cf8290858f 0x4092491c6bf1245 0xfbc6614b79848e 0x318a5cac41b082a) (w 0xdf41634bb187d6 0x31a4373907e86fb 0x1df43b18e4b1716 0x306648388ff180f)) (q (w 0x307603c86c31235 0x308660e8de712ad 0x1d5461086c306f9 0x15cc08b8c190c3a) (w 0x259a1becc071246 0x24ec1be8c070d82 0xdf604f89371246 0x3c2c01f84d918c1))) (q (q (w 0x2204754817b0cde 0x157c0ad82090f52 0x318c49949238ae2 0x18746ba82090f46) (w 0x1df474883eb11ea 0x46c08b87891246 0x24dc3aa837d0ae6 0x12ac32b437d813e)) (q (w 0x1afc1be44ab8952 0x1fdc095437d923a 0x5845ec45738f92 0x305465841618f9e) (w 0xd2a3fbcf0b0cde 0xdf446d49238e5a 0x301e2f78a1c86fb 0x1e8a60ccbcf11e9))))))) (q (q (q (q (q (q (w 0x30865a0839d0e2a 0x1a04060888d1a95 0x309e2d2860f141a 0x309c1158c19037d) (w 0x30ae1be81bf928a 0x1b5c1238b2f1f69 0x2cbe6a2879f1306 0x1ffc453810717d5)) (q (w 0x2c9c1a84c338eaa 0x30ac49d4b27914e 0x115c7244c2b923a 0x29e653c8fb4989b) (w 0x30ae04f8c2b126d 0x315639d873d1acd 0x318e1a883371915 0x2ebc257860712c5))) (q (q (w 0x31ae3aa87050e06 0x20164ff88050851 0x23d2636c11711e9 0x35d463ac8db0d1a) (w 0x1e746b8866898f3 0x10cc6564c7d8bb6 0x159449e8c818dae 0x1d5463e8e431386)) (q (w 0x328e71b8656993f 0x1e763e186070f3a 0x15946cc86d31a31 0x1cec3ce8e431386) (w 0x10845d78eb10e0a 0xcac1b981d9100a 0x1cec64f4ca58eaa 0x269463987051d62)))) (q (q (q (w 0x327e1ec83c9175e 0x1b5c655c2471935 0x327c5c189ff127a 0x18cc1018ca51216) (w 0x1d542b88c7911ea 0x24fc6ba877d0cba 0x1ca42ba4c9f9266 0x234c28d8720994b)) (q (w 0x24fc656893c9963 0x390c2b686d70866 0x1c1439d879d1e7a 0x19743aa85711a9a) (w 0xf2450289a5175e 0xf641b981d90316 0x1b4c2da41d998f2 0x2012502c65d0ae2))) (q (q (w 0x76450283730656 0x390c36a41d98eaa 0x269463987050f3a 0x15c41ec83c9175e) (w 0x10b2502c5a90cba 0x1ba44d28805031e 0x142c500418f93fe 0x1f0c31386691182)) (q (w 0x63c197871700ba 0x27fc2ed86e9134a 0x1d5404f8a0512c6 0x1c2c0ec8c791aea) (w 0x6c78b418f8eaa 0x1cb4394834b069a 0x118c5b1899b0af6 0x14cc3948b7e83b3))))) (q (q (q (q (w 0xd9411f8c9a8cd3 0x1cf448e893f127a 0x1ba44d287790e2f 0x2e0c30385610dae) (w 0x19743f3896313fe 0x15c43aa870b0efa 0x270c6408564900b 0x3ac43ce873b1f8e)) (q (w 0x31cc15689a50e0a 0xf541ec83c91256 0x1e763aa870b0f12 0x80c3e5c7cb0915) (w 0x23d40e08021020e 0x2e0c385891d0e2e 0x1f844ff86d70efa 0x258c4ff86070dd2))) (q (q (w 0x1d542b888050f3a 0x1a92010cd750cba 0x14444947179a16 0x1f862d58ebc8f3b) (w 0x20161ec89a51d61 0x1d7c40283471349 0x24fc4cd8934868f 0x10047a78b110a66)) (q (w 0x16ac35f86cf0726 0x242a1c9cf290c4e 0x1b445b6893f1956 0xe4c76286d7123a) (w 0x22343bc84af0e06 0x15c42d586bf0d9e 0xe4e683875f0cba 0xb0e37482c30e41)))) (q (q (q (w 0x83c3bcc15b1601 0x24cc46d890b126a 0x224e1c986d10d9e 0x24ae49983ad11e9) (w 0x15924e1c2a715c9 0x1e7c6cd8a059a32 0x35dc3d04ae58eaa 0x80c3838c7c96ff)) (q (w 0x12bc8238c73175e 0xddc2038b7f0792 0x2dfe2b8855f0e72 0x107c5d782fb18f9) (w 0x80c367873915ca 0x1f8439d8b1111ea 0x1b5c64d441f8b56 0x242c123841f0f42))) (q (q (w 0x157c5bf893d127e 0x22343aa86bf0ae2 0x1ce439d8ae50c32 0x1b1c2d586cf0fc2) (w 0x1f865588934883f 0x107c48588db0d9e 0x2b9616c8c7a883f 0x36fa5bfc39d0f41)) (q (w 0x236a63cc7550c3a 0x2214477875f1d36 0x1b3c3f0890a98fb 0x2cf43f947e198fa) (w 0x1fce1ea836d0ed6 0x1ba438d8d7f0479 0x1d0c5e287a119d6 0x15842148dd506ba)))))) (q (q (q (q (q (w 0x213c1858c0518e6 0xdb43f98885052a 0x24cc363875507aa 0x260c65589848ac3) (w 0x309a59ec927122a 0x1d045974bc5846e 0x2282597c7551866 0x1b5c2b68c7d8866)) (q (w 0x1e8c3d28c818e82 0x1ffc0838b2f073a 0x3a143cf4b2f8eaa 0x30cc7da87410e56) (w 0x30ce123860f0eaa 0xe746c58c810f45 0x1d543ff81071866 0x41c0f44c338c1e))) (q (q (w 0x15b2640c7550ada 0x3da017c6a5005e 0x3de1e48baf18e6 0x1b521e4c64b1715) (w 0x2f9463485a10ec6 0x50c4d64cab8c1e 0x183c245833a935b 0x37240fd8c8c8677)) (q (w 0x122e30785a11d6e 0xf543aa8beb0a59 0x23d2296ca270e82 0xcec29681070c5e) (w 0x251219dc60f052a 0x18be0a185a51132 0x30dc1294beb91b6 0x12bc2a1864b0ada)))) (q (q (q (w 0x1d5465588990b42 0x94e7258d070c1e 0x32ac0d48e19095d 0x4dc683860f052a) (w 0x5b41bf830b04a6 0x16847be896684a7 0x3bb44b34c379b92 0x5ec2bb80790c4e)) (q (w 0x3236307853302b6 0x84c64682e9186d 0x94c4ab891b120e 0x2ebc3544253852a) (w 0x1aa61ff8db485d3 0x1032108c2111be1 0x236c34688f5208e 0x1d543078bc5080e))) (q (q (w 0x223454f856e881b 0x323668384ae986f 0x12bc32d85230ced 0x183c2d2888d191a) (w 0x32ae2b888db0da6 0x114659c0751bcd 0x6bc0e29047126a 0x192c70a839507ca)) (q (w 0x26e43aa89630a86 0x11668384af0c1e 0x15ec60e84631329 0x3076313815b1bce) (w 0xf9419c8cb311a5 0x1ba460e85d9072a 0x1dfc2a1879f0f46 0xf964ab860f0eaa))))) (q (q (q (q (w 0x1b0c37a8ee51329 0x1e7c3c085c50e42 0xf9425786e70a46 0x1d54022899112ce) (w 0x1342022ccab0c1e 0x38540d4800b026e 0x1d5468384af0a86 0xf7c45b82ab052a)) (q (w 0xf9636989450c1e 0x183c2d28be51289 0x121474b856c89a3 0xbe442984ff0392) (w 0x1d8c3e1830d1cca 0x1c0c4dc86510e76 0x1d543be896318d2 0x171628b84a90c1e))) (q (q (w 0x241c03a833911a5 0x24c460e868d1bce 0x15c449985c512ce 0x134626888db0c1e) (w 0x350c3a48be108ad 0x16946d3814306de 0x1e74242436f8c1e 0xc3411d82f909fe)) (q (w 0x12b425486510f86 0xf7c45b87070a2e 0x405c2e18bd8890b 0x22ac452883d1af6) (w 0x10f421b86ff1146 0x118c34a8edd13b2 0x259c47789950d06 0x1b5c36184851322)))) (q (q (q (w 0xb5c18b87070e42 0x145c26b8571116e 0x134414a836f07be 0xdbe36984a90c1e) (w 0x183c3aa8d991899 0x169411b8680890b 0x170e38786a889a3 0x1c3413b847d0d71)) (q (w 0x11f607c814c84ef 0x1e8c37387410909 0x1d0472444859b16 0x52c6c587a31a32) (w 0x13f407045c586ae 0x21a433b823b0052 0x145c060871d1a32 0x183c61b856f1a86))) (q (q (w 0x183c3aa85c48adf 0x15be1ef856e8b8b 0x326c21b8f8518ed 0x1a0c1238a4f1f6a) (w 0x1c361ef88b68d53 0x327a387c4bb0885 0x1da448a871d831e 0x1e763aa870b080e)) (q (w 0x101c3b4871d1309 0x3b32429c7550e16 0x2e944cd82e51a26 0x7464587cf1dca) (w 0x3ed41a8872d01de 0x12ec36b89ff073a 0x91c7e78a4f0d2e 0x21a63d5809f0d06)))))))) (q (q (q (q (q (q (q (w 0x214c434871d1305 0x1c2c20387690f3a 0x8449d479d8eaa 0x1e7649987ab0f3a) (w 0x7466184a50fad 0xd443968335066e 0x214e1238fb5114e 0x10541f58e910da9)) (q (w 0x19ac2ed87a3073a 0x1da43aa8633041e 0x1e763ce893b0efa 0x1cb429d86f70d51) (w 0x110a4b1c99b1dca 0x32a442887ff0fc6 0x19ac650883b0bb6 0x27ec47c8203182a))) (q (q (w 0x27c3c48963128e 0x326c25d86d70d06 0x242c4a28a4f048e 0x582221c5710abe) (w 0x176c3ff810f0242 0x43e101866b0fee 0x23d42168a9718f1 0x31bc4608233208e)) (q (w 0xdf4737810f1373 0x25142b8855f127e 0x242c49a89330682 0x7b4354410f8886) (w 0x12ec21e863b094e 0x2cf45278fcf12c6 0x262c61584d7130a 0x24544ae8b2f13e6)))) (q (q (q (w 0xd043ce8789021e 0x18c47f5410f927a 0x7b43b689e483db 0x30d43aa8a79165a) (w 0x1e744a2890b0c62 0x214c2094443821e 0x258c77283ad0f5a 0x30ac30e898511fe)) (q (w 0x24544ae8b2f1316 0xd043ce87890886 0x30d40f64443821e 0x245c4c881ed8c62) (w 0x43c221898312be 0x37dc427410f8f3a 0x110e0a1836b0a5a 0x1e943a0814b1409))) (q (q (w 0xf543aa8a270a5a 0x18c422189328c77 0x19ac7548a148d53 0x237410187788f5b) (w 0x1eb42ed863b11ee 0x247435485b5052a 0x18c448587690ae2 0x24d43ce810f128a)) (q (w 0x18ee0fe817a8b6b 0x19c22dac5b51275 0x1aa628385ef8bde 0x40223bcc3030831) (w 0x24c2427cc1510ce 0x2a3a429c90903da 0x1a6c34b84890e52 0xec420d887f0562))))) (q (q (q (q (w 0xf7c45b82d7143a 0x19ac28185db10ce 0x86c60a86a90cde 0x246c48988f1186a) (w 0x106a244c5710f12 0xb5c1d8841501a2 0x178443383df116e 0x19bc33585030bb6)) (q (w 0x241c2af821b0d52 0x7b414a84890ae2 0x16d442982950912 0x213a068c79d021e) (w 0x86c785866f1d76 0xa543188c3511f2 0x344487892112ce 0x3462da810f0f3a))) (q (q (w 0x24ea087c0771539 0xec420d40d181a2 0x346068893c83db 0x15a40c985451a71) (w 0x322c2ed86fa87bf 0x122604f8f0b0cd6 0x25422dac70b1265 0x1d5443485b50e3a)) (q (w 0x322c42345b58ed2 0x15dc25280eb0912 0x176c3ff81070cd2 0x1d5404f8f0b0cd6) (w 0x16d44a24489848e 0x2514010891e8b6b 0x16d648585b50d37 0xd044a280211265)))) (q (q (q (w 0xf7a2dac5b50043 0x1d5446d85a91ebe 0x15dc0a9816f03f6 0x1d543ff81070cd2) (w 0x80c4dc43df848e 0x17406387ad0cd3 0x12241ef85db0c3a 0x3aba063c4870c62)) (q (w 0x1d543ff879f020e 0x31e063893287bf 0x1faa221c4431239 0x1f2a37dc8d902b6) (w 0xf542968c05020e 0x3c2c24384430df6 0x18c433585db0cde 0x236c10686688887))) (q (q (w 0x31c31884430412 0x3442da89331216 0x1222063c93b127a 0x121c4858633041e) (w 0x3282221c0c701a2 0x24fc244cc7f0d06 0xc3c74888f50bc2 0x106c3358f0b07d6)) (q (w 0x83c3198d6b082a 0x1e8c1ce891d052a 0x2514295877d0eaa 0x110c068890b090e) (w 0xa4c78940d1818e 0x3c2c75d884f0527 0x27c3c4866f0cd6 0x83c4858631186a)))))) (q (q (q (q (q (w 0x24ec49e80c701a2 0x30fc0ab8fd4818f 0x7b666181ec81a3 0x47e7815d141d) (w 0x30d40f680d1000a 0x3461f98778800b 0x259c07b84630d09 0x2654219844b156e)) (q (w 0xf641ea86bb005e 0x285c39f87410efe 0x1e244ef8e431a8a 0x1b843458755013e) (w 0x7b42ed8e2e83db 0x63e3b4818e8887 0x14b635d8c9f1266 0x14b42dac203120d))) (q (q (w 0x1a6c22181ed0c3a 0x17433740218042 0x27ec07b85010a36 0x1b846408ab71266) (w 0x351450b877f0e82 0x1a120f6c0210c62 0x10cc390892117a6 0x1aec0178c730d92)) (q (w 0x1b843aa83d507b2 0x1e043a0873f142e 0x146c55b402f9a8a 0x50c18e856d0e42) (w 0x2bb410c88dd1186 0x1b2464188c28433 0x19bc2808721063a 0xa543868e5f0432)))) (q (q (q (w 0x1bd40f6802f123e 0x1d043b6877f0f5e 0x1b843aa8d45142e 0x12ba017c0210c62) (w 0x3de30c860701ee 0x1ebc37a88350e41 0x1b8407b8b830eda 0x38c1678d3081ef)) (q (w 0x86610188f683db 0x19ac333850101ee 0x18c401785db0c3a 0x248a010c0c70042) (w 0x157c5b1899b050a 0x26544b384630926 0x112c4858f210ae2 0x390c35d8c810866))) (q (q (w 0x285c1ce8d450e82 0x2f041ac856c805f 0xc3c65840f78eaa 0x2adc383841b0602) (w 0x1c34828821b01ee 0x1a2c3c489111262 0x1dfc3a08e430dc2 0xb3e50b839d1a8a)) (q (w 0xbc16787151a89 0x31c010852b013e 0xc7415640219276 0x31e1008e7e805f) (w 0x582152c2a51099 0xd420afcbd902be 0x229a0b0c1b9036e 0xb3e1238fb518c6))))) (q (q (q (q (w 0x302a18ec06d1af5 0x1b4581435980da 0x112e75d866e8887 0x159a15fc2bf0f5d) (w 0x9a42bd452b827a 0x14b64cd84630e52 0x18a4334c5e10cd5 0x1a6e32e80208c53)) (q (w 0x2514203818f193d 0x1bee090824c831f 0x63e34d86c3031d 0x1fdc49e86fb02bd) (w 0xdcc1958a6111ea 0xd2c0908a6a8e17 0x2154522824b06a2 0x30544358867143a))) (q (q (w 0xb5c622893d11ea 0x3c2c2ed870b05d2 0x298404f844b0cd6 0x15ca090c3730656) (w 0x3ac00d80490406 0x29641a6834b0aea 0xe741f58aef134e 0x4840fd8431085e)) (q (w 0x5b43aa809f031e 0x247434d832b06e6 0x48634d865d006a 0x2eba0c7c3f90f69) (w 0x394218842f05f2 0x1c2e10188f486e7 0x24fa38ec1211265 0x57c435479d9d22)))) (q (q (q (w 0x7643ce89910df6 0x2f2c20a82db07d6 0x1a6c1408629075a 0x76633785031e16) (w 0x14ec40e88830bfd 0x1e8a2ffc99b0a5a 0x1d543be879d1762 0x1e240ec85ff128a)) (q (w 0x1c7434d8281013e 0x83c33585db0cde 0x14b449f41d98e3a 0xfac4358e91103e) (w 0x1df43d1839d082a 0x14b614089450eaa 0x251448e8a4111e9 0x140c2ed852d0bc2))) (q (q (w 0x83c6b58b1b1e16 0x76634d871d03b2 0x2d0453e8c5f0761 0x3c2c2258c1510ce) (w 0x19bc3358f0b0526 0x764499820f0896 0x486090809f0f12 0x486090878f0d35)) (q (w 0x48609086cb0d35 0x2e9441e82e51a45 0x5422341d99dca 0x3d52149c4950922) (w 0x482225c29310aa 0xeb420a41218c66 0x46c08587d88a5b 0x19bc246857a8bff))))))) (q (q (q (q (q (q (w 0x3182314c6a91eaa 0x3c2c2bd84d90bc2 0x17ba38ec66f0cd6 0x1fc38e8f550a12) (w 0x1f3c3e687df0c52 0x236a03fc0110212 0x11a478945098242 0x1e2434688810f52)) (q (w 0x19ac7858509013e 0x14f461845ef8cde 0x15ec008803f00fe 0x1fe0bd81770aee) (w 0xdf449f85ef1239 0x24ca090c6330242 0x56c28445ef8382 0xa0404f878900fe))) (q (q (w 0x142434d81210682 0x1fe28482090c66 0x253a090c6c502f9 0x2f14521890d1866) (w 0x30cc46c4509984e 0x142628488d711ce 0x239a314cbc51265 0x142431488dd0676)) (q (w 0x24f234dc07f0042 0x2474362c90b1866 0x24ea38ec07f1276 0x2c4c245478f80fe) (w 0x56c3078eed0c4e 0x1fc01085090917 0x24f419d89328043 0x1da436a80210677)))) (q (q (q (w 0x2d0431740218f1e 0x7ec0a18df9073a 0x23d400282528a13 0x1424485893d11b6) (w 0x3adc0fd870d05ae 0x101c3078eed0c4e 0x1b54010871d052a 0x2b2a002c78f0ed2)) (q (w 0x6fc64088db0866 0x24fc49a891d08c6 0x1d046c28e4b1216 0x143aa86e10f3e) (w 0x2b2a010c78f0c1e 0x24d446d81bf88c6 0x3dc219890b127e 0x1d046c280211b4e))) (q (q (w 0x1e3c3078d8b0f3e 0x163aa80050dc2 0x266a010c5a90a55 0x3de59686450e4a) (w 0x23ba295cd7b10b5 0x18a446d462f9436 0x170c206479d8f1e 0x2514307875505d2)) (q (w 0x10365e3893485d3 0x17bc48e42e985d2 0x17be59a89348b87 0xba42e1840d1289) (w 0x1b4c3c780050f3a 0x39ea174c933000a 0xdbc655440d875a 0xf961b783e48b87))))) (q (q (q (q (w 0x7ec30787551841 0x237a3cec2e9184e 0x170c3ce80f70da6 0x1e3c1748407000a) (w 0x14b6109852c81ef 0xdbc1f2848b0089 0xba407b878f080e 0x1bc66c4045800a)) (q (w 0xf9600e849286df 0xba407b8e810089 0x3de29e8ef2808b 0xba62318edd1f49) (w 0x1602286cb0009 0x56c31d4045927e 0x18ee1f984128917 0x1e3c022862906f9))) (q (q (w 0x5b43d585c28c53 0xdf403f8c2b0f1e 0x18a4203871d008a 0x170e0b6869a80ff) (w 0x1e3c03f8509184d 0xcec3c745098b86 0x94c5f5433b80fe 0x39ea129c78f0ed2)) (q (w 0x1e8c1ce88d507ea 0xa5428487550e2a 0x3a0403f878f0c1e 0x1fc19d840704a6) (w 0x94e1098cba80ff 0xcee61f8afd0fad 0x112155c2ab0e19 0x15ca03fc07f0d86)))) (q (q (q (w 0x1aec022450981d6 0x1e4245404580fe 0x170e022894080ff 0x24744ce87ab083d) (w 0x1b542d589331276 0x106c29d8c668c53 0x1a6e10d88bf09ae 0x186449588f5095e)) (q (w 0x10dc36b83df0c3a 0x25145278c9b0866 0x242c49a82470726 0x2db449d893f123a) (w 0x1b542d5888d0f12 0x35321c9c629080e 0xd1c57a4629868e 0xd1e683875f18d6))) (q (q (w 0xd1c386cab111b9 0x24ec48583930b86 0x11455888ea868f 0x1c5420f870c8e2b) (w 0x24ec1a3890b0726 0x2ac44844347926a 0x107e46c89271242 0x170a1a3c393068e)) (q (w 0x24ec1a384071126 0x12bc1d6869a8e1b 0x1874303861911aa 0x1b5c219843707be) (w 0x1a0c1238c9b0d32 0x2ac43c488e711de 0x1f5c4108b7887bf 0x42c08d89f502ba)))))) (q (q (q (q (q (w 0x23a4448863100f2 0x242c1ef898d132a 0x24547be88e487bf 0xe4c1a3870d07be) (w 0x19a42534347926a 0x4560be81151af6 0x1b141c98347083d 0x221446d4347923a)) (q (w 0x23d21c9c3470b86 0x141c281817b022a 0x1e411086310cde 0x24ec1a382950fc2) (w 0x170c2b083931216 0x15ba08ac935068e 0x1a7444287f30b8a 0x1d5414a85c30b46))) (q (q (w 0x45608a860f068e 0x45608a86bf0b85 0xd1e32785950b01 0x1e5a1c9c2471b05) (w 0x82465d43df8bd2 0x15042c68580883f 0x158639a8580886f 0x32922b7ca750ab1)) (q (w 0x19ba2e2cd2109b6 0x7140d446078446 0x223230cc101072a 0x180c4f046698a52) (w 0x1a7621c8cac8d37 0x6a42c1800d0905 0x120a1cac3950c32 0x1cc47c6461980b2)))) (q (q (q (w 0x24721cac3950f46 0x1242362cb411256 0x251436289471546 0x40422e81a90556) (w 0x1d9c5c58e3d0b02 0x7ec2a38e13072a 0x35141158dfd0a02 0x1dfc25686770cf6)) (q (w 0x2ffa0d4c69b0c06 0x25ea155c125075a 0x35144bc8b8b195a 0x1b163ab879f0dae) (w 0xe743628b411301 0xaac49287570f46 0x256c47e89790872 0x8ac6a281a91296))) (q (q (w 0x19ec0fd877f1bfa 0x6a634d809f0c06 0x249403a811f02f9 0xaae46488e312b6) (w 0x1e8c3988ced1c79 0x19ec2a38e13038a 0x716301877f034a 0x28b40e2809f0555)) (q (w 0x1a6c33d81fb0476 0x19dc297877f0352 0x1646ce41c58c06 0x384c1ca87671c7a) (w 0x12b447182ab8a8e 0x8c43bf869b013e 0x6a4301867b038a 0x1dfc25682aa872b))))) (q (q (q (q (w 0xaae301867b0462 0x25e44ad80751881 0x7141ca82ab1192 0x14043bf8d450a5e) (w 0x6a404f86030cee 0x19a449b41a98d36 0x6a60d486030cee 0x7160bd8bf70929)) (q (w 0xaae0bd8b03111d 0xe5610382051185 0x16021ecc3d91aa1 0x3fbc3d8466988e6) (w 0x1b1627b87208d37 0x19a632685950cd1 0x1c362ca864d1a69 0x1ae238ac0731ed5))) (q (q (w 0x1c763b385810e8a 0x12ba3c7c7651501 0x166411b879d96e2 0x3d02301c6030c26) (w 0x19ec32480c11a96 0x1ed63a68dd68f5b 0x352a3e5c0c11a95 0x1f7e33d80c10c92)) (q (w 0x166411b86030f59 0x1eb63268dcc8c07 0x27523f0cb91095d 0x148c7a047eb8e62) (w 0x6a632481a88fe7 0xd1a2b0c7310ac1 0x1ce460443478eca 0x1c3456885889043)))) (q (q (q (w 0x21360048168908f 0x160c2c385d30cb1 0x5ec00881768cb3 0xc241d9841a909f) (w 0x30a434c22110a7 0x193c60140c389fa 0xec64e44fd8eca 0x220e693817702fa)) (q (w 0x129a42ec3b910b9 0x545f948858bbe 0x5f42ae85590076 0xfc359489382ee) (w 0x22de666817b007a 0x22fe3ae81491b0d 0x24e4464c09f126d 0x236600c894a91af))) (q (q (w 0x23ae59b8c0f0af5 0x23c611883c70855 0x242604f804512d5 0xe4e1c987291f6d) (w 0x218623688611051 0xd1e32789b7068d 0x1ea486c5990cfd 0x12fc2fd407b8972)) (q (w 0x2446327878e921f 0x244e69084610921 0x1df45c14915943a 0x246e2708a1c922f) (w 0x156248fc1131ffd 0x248e08989218a72 0x19c2492c6271a2d 0x120a493c66703ce))))))))) (q (q (q (q (q (q (q (q (w 0x18345b2493189da 0x2676570855892c7 0x32e24d3c6370ccd 0x24324dcc6b109c2) (w 0x47c1c9490d8c9e 0x1ac468e86ae93ab 0x2786308856693bf 0x3a1a4f2c64f1631)) (q (w 0x184445f421d843a 0x27fe01e8178917f 0x1f5a34aca470d29 0x15aa502c10d023a) (w 0x10c2507c58d0eb2 0x159250ac42b146a 0x3f642ba4a1b8eba 0x16944f04a2d8a76))) (q (q (w 0x2906326805893c3 0x3dd2521c64900b1 0x5042b54a478a5e 0x29ae0a18d6894b3) (w 0x1f3253ac083001d 0x3fd43cc47cd8216 0x3fd468847998d06 0x1a8469b4a798d06)) (q (w 0x1a863a8835d1bb2 0x2c7a54bcb071f69 0x82c20d4a9d8446 0x27ac2ab4aa3861e) (w 0x1bc03282e895a3 0x141c2f6867085d3 0x2bbe76f856a95db 0x8b407384f301b9)))) (q (q (q (w 0x2bd60fe8cba81bb 0x2bf6032804702f5 0x186c30480dd095d 0x1d9c23c8b4e81bb) (w 0x2c6630084ae9627 0x8546d04b1f8c1a 0x19243008dac965b 0x1d7467e4b2f8a82)) (q (w 0x2cf63068dec966b 0x2d3e15e82b50835 0x2d9608b83bb06a1 0x203a59ac5451669) (w 0x136c287480f8c22 0x75a5bcc6710cd6 0x31ca0e8c1d107ce 0x12cc22343e796b6))) (q (q (w 0xed410b841a96b7 0xe743948694842f 0x38f234acfad0ab6 0x113452c4b918c92) (w 0x29663048568889b 0x15a24f0c13d13c1 0x2ec63ae8545026e 0x2f0615982b106a1)) (q (w 0x66c2b4802915fd 0x8ac30889e11ac6 0x82e1058dde95ff 0x2f162f480410ce1) (w 0x161a5e9c3551059 0x1fc42b44bd982ca 0x2f862a685db0be2 0x3b25f5c44f1bc9))))) (q (q (q (q (w 0x13e45874bf7846a 0x2ffe004814c961f 0x27ea601c47d19bd 0x18742b28d991a32) (w 0x33e2604c5910a82 0x37b42574c0b845a 0x303e0d48b711dd6 0x236176808d0cf5)) (q (w 0x19ec34086491d8d 0x2dc459e8b18983b 0x267a58cc58d183a 0x2fa42724c1d83c6) (w 0x1c0436a4be98452 0x2edc0f7827c9843 0xc6c5d78834984f 0x16142ea874a906b))) (q (q (w 0x120a07ec0f901fa 0x1f3a2eacd251c3a 0x115a5d7c06f00ca 0x164c2c04c2b8eb2) (w 0x26dc4d84c338a82 0x13c627884ed1363 0x2bca169c63905a5 0x18e458a4c378c72)) (q (w 0x310631c8eb8962b 0x1eca626c4a91c9d 0xcbc79b4add95ba 0x1c0c32a878e98c3) (w 0x2bc621a8af08f1f 0x124215fc2bf0f65 0x18d428187af09c6 0x319e110841a98c7)))) (q (q (q (w 0x124424b803f08e1 0x18d4281866688e3 0x1e4c05d827c98d7 0x1dbc4cf89cb0702) (w 0x31de3b28cd68177 0x1fda23fc47f1b71 0x5045d94c818f9e 0x320e0a08fe49767)) (q (w 0x3276119832f01cd 0x115a64fc7670b09 0x29dc6e84ca5989a 0x18342574a779bd6) (w 0x2ee10a80ba9953 0x1ec2625c6391895 0x88405d4cab9fea 0x345ff40bb8cd6))) (q (q (w 0x159401885d897ff 0x32c632684ae8063 0x3e3a659c2b30831 0x32dc7c5841b07e2) (w 0xbec5404cb58442 0x2a063be87c11cca 0x16446cd8a770e25 0x8bc33c4a778a82)) (q (w 0x1f3c68d886a9973 0x2a02660c15502b2 0x22dc5434cc58eaa 0x1152543c683192e) (w 0x1f3222ac02d099a 0x13642e247cd8236 0x15d439482688b8b 0x56426042698af6)))))) (q (q (q (q (q (w 0x106c0bd830902aa 0x3d42260c207082a 0xfb43e94c9782aa 0x184452a4cd387e2) (w 0x152c2e74a55845e 0x173e2a38a9a8a97 0x1bc63ad825d0de1 0x1ede29b85e30f6d)) (q (w 0x287210bc30f042d 0x10543cd82db096e 0x2a6e6c78c950836 0x1f3a66cc1171d49) (w 0x2772672c35916ee 0x272c3ca80d9097e 0x1dbc3cb85bb0ede 0x3665db899f09ce))) (q (q (w 0x2792343c7590d0d 0x177c78749dd8eca 0x2796785866b0cde 0x1f2450285391f6d) (w 0x1940378811102e 0x185c3a98a8099db 0x1c8c6f087c699f3 0xad43ca47c78eda)) (q (w 0x124267ec3b30826 0x219c26e86dd087a 0x2ae425b8e929a03 0x6ec3e74d0980f6) (w 0x14f450e8d0109ba 0x9f42bd85750a76 0x20bc4148ee1113e 0xb9c13e41bb905a)))) (q (q (q (w 0x12680c99f0aeb 0xdb45a640058d4e 0x28863ae8a20969b 0x26b2154c2a9110d) (w 0x16844fc48878eba 0x243611b890c935b 0x2f624fcc5471485 0x15045074a438a92)) (q (w 0x2cbe2c68b2e941f 0xb1a278c65509e1 0x19544d842c78c2e 0x18a63a686289363) (w 0x3022568c43915a1 0x1d6c38b4bd98e9e 0xba603c82e88e2f 0x1a52260c0790981))) (q (q (w 0x4d45044695823e 0x37c17880c49813 0x27c4a14d0b81ce 0xe2e11b838a9a23) (w 0x28321e4c7830791 0x344e11b838b0b9a 0x13fa68bc6051bc5 0x16ec3cb4d1d8a2e)) (q (w 0x27c4b645bb8ee2 0x34862838fde8ee3 0x2be05786eb09a9 0x2522691c2b10d2d) (w 0x3afa46cc95311b2 0x2d8458b4953827e 0x2c5e4cf827d0cce 0x6824e8c3bb13a1))))) (q (q (q (q (w 0x2efc5c14d27827e 0x162698c7530dc2 0x382a69ac7650c9e 0x1144b74d37826a) (w 0x2dcc7834d39813e 0x34ee11786170d02 0x2f8a69ec22f01d9 0x350e2578d3f8c9a)) (q (w 0x272a270c4e12051 0x9f20dbc1b5036e 0x241226ec4dd09b6 0x1ad2002c8fb000a) (w 0x124a6a2c2e105ce 0x1daa5adc49516b6 0x13c433f437186e2 0x19ec262867e8ed7))) (q (q (w 0x186630c85609a9b 0x369a6a8c6111b55 0x82a6b0c5430c02 0x9c7464d6587ea) (w 0x359e3ae81431766 0x33c26b4c63710cd 0x14e40884cf18e66 0x35c62ae85590a6e)) (q (w 0x21aa6bac36b1685 0x15244e34d778c6e 0x31c24e3c59902ca 0x5f26bdc5e30be6) (w 0x66a18ec177063a 0x3e147d04d7f827a 0x18c46804d838db6 0x2ebc5b584949b0b)))) (q (q (q (w 0x1bfc45188a5107a 0x120644b848096d7 0x21ac6388205188d 0x36460ad857a9b0f) (w 0xba6cac4510acd 0x14cc2c2402f864e 0x1ccc3de432782a6 0x186639a86189b2f)) (q (w 0x2b0a39ac4110f25 0x3444d14d9d841e 0x368e281866e9347 0x3e5a6d6c5e91b39) (w 0x36be44f84a70dba 0xafa6d8c631194d 0x2ac5864db99152 0x33b4394824e961b))) (q (q (w 0x33b60be8fb700de 0x48a6cfc5f11b3d 0x2ebc0be817b02b2 0x48e61184a710d6) (w 0xb6416f8fef0f25 0xfc453c84190dba 0x227465b8d8f143a 0x346c0914d8f90ce)) (q (w 0x1cba091cc1f1a42 0x4e44d740ef81de 0x36f62e284a6935f 0x27ca54dca9b0ce1) (w 0x37066628dbf8f1e 0x370e16c82df0d69 0x1e4a2bcc84f0af1 0x371e2f68667096e))))))) (q (q (q (q (q (q (w 0x1ea40ad80f70af1 0x48a2bcc6330412 0xc047cd41238412 0x5400f82909b9b) (w 0x303e2cc8c0e9baf 0x125a676c21319d9 0x8140e24ddf80de 0x130e26185669bc3)) (q (w 0x156a6f1c0751ed5 0x13e402a4de597e6 0x1d5c41a83e680ab 0x30121f3c32b07aa) (w 0xacc7f844f9942e 0x29246228f0b0cde 0x10645a082d318be 0x2dba169c3f5041e))) (q (q (w 0x35d448e4b6f8ca2 0xc36328830c980b 0x35d6300864b1bf9 0x31e256fcadf1239) (w 0x2b526f3c7551d5e 0x18044134ad58972 0x37ae0228942904f 0x29064fc8a41095d)) (q (w 0x37b61e883230859 0x1dc26f8c5eb12e5 0x59c23f4771808a 0xfa61f4891c88ff) (w 0xf561ea83e70861 0x293a6fbc8d71285 0x153446b4df98866 0x38162fb88f49c07)))) (q (q (q (w 0x1e0c32981a51449 0x31661d38c58834b 0x381e11886110cf5 0x159a68fc4bb1a3d) (w 0x31f62ed879118fa 0x382e3b286531c79 0x50c504c60d1411 0x33a44414e118b5a)) (q (w 0x1d7441b8b289107 0x2694555839a99d3 0x17c4583439b855a 0x3ad24e8c9d10776) (w 0x3c2c26c803f0af2 0x18cc6c687a90cde 0x2aae104884f02f6 0x329c5e286371125))) (q (q (w 0x224e104811f0bd2 0x1a02583c4cf0de5 0x2b0270cc67f0b9a 0x19246d44e1d823e) (w 0x28262d08a089c4f 0x1b5639086e30da9 0x1eda71bc3bb1339 0x19ac6e38b1703b6)) (q (w 0x1dbc31c899f2006 0x76e2f48ab9057a 0x7523dbcceb1239 0x1dfc3708d19005a) (w 0x333a0eacde70f02 0xaec1a84b178eb2 0x333e1dc8fa10577 0x272a12dc25b1a4d))))) (q (q (q (q (w 0x23ea20bc99f082e 0x3a675c5e90be2 0x34e44bd4de7804a 0x25de48489769a73) (w 0x240c25d8ed11915 0xcdc08f81170d2e 0x3ed445383510e56 0x1dc44bc4e39848e)) (q (w 0x39062f68fa69c77 0x3eea722c4d7095d 0xe7c4d54e498236 0x3442378b949357) (w 0x392e2cb81a8972b 0x1fba5aecb5d11e9 0x24f45698a910486 0x22540838c7c8487))) (q (q (w 0x26c23f7c24717e2 0x1a024d8c70908f2 0xecc4174a918a4a 0x25244ea894698fb) (w 0x91c5934e4f929e 0x2c9c2ed8a96964f 0x22f608c88bc9ca3 0x106c184830313c9)) (q (w 0x394e319820f196e 0x395647c89d51201 0x1e433789250929 0x395e4ea898e924b) (w 0x235200bc0171239 0x393c46e4e559caa 0x236c4ea8b5e9c9f 0xdd41b6890b123a)))) (q (q (q (w 0x3864819868086eb 0xf2e1e581d69c33 0x394272ecf7d1271 0x3cd447a4e5f875e) (w 0x399e49488c09ccb 0x6ee57d845f0375 0x2b3a736ca311b31 0x2af400b44e389c6)) (q (w 0xcfc09b8364957b 0x64c4d78a74826f 0x15042c88564935f 0x28c46ca4a758e9e) (w 0x1c246da4d95895e 0xdc63a883708e13 0x23647b86cd0119 0x2ce23a8cce91239))) (q (q (w 0x296205ecb3f017a 0x374c48e4a598a86 0x2a365468d2a967f 0x39406f82c50169) (w 0x37e1178a90816b 0x250a162c5251971 0x17ac44145259c06 0x194c54f4883842a)) (q (w 0x2d1e41d8b469523 0x33e1dc80cf0f29 0x1ccc2b086bd0c31 0x105235ec64f0c33) (w 0x189265cc3af17be 0x12a433b867f0456 0x184469b4ce9895a 0x27c59989429b6b)))))) (q (q (q (q (q (w 0x2d463b08b509667 0x247206fc61501bd 0xdb45a143d387a6 0x2e005884c86db) (w 0x2472426cab70ac9 0x17c47184dd39eca 0x1c843b68aba9c07 0x4f45324abb8f7a)) (q (w 0x8b41978e209c63 0x186c2c78c089c43 0x3dc0ad8aaa9813 0x2aae5f6891c81ef) (w 0x2fb6037811b02f1 0x19fc3408651163d 0x39ee61f882c9ce7 0x215a73fc7331d5d))) (q (q (w 0x2cf47398517163e 0x17a40ed89ca90af 0x3a160d484ae83b7 0x2ae2716c4731c59) (w 0x17a468483df0aa2 0x154631a862b0ede 0x3092169c63905a5 0x1d943c78cc51a0e)) (q (w 0x3de31980f6998b 0x2472746c4d708d9 0x52448e48bf917e 0x29362918a4c9d1f) (w 0x38343df4e91895e 0xabc5dd4e0d8e0a 0x4ee09d891c9d27 0x175625686530ba9)))) (q (q (q (w 0x19aa19fc33f1239 0x1cb40674e978bbe 0x5260a483ca819f 0x24721e5c733177d) (w 0x45c542436b86d6 0xac41754bbf8426 0xeac5a7841b1a56 0x13c6278890c85d7)) (q (w 0x24721eec3dd1239 0xd7c48e425584aa 0xd8e1b1891c86bf 0x24721b0c3611239) (w 0xf4448e43c5878a 0x50e0a1891c87a3 0x24721b2c3651239 0xd040a6435d86ba))) (q (q (w 0x5160a2891c829b 0x2472098c1311239 0xd5c48e413f827e 0x52e0a5891c86af) (w 0x24723abc7571239 0x1d6c48e475d8eba 0xda61b4891c8eb7 0x247212bc2571239)) (q (w 0xf3448e433d867a 0x96612c891c879b 0xde212ec25d1239 0xd041bd43798682) (w 0x97e1a0825e86f7 0x992131c34104c5 0xd6c48e42658682 0xf861f0891c86b7))))) (q (q (q (q (w 0x24724edc9db1239 0x2d5c48e4a5f94be 0x2e065c0891c96af 0x24725c4cb891239) (w 0xb2448e4b8d971a 0x2a26544891c8593 0x247259ccb391239 0x2fe448e436786ce)) (q (w 0x2f9e5f3891c97f3 0x24725e1cbc31239 0x7e448e4b319662 0x278e4f1891c83f3) (w 0x2472629cc531239 0x2eac48e4ce199c2 0x273e4e7891c9757 0x2472511ca231239))) (q (q (w 0x35bc48e4b5396a6 0x2d0e5a1891c9adf 0x24726eacdd51239 0x20dc48e4a0b9416) (w 0x289e513891c906f 0x24726d3cda71239 0x34bc48e4105820a 0x3a2e745891c9a5f)) (q (w 0x24724e4c9c91239 0x33ec48e4e4d9c9a 0x3a0e741891c99f7 0x2472514ca291239) (w 0x389448e44998932 0xd601a891c9c4b 0x247274dcf051239 0x33cc48e4d539aa6)))) (q (q (q (w 0xa5614a891c99e7 0x3d3a439c8731239 0x3ee448e4e9f8682 0x396e72d891c9d43) (w 0x24721c1c3831239 0x79448e407d80fa 0xbce179891c83cb 0x24722fec3410bf9)) (q (w 0xc1c48e40d381a6 0x7d60fa891c860f 0x24720e0c1c11239 0xc2c48e41eb83d6) (w 0xc161a083048617 0x2472443c8871239 0x315448e47178e2e 0xdf61a0837c98ab))) (q (q (w 0x247223ec34108f9 0x29ac48e41a18342 0x2ec65d8891c94d7 0x24720e8c34103a1) (w 0x1a8448e4a1b9436 0x2d365a6891c8d43 0x247259acb351239 0xd046014a219442)) (q (w 0x1bc6378891c9807 0x24725ffc34117fd 0x254c48e4d619ac2 0x33c6678891c92a7) (w 0x2472693cd271239 0xf5448e4d679ace 0x37b66f6891c87ab 0x247209bc1371239)))))))) (q (q (q (q (q (q (q (w 0xf9c48e425b84b6 0x13e627c891c87cf 0x90a708ce111239 0xdc448e42438682) (w 0x2f605e891c8683 0x24721b8cc391239 0x52448e436d86da 0x11045288ece8293)) (q (w 0x156c3968ae88883 0x25ba00ac0150026 0x175248ec9710d7e 0x26942164a518b32) (w 0x38de2fb8e369873 0x3a8e26e84e10929 0xe1e093838706a1 0x2dd61478b750929))) (q (q (w 0x18f2753c24106a1 0x17dc4ce463d8232 0x3aae03a8cd89d53 0x25ea4d0c11b1341) (w 0x6aa756c91d013e 0x1d6442645d18ba2 0x2bfa426c58d0a82 0x1d946654aff8b4a)) (q (w 0x31f61d18c7c9997 0xce24dfcdab137d 0x30ea757c64b0c0a 0x3f8261dc5410b1e) (w 0x86c4338e2b01b6 0x1f3c61f81569d63 0xfbc7f0882916ee 0x38ac06d80d106b2)))) (q (q (q (w 0x4240ab4c3f8436 0x55e6c0893c8213 0x15042ca8b13127d 0x33fe67f8d6c9d67) (w 0x1b4c4854eb588ee 0x236c1dd8e391d6f 0x1a9c243894311ea 0x3ae67af8a669c73)) (q (w 0x1cc475a89bf1411 0x14742248541135a 0x30f471c49bf8b2a 0x3ad475c81571436) (w 0x11242a089ad0e62 0x41ec50485950a3a 0xc42574157937e 0x1ce46cc847d0b12))) (q (q (w 0x55c2a085950e62 0x2e4464285868063 0x14762ca8a4102d2 0x11dc2ca85890fc1) (w 0x1f842bf8eec8fc3 0x1cc46cc800f0aff 0x55c2a085950a3a 0x19240188e3c935b)) (q (w 0x2ec407c8589095e 0x26b40ab8595001a 0x3c0b387e08063 0x1f860ab8f5f0266) (w 0x36ac00781570afd 0x1f8401881350b2a 0x1f8401881350a3a 0x159a018c1570a82))))) (q (q (q (q (w 0x15a43988a41115e 0x16540ab85410062 0x38f408085d8826b 0x19a409a84af0c92) (w 0xc42b487310e66 0xc62a0859502ae 0x250c08b83bb1611 0x3da2080c8f511b6)) (q (w 0x1a4409b41358ede 0x250c3b78ac70866 0x176c0808945127a 0x59461d86110c1e) (w 0x19342b0856b1b8a 0x162407c8595190a 0xc43068601095e 0x1654589893f0a82))) (q (q (w 0xc43068601095e 0x1f6c6f340f98a82 0x1aba080c563093e 0x2da41fb83f910c2) (w 0x250c341876f176e 0x121c4a2893d11ea 0x176c2b88169006e 0x3e401886110c1e)) (q (w 0x16243648c3b09ae 0x273400741379d66 0x11cc2b085410202 0x347402981688203) (w 0x162407c81370dea 0x402029c4730c9a 0x1654326805308f6 0x2c7c29480f90062)))) (q (q (q (w 0xad469140318062 0x3e61dd84a080a7 0x1ef2080c2331809 0x4de3b287830ca6) (w 0xee414582b51f41 0x37bc17e41578482 0x5a60188d8b10de 0x5bc3e78f0b10d5)) (q (w 0x8d46a9416f8236 0x1cc439e8362856b 0x14761dd8b9888f7 0x3b2a2b0c64f0ed5) (w 0x189406045638482 0x37f2060c4a9095a 0x15fe327890d098a 0x16265b88eeb0d01))) (q (q (w 0x2242ce81670325 0xcd47c48c8e8bb3 0x1ac0308a991e76 0x227a035c2470522) (w 0xf0636f83c11092 0xd02312c4bf0db9 0x2bba334ca6f08f6 0x337a348c6690e76)) (q (w 0x4ec1b046df8a8a 0x245c4bc476b87c2 0x212619f83608fc3 0x1892430c13b0335) (w 0xa847de8fdb048e 0x23d41dd89428c4b 0x22be262862290df 0x25da2f0c5e1180d)))))) (q (q (q (q (q (w 0xc449d490d8c1e 0x1a1e3b18686935b 0x12ba4dfc15b1271 0x2ddc2ff45438a86) (w 0x22042bc431d863a 0xa147c4834e8af3 0x273612e8364850b 0xc42303c50b0c0d)) (q (w 0xb6c4188a1d0a0a 0x3c2c74b8cb719a6 0x35ac1758aad082a 0x20c631983af041e) (w 0x2922520c62b1d2d 0x2843e983550aea 0x1b746358897113a 0x18e462245758f22))) (q (q (w 0x2b1e30d8d029493 0x2bbe3548c151981 0x2c5258fcdbf1989 0x1b1c08a4b698bb6) (w 0x2e463af8a80822b 0x29fa025c04b04dd 0x7ec5a04b99873e 0x301e7e88a169763)) (q (w 0x371c1c082bd0ae9 0x267c1ef85e91572 0x2f9425745758ede 0x11c642f847098d7) (w 0x165c5a889f90905 0x32cc20a49f98ec2 0x1f5c7b88efe96a3 0x14e40da801102e6)))) (q (q (q (w 0x141c77e8d21092e 0xaf46b880a1086a 0xf7c2a88ab908ce 0x1dbc31586350bd2) (w 0x10942738fd282e7 0x191c25341b58142 0xb647f745518c7e 0x83c6c74c8f98ba)) (q (w 0x1afc25689f89967 0x14dc21a84ea93f3 0x15642ae801f04a2 0x39c2275c11f1c3a) (w 0x18dc6594cc18e4e 0x1a4c2504cb38c5a 0x17a41d782e315c6 0x28ec70683ce8d27))) (q (q (w 0xf3e257851f0dce 0xf3a28fc6ff13bd 0xf3e3b2878f0efa 0x194c52581a717a9) (w 0xf3c0d3c60b0a8e 0x11c641e8470879f 0x303a220c1270881 0x136456249df8456)) (q (w 0xf843d244d9892e 0x2b163c8855c9497 0x2a0434487871dd1 0x1d5c0f2870117aa) (w 0x193c3b28c691222 0x2a0608c8cec8f0f 0x3a12309c6131471 0x95c1ae4a398b2a))))) (q (q (q (q (w 0xbec2024c0f86d2 0x1d54307848485f7 0x16040c2858a890b 0x110c3eb8b94830b) (w 0x31c442a8292972b 0x19042744cc590d6 0x2ca2274c4dd0dee 0x412c39a4ced804a)) (q (w 0x32542aa8a7e8e6b 0x17a458d4d1d8746 0x279468d8bfa9a47 0x4401f8efe97f7) (w 0x2352008c4970922 0x17a456d44978bd6 0x362e609893695b7 0x363e6758df11209))) (q (q (w 0x260257bcaf7126d 0x251204fc975013e 0x24e26ccc9431572 0x2326dfc9370032) (w 0xeec3cb4de78b32 0x16643d64def8bb6 0x12a425686208f5b 0x1c8437a87b0895b)) (q (w 0x297423b8d6c8c43 0x31545d589cf001e 0x164c1b588730d92 0x3c2449d48738a82) (w 0x1d741b58cdf1766 0x21cc2a085930286 0x174408248739272 0x20dc00783d3078a)))) (q (q (q (w 0xdac5c68a290eba 0x1f9c31145d18286 0x1f6c6b685cd03ea 0x65c7d8823700a2) (w 0x50c1b581671ac6 0x28a45c684c90b26 0x17442298872906f 0x21ce49c8b8d106e)) (q (w 0x273e3278b530f81 0xf4c1ce8e050751 0x33c423d89cf1702 0x66c4a18937004e) (w 0x24ec11b83670b32 0x21cc49c836b027e 0x176c6648a0a8753 0x189c760867b0136))) (q (q (w 0x3a439c237133e 0x16641b582371d36 0x282e1e9835c939f 0x2d4e3ab87e706c1) (w 0x24e41d489cf1275 0x1efe67887be8753 0x242a4e7c32b1215 0x133c5c94b8184b2)) (q (w 0x133e56f8ec70d02 0x10ac1f5899f1289 0x193c32684af099e 0x6643ed86270c92) (w 0x180c2cc894302ce 0xea449d836b046e 0xf4c0d043a99272 0x1d6c1b044cf8276))))))) (q (q (q (q (q (q (w 0x3a844e5893d073a 0x404098833f128a 0x26c0078d8b126e 0x24d43c4836b0ba2) (w 0x230413a88f49727 0x2e4c013808b099e 0x33cc49e4b93926a 0x1d245fe4bb3926a)) (q (w 0x4ec179866703ea 0x142c1b5827511ea 0x9d41e988f497fb 0x24dc4608bb317fa) (w 0x20c02889351b16 0xdac5c98167106e 0x2c2c4a24b938f12 0x8a447a81db15e6))) (q (q (w 0x5942a48e9b03f6 0x16741b5800f126e 0x2e4c04480910ba2 0x160a585c3a91272) (w 0x4c40078477195e 0x2e4e2ce8197027e 0x335c12dc3d104b5 0x25143b28af30c4e)) (q (w 0x3c67d893703b6 0x80c5c9816502ce 0x167452f88f50be2 0xea449c8b0b06d6) (w 0x1f2424087929727 0x2a9421d87250a72 0x26741de855d0ab2 0x33ac083803711ea)))) (q (q (q (w 0x24d41d4813b0286 0x2c5431744819392 0x231c119816d180a 0x33ac3f8895904ea) (w 0xea4240813b0286 0x20dc49b44819726 0x1f0456189448c5f 0xcc210847b19e2)) (q (w 0xdac31787510ba2 0x17340fd8593171a 0x297c0cd80cd17c2 0x1d7451485930a82) (w 0x1e2432e836b126e 0x8cc67386708b9b 0x97461045d183f6 0xf44192835d1576))) (q (q (w 0x19c4313850118ee 0xdac60281fb0cd6 0x17343b485e90eca 0x18bc0ed89448c5f) (w 0x2c2c5c984810b9a 0x22ea240c3a91272 0x10e45fc878b0bd6 0x24042f58b148b9b)) (q (w 0x30dc4b3462f9322 0x18bc2e687f191f2 0x1f9c485836b00ba 0x17361d484811286) (w 0xd9e09d822906cd 0x12044a1836b0b9a 0xd9e1b583668b9b 0x1aec26282fb0da9))))) (q (q (q (q (w 0x338c27c8f390852 0x17341b383e70dc2 0x1da41d4865d06d6 0x12044a187e70eae) (w 0x2c5447c42fb8a9a 0x4c419f8b5286cf 0x8cc1ea45cd86d6 0x12044a1836b05f6)) (q (w 0x164c41b875085f7 0x24dc36ac36b0286 0xdac1ea48378fce 0x250c41b8938933b) (w 0x326c4ca48378902 0x1e8436b8ac31322 0x349c555823f0e86 0xbe443d86c1001e))) (q (q (w 0x176c25684051e2a 0x1b2427c84290616 0x8a42e6875707ce 0x7ec32e87e70daa) (w 0x20dc17d836b133a 0x24e424089430752 0xbec3b28d6e85f7 0x24e41b584811286)) (q (w 0xc2e02e866a85f7 0x6c463b8ceb0c4e 0x250c12a83e78202 0x101632e80350382) (w 0x9fc1ae818b0d6d 0x19ac313807d0842 0x1b0c6758c0503f6 0xdac20284cf053a)))) (q (q (q (w 0x24e40e089430656 0xea432e82fb006a 0xff43c2838e80fb 0x382c6e781ab0906) (w 0x30140d8818d1486 0x3c0b28549020a 0x1b4c3b2807d010e 0xf9a03ec93905f6)) (q (w 0x7044a1807d04b6 0x197417d80351272 0x2dc4ba407d8752 0x2de4e58ae11322) (w 0x133c1ce86cb19d6 0xd409f8257181e 0xef45b041058cba 0x14dc21a86b118b6))) (q (q (w 0x3bc44808991131a 0x63667985590aba 0x1b6437c8bd3082d 0x2ae462d83bd1736) (w 0x23ec4b6896f0ba2 0x33ac1b5818d12ea 0xdc56c8bf2831b 0x15743b78c931f7e)) (q (w 0x257c4b0800f0ab2 0x4c40c68a1112ce 0x2dc1ce835d020e 0xa7436186cb04ce) (w 0x1b4c082832b06d6 0xbec01a8ceb00fa 0x259a05bc3a90cba 0x33cc317418d86ce)))))) (q (q (q (q (q (w 0x33ac1b5818d126e 0x1b4c05b8259031b 0xbec03e865d006a 0x29740c840b78752) (w 0x41405b813b0452 0xea4369807d06d6 0x231a05bc93905f6 0x416338850b15a2)) (q (w 0x25b44808c371321 0x259c61b82a28357 0x101c0d5810512b2 0x1b2c1958a610da6) (w 0x8cc0fd865d006a 0x8fc1b5894307aa 0x1d043bf84f48357 0x289c0c5817f0e72))) (q (q (w 0x1eda0c5c36b060e 0xd7c17a8743067a 0x62c2ed81ab053a 0x1d5c3f383d50852) (w 0x24e41b580b71286 0xcac03e83a90cba 0x2e446940b785f6 0x2b0c4ba896717ba)) (q (w 0x2e4598800e8173 0x1b4c1b581fb030e 0x21c02f865d006a 0x63205cc093011e) (w 0x2cc432e80350da6 0x133a0c3c36b0262 0x21c0078187052e 0x1f417d80b7011e)))) (q (q (q (w 0x2e41ea89430752 0x1f417d83a906d6 0x62c1ea40b7816e 0x343421340b986d6) (w 0x17a41e9822912ea 0x176c05c89431b1e 0x24e41b5832b016e 0xea432e82fb006a)) (q (w 0x17ac47c407d80fa 0x1f44a040b792b2 0x10ac19e8a3480fb 0x4c442440b98862) (w 0x24e4697807c8263 0x61e1198fb280fb 0x329a0c5c31504e5 0x265c318818d83f6))) (q (q (w 0x6c6318899e8357 0x706399874306c1 0x30140fd8e2f1275 0x8a471a807d0706) (w 0x7d46b78943180a 0x7d61c1893b06d6 0x1e244b58d8f0615 0xdac2d586a084b3)) (q (w 0x36fa12dc8870e92 0x9ce4a082678ae2 0x2cfc535829780fa 0x6c449d42a386d6) (w 0xcf4639842707d6 0x15c42d98887128a 0xdac1ea894303ea 0x374c13942f580fa))))) (q (q (q (w 0xbd61b5807d05ea 0xdac17a80b91ba9 0x39bc47c40b98342 0x1e2433585f105fe) (w 0x7ec2b8893b0abe 0x7d405c82330452 0x4144ac42f580fa 0x15c44bb80450ee2)) (q (w 0x1e8c5c185db1282 0x1cdc17a89431a22 0x68411f836b0382 0x1f405c823303f6) (w 0x261c0d58970820b 0x2d4c535894304ce 0x7d405c836b020a 0x363c335410580fa))) (q (q (w 0x96c464893b0abe 0x2e40fd8229020a 0x2e60fa807d0ae2 0x267c1f5818d084d) (w 0xdac1958035126e 0x24ec03e85710abe 0x2e7440a403583ea 0xcf402e82f30582)) (w 0x15c41b58c73065e 0xfac3d9410580fa 0x6346d88105084e 0x4163b7836b00fa))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,47152682302493003382161436),(3,220453289377796),(5,10201784453),(8,198092471690860207566194122770),(10,3136185197056112009221),(11,8412152194057900466201),(12,8120885333),(16,8117526769666905841817),(17,722987208043732520057752944644),(23,12483698833),(24,123709488275657),(26,4543737652898887542266895761645620),(32,68725181653069),(34,139102516093015),(37,2619698892536864374823),(41,55531914272813),(42,126457260597391),(44,9076798002144061571207),(45,1035941177416278183),(46,85771571437601),(53,250079907973851330217171386385),(61,51132458672198),(62,106113140441140),(63,391853302507347993),(64,65288783422208158022705300),(70,557140121031331022552951160860),(79,1144053407936053374),(80,4021840617514677665836),(81,68726724984883),(87,8117504253867792375965),(89,572025878662610973),(90,515044717463179285298995593348),(91,7822320292946741272648),(92,67707225465346810048577588),(93,38388006895683750760710169),(94,9408708773485762191412),(96,76170628643448888942133404),(97,122607224619151),(99,103912372183069),(100,247613700556333164107648778244),(101,563003285440184340),(102,5111771402567281864138860839272596),(103,563017029201076269),(104,571992889958408224),(105,1148524019194265652),(106,27204041017111690512547879),(107,436899746289295377),(108,4686036000755103023164),(109,292758717542432797),(110,547233879785268492816664854664),(111,1013428677172764817),(118,1013430876934242449),(119,549493036112060435),(123,563003285574320153),(124,563000534513254429),(125,69823350833177),(126,4990076945549871644891738849583251),(128,1148524018120400948),(130,2241487621679856344543528968280535002128228404),(132,391830761713639443),(135,328798509677707281),(136,27203967239142594794635270),(138,9335174014715659878487),(144,2213847997219260760069),(145,53332018798617),(150,25389360799404313821626372),(152,9002857885865545457716),(154,38388006922695450907066412),(155,140203706245335),(157,86321931657268),(159,84122639835188),(161,117108257234996),(162,86321663090740),(164,66498779175494311507755060),(165,117107988668468),(166,5756068780064155664437),(167,954848893111279751),(168,35893456234921920675547322936431018116),(171,4686035973815725793318),(175,1787980734951661572),(176,418863904819781661),(180,1139534415213011132),(183,16118796218247631296296920847959080966),(185,2576175535807113129702865215496238),(193,9408852905719624155286),(194,74357129229057803179991193),(195,65289115531148881464270983),(197,58337459986447837324058759),(199,69826371108911),(206,9371648620262064889941),(207,16643711061),(208,7121289979352054923316),(210,631415919036265033522105000068),(211,77078356160939826206998685),(212,1139534415481471191),(214,122608030015634),(216,572025878663061566),(217,563000536124137532),(218,2576135920818977133846715372519468),(219,572025874367619093),(221,11602063208964857935087172587769505039212182093868),(222,418870503634346005),(223,3800421132488487018521),(224,1130506872912248884),(225,10847149441632870662150),(226,4990022472863264430258459691393032),(232,5111711971772292256281481385705525),(234,42041926838358558450422165389465329812),(236,311992023466418580665611681865),(237,69827377766485),(239,238715522013962260),(242,9408979010356273111092),(244,9335083946571133788180),(245,9335174021312259760180),(246,515044718533180521813973803150),(248,58337681405931764137042065),(250,9408708775684315709492),(252,968343197439230004),(261,35738288988177),(264,328778717394550801),(267,562985690300915729),(268,864776896872185889),(270,292756517445337105),(274,83568588398613),(289,8412616101107161800757),(294,454903698095767557),(295,88255311515560969450618884),(297,2693517391279308349460),(298,95119098552372),(299,92919806599220),(300,67707668020547201729806420),(302,125905692565556),(303,774711505958502453),(305,1026913085091250229),(306,1026915284114505781),(307,14228070487),(308,10847149437785721061416),(311,2140029502325107515398),(312,1324114368627269641),(313,16644735063),(314,563003284634443793),(315,9076838540037728886919),(318,69827377872990),(319,126456656355462),(322,255031667983396377978766172164),(323,22542538678277),(329,97926681115946059326627910),(330,139102516387892),(331,1117009268773691444),(337,7121289987048636317748),(338,175375997321260),(340,7121222419309793493125),(341,27203708975707366006923272),(346,68010047175509187411091508),(347,37479061866046405432614940),(348,900803494196871191),(349,490925348289355796),(351,13503588686185123004494),(353,1139541561568633005),(354,68010268698602297154052241),(355,9335151503314123161757),(356,9002839868169843277876),(358,85767611654165),(359,250089278182088114108220383238),(361,8523620417),(366,418877101442629640),(369,563009333223759925),(372,3800470679781304901641),(373,562985691106353184),(374,1013431975707672733),(379,1144031959606591520),(382,1139534415213011140),(386,7379400237759766896661),(390,1148541614803247264),(396,106115355779217),(398,15089828494601804316697),(403,9076798002144060530711),(412,1013431976714281105),(413,122406432604747098205863942),(414,12550823988),(415,12013690932),(416,1121531561642238004),(417,572024227247915055),(419,9408911458012673679558),(425,73752518749803148616515732),(426,1824027674583752780),(427,103916265185332),(428,184665178854596613),(429,134702859329588),(430,846777896022474804),(431,9002857885867223318580),(432,9002857885867223187508),(433,9002839868169239298100),(434,9002857882567748780084),(436,106115288604724),(437,106115288473652),(438,1148554807130456116),(439,454903699236659205),(440,73752592536779443454320692),(441,626460531142294351367126524040),(442,9187347845150466154581),(444,864792844556238901),(445,1116998273120665653),(446,1139537709519003701),(450,8265145769249046364316),(451,46733271146501),(452,831925025839625061987854589985),(453,1013431975439507609),(454,15369576488),(455,140204511649982),(457,3726625148993387438100),(458,105562780213273),(460,1148553159809392795),(461,77076142290419659933319322),(472,1819489987679600669),(479,3800470672084522532871),(480,307042075775552169938994429980),(482,106115557187636),(483,106115557081245),(484,140203236532443),(485,1130533264211607716),(486,139100906020916),(487,77078356160937626244219037),(488,106115557072948),(489,106115556941876),(490,1139516820946157620),(492,139102986444973),(494,103915459944500),(495,563017030140862524),(496,139100905775156),(497,139103053660317),(498,328801257114370053),(500,77078282130749906077515828),(513,53332421550148),(518,35738289086493),(520,37782363340203724858834988),(523,477900472245833618766617624668),(527,436889298781020180),(530,4021840609816753848364),(539,9076811516241478590662),(544,55531041890309),(545,238713322386694149),(549,2028481149447986733830678185058374),(550,73752444949314405024342149),(554,116561655931021),(562,2535548814156867580247910194921476),(567,1819489987679658030),(568,252566972018359216770139103300),(570,1040453574143418569),(573,1112490274037334068),(574,5756068781163868618805),(575,8523368657784918974599),(578,76472970819351584565690556),(580,2089338282383829604903477802434576),(581,47830702170120),(587,5756068751473296187416),(588,66498779337646440899985460),(592,563000534983155748),(594,391858250309730311),(595,224306412503116),(597,123160269340877),(606,1639370194458083389),(608,2693517401725474119684),(609,8117540287063730528404),(611,139650862653527),(616,8302025742199268319385),(617,5756068766866458976280),(620,3726625152293264719880),(622,69827377635407),(623,30226134187202777844858884),(624,69827377619015),(625,4095636590562067726380),(626,7121271971552024567961),(628,4686036001306335371334),(629,2028468767024947240043588029317145),(632,77077323008161510090875033),(637,1148557009710866622),(638,1148557008301646014),(644,25388475337674377253666820),(646,13503584172140067930182),(649,14757823148216879308818),(654,563017029335293981),(655,7424169089927089231643979087937582),(658,14362312789),(661,1463717709329129476),(662,292768064196550681),(666,463918596079820825),(671,436900846203305999),(673,117112150016204),(677,74357940935342691024519315),(680,224308895670348),(687,139652338819167),(688,9408852906269715587232),(689,490921499461754888),(691,990910679573102740),(695,414377898989232148),(697,25388475337673277540712452),(698,38388006909196199044751433),(700,463924093772202009),(703,77077323008161509956657305),(705,999917878962077846),(708,9335065929974877388960),(728,977347095474798616),(730,1144000075715584033),(733,68725852823612),(734,1144030860094988372),(735,56631627382820),(736,110016861721360227189096492),(737,139104865656919),(738,56630687965263),(739,4021840617514879008812),(740,819240),(741,722987208486467894123423760388),(743,76473634987712128990503090),(746,77078097834465200302645448),(747,328789163828887559),(748,7933005263191407755399),(752,29319882571365127322697757),(759,900789751375388694),(765,29017651170518961356374044),(766,702645110458195989),(767,1842001386330562566),(769,1139534415212847257),(771,436900845800923153),(777,139103322087612),(780,631423778013390785985061249224),(783,1139548160047816861),(784,8707800048278948495422),(786,13429792686745225437225),(788,9408979025203304079544),(797,571992890830880815),(798,46731190542358),(801,14462711280079942778886),(812,628947897159993720095716720790),(820,9187451416397091078196),(834,114903864623172),(835,77078245412926886963200178),(838,47832312815641),(839,360328107062009881),(840,5050931607441117862727569982521396),(841,4612140935321771057205),(842,76472675112928023675314201),(845,572017632728301606),(846,486445391383535689),(849,3689691127350883926025),(852,436891499951816733),(862,631423778013390787634328690888),(866,1062963875161890992),(870,1013398437112578076),(879,604183655912936424537983180932),(886,184665178586136583),(887,1148557008569901247),(888,8449626711987856973876),(893,454903698095841285),(900,1148544913673674942),(901,10469777441),(902,1013428127551529120),(903,11953981098307493601284),(905,1121517267924459668),(906,22541666271249),(907,4787215711312250152694669764755508),(908,140204242903217),(910,71939609662750368669941926),(922,309521886043722883689515171884),(936,534855084593248318369779728436),(939,16980549684),(941,16443547700),(942,16443416628),(949,76473560930493464069742644),(954,2039910),(956,292768063793995808),(957,85772108210197),(963,77078356079878331449212980),(965,436889300593090577),(967,140204712845519),(972,3800484178484686872608),(974,8302016736649750872224),(978,139104060407996),(979,626471413061253009550160543838),(980,53332152991769),(982,8302003220899375030417),(986,1139547609352380569),(991,631423777754956204073821569076),(993,140203706269886),(994,292763115857453076),(995,77078097798420454123036742),(996,213856219611140),(997,8302025744948584390816),(998,1769943792292634630),(999,218254266122244),(1000,50583239548948),(1001,213858904293420),(1002,55531578957860),(1003,222652312633348),(1004,224851335888900),(1005,999917878961578119),(1006,1013398437112283152),(1007,8302025743849005654176),(1008,9408979005957957517398),(1009,26391030702085),(1010,9408979022452780179613),(1011,139101174472756),(1012,68725651152941),(1013,139104798736604),(1014,436871705521192977),(1015,534854476883351220476549963817),(1016,76774168945773310303076384),(1017,8302025743298578620569),(1018,18135842856279375626797062),(1019,119688342051743856322674717),(1020,10219933115482406223945),(1021,1121446890589298761),(1022,136902151184436),(1023,9335043348743948935188),(1024,3350805),(1025,3252503),(1026,1148557009710751933),(1027,68726255132717),(1028,3318043),(1029,1139544860909068476),(1030,136902151184424),(1031,8449622212786611527828),(1033,3252517),(1036,3350821),(1037,1116994422614433833),(1039,3252519),(1040,1130522268155822230),(1041,2028451434957481429006789376000004),(1042,216057927548972),(1043,1013431426489131212),(1044,217707194990636),(1045,307039658735623721469522329636),(1046,222105241501740),(1047,224854020571180),(1048,4612122915424361160744),(1050,139103590424753),(1052,3350833),(1053,213861052039244),(1054,216060075294796),(1055,9335178535358992711837),(1057,983112),(1058,60451899439488349652942889),(1059,8302003220902125445140),(1061,9187491979583754051737),(1062,69219305198682468769243342),(1063,17593863946245),(1065,562985690569449504),(1066,3252549),(1067,1148541614534860960),(1068,3318085),(1070,562979093835259945),(1072,65288783381671362859958324),(1073,3318087),(1075,222657145061452),(1076,4612122903328390979609),(1077,217709342736460),(1078,1139547610023649464),(1079,138548934582325),(1080,3431418694817707868166),(1081,2509127872034329572782664931290881944380227636),(1083,121504558489632),(1084,3318097),(1086,7933059319581075726472),(1087,4575283464424686755886),(1088,6107619353),(1089,3726679198784374906900),(1090,15053106167432971141196),(1091,7859182273494391136308),(1092,3318109),(1093,68725181423645),(1094,1139531116745236680),(1095,3320765255821773955076),(1096,3578997148809330630676),(1097,563003285439946777),(1098,486444288650321940),(1100,9408979012007151444116),(1104,486444289657053225),(1107,454900949786730537),(1110,1148541615004664012),(1111,9298167940976811319452),(1112,1134992872366907445),(1113,18135842856281024290144260),(1114,18135842856281025699545094),(1115,3800484196624749502471),(1118,382841704400756744),(1119,1013428127953821748),(1122,1139544860908699805),(1131,16980295892),(1132,1117010369560707136),(1141,77078245480411603684343830),(1144,8301904132363334828189),(1145,1148557009711046881),(1156,1139533859148005463),(1158,9335047914476721348704),(1159,32946770778245046251143196),(1160,1148557009174143191),(1161,463924642991120452),(1162,2089330852627457163428967479623724),(1163,140204712960188),(1164,1148557009711013988),(1165,28715308972093318854197292),(1166,116556286443604),(1167,1787975784867209222),(1168,50583239294995),(1169,50583239565331),(1170,40878142403238240929875604352962658329),(1171,53332488618047),(1172,328780366661976081),(1173,105563585749045),(1174,9150274193224595308596),(1175,328798508603834385),(1176,1035942826683719814),(1193,65289115463598735545638964),(1201,8302007727800557576352),(1211,1139533865389334624),(1214,977398225181523992),(1229,463922444504809545),(1231,69827377741886),(1232,238718270792998917),(1233,314462462050491363246976794649),(1234,140200686117036),(1235,53332488618063),(1236,108313439240333),(1237,382841706414252057),(1238,118211795820640),(1239,534838459797035636284502196369),(1240,1148544913069760719),(1241,896256462584881177),(1242,140202833862860),(1243,140203706269907),(1244,4685968447311387877414),(1245,66498963579883003948712076),(1246,51682885394454),(1247,14361501719),(1248,1148557009912430812),(1249,12886466733),(1250,50583374045204),(1251,1148541614467260563),(1253,69827377725500),(1254,73752924452052736723288116),(1255,12953460776),(1256,563003283292266521),(1257,572010483352510493),(1258,3726625148993387438105),(1259,3579091728801565245449),(1260,60480052568134),(1261,8117540287063797211188),(1262,1148541614467752086),(1263,1139534415212552345),(1264,1013427027301343385),(1265,1148557007965880372),(1266,309514329740787404001386004512),(1267,977365238222061640),(1268,64987179143083960426365063),(1269,454910297179234340),(1270,106115288473640),(1271,109414628007944),(1272,101709120864280),(1273,139103053717710),(1274,38387158331941711673212932),(1275,1139529467276009619),(1276,1121520016971981000),(1277,1139540462392582301),(1278,1139534415614607388),(1279,175654130839355399),(1280,119307279958088),(1281,14905261979071758606377),(1282,1824004580007124998),(1283,6825997952931338715164),(1284,1013427027905683604),(1285,7121271964953813876788),(1286,1013430875927609497),(1287,8449622213886928781460),(1289,84122639433780),(1290,7121289991448763343008),(1291,139103590645948),(1292,139104060145843),(1293,8117540287063797563444),(1294,3320765255823988736044),(1295,1121530462735098040),(1296,959370087072161844),(1297,117107988676660),(1298,968384434159108228),(1299,1139548159443738676),(1300,990910129816936500),(1301,1026935627428962436),(1302,563009333156831302),(1303,136903627808952),(1304,121510330744989),(1305,101715093651496),(1306,105015844151461),(1307,139102986592444),(1308,9335065929424517562569),(1309,139101979771037),(1310,7969952819276588228755),(1311,88859811116179601865359365),(1312,572025878663094304),(1314,1819487788119474205),(1315,1013430876934512785),(1316,8523620411),(1317,1139540462862049332),(1318,1139534415682797773),(1319,463926291520200745),(1320,631423777459965944126303174809),(1321,1148554810553467064),(1322,1013427027636887697),(1323,427876601364160520),(1324,9002997515050206601364),(1325,968358042658717828),(1326,118207768879236),(1328,9334921797191997825177),(1329,563017030140600349),(1330,7969952819276588228756),(1331,959350843269759108),(1332,117108257235078),(1334,121508719468666),(1335,136901614051380),(1336,136901613223960),(1337,65288783381671362859958405),(1338,1121517267924459716),(1339,1121518367771648213),(1340,463926291318824992),(1341,4095636601008770613294),(1342,69823350833184),(1343,32989308690452),(1344,2048733841840902485388977934409753),(1345,900803498021822473),(1346,292763115857379348),(1347,2089338270595290063989420543066116),(1348,139100905914420),(1349,30226466255621554296102916),(1350,4612172462716843630628),(1351,572010484829143110),(1352,9408979018604690989262),(1353,55531042119757),(1354,563003284902903825),(1355,4612140932571314167849),(1356,454892702644117542),(1357,309514329667076999896604573728),(1358,436884902009708561),(1359,139104127500494),(1360,16712114228),(1361,35738154770449),(1362,454914145604149268),(1363,1026930672377962516),(1364,869299193499615293),(1366,562985691106377760),(1367,47830903496712),(1368,436896997510029337),(1369,83015275585544),(1370,454914145604223049),(1371,1031444175731146949),(1372,69827377856604),(1373,631423777755100332456842076252),(1374,564538440425052069116923682841),(1375,2951807851951936446485),(1376,414377898519330836),(1378,4612176957520579371028),(1379,64382863906313925882445969),(1380,436884902144081945),(1381,328801260268757017),(1382,19647000139804861551255560),(1383,4095636594410358423596),(1384,454914145604149284),(1385,125357748035653),(1386,68727664648261),(1387,454899300049461268),(1389,563009333559468052),(1390,4685959439013628117054),(1391,106115557081140),(1392,68725651431484),(1393,563003285440069692),(1394,2361444477154198085648),(1395,382843355278901268),(1396,382835108740366361),(1397,3726656680789190877209),(1398,563003284903239712),(1399,314466089122981010476131082244),(1400,436895898602676297),(1401,436900846605959197),(1402,328785314732777492),(1403,116558702321757),(1404,391853301903335431),(1405,38387896237737305700835372),(1406,328784215422476295),(1407,73752776990693435192320148),(1408,328785314934104086),(1409,238708374114467845),(1410,3726571094801937383449),(1411,1135037413527888044),(1412,563000534983155732),(1414,7674624745370176069774),(1415,62871780468309880617443461),(1416,9335025395928627650713),(1417,8523409190731657134287),(1418,69825498677277),(1419,8449599695888791928980),(1420,123709488275616),(1421,53332488675393),(1422,68009493773195773224362132),(1423,140204712845525),(1424,7084252354570109820981),(1425,1013431975908450337),(1426,140202699579488),(1427,66498890031566697129222185),(1428,9002984003701568995476),(1429,562985690770677785),(1430,436878302859436054),(1431,8302021239699487768724),(1433,47834460299284),(1434,972894630654926900),(1435,495452589698629654),(1436,7121298997546895679540),(1437,30829121195326570865147908),(1438,1013428677710028960),(1440,69823350931488),(1441,1148524020200898612),(1442,562996688168656921),(1443,30226466282644251840389124),(1444,1121531562246709432),(1445,66497856833787026402869393),(1446,1121520016703365172),(1447,59927746158624),(1448,35738289020960),(1449,9334921797192131969076),(1450,76468284715779237832204329),(1451,869295894763405364),(1452,69826370846779),(1453,97926681115942210632744964),(1454,8301904129064263073820),(1455,2039880),(1456,38387490413869084560539692),(1457,463922444504735782),(1458,562979092895604761),(1459,9335065929974206242976),(1460,121504558489629),(1461,2555858459952540790044295180787730),(1462,2039908),(1463,1148541614534811808),(1464,1013428677844263072),(1465,8302021240249377882269),(1466,4990062091780815136696132941717512),(1467,391835709717291015),(1468,101553347930352102320373776),(1469,463922444504735766),(1470,572025877857533981),(1471,1139548161054703677),(1472,125905154768936),(1473,139105000005820),(1474,69827377684542),(1475,463918595878494230),(1476,7969952822025031721012),(1477,140204511650014),(1478,968391031027605556),(1479,9335065929974206136480),(1480,9408979025203170099420),(1482,314456416978594864540265103366),(1483,869299742986707031),(1484,35738087759892),(1485,60480052568102),(1487,8301827554674377588872),(1488,66497856797758229383905413),(1489,56631627399206),(1490,463926292795432998),(1491,69827377684545),(1492,1148553160883183793),(1493,65289853477490067149840436),(1494,1139534415213011092),(1495,1787969185918369801),(1496,88519209394236),(1498,74659139314011080502747269),(1499,69827377872958),(1500,138548934615101),(1501,1148553159809417388),(1502,9298059818841827450941),(1503,292763115857354777),(1504,29140346839060),(1505,963868736682508340),(1506,563003285440143392),(1507,572013783363952665),(1508,69826371051545),(1509,292763116058705949),(1510,959350843269857414),(1511,69823350874141),(1512,572024229395554336),(1514,9408979023552426016954),(1515,14647106647829904506884),(1516,626472923923357118407934222493),(1517,222657480679500),(1519,17046183999),(1520,4949442797771027083831316274978868),(1521,1013431976714764495),(1522,1148541614803321039),(1523,66498890031595289398247476),(1524,9408708773486836031641),(1525,8449622214436684669076),(1526,328791911534084101),(1527,4501505510174121058354),(1528,563009333827960868),(1530,436895897662758937),(1531,1013430876934185105),(1533,309514329076704617347842146336),(1535,702645114753835061),(1536,31131979875570177766735876),(1537,332153477494243710764112688966967449649205),(1538,1148524018590228532),(1539,9335083946566503374873),(1540,7933059331129169125523),(1541,869298094524833937),(1542,53332488708128),(1544,106113676836880),(1545,138544975421525),(1546,572010485097168925),(1547,572010485097603104),(1548,85770430324789),(1549,1148557008100319422),(1550,572025876313808919),(1551,53332421550112),(1553,46731391868947),(1554,1148540514956067020),(1555,69827377872919),(1556,454889953395154949),(1557,9039863975001919627396),(1558,37479061866046405432672284),(1559,69827176439870),(1560,25389360799403214108672004),(1561,9076798001594171441305),(1562,69825297129531),(1564,9408708775685859410080),(1565,1148536116775346377),(1566,1139528917520589001),(1567,314466089639638480371205775385),(1568,69825498578969),(1569,3726625152843020312601),(1570,8523595835),(1571,1787975784061992985),(1572,7932996253789706584092),(1573,69825498677273),(1574,139653010940109),(1575,56631425687559),(1576,4462664967283387205360403575185556),(1577,4624934147632914851794180778467380),(1579,69827377766462),(1580,68725651234869),(1582,69827176046639),(1583,69825296998447),(1584,869299194304897169),(1585,4686022487208381456452),(1586,114361021358189),(1587,436884902009765913),(1588,1148557009711014095),(1589,9408852908468940243148),(1590,85765463941141),(1591,12953460752),(1592,3542180230654153293840),(1593,12953534641),(1594,85772108226613),(1595,1148539965200146604),(1596,1139548158973976733),(1597,2361444477154332344336),(1598,1842040971433844782),(1599,3320778767723590647824),(1600,2576106208443833637324310746021892),(1601,8117540287059971874949),(1602,981902929958609095),(1603,9076798001594171465878),(1604,25390246441303524050518020),(1605,25390246441303524251942918),(1606,1148557007831867598),(1607,572017632728195119),(1608,37782953708079925550268453),(1609,68726255427661),(1610,68725651284027),(1611,218254736023556),(1612,382828510462550021),(1613,59380540940324),(1614,7674714813513627435144),(1615,8523395679932775022742),(1616,463924644199129120),(1617,5172603779724764302148122281754800),(1618,76775202269755489650253956),(1619,563003286044188704),(1620,1013431426824708302),(1621,4686022494356817854511),(1622,59380540940356),(1624,1013432526336352460),(1625,37782732329137742709096513),(1626,309514329593235979306726195225),(1627,68723839295520),(1628,1143983029191352352),(1629,328785314934104084),(1630,436900845800595473),(1631,572025876515348512),(1632,563017579560869933),(1633,1819489987478298665),(1634,2028478672056640181063602672287760),(1635,140203236507838),(1637,9408839394920943370390),(1638,56631627014151),(1639,572025875709927444),(1640,314465183056012789434441646124),(1641,213859374194732),(1642,563005484866117705),(1643,1148553159809441964),(1644,238706724847099912),(1645,999917878961684551),(1646,113261375807631),(1647,604183655912936430039030988932),(1648,8412688192242478899252),(1649,139103590383803),(1650,119989097514885949906165778),(1652,623989790068512244248981659801),(1653,954848891298914397),(1654,73752444958323253210849413),(1655,74357129233564152391467154),(1657,55615199843205515028537396),(1658,563003286043754525),(1659,702630267856863264),(1660,77078356160945324436471965),(1661,968391031362986036),(1662,563017027993190445),(1663,4990007617582904262690735348285575),(1664,69827377741871),(1665,66498484090639526938181777),(1666,1148555360443285679),(1667,140204712829133),(1668,572025877320769606),(1669,62871743399174749788635270),(1671,138001393885276),(1672,8322211925),(1673,1013430326172065945),(1674,563005485335814217),(1675,8302034752697057943709),(1676,1067478469435760772),(1677,53331616145440),(1678,4612068862333228113973),(1679,4021840607618468773892),(1680,436895898267099168),(1681,563003285574426689),(1682,1148538315999994054),(1684,5172623582532897679568312717508646),(1685,563017030878896181),(1686,1076486768202145926),(1687,136903627317300),(1688,1139536612960993444),(1689,436900846606229533),(1690,9408852906269715611783),(1691,9003002018649833971859),(1692,1139537163924217958),(1693,9335065929974876971153),(1694,1013430876934217873),(1695,1013430876934693071),(1696,76473782561643824523026564),(1697,8302025744948584440012),(1698,56629546967087),(1699,140203236270257),(1700,31133566489239492302807065),(1701,123709689569486),(1702,1013431976446238880),(1703,69827377766429),(1704,8302007727800288780421),(1705,65288783381669163299807284),(1706,65288783381671362860032133),(1707,14610226678178284904519),(1708,4990042280206309504225034221305990),(1709,1139547609419669688),(1710,9408708775686396280992),(1711,1013427027637182621),(1712,1013430326977044532),(1713,7969822190145161560199),(1714,69823350775825),(1715,65289853400911828973822004),(1716,1824011181775077452),(1717,53332153073729),(1718,9076770979996407218326),(1720,3394583758416736583686),(1721,9408979022452310376605),(1722,77077323021672859131453593),(1723,1783478785128742988),(1724,4575283472122610548773),(1725,37782474056700813969571856),(1726,232759931426677612220204130308),(1727,65289853400915678606860424),(1728,1031445275377049801),(1729,572025878931587117),(1730,572025878663061551),(1731,237711691510045668923557617689),(1732,1121490876490883204),(1733,138552692973661),(1734,563003285842878496),(1735,1135023664799686749),(1736,51682885550105),(1737,1013431976379097248),(1738,65894427121817113412665477),(1739,1148553161353314526),(1740,139654889046108),(1741,9187469459386929922181),(1742,69825498677313),(1743,563003285104205849),(1744,238708374383042582),(1745,436900846203641888),(1746,140202632265903),(1747,8302025742199402209332),(1748,1013431976714756297),(1749,8117540287063193264261),(1750,572025878663045185),(1751,123315045737117300424278060),(1753,8302034753247350358097),(1754,9003024536647970824339),(1755,140202833731774),(1756,14905541235787048927310),(1757,1139540462862344349),(1758,15053007084392475664460),(1759,14363033721),(1760,9408979023552426205397),(1761,56629546852399),(1762,1031442526463664276),(1763,563017030140936269),(1764,9335065929974743187604),(1765,76473782561666368001384636),(1766,797177268970749977),(1767,9076770979996205965462),(1768,1121518367436087446),(1769,65289853418943271457202228),(1771,37936372719621),(1772,9002984002601856114836),(1773,9408879927867479834831),(1774,9408960992110882447510),(1775,360328106927661061),(1776,4990022472863264430258459221565448),(1777,40133852315665),(1778,25692551701197325070286852),(1779,557140120994437534405532057628),(1780,53330676531248),(1781,117106310848599),(1782,7121298991499581726772),(1783,995364245313331229),(1785,1139528917520195737),(1786,88517196365916),(1787,14363033724),(1788,887265758219247657),(1789,1130525566757953671),(1790,8302034753247350628505),(1791,1148541614467653792),(1792,69823350931481),(1793,68725987008541),(1794,85770296336469),(1795,8302034751048126046365),(1796,9408852908468806017232),(1797,1148538315999994006),(1798,9408965512754483560623),(1799,8302007728900203028615),(1800,8301994212603360124980),(1801,1139534415481462938),(1802,9408852908469007302810),(1803,140201759989950),(1804,8302007725051845279901),(1805,8302034751047790502041),(1807,9187469458837173674137),(1808,7674768878700193783944),(1809,7563957791726800871560),(1810,1139536614906896436),(1811,1013430877136019657),(1812,1117019166727536681),(1813,436884902144081949),(1814,65289927291497307480203399),(1816,7969952819276588228761),(1817,4990042282019735149658621567631494),(1818,85770296369245),(1819,562996686222499860),(1821,1139536064412590180),(1823,68010047175511386971357332),(1824,314474553005990655443782287404),(1825,140204712960220),(1826,14631403599),(1827,1121531561441165465),(1828,27203708975707365537128454),(1829,1139547610023682263),(1830,7859141735599247138868),(1831,564564738362135384879714967593),(1832,65289853135170858488602665),(1833,37782510923160765480796201),(1834,564561109961182881686277660700),(1835,623990693146725068796143673369),(1836,4612122903329531928601),(1837,1139479981668597788),(1838,963810456794112025),(1839,65289853135170858824146985),(1840,10847149439983603220486),(1841,1842018980395655174),(1842,702630267856863297),(1843,648558480663453716),(1844,572025878662783005),(1845,563017029805056045),(1846,73752444949314405359919237),(1847,53332622778385),(1848,563000534513369133),(1849,9408852906269581377696),(1850,69824827367446),(1851,463918596079820822),(1852,121504558719036),(1853,17531121683041232512786438),(1854,68723839320093),(1855,1130524467044843668),(1856,69824827367449),(1857,7859258841833204129844),(1859,184665178586120209),(1860,1148557009576632508),(1861,9335065929424986906676),(1862,12028209428465325760518),(1863,117108525670452),(1864,9335065933273613664462),(1865,1148553159809417261),(1866,27204004159657838140555282),(1868,9408961008054606422200),(1869,65289927187891973176582196),(1870,572025879535558743),(1871,864795044049289269),(1872,55615199843208263807606836),(1873,572025877454987272),(1874,130618134431408136),(1875,270245117720600596),(1876,562996686692261908),(1877,328791911802544145),(1878,9335088446873300566118),(1879,1148541614735728785),(1880,2576106207235092483328596299292701),(1883,1646632),(1888,1013431976445812881),(1889,139101979811997),(1891,15101280465),(1896,463893304023654407),(1899,454914145738465353),(1902,463918595274121235),(1904,38386900045993434027507756),(1905,495452590436966473),(1906,495452590638293065),(1907,4949452701289053704875105606770758),(1909,139103322218702),(1911,1148541614467260561),(1918,563017029335531597),(1923,123709689569425),(1924,68009936535594184767340680),(1925,53332622811168),(1926,1008928926910300366),(1928,1121515609998917656),(1930,1144037465621504206),(1932,463924642588205063),(1935,53330676531260),(1936,69825498456124),(1939,247606143699950350403966746630),(1943,572010485164728352),(1946,563003286044024861),(1949,454892702778335252),(1951,954848886466486293),(1953,67103352950413652806238343),(1956,572004986935435337),(1958,47833118089236),(1964,562996686692458525),(1966,563003286044188737),(1968,69824827506713),(1969,454892702644117512),(1974,382835107062530056),(1975,454896551270359060),(1977,68009936535594184767242373),(1979,1148555359906750654),(1982,391853304118059033),(1983,8302034749398522790045),(1986,55531914371117),(1987,1842007985816510510),(1988,31131795439656287464644612),(1989,436884902143983641),(1992,3800484189480675614761),(1997,328789163828871193),(2000,69827377856572),(2001,572025878662881333),(2005,495452590168531017),(2006,382843355748802585),(2007,463922444504735795),(2008,65289853441461269392728214),(2010,454896551270432809),(2014,68723436593188),(2015,572024229798355023),(2016,3726625148993857298457),(2017,572025876515299353),(2018,572013783632502857),(2022,454917444138770437),(2027,360328106927792153),(2029,68726724976693),(2030,139104060407869),(2032,1819524072808636460),(2039,67627347927078),(2042,56631426015279),(2043,53332622876701),(2044,240187571441019951737509085201),(2046,436895897461628957),(2049,69825297096763),(2059,123616465476733266517180420),(2065,123314160279890963483697184),(2072,12839492374438441771036),(2073,1013431426824650909),(2074,68725584339004),(2076,123709890871453),(2078,563017030409134125),(2083,139100905013276),(2085,68726725025851),(2090,1783494178157273166),(2092,105559827742784),(2094,88255274414892394825711620),(2095,1876040),(2096,819272),(2102,3726535066004918345748),(2105,217707664891948),(2107,1646692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2756144 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d246e98be11be9 0x24dc3ae88870b52 0x6841b58035020a 0x7d405c893b0abe) (w 0x7d44a2807d0ae2 0x350474188d6806b 0x1d5c5a987490da6 0x15c405c80351286)) (q (w 0x6841b581c100fa 0x285419e82a2806b 0xdac0d08035046e 0x3014060865a806b) (w 0x15c41b5816b1756 0x8dc1e987e700fa 0x654689838b0b5a 0x8dc58e8d63006a))) (q (q (w 0x362205cc5ad06d6 0x16bc0cd8669004e 0x8dc01a83d106d6 0x2adc28c81ec804f) (w 0xd6c130856b1bb2 0x9cc15a8d611c9a 0x2b7c18c8b3905f2 0x15c40b58bc30206)) (q (w 0xf141e883d300fa 0x6546b18027006a 0x1f2060c23706d6 0x169414b4103833e) (w 0x26a060c0270182 0x3c242d28d671ac6 0x9ca04dc23706d6 0x30404d807d004e)))) (q (q (q (w 0x20433440278172 0x20611b836b0b5e 0x1f9c4a188731289 0x10bc1f5823712a6) (w 0xdac6b1819b0532 0xd405c8027046e 0x26c2d289368137 0x34c01380810206)) (q (w 0x2b7a013c237004e 0x1bcc65140818636 0x1c1468284ab0f06 0x2043af86c71b4a) (w 0x9c3f3807d0ae2 0xf4408189a515be 0x276c12c4081806a 0x195c29885d3093a))) (q (q (w 0x12ac3138e171e1a 0x1a7c23d87be8137 0x12ac04d87210de6 0x269408087051b4a) (w 0xf4c03e857115be 0xd43f3894307a2 0x31cc1b58081004e 0x232a040c035078a)) (q (w 0x26e02e88ff03fe 0x267c48385b519e9 0x2ce449d83eb0abe 0xf4c03e857106d6) (w 0x9c01a87e71286 0x3cba05cc2330102 0x1f9c4a183d31c6a 0x20449d894500fa))))) (q (q (q (q (w 0xf4c01380b90136 0x13747734027806a 0x99c03e40358c82 0x1fea040c0270286) (w 0x250c5af89371c0a 0x50c09d807d03d6 0x67c496409b804e 0x204013807d0136)) (q (w 0x26e50980268103 0x2e66888ceb1389 0x41c05c8b3311fd 0x26c01381430276) (w 0x242a013c07d0102 0x1b44485407d810e 0x39c27980c48103 0x8cc15383230552))) (q (q (w 0x18543f940878116 0x2db47c8893e8137 0x9c35f86d11216 0x1ed44a140b996be) (w 0x24e436881148183 0x24dc36789430182 0x2e449b40c18172 0x4f45da8cde8173)) (q (w 0x1cec2d5874f0452 0x2e436383771c8e 0x3046a788f481a7 0x4065af848701a6) (w 0x337c0838f6f16d9 0x9c49d8237176a 0x242c243874f0202 0x391c39d85ab0da2)))) (q (q (q (w 0x2d7c05c83770d8e 0x1e2401380d310de 0x3065af84870182 0x2512069c13d15fd) (w 0x1d3c2d58a530182 0x250a05cc3770172 0x24d413a80c19a0e 0x289449d88f51182)) (q (w 0x382c6b68dcf095e 0x40600781670eca 0x24d2081c6e50e41 0x21fc03541059cde) (w 0x293c44a81df0976 0xb5c132818b1216 0x9ea035c027054e 0x1ac06189e90da6))) (q (q (w 0x65c0838e69188a 0x41847d888f5127e 0x28942c186c9090e 0x23040138639020a) (w 0x66411b893b030e 0x251443e800f02ce 0x6640c382370202 0x21f400781671f62)) (q (w 0x1ae43e800f08fe 0x3e12061c2471519 0xadc616834f0e56 0x45619282d48203) (w 0x2b3a0b5c59909e1 0x9c4148418789ce 0x22ca0c5c2471532 0xec20a8bbf05b6)))))) (q (q (q (q (q (w 0xeb40be81770836 0x6c284418d822e 0x65e2d08d508037 0x67e107820711c9) (w 0x235a01ac45f0069 0x24ca0d0c939008a 0x293c00b41ab85a6 0x2f445208cd08383)) (q (w 0x22044278d7c83d7 0x7b6104815b0c66 0x236a0fac5db13c5 0x34e475641ff804e) (w 0x16688800484b3 0x258a0a3c1471b29 0x1d741b8425b8b42 0x9c62ce8e2c84cb))) (q (q (w 0xb12139c7650ba9 0x16bc1a0427b8c2a 0xa662938e20852f 0x2e42151c5a90899) (w 0x1d5c3b542a98e9a 0xade2cc857e856b 0x3412160c6171495 0x1d7c31442c587fe)) (q (w 0xbce3b28a5085ab 0x2f82043c009010d 0x3fc07e42f58eba 0x3fe398861881fb) (w 0x323a17cc7650d79 0xaf41e042fb85be 0xc1e2f48d7a85ff 0x26ba185c76f0685)))) (q (q (q (w 0x11a42744319844e 0x70634581c08637 0x22da00ac11d0029 0x1fbc72843238d06) (w 0xc7e18f890a8657 0x242a190c3211215 0xc54485425584aa 0xca6194890a862b)) (q (w 0x242a1a1c6cb1215 0xda4485435b8d86 0xcb6196890a86cf 0x242a18bc3171215) (w 0x25c48540938126 0x23e047890a812f 0x242a042c0851215 0xa6c485425784ae))) (q (q (w 0xa7614e890a8537 0x98213cc28104f1 0xa0412f42618502 0x98e140826284bf) (w 0xdfa198c2810661 0xa0404e43698502 0xdae1408378813b 0x220a140c28106f5)) (q (w 0x158c7d043718232 0x177c60643778772 0xdee0aa8bae86f3 0x2fa21bfc6f91955) (w 0xe2e4e7838393da 0xed409487f90021 0x2ad4571824901e2 0x10e45688cd5154a))))) (q (q (q (q (w 0x2a92078cc930bd2 0x17a45688ae30692 0x1d7c1a041298872 0x1a745628fc08493) (w 0x1a5a1d4c11f0872 0xd3c1a8872b0f22 0xa344038ae4877b 0x82468d43c18522)) (q (w 0x12920f6c0f703da 0xf161a582cf0e5a 0x7b21f3c5ed03d9 0x16ec54d41ed9b8e) (w 0x22aa1fec67109b6 0x764286853b202e 0x32ea202cedd08c6 0x8bc5cf4421842a))) (q (q (w 0xd3a213c0a5065a 0x4e08d81790026 0x1112215c72d1045 0x3db2226c55b0972) (w 0x3a9222fcccd007a 0x1d741b241198232 0xeb4090818c88d3 0x6361098121822e)) (q (w 0x1cfc35c827906b5 0x1f5a23dcb8b0e02 0x3a240ca051242 0xf6c41f449d809e) (w 0xd9c21444ab8efe 0x153c2a98ac0895b 0xab225cc247149e 0xb8a18bc321062e)))) (q (q (q (w 0x27e425743218bd2 0x165c6a68b711b26 0x136e2cb8d3e899f 0x38a274cbdb1059) (w 0x97a026c0e7009a 0x1a9426a82cb0056 0x24fc5bd89348057 0x3a3c505425f9272)) (q (w 0x13ce012809c89e3 0x96227ac08f1ee5 0x9662b8837d008a 0x57c0008071147d) (w 0x1144ac4071903e 0x13e603e806a86fb 0xcdc7c480471675 0x91c79d824d02f2))) (q (q (w 0x3222126cb0500f2 0xd3a284cf9b1852 0x5e228cc10b066e 0x127a024c03f0092) (w 0x28c46d545318a2a 0x349430481a48a93 0x25aa0d2cc3b0a92 0x153e083811f1b8a)) (q (w 0x159a2a9c6c71305 0x3d622afc61b089e 0x35646b643ad875a 0x15fe2298b288ad7) (w 0x1d742b48a6d06c1 0x16b64068a2e86c3 0x15a42b38c831855 0x13e22d9cc4d1e2a))))))) (q (q (q (q (q (q (w 0x13e6004854113da 0x1a422dac12520d9 0xd721a0c3410286 0x20209fc13f04ae) (w 0x17366ad825786d6 0x35b22b5c5410ad5 0xa4676405180a2 0x13e02780508053)) (q (w 0x338419f8b8106c5 0x31c2028c75d1466 0x29c04345d18966 0x29e1d38a7e810f) (w 0x266c0f781e30829 0x1be45db45d3970e 0x3b745d743f387e6 0x9f47fa891a8bab))) (q (q (w 0x1a0c5b087b113b2 0x92c34b46098ede 0x1cc08c424b8db6 0x13b627686c48233) (w 0x18664e789ed14c1 0x3832314c7651009 0x3a243cf8a89098a 0x13163ab877d0dce)) (q (w 0x1a220d3c765034d 0x1c1409b462f922e 0x1d942628a89095e 0x18a449946418f1e) (w 0xe642004657922e 0x17ac56043998e0a 0x35e232dc247024a 0x1a0c34e85bf1226)))) (q (q (q (w 0x1a7e12a89a48d23 0xd7a350c137095d 0x3fc3a183d104aa 0x1c0c32a87bd18ee) (w 0xd72352c3670eca 0xd761b384ad0d3e 0x1a7e12389eb16a9 0xf6c4fd861d03a9)) (q (w 0x41c08b890718f2 0x236c569869483ab 0xcc43904695927a 0x313a161c7110586) (w 0x10cc7d646b78e52 0x47c50b81e9073a 0x1b5c7ee8fc083d3 0x236c0f48243127a))) (q (q (w 0x1adc6b841e9926a 0x90e03c81790ab2 0x15bc57583b709d5 0x38245f28d4a876f) (w 0x33a235bc59905e6 0x34d471946bd8a2e 0x13aa361c7650c9e 0x23dc81c84d70486)) (q (w 0x15bc1dd83b90752 0xd1a121c5db023e 0x18142578c850e06 0xd1e3278da90c2a) (w 0xbbc2298b0709d9 0x3c4e184011652 0x150469a89c702fe 0x15844ee8db717ca))))) (q (q (q (q (w 0x13dc3de87850b1a 0x5fe3278765086e 0x1012177c7311b2d 0x34541b784950b8a) (w 0xba6341846305d2 0x26c2178c2f10661 0x9404c43318b1a 0x25cc72b88ec804b)) (q (w 0x2f611c80bc8133 0x1b0a1b7c2391bd9 0x163421b87c309ee 0x10c2200c64f0a82) (w 0x24f2202c9ed046e 0x13ae49b893f0752 0x12ba27bc23105d9 0x13aa0b5c16b05e6))) (q (q (w 0xadc0b544eb8686 0x1f043c184ae8ac3 0x1b163b2864f1b6e 0x151c46085011bc1) (w 0x1d943278eaf1a2e 0x1c0c0818e288d97 0x378c46741038a2e 0x12ba368c96111d2)) (q (w 0x169411b8b3d1aea 0x1804325867c8da7 0x1ae402b81828dab 0x1c044db876308f6) (w 0x60e3278b8b0e7e 0x148c23dc6eb0e41 0x60c23c84af0d73 0x10b440d83568e6f)))) (q (q (q (w 0x15b42b28675085e 0x148c26887210996 0x1e142578c730c1a 0xe3c38487330e82) (w 0xd6c38083c9198e 0x10be2d28e1a86af 0x238446a85fd1c6d 0x209c33d44d191da)) (q (w 0x169411b842f167a 0x14ec4d08d7c885f 0x12ba2b2c99b0e5a 0x8dc5b88b730136) (w 0x1b54456867e8137 0x96e2d0825b0a52 0x24dc3bd8e871181 0x23c007456d91b6))) (q (q (w 0x23a203ec07d011f 0x19d64b0896f0246 0x1b564ad812312d1 0x1d046fd8d2d0b01) (w 0x1c263b287c10f86 0x2f543a583cd0c5d 0x12bc329854703ca 0x1df43c78757098a)) (q (w 0x100c34843cd8eca 0x390c49e8ad30807 0x1e2449f88f507c6 0x1e3c49a8d210c5f) (w 0x19aa348cffd0342 0x250c1d785e907fa 0xf340d046918d22 0x28cc75085c8879b)))))) (q (q (q (q (q (w 0x1dac65989608ed7 0x250c2f48bc50cd6 0xf361078691079a 0x18ba201c4390805) (w 0x12bc49a84b10f1e 0x238a317c78f04e6 0x3ff400c862f0daa 0x18be1e687690b6e)) (q (w 0x1e3c13984c5095d 0x100c71d46918eca 0x256c11083431a42 0x18bc34888e312f6) (w 0x643b485b70f12 0x32cc33a4403879a 0x16de2f4866b178a 0x250c2db822111b5))) (q (q (w 0x24cc49b83cd0806 0x100e28189a6879b 0x26d21e6c3cd1275 0x1a543be8cf90c3e) (w 0xfac29688f50c2e 0x1d944a188db09fa 0x23b40c689048a5b 0xa9615283fa8b6f)) (q (w 0x5f40bd81591409 0x41cc4168c23175e 0x3a421fdc20707e2 0x14b4634859905e6) (w 0x14b63b2864f1286 0xf320d3c1a7153d 0x14b600c89390a5a 0x1e3c3748eeb0f49)))) (q (q (q (w 0xab41cb8e128c3f 0x184c30f8705095e 0xe5e27e89110f1e 0xbcc35b86bd2065) (w 0x250a30fc64f0b32 0x236a317c39d072e 0xf3447a861f09d6 0x24d4296888b0f12)) (q (w 0x23cc3c3452d9b7e 0xfea33ac7651286 0x19d41e643fb87da 0x2ee475446918a5a) (w 0x33cc480469591ea 0xd0c20a83b5177a 0x353470481fb0bb6 0x1af41f584af0a46))) (q (q (w 0xbcc519861f0e12 0xf34327852d0b32 0xfea179c6910f12 0x81c20a83eb1d26) (w 0x38521fdc7650c9e 0x151c30281370732 0x24521ccc7650c9e 0x324c66a868314f2)) (q (w 0x81c1a1893d15a6 0x236c1fd83a30766 0xbcc1e68691127e 0x1c0c55d42f3926a) (w 0x24dc1798dbe879b 0x9be172826e85e7 0x24a2179c2f31265 0x23dc19c88c3072a))))) (q (q (q (q (w 0x90e445811f0486 0x24f21fdc31f1ab9 0x250c16686ef154a 0x14b65f480270852) (w 0x2bdc29686291285 0xbcc4e789ed17d2 0x23d2296c93b126a 0x27b45f480271116)) (q (w 0x14b629682f3139e 0x24d42a3c12311b5 0x1a4644988da8c3f 0x14b649d852d0c3d) (w 0x8c41e983fb0861 0x18a41cb43fb86ce 0x236c27589428c3f 0xbcc29685610c3e))) (q (q (w 0x9fc012829c89d7 0x2f4214835d029e 0xd9c1fd83d104aa 0x9617989cf004e) (w 0x31dc01284eb1269 0x24dc179852d0c9e 0x2f61148a72804b 0xc7c18a89a511e1)) (q (w 0x36fa0a7c9ed17d2 0xf3a012ceb7004a 0x1e3c775427f8eca 0xc561d688f485e7) (w 0x3e1c43188ab0a3d 0x1a0c53c8ca108de 0x34443f08942863f 0x199a1d6c39d075e)))) (q (q (q (w 0x12d42bc43cf8c66 0x173a1fdcd6b1636 0x1dec34a44b583ca 0x2182275c9330cea) (w 0xca40f8451f8456 0x961ad802483e3 0xca63c784c50d41 0x1052296c1a11285)) (q (w 0x175a2b0c4191406 0x1a444a1457984da 0x18a61008bca8baf 0x22ca348c2271a05) (w 0x1dcc1ef4695923e 0x316441443df874e 0x1582350c9230f9e 0x1f3c3eb8a8520e6))) (q (q (w 0x5f40aa815900da 0x2302374c20902ee 0x1bbe14088f51aaa 0x5160a28ba106c9) (w 0x6b619e833f0359 0x1d043c18b13095d 0x1d6c1ee89cc867b 0x8fc6e6842c87bb)) (q (w 0xf4c1ee8365134a 0x1dec57a43658eb6 0x1f3a3b5c93511ea 0x41cc0858acd00c6) (w 0x8842218f8b0dd2 0x2fea3b8cc670756 0x346c433477395da 0x11123bfcc1f1a42)))))))) (q (q (q (q (q (q (q (w 0x14e4079855b1e76 0x3c2c0b1891f0006 0x215440181ef008e 0x3cec2f3844481e7) (w 0x14e449183370ab6 0x264a001c0030226 0x7cc3138c1b0d82 0x10e3eb8c010086)) (q (w 0x9140938dd715cd 0xfac07980428227 0x264a021cd110efe 0x306c36086ff0d6a) (w 0xe40f986270c6e 0x10c147803b007e 0x22ac1f587ab126a 0x18a460f81a3105e))) (q (q (w 0xc08987d71012 0xfc4416820f0efe 0x94839885507da 0xeb418f818a8073) (w 0x83c20d877f0072 0xfc441687ab1276 0x3444839881f07da 0x306c0d04039804a)) (q (w 0x106c69983c2807f 0xfc313893b041e 0x334c42080391286 0x106a01cc3ed07d6) (w 0x10e1d5893b041e 0x106c335839d03e9 0xfc313893b041e 0xfac01c80431286)))) (q (q (q (w 0x943b8893a8073 0x10e48b8942807f 0xe7402180171275 0x81c0128d110836) (w 0x23d201cc039007e 0x3fdc25789331d86 0x1e3c01fc6270ca6 0x250c68889391836)) (q (w 0xfac01c80439276 0x34440fc89388073 0xde46b440f38f56 0xecc4168bc51eba) (w 0xfb41f8820f0836 0xa92093c93b0072 0x128439182411fea 0x2a6423241638f2e))) (q (q (w 0xa3c285850500c2 0xee46308c011182 0x249c0208163073a 0xfac49f811307be) (w 0x248c44588f51266 0x343c21640618bd2 0x1840b1cd47071e 0xfac3d585d70452)) (q (w 0x222c47a85e90f12 0x282030c933004a 0x12ec1208d1f0806 0x2b8c81a879b0942) (w 0x35da0c5c5e9070e 0x311c6538bc506f2 0x7fc49941ef8412 0x940f7c1ef03e7))))) (q (q (q (q (w 0xe4093806103eb 0x131461240399276 0x1863b28c1b0f1e 0x2b8a093c4bb0849) (w 0x15720fcc5e90b82 0x157218fcdd70fc6 0xe3e2f48adb1a3e 0x1e5c3ca85f30849)) (q (w 0xfac27e8942875b 0xf0e00c89390072 0x118419c84331089 0x23a446f88d50de2) (w 0x1664623873511ce 0x102c2ed86771b52 0xeb43c98d2b076a 0xfb41f89073084a))) (q (q (w 0x1e5a201c5230962 0x92222c41b1646 0x1cfc5dd83c30806 0x12bc3e187010eda) (w 0x193c3b287c10f06 0x100e01c83eb1b6e 0x311c474869d11bd 0x1e4433b8da90b32)) (q (w 0x3bc49044658bb6 0x1a0c5cd8c010a72 0x41cc232893f063e 0x148c222840b0746) (w 0x1bd438084af0806 0x1f043e1876d0f06 0x36dc01287650c9e 0x24e41e183eb0072)))) (q (q (q (w 0x13dc46a40ef8032 0x16640fd8c4711ba 0x1b7433b867d1136 0x1e5c3ca85db0bee) (w 0x45218fc5230962 0x24cc36483cb08aa 0x13421e1c6eb127a 0xf2e46e81ff09ee)) (q (w 0xb84145823f0785 0xc7c1ce8381054a 0x1e0c257876d0f56 0x2eec4a18db70f82) (w 0xfac27e87650c9e 0xe407780191272 0x36a4714431f804a 0x2e6c49f43c38bb6))) (q (q (w 0xe0415282e10807 0xc7c34583c30f2e 0x1bd401287ab0ed2 0x1c044a187c10eda) (w 0x13f43b2864f0f86 0x3bc00c893907d6 0x193c5dd40ef8072 0xabc49c82a58eca)) (q (w 0xfac01c801901de 0x3be6f4893a8073 0x1a8c35942af8072 0x1574392872915aa) (w 0xa3c69483490ab2 0xf7c6008a990516 0x24fc2f489230226 0x24ec0fa8cc7004a)))))) (q (q (q (q (q (w 0xb8615780430eca 0xd242ae848f071d 0x2a64145828f0316 0x248c08983df1802) (w 0xabc499431f8bd2 0x199c18f893e8703 0x58c01286270bd2 0x17a4313866b03f6)) (q (w 0xb841c0893b03ea 0xf62021c2af0086 0x196c63b88f507c6 0x1e3c32b893d1266) (w 0x1e3c01f80f3004a 0x3ce49d803f9286 0x2ac08a4163855e 0x24f411f88c10dca))) (q (q (w 0x19c454c828b041a 0x44c1ef831f1802 0xf5c2f48923127e 0x442089c88b11ea) (w 0x18b42488b7500ce 0x199c22e89350c6e 0x1cfc28081850d82 0x1c045c58abb136e)) (q (w 0xc942eb84e50226 0x24cc63b83ff11ea 0x1d94012888b1246 0x940f785e90f12) (w 0x26945d4847a80cf 0x1d9433385011266 0x195425787bb0c4e 0x24ec2f480670ca6)))) (q (q (q (w 0x10c01c816301de 0x19e19489428087 0x10e00c80431271 0xfe00c803f1271) (w 0xfc2f483b90941 0xfc0fa80250482 0xfe02182af1276 0x10e3cb82bd0f25)) (q (w 0xfc01c862f0825 0x104a077c0191272 0x28d41af4111875e 0x1d0c3c28abb06d2) (w 0x1ef417785db0b32 0x145c381830d16e2 0xbb43628399095e 0x104c0fd839d1772))) (q (q (w 0x101c01287690832 0x44432787650f12 0x36fc01c803f01de 0x1adc72786408073) (w 0xe5c5c58e431b52 0x193c3be861f05e6 0x446012894301df 0x44e32782b71bcd)) (q (w 0x23dc1a38243128d 0x1f0c380895102c7 0x13dc47a41ef8c9e 0x222c08983cb03de) (w 0x36dc088802501de 0x7ca0f7c64f0d8a 0xe4499424382da 0x10b40fd856c8517))))) (q (q (q (q (w 0xc9427b83d106de 0x940f782430516 0x24e432786c5054a 0xa9601f80190072) (w 0x1b340468dff02d5 0x193c2cc86bd0226 0x25440b188dc811b 0x206c5ae41638c9e)) (q (w 0x26941ff832502d7 0x3bc3b4808d02c6 0xcf2046c111004a 0x2e2c2cc86bd0226) (w 0xffc0b541138c9e 0x1aec0898e4f1a8e 0x1da4445808d0d82 0x236088802501de))) (q (q (w 0x40c03c86cb095d 0x193c1a384f7126a 0x165419340ef864a 0x23d43b58b450c7a) (w 0xa2c4d281ff01de 0x44432787650ed2 0xa94012808d0486 0xfc01c80191272)) (q (w 0x24d456989b28207 0x24cc0ff83ff0306 0x23408186c10d76 0x6401c8939004a) (w 0x24f201cc2a5007e 0xf8c721403f8d76 0x49c57141038f1e 0x250c1d783df0642)))) (q (q (q (w 0x24ec7fe88f50206 0x1dfc2b041038d16 0x11842494113804a 0x3ef425f80a10512) (w 0xc248258c951a3a 0x3c62093c3af206a 0x20a41d686950e46 0xe1c1848303024e)) (q (w 0xc0c0814127875e 0x40e01280390612 0x58e31b853f03ed 0x5ae08180611285) (w 0x245c72d839d1c55 0xfac34587ab1286 0x40e081893b02d6 0x19c45bc85031b5d))) (q (q (w 0x225c0fc840f178a 0x20b43e9882f10f2 0x24ec0b5c5e9192a 0xc3c18183090206) (w 0x40e3458039004a 0x155c1a486a30519 0x370c39480cb1dfa 0x17a449186b11fde)) (q (w 0x219a065c2df05b2 0x2f143388c1f0a0a 0x32c4168c7b041a 0xe43f4893f0316) (w 0x32e2f4802518b2 0x40c079868b03ea 0x9fc49a41039276 0x24f44a188f51f22))))))) (q (q (q (q (q (q (w 0x10fc4154183927e 0x3ed4453872b066a 0x408c433418b848e 0x202460f81a302c6) (w 0x60a001c1130006 0x44e01284071ffa 0xca425787bb0969 0x1e3c0308757098a)) (q (w 0x1d9449d81131286 0x44e20381030d12 0x330c43c820f16f1 0x32543498c9301e2) (w 0x642f48abd02d6 0x3c61848303061e 0x24ea0b1c55506a1 0xe4012811301e2))) (q (q (w 0x12e439741138206 0x1e341a2893f0d06 0x91c5f884a11582 0x32e2f480250196) (w 0x32c0d1c01703e5 0x3cc49d8019004a 0x32e6df81030226 0x1a7c46641038d76)) (q (w 0x1b0439089350a4e 0x1e3c09b84af0dce 0x1c0401c8301004a 0x103c20480028227) (w 0x11bc42c8f87073e 0x3ff4089898f0316 0xc0c08180cb061e 0x1d8c0338039004a)))) (q (q (q (w 0xe6df80cb0e02 0x19e00c80f31271 0xe03380031275 0xc240b5868b01e1) (w 0x24d2033c30f0606 0x32c49e81290d82 0x40c0d181030006 0x6401c802500ce)) (q (w 0x58c45340038006 0x19e1d78247152e 0x250a001c0031275 0x24e400187651232) (w 0x16d40c140cb8032 0x9434584070cea 0x250a065c0030196 0xc06587011222))) (q (q (w 0x44449c40cb9b7e 0x32e06580030032 0xa9c38083c90e6d 0x49c1a3893481e3) (w 0x32c01c893f062a 0x12ba079c0250006 0x3abc30a85db079a 0x3bbc29784eb0672)) (q (w 0x193c3b287891182 0x32c18080f30207 0x9401c830f080e 0x3bbc46d40f38006) (w 0x19c08141119182 0x101c065830100cf 0xc01c8025061e 0x19c01f40f381e6))))) (q (q (q (q (w 0x9418784070196 0x3cc00180390602 0x2340f7403f9b7e 0x31dc077876a80cf) (w 0x7cc12187691266 0x193c0128067090e 0xfc00180191272 0x7ec11c856c811b)) (q (w 0x24cc49a83471bfe 0x6401f8939004a 0x19c121808d0006 0xc00c803f1272) (w 0x193c0788c76804b 0x24e401c83011266 0x940018019007e 0xfb45fd4003926e))) (q (q (w 0xe612383c4804b 0x2c0468d8aed111d 0x2c0c01fc20906f2 0x332a033c20900f2) (w 0x23622e848d1566 0x1bc3eb846f1165 0x5dc0be815902aa 0x1d946e040cb950a)) (q (w 0xb6c576802481df 0x2ab41758415126a 0x3bc4a1820f075e 0xa40cd40f18006) (w 0x188c3a8800f039a 0x9cc02c80510992 0x2e3451481431466 0x1d742a087650b26)))) (q (q (q (w 0x3cd42f883fc8053 0xa446d4051876a 0x24ec00180ef01e2 0x3bc00140f19266) (w 0x15c2c540f39286 0x201c5fd405780b6 0x16e65b8aed14f2 0x346c1bc8cb50b92)) (q (w 0x88449f893515da 0x4b404683e48207 0x15340bd817d038a 0x44e00185410eca) (w 0x24ec078810301e5 0x30cc27c848281e3 0x274447a41038b26 0x48449941279276))) (q (q (w 0x86c028412191ea 0x4b62288e7e80a3 0x48647a82130241 0x1dca0b1cbaf0925) (w 0x3c4499416b85d6 0x289451e8c8481e3 0x30ec2c78549034a 0x1e5c3e3893e8307)) (q (w 0xeec107841507d6 0x24ec47a89330be2 0x160422e81831286 0x15043b280f10b1e) (w 0x17220c5c00301de 0x5da0d1c7ab0a1a 0x7140a98baf0216 0x68c22e808d0b16)))))) (q (q (q (q (q (w 0x2bb4435883d1146 0x236c1048d1b06f2 0x15043b2893f126a 0xe0c4a1808d8006) (w 0x68e4e7800301de 0x24c11980870169 0x230402a89310952 0x164c61984f90206)) (q (w 0x24d447a808d04ea 0x68c4a1876519ae 0x236a043c00301de 0x3adc043408d824e) (w 0x5aa043c18b1276 0x83c78f83ed07e2 0x2d649a8933075e 0x332043c35b010d))) (q (q (w 0x60c24c833f0a96 0x16043448a251446 0x3363648cfb00b2 0x3bc2a087650b1e) (w 0x21c07881038eba 0x15c14e40f18006 0x3c3de80850e06 0xd7c11e814b0e86)) (q (w 0x2d5c510835d09e2 0x335c1b383d104aa 0x15043b280f1139e 0x3bc08180290eba) (w 0xa61ad8003010e 0x15e15080a11fb5 0x1014042c00b1805 0xd0c58382d11386)))) (q (q (q (w 0x18443c2831709da 0x10043818be50f7a 0x3bc2a086c301fe 0x10dc2c689dd0062) (w 0x382043c35b0eca 0xd0c14d8457005a 0xc5c1f48b290476 0x1a943c28a2302fe)) (q (w 0x2f943de8611010e 0x15449884a90e06 0x2c641ad86c301fe 0xc42c68d35086e) (w 0x15043b280ef0052 0x1d642bf40298006 0xbbc09b8352805b 0xb471487011bb6))) (q (q (w 0x1640b2800f0282 0x1d943b485930b0a 0x236c01480030a82 0x24d4033802880ab) (w 0x250a02ac0f300aa 0x21e00180ef011a 0x1bd449f89d91279 0x59400782a305de)) (q (w 0x160422e8183010e 0x11d43648c8700b2 0x15043b280550b1e 0x1bb43e740558006) (w 0x41cc08d810b192e 0x319c56486e90612 0x397c47b40878442 0x397c473408d9202))))) (q (q (q (q (w 0x2344e888dd01c3 0x15602a893a81df 0x23047368501161d 0x23d40b2800f0922) (w 0x16422e843301ae 0x2e3417a80510b0a 0x236c0f985931866 0xc3b2875d0a82)) (q (w 0x216a02cc0f300aa 0xd6408940d79002 0x1e4104803f0002 0x3cc02a80590052) (w 0x11d40664059926a 0x1d742a087650b1e 0x10641f88c7c819b 0x129c4338cc30836))) (q (q (w 0x2bb41bc8cb71a36 0x1e24066805881e3 0x24ec02a800301e6 0xebc703893280ab) (w 0xb449e8e5110de 0x236c4e3800f0282 0x1e242c685411a6a 0xa4079800300aa)) (q (w 0x7ec280867e80b3 0x16403c817b0d1e 0x27740a9858d0052 0x1d9402a843708ba) (w 0x85c08840598006 0x250c45f88f503e6 0x2eb459484331596 0xa402c875d1446)))) (q (q (q (w 0x11742c685411a6a 0xc3b28055086e 0xc02a8031126a 0x12bc06080028053) (w 0x15601486550ca6 0x66a02cc13d0d21 0x2c5a060c87d179a 0x2d449d40cd956e)) (q (w 0x15424380290c9e 0x17404980c0816b 0x33dc060c59303f6 0x27c42c984f90706) (w 0x101c313800311b6 0x3ce014864f1276 0x346c1bc805f0555 0x3cc09382090532))) (q (q (w 0x189c49d81051182 0x194c25784b10c9e 0x15424380290caa 0xa205ac0b5139e) (w 0xbac5fd40f3964a 0xebc78f83f107da 0x3fc67a88f681ff 0x42c0ac816e81ff)) (q (w 0x40e104817d02f6 0x15042c981431bb1 0x31f420d41058eba 0xd6c474805b14f2) (w 0x83c68d8379094e 0x15425888dd11ce 0x12bc05a8343020a 0xc01486550ca6))))))))) (q (q (q (q (q (q (q (q (w 0xb6416f840280b7 0x219c403882d06b6 0x12c465b893d196a 0x195432984af0686) (w 0x24cc014820906f2 0x16c10480551a36 0x16e014864f1276 0x19ac28585f11821)) (q (w 0x189c5a181fb0cde 0x16c1b3802900aa 0x2b1a02dc0f3016a 0x22e446a8e8f07a6) (w 0xe74728894e816b 0x230c09e8059019a 0x142c25880f101fe 0x189c33585db0cde))) (q (q (w 0x195432984af00b6 0x16600185930052 0x3ce1d78cc30835 0x1894079805911b9) (w 0x12c441d8867112e 0x140c32a8653095e 0x16c33585df0cde 0x16602a80290c4e)) (q (w 0x132c3998e0d078d 0x8a42b38dd918a2 0x164c47a80f3827a 0x12bc00185410eca) (w 0x33d424386550ca6 0x19ac2ed866f0a02 0xb1207fc0290c4e 0x31404e84f3025a)))) (q (q (q (w 0x2b4026c0e3009a 0x22e41978299045a 0x176c02c80ff11aa 0x19ac67a85010a16) (w 0x189c3b280030cde 0xa432a8653095e 0x16602a805b090e 0x26ec1538cdd1619)) (q (w 0x2b430d813d03a2 0x83c46188f70a4e 0x7ec2578e6f0406 0x67c46e409d8c4e) (w 0x3ca04ec09d018b 0x38e30d813d0986 0x15043b285930e16 0x195432984af0006))) (q (q (w 0x3fe24380f38052 0xa64056861b0099 0x22e446a8527065e 0x27407f8e6f0406) (w 0x189c3b2805903f6 0x341c02d84870c9e 0xa432a8653095e 0x3c446e404d8006)) (q (w 0x22e41168c5280b3 0x3a3c1e98e6f019a 0x19ac2ed85f111aa 0x121c313854100b2) (w 0x1344a1810500b6 0x195432984af1a0e 0x237202cc0030052 0x67c1068203016a))))) (q (q (q (q (w 0x134082805903f6 0x194c257864f0006 0x152026c0290caa 0x16c0268443007e) (w 0x176c066801680b3 0x32ec3358059020e 0xc2b8804d0412 0xa432986550c4e)) (q (w 0xa4327893b00b6 0x23b461e88de809b 0x16e026893480b3 0x341c4b2409d9d6e) (w 0x157c72f895e815b 0x33d447c40b5827a 0x12bc31380b501ff 0x13401486550ca6))) (q (q (w 0x1344a380030b26 0xebc59040b580aa 0xc2421282e28223 0x105420d83f107da) (w 0x12c404685f11cbe 0x2d471881110d92 0x195432984af0b26 0x23602a80030052)) (q (w 0x23dc12385f101f1 0x38c4026808d20b2 0x194c2578593016a 0x15400180290caa) (w 0x16436480e0811b 0x12bc02688df0b1e 0xc01486550ca6 0x16604e808d11ba)))) (q (q (q (w 0x15043b280e301fd 0x195432984af0c4e 0xc2c9804d0052 0x21bc728893c811b) (w 0x15404686c91c62 0x1642c98d07013a 0xa432a8653095e 0x86202cc8db0006)) (q (w 0x83c4a3408d841e 0x163c71880c4816b 0x299a046c08d016a 0x15f468581930152) (w 0x254290849f08ee 0x3cc2248e3100ba 0x194c25780030b26 0x1760fd80290caa))) (q (q (w 0x51c6b6849d093d 0x235429081831812 0x80c2c784491172 0x23402e88df041a) (w 0x193c3b2800300b2 0xa432a8653095e 0x22bc67f4059809a 0x286c7478a23144a)) (q (w 0x30f42248dd9166a 0x237c02ec58f19f6 0x1d9402c875d020a 0x12bc32780030a82) (w 0x13401486550ca6 0x21c1d780ac80b3 0x194c25789470006 0xa402c804d0caa)))))) (q (q (q (q (q (w 0x3bc2db8954810f 0x5dc0a985870306 0x176c6c08567020e 0x189c2a087650cd6) (w 0x30f42c7805902da 0x12bc04e80870892 0xc01486550ca6 0x71c162839a810f)) (q (w 0x135439f8747039e 0x1b8c06680af0056 0x1d940018759156e 0xa432a8653095e) (w 0x70419188708057 0x39fc4d28f76811b 0x351c39084cb0dd6 0x23408389610e02))) (q (q (w 0x257c12383bd0a32 0x1544e888f90056 0x19ac33785db0a02 0x194c25786270ae2) (w 0xc014804d0caa 0xae04e808700b2 0x177c62484891201 0x161c0c1805513a2)) (q (w 0x41c0bb87ed02a6 0x19bc2ed8d810ace 0x189c2a087650cd6 0x27402c804d0962) (w 0x12bc01584490b1e 0xc01486550ca6 0x1d7402e805a8057 0x1d9402c82090056)))) (q (q (q (w 0x12bc32780030a82 0x24ec01486550ca6 0x282014c0290c9e 0x25d2015cab91cd6) (w 0x125c470404d833a 0x140c2478de480ab 0xa44a240598cde 0x106202ec63900b7)) (q (w 0x219c6688fe118be 0xafc23383be810f 0xac41a587270e56 0x2a1420d8e630aaa) (w 0x129c33580870756 0x19bc28188671152 0x10c2043cd21182e 0x29452e8191039e))) (q (q (w 0x18644688093193a 0x2364f689cf0452 0x27633785011266 0x239c1f5843915b9) (w 0x36ec50b8c610dae 0x237445c88ed07b6 0x176c1838087013a 0x19bc335850b0a06)) (q (w 0x64204ec05b00ba 0xfac52e81f1039e 0x27b430c8973133e 0x39c05282d31292) (w 0x231c0498227065a 0x18e433785010a16 0x27602d809d11c2 0x318202cc63900b1))))) (q (q (q (q (w 0x48c49b40a587b6 0x18e44b3409d813a 0x27449a40a98052 0x1dbc094802a813b) (w 0xdca015c62b0c6a 0x24c19680ad8466 0x22ec47b8a07120a 0x142c281830711aa)) (q (w 0x2bcc33580870a02 0x27402d805d0cde 0x35c4281867080bb 0x1946908059009a) (w 0x17479f817d00de 0x16f2026c09d0052 0x274c47d40598052 0x2b202ec02912ea))) (q (q (w 0xcb402e894913da 0x140428588c70126 0x39a44b980590cde 0x16647d802912ea) (w 0x2cb40be806f15dd 0x23ec02c88e11e7e 0x274014804d12ea 0x1343f88958809b)) (q (w 0x83c026c029013a 0x24cc30c8d8a80b3 0x105c046405d80b2 0x14042858933139e) (w 0x7ec4f886390cce 0x164026805d00b6 0x18644b2405991b6 0x259202ec9470bd2)))) (q (q (q (w 0x2a44e78619082e 0x83c4a389ed00ba 0xa402c896711be 0x134104804d03f6) (w 0x136026870b126e 0x293a02cc2d300b5 0x24fc02ec93d15a6 0x18842778184810f)) (q (w 0x1d043b683eb09da 0x10c421683e30e72 0x1b843a98a170f42 0x8a44a183db106a) (w 0x1ca41bf408d9266 0x15d4015817315e2 0x3e44046876f0bd2 0xae169893f010e))) (q (q (w 0x250c35d869f1279 0x16c026802b03b6 0x91c568402b8a8e 0x118439186ae810f) (w 0x2872046cfbf0dee 0x24d2049cb61031e 0x27657b802b8056 0x10cc11f839d1a61)) (q (w 0x2b042b789430153 0xb3449e888b0aba 0xac04e808711ea 0x2a44b24087809a) (w 0x1574560856f12be 0x2dc182865b1116 0x134015808711f2 0x21642238c628057))))))) (q (q (q (q (q (q (w 0x3ed444e82450142 0x3f6c1d386251f7a 0x17b43b782a1066a 0x69c4e040878bbe) (w 0x391450e409d8f1e 0x202c1ce83ab1476 0x231416b839d073e 0xa7c04940a99e42)) (q (w 0x101c04e8944815b 0x2743a680a8813b 0x2be0408940813b 0x1e3c4e08a910551) (w 0x12bc34480fc816b 0xfc41108024816f 0x293c4af40259cb2 0x259c1398655156e))) (q (q (w 0x1afc7d1889112c2 0x1c4c08384330b22 0x92062ca7714ea 0x2504062895910d2) (w 0x176c05785e90bda 0x23a2012c9410d9e 0x2402062c903027a 0x293c36388e7027a)) (q (w 0x29d43898433018a 0x25040128d8b0d7e 0x2bc2ed87890be2 0x366c3638ca4804b) (w 0x150453b8a750b22 0x240a062c0b50d9e 0x179c2ee85eb0152 0x176c05a89950e9a)))) (q (q (q (w 0x264c062891d0d7e 0x1afc012865d0bb6 0x2bf45ca40259282 0x25cc05a89748153) (w 0x3366fc8a74818b 0x2bc2ed8b6d126e 0x272012c0251282 0x304c2f385dd0bb6)) (q (w 0x2504012854d15ee 0x2c640e48168804b 0x260c4b6809d975a 0x34ec08788c681c3) (w 0x3344b589590b2e 0x1b1c07082470d9e 0x176c35f893f0102 0x380447340e1804a))) (q (q (w 0x2642071c3af0d8e 0x38c2a986c70c9e 0x29dc38981071ede 0x389c4fc40e3875e) (w 0xc3c039829081cf 0x39c25780df118e 0x165c26d896d048e 0x38c4b588e10d8e)) (q (w 0x3be0738d4a81c7 0x387c4b584db1096 0x3cc071808081e7 0x3ce527899081c7) (w 0x176c07080e31285 0x27544c140e1804a 0x5d207cc6c701c7 0x91c08740fd823e))))) (q (q (q (q (w 0x237c47388b901ff 0x120c410815301fa 0x72c26a84590012 0x212c3408a8303f6) (w 0x28ec29180df0f3e 0x392c04084af0dce 0x24ec363859709b6 0x1afc3a6854d0d9e)) (q (w 0x37e07080250bb6 0x32e2070c0251275 0x148c704868103f6 0x165c26d80e7095e) (w 0x176c06f894301c2 0x360422480b681bf 0x11f40a6856b1b9e 0x1c4c6cd874f17fe))) (q (q (w 0x1afc2a08a750b22 0x38649b80b78ec2 0x3f636780f912b9 0xab4388802f0d71) (w 0x1e7c74f82c30f02 0x12bc37385230c26 0x2d43a686bf09b6 0x176c4a1802f9c96)) (q (w 0x2402082c93b080e 0x17dc1d786c71ede 0x19dc5f180ee8223 0x412077c5970c9e) (w 0x38404085fd0222 0x38606f80250bb6 0x1afc4c28a4f0aa5 0x25ac53a80810866)))) (q (q (q (w 0x446203802e820b 0x44e2918bb10d01 0x167c26d80e7095e 0x44608281111162) (w 0x19242198ab701e5 0x265453b8a750c9a 0x3bc35f811112ea 0x260a079c081020a)) (q (w 0x1b3c4ae86c70726 0x41647f8081024a 0xbc25788b10225 0x101c2ed84db01ce) (w 0x3bc4a281050b3e 0x3cc04085db020a 0x942ed80df01c2 0x1f7c2c440259282))) (q (q (w 0x29340d48d42805f 0x12bc1e4827281bf 0x38245f285290a46 0x17345ec893681c3) (w 0x23ea077c6c70d9e 0x3be2ed80ef016e 0x153472783751279 0x2043678d5b01de)) (q (w 0x2392077c6c7004a 0x2dc49b85eb01f2 0x2045af80ef035e 0x142c49240ef8bb6) (w 0x1d8479d88e7119a 0x2d7c2438ca481e7 0x150453a8d9b0d8e 0x3e649b87ab0bb6)))))) (q (q (q (q (q (w 0x2642f480e311c9 0x15343638b5f0102 0x228204cc0ef01f2 0x1b5c49b893d0872) (w 0x38e36385911b76 0x1ffa077c5eb1ca9 0x3c444b688fb022e 0x164436380e301de)) (q (w 0x176c2b88b5f0b36 0x239407e896a81c7 0x94499808101c6 0x362a071c0990b22) (w 0x264071893b0b22 0x24f44ea88da8133 0x2d7c49b80810d8e 0x2662ed809914ee))) (q (q (w 0x312071c3b91d4d 0x1b1c4c889d5019a 0x1afc05a8b5f132a 0x2d604085db0f12) (w 0x23bc3f280b700a9 0x176c3a680b511ba 0x7ec0794055804a 0x1d2c08a8c390666)) (q (w 0x1c8438287b9078e 0x133414c89450e32 0x1b3c68c84571456 0x1b1c5af868904c6) (w 0x1d840278a750d7e 0x2dc69b8d9b001e 0x176c53b8713020e 0x13e2a085910e9e)))) (q (q (q (w 0x2d623084671c91 0x362a027c04f1b15 0x154499804f0b5a 0x250449d8099004a) (w 0x15600f8446809f 0x266324864d1099 0x2382062c43b1bbd 0xdd45b640cd89a6)) (q (w 0x5f2077c86d126e 0x2d7c2438a8303f6 0x33479f8a470102 0x8c405b80ef1286) (w 0x39c25785230d02 0x2504027859709b6 0x13e01289330bb6 0x24ca04dc5990135))) (q (q (w 0x13c4a080cd8172 0x1f4479d4025804a 0x39e63d828e809f 0x1e4c29b84350141) (w 0x37a077c5590aba 0x3ce2c6860f0132 0xb207cc13300f9 0x4bc03e402d8282)) (q (w 0x2f207ec199032a 0x3f40b28a5d00fa 0x2f62cc8e0e80fb 0x3f613582fb051d) (w 0x2663268ca90131 0x9446d8c4b1289 0x24dc112841e820b 0x3742088cb5f11b6))))) (q (q (q (q (w 0x8c405b8673010a 0x1d3c2c885411632 0x27544b540859276 0x275449e40b79306) (w 0x2145af8113926e 0x250408288db0d8e 0xdac5174105815e 0x41408ac6c71c9e)) (q (w 0x3232082c0af1282 0x2c6ee41258f1e 0x1d3c2a08cdf06a6 0x49e35f859104e6) (w 0x49c083841f11b5 0x2d7c08280af0d8e 0x250405781111282 0x21636380848223))) (q (q (w 0x133c3848423143d 0x1afc2cb864f05f2 0x239404280b6824f 0x2d7c08886c7024e) (w 0x45408280af1282 0x250a042c941015e 0x373c1a940b79f46 0x101c12b8a2e820b)) (q (w 0x24dc08f8aa68223 0x9404281110d8e 0x210a042c8db1282 0x2160428111890e) (w 0x4560668d9d1289 0x2d240c081890209 0x167c3b089f91632 0x41649d874f0a82)))) (q (q (q (w 0x24d449b8f911279 0x45408286c70eea 0x397c49e41058102 0x49404080cd1286) (w 0x167c08282730d8e 0x1b1c02e41058d7e 0x41449b87750102 0x944a080850d9e)) (q (w 0x1765d787f6804b 0x1dbc4e5890f0f29 0x4162d48d7e810b 0x4564d2841d1695) (w 0x169459e89b51d81 0x2e446d4125846a 0x49e01289388173 0x2ba094c7751281))) (q (q (w 0x3b2096c1271562 0x81447a88c10c22 0x3b60fd85a303fa 0x3b4099c9bf02f5) (w 0x24da0a0c93b026f 0x4b409481410a6a 0x1e40938941004a 0x49e4a08b5f015e)) (q (w 0x1aca094c30b1169 0x49c46d412d85ca 0x3364a080cd0283 0xe7430e8a371621) (w 0x16ac4e98f2111ea 0x24dc0a080b71282 0x197c22540b7819a 0x2de05b8944828f)))))))) (q (q (q (q (q (q (w 0x25020a5c6df001d 0x16ac72f414d96da 0x35cc495416b9282 0x83c1f58415073a) (w 0x341c44684af09f6 0x16ac0a6816b1286 0x1d7c243874f0282 0x3342038941016e)) (q (w 0x25045af8937015e 0x49c59388e6816f 0x183c3638485073a 0x5ae4a085a3090e) (w 0x2fdc46080ff1279 0x183c363893302d6 0x25042d189430172 0x131a07fc1271276))) (q (q (w 0x250449c80ff0172 0x9409380b7015e 0x8d408788c081ff 0x50442b893d048e) (w 0x3fc36380b91266 0x2dc49d85a3015e 0x25045af8941024e 0x1f2c42540af926e)) (q (w 0x2e9c06640b78b5e 0x9449c80af1a22 0x192c05b40b9928a 0x40e411585af0cf6) (w 0x199a05bc22b16de 0x344207fc66b0712 0x2bc49d814d0d26 0x43e06680251272)))) (q (q (q (w 0x3dba05bc5af016d 0x2e405b8b6d059a 0x43c04080cd075e 0x25040578d110282) (w 0x712012c0251272 0x1252057ccbd0c4e 0x108205bc46700ca 0x11746b640b9822e)) (q (w 0x10cc0bc8acb02a6 0x16345d682fd020e 0x20a2066c76700f2 0x29c0be817706f6) (w 0xfdc0ee8390821f 0x1dbc1d38335188a 0x1abc02586b0824f 0x21ac5eb84928097))) (q (q (w 0x14ac5ad4141968e 0x23d475588c0829b 0x5be051834c82d7 0x532090c1211265) (w 0x78460e414d82e2 0x5ce0be817902e3 0x2eda065c2fb0195 0x333c5b08a1d1a8a)) (q (w 0x118c18d8fc51a12 0x39c43044175814e 0x17ec0a0872d18b2 0x46c08b85d5202e) (w 0x34240ba886b094e 0x3b74231831b1f8a 0x87c28580ae8283 0x5fe1ad893e815f))))) (q (q (q (q (w 0x183c0b58a470241 0x24e204ec58d013a 0xa44bf412180b6 0x9644a141819332) (w 0x2a611080a88307 0x10a43b683eb185d 0x23d4499904718f2 0x3d8c28c83010152)) (q (w 0x1e449e8b05048e 0x206c49d81130172 0x1aec0bf80250ed2 0x1aec08940a9927e) (w 0x24fc0548939019a 0x9402d894302fe 0x2fb44fa405b9272 0x940c1805a8153))) (q (q (w 0x13741738a7a80b7 0x371c13e899f0bbe 0x1dbc31c8c4b1882 0x33674a8c908173) (w 0x44e1dc86db1f41 0x2e602d80b91275 0x5aa0c1c02b126d 0x24da0b5c2310472)) (q (w 0x5ae0b5811f1632 0x16c49c81731266 0x3f0c0bf80790172 0x191405440b980b6) (w 0x243c62c40a982b6 0x2a405c41859fb6 0x255c014894a8153 0x2be03a80ae8173)))) (q (q (q (w 0x2a40c4c1210049 0x8244eb817a8317 0x63e0ad87a90c66 0x355a0c8c2470781) (w 0x12bc0af8d910962 0x3abc19c830d0c4e 0x25bc48186d10c22 0x22042438995130a)) (q (w 0xf5c5cb419b82b6 0x31d44608c0b06ae 0xc3b4881b1266 0x66c4a2893b004a) (w 0x378c5f6817b03f6 0x16c346815b031e 0x5fc00c80790152 0x5fc7be818b004a))) (q (q (w 0x17447a405b8316 0x8240bb817d02aa 0x29202ecc6d0c72 0x1db446087b307d6) (w 0x18e465e805d18f2 0x9402686d480bb 0x29402e8942814b 0x17649d8933090e)) (q (w 0x3bac47a84d7076d 0x47c0f485db0c2e 0x250c243809d126e 0x94090805d1272) (w 0xde4576809280bb 0x1dbc7df82090c72 0x29666780a7013b 0x2afa054c05d00b6)))))) (q (q (q (q (w 0x5562838aed15aa 0x31642ef80cd00ad 0x33619a8fbd1fb6 0x2d44358b4702c5) (w 0x3efc0898e6b0bbe 0x554085811b023e 0x3efc066809d0ede 0x1dbc0aa810b023e)) (q (w 0x16c02e80a9013b 0x1be41fc8bb68153 0x342426e8510816b 0x325c23380b71bc6) (w 0x20b441488790fae 0x191c0c240b7816a 0x3361d38c450b76 0x24da054c0a91275))) (q (q (w 0x146458c82510752 0x1bc0878baf03f6 0x2d4414881302e6 0x24e40b58ccf014e) (w 0x2a602e805b0152 0x345425785b90c11 0x3c12880bf0d06 0x3a428c8e2301ca)) (q (w 0x23dc196852f084e 0x7f41ca8813175e 0x20a402f806f03f6 0x253405a8173021e) (w 0x2960538ccf014a 0x3344a78113016d 0x150430885690eb2 0x252447b894d0b1a)))) (q (q (q (w 0x46c08b810b013a 0x252c0528107023e 0x17602e805b0152 0x62204ec2311631) (w 0x32c07d405d80ba 0x29602d805d040e 0x2ebc233832316b5 0x2a641488590fae)) (q (w 0x21643eb846716b5 0x2a6054882c816f 0x2a417d83f90831 0x47c1038e01073e) (w 0x380205fc10b0236 0x17405280bf0756 0x262202ec18900b6 0x37ac49b40a59212))) (w 0x1945ad40bf804a 0x204440b87c910b2 0xcb 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,17114497145),(2,5755942663878540451868),(3,220453289377796),(5,10201784453),(8,198092471690860207566194122770),(9,238718269719232517),(10,382835107062423557),(11,8412152194057900466201),(12,8120885333),(13,25388807397082652425232390),(16,8117526769666905841817),(17,722987208043732520057752944644),(18,983093),(19,12953264180),(20,17114521721),(21,64987585124560023428177973),(22,8449581681490282094725),(23,9335065932173967810720),(24,123709488275657),(26,4949452701289053853514784500736073),(28,250090185171618751255503347753),(31,4612122907726168924164),(32,68725181653069),(33,68727664771117),(34,139102516093015),(36,39034340671495),(37,33249260510066138878935080),(38,64987585124560023427915816),(39,3726656680787848798228),(40,68725986828317),(41,55531914272813),(42,11953940565911115702309),(43,37782621617138756137476149),(44,118205620953153),(45,684603223352713241),(46,5608197548111389065241),(48,1148557007630352436),(50,725463089266105012460842008580),(51,4612122907726974361625),(53,4381532852988701921376667887009924),(56,119989651155929180966133801),(61,51132458672198),(62,534855083855360527829352783912),(63,391853302507347993),(64,2039848),(66,314474552452529779289507725340),(67,2576175533993466087304997990998057),(70,572013784035090505),(71,689131016531525672),(73,314467903286734919235539517484),(75,110511187370024),(76,8449622218285310992597),(77,1013428126611644569),(78,1013428127954116765),(79,1144053407936053374),(80,4021840617514677665836),(81,68726724984883),(82,1008874494372872279),(83,68723436593172),(84,17115514348894275461300690487269801988),(86,314467903286734919235539517487),(87,74356870952060642312527889),(89,572025878662610973),(90,69827377815599),(91,1002762565350740256613531189252),(92,864760405808562240),(93,38388006895683750760710169),(94,1013428127551135879),(95,68175560081461),(96,4361245482858188488694122246635553),(97,4612172462716843630633),(98,382849953690755077),(99,103912372183069),(100,247613700556333164107648778244),(103,563017029201076269),(104,571992889958408224),(105,9003024534996757225625),(106,27204041017111690512547879),(107,2662677),(108,4686036000755103023164),(109,292758717542432797),(110,547233879785268492816664854664),(111,9335065933273747882199),(112,1148541614803321047),(113,562979093499682836),(115,158473856150211723017542828040),(118,1121520016567836697),(119,2535603288052584509904627901497364),(120,4612122907727779668000),(121,1139536614907371733),(123,563003285574320153),(124,959350843269783592),(125,69823350833177),(126,572013780679335944),(127,831925026319303459398866239553),(128,2515268874085806657233966676017172),(129,29319919518907465856131080),(130,64382716314346937696592008),(132,391830761713639443),(136,1646712),(137,572025878931218477),(138,5172559200886179811323421951950993),(140,382828510261223441),(144,8456708182),(145,53332018798617),(146,1148541614333042833),(147,572025876112646177),(148,2576175524320841905651567187623942),(150,499956190064197679),(152,9002857885865545457716),(153,117649891860488),(154,38388006922695450907066412),(155,9187491976285553631240),(157,86321931657268),(159,6936804518167793008680),(160,2576175535806965510708231145955353),(161,117108257234996),(162,604181237028121879175312220212),(163,2028481149448208108272560605044806),(164,66498779175494311507755060),(165,604183655912936424537983074436),(166,2028456387322138450370251194540036),(167,9408852893621439111208),(168,35893456234921920675547322936431018116),(171,4686035973815725793318),(175,1787980734951661572),(176,418863904819781661),(180,1139534415213011132),(183,563009331076177940),(184,69827377242135),(185,572025873830674440),(186,38388006922701498959175700),(191,835624),(192,1134976383652405334),(193,7933054824775393484853),(195,4095636603756207259692),(196,8456421429),(198,35737684910105),(199,53332153016345),(200,309515537559734817464462213128),(203,1013427027636887685),(207,123155503390753),(208,16980295801),(212,1139534415481471191),(213,12885942369),(214,122607560253492),(216,572025878663061566),(217,563000536124137532),(218,2576135920818977133846715372519468),(219,572025874367619093),(221,11602063208964857935087172587769505039212182093868),(222,418870503634346005),(223,3800421132488487018521),(225,10847149441632870662150),(234,5152358501370082151474189029285909),(236,311992023466418580665611681865),(237,69827377766485),(239,238715522013962260),(242,9408979010356273111092),(245,21104030036372685446239567487525290016),(246,4612235510914549997593),(248,58337681405931762861875240),(249,4295393304),(261,35738288988177),(264,328778717394550801),(267,562985690300915729),(270,292756517445337105),(292,1148554808673902644),(293,563005485335617581),(294,30528070408619120513982484),(295,88255311515560969450618884),(297,2693517391279308349460),(301,1148541614333436064),(302,125905692565556),(303,1035945575461928982),(304,1026915284114505769),(306,8117540287063797243956),(307,14228070487),(308,10847149437785721061416),(311,4095438417333848432646),(312,7933032307332046069895),(315,9076838540037728886919),(316,95668719894569),(317,8302034751047588880529),(318,69827377872990),(320,1116998273119723561),(322,255031667983396377978766172164),(323,22542538678277),(329,97926681115946059326627910),(330,139102516387892),(331,1121531562246217780),(337,9002970490153102155909),(346,9334881261495541506100),(348,900803494196871191),(349,490925348289355796),(351,13503588686185123004494),(352,1139540463197593652),(355,9335151503314123161757),(356,9002839868169843277876),(359,250089278182088114108220383238),(361,8523620417),(362,1148557009912078520),(366,418877101442629640),(372,38085775467805539186581529),(373,562985691106353184),(376,7084346956006177234985),(379,1144031959606591520),(381,69825900978223),(383,37480722140570333244506140),(396,65287787225962336526418065),(397,572025879065714767),(398,15089828494601804316697),(401,463926289104052231),(404,9408979023553499947060),(405,65289853135174709530763305),(408,9408879932815282184399),(413,122406432604747098205863942),(415,12013690932),(416,75264635255013267310059572),(417,1876008),(426,1824027674583752780),(428,184665178854596613),(429,1892392),(432,4381527900320891116878976013778996),(433,9002839868169239298100),(434,347126067325682384471087687054379989671961),(435,106115287646248),(436,1116998273120534569),(438,1148554807130456116),(440,454916894382858265),(443,4686035973815725793288),(444,68725987041312),(446,9334953287748799856712),(450,8265145769249046364316),(453,1148524018388901928),(454,15369576488),(472,1819489987679600669),(487,53332488675408),(489,106115556941876),(490,1139516820946157620),(494,8449410521610939695156),(496,139100905775156),(497,139103053660317),(499,563003285977096217),(505,572025879065534511),(509,463924093772111897),(518,35738289086493),(520,37782363340203724858834988),(527,436889298781020180),(530,4021840609816753848364),(533,247613700187312731283102154756),(535,1013431976244813977),(544,55531041890309),(545,238713322386694149),(550,802215372033894032627111985156),(559,31133566480214698580189191),(564,7859159749997756579892),(567,1819489987679658030),(568,252566972018359216770139103300),(575,8523368657784918974599),(576,14942277077601376845828),(581,47830702170120),(592,563000534983155748),(594,391858250309730311),(595,224306412503116),(597,1139544860841746589),(598,7121298999746991915048),(606,1639370194458083389),(608,2693517401725474119684),(610,1148557009710850100),(615,1121520017173307552),(620,3726625152293264719880),(622,69827377635407),(623,30226134187202777844858884),(624,69827377619015),(625,4095636590562067726380),(628,3505273228957730586668),(632,7859182271294428389428),(634,68009936535594184767217704),(636,65289927318514504312086568),(644,16783207357379011348564428296804253702),(649,14757823148216879308818),(652,29139474259987),(654,563017029335293981),(655,68010047175511386971242548),(658,14362312789),(662,14362312825),(664,7969925795479599743112),(673,117112150016204),(679,567044245771607813137906212885),(680,224308895670348),(689,490921499461754888),(690,2089320948200522316165638569402393),(693,609136020532996767301737037958),(697,25388475337673277540712452),(700,463910897015136263),(705,999917878962077846),(728,977347095474798616),(729,345764107699067652617572151408804045684873),(735,56631627382820),(737,139104865656919),(738,56630687965263),(739,4021840617514879008812),(741,722987208486467894123423760388),(743,76473634987712128990503090),(744,3542180230654153236496),(745,3800421137436625084476),(748,7933005263191407755399),(752,29319882571365127322697757),(759,900789751375388694),(765,29017651170518961356374044),(767,1842001386330562566),(769,1139534415212847257),(771,436900845800923153),(772,314474552710833739215743172652),(777,139103322087612),(788,35737685065757),(797,571992890830880815),(798,46731190542358),(801,14462711280079942778886),(812,628947897159993720095716720790),(813,3726679198785985650717),(820,9187451416397091078196),(834,114903864623172),(835,77078245412926886963200178),(838,47832312815641),(839,360328107062009881),(845,572017632728301606),(846,486445391383535689),(848,309512818251381413798393987076),(852,436891499951816733),(873,9408852904619844051097),(887,41210449345224118584502896648593309712),(893,454903698095841285),(900,77077507502624395243356350),(902,1013428127551529120),(903,11953981098307493601284),(906,22541666271249),(907,4787215711312250152694669764755508),(910,71939609662750368669941926),(939,16980549684),(941,16443547700),(942,16443416628),(949,7379400274594278744089),(956,292768063793995808),(957,85772108210197),(965,436889300593090577),(967,140204712845519),(972,3800484178484686872608),(974,8302016736649750872224),(978,139104060407996),(979,626471413061253009550160543838),(980,53332152991769),(982,8302003220899375030417),(994,292763115857453076),(996,213856219611140),(998,1769943792292634630),(999,218254266122244),(1001,213858904293420),(1002,55531578957860),(1003,222652312633348),(1004,224851335888900),(1005,999917878961578119),(1006,1013398437112283152),(1011,139101174472756),(1013,139104798736604),(1014,436871705521192977),(1018,18135842856279375626797062),(1022,136902151184436),(1031,8449622212786611527828),(1033,3252517),(1036,3350821),(1040,1130522268155822230),(1042,216057927548972),(1044,217707194990636),(1046,222105241501740),(1047,224854020571180),(1048,4612122915424361160744),(1050,139103590424753),(1052,3350833),(1054,216060075294796),(1059,8302003220902125445140),(1065,562985690569449504),(1068,3318085),(1070,562979093835259945),(1073,3318087),(1075,222657145061452),(1076,4612122903328390979609),(1077,217709342736460),(1079,138548934582325),(1083,121504558489632),(1084,3318097),(1087,4575283464424686755886),(1088,6107619353),(1090,15053106167432971141196),(1092,3318109),(1093,68725181423645),(1098,486444288650321940),(1100,9408979012007151444116),(1107,454900949786730537),(1114,18135842856281025699545094),(1118,382841704400756744),(1119,1013428127953821748),(1131,16980295892),(1132,1117010369560707136),(1141,77078245480411603684343830),(1158,9335047914476721348704),(1169,50583239565331),(1171,53332488618047),(1175,328798508603834385),(1211,1139533865389334624),(1214,977398225181523992),(1229,463922444504809545),(1231,69827377741886),(1233,314462462050491363246976794649),(1236,108313439240333),(1237,382841706414252057),(1238,118211795820640),(1242,140202833862860),(1243,140203706269907),(1244,4685968447311387877414),(1245,66498963579883003948712076),(1246,51682885394454),(1247,14361501719),(1249,12886466733),(1253,69827377725500),(1255,12953460776),(1261,8117540287063797211188),(1262,1148541614467752086),(1263,1139534415212552345),(1264,1013427027301343385),(1266,309514329740787404001386004512),(1267,977365238222061640),(1270,106115288473640),(1271,109414628007944),(1273,139103053717710),(1275,1139529467276009619),(1278,1139534415614607388),(1279,175654130839355399),(1280,119307279958088),(1284,1013427027905683604),(1286,1013430875927609497),(1287,8449622213886928781460),(1289,84122639433780),(1291,139103590645948),(1292,139104060145843),(1294,3320765255823988736044),(1297,117107988676660),(1299,1139548159443738676),(1300,990910129816936500),(1302,563009333156831302),(1304,121510330744989),(1305,101715093651496),(1308,9335065929424517562569),(1314,1819487788119474205),(1316,8523620411),(1319,463926291520200745),(1322,1013427027636887697),(1323,427876601364160520),(1324,9002997515050206601364),(1325,968358042658717828),(1326,118207768879236),(1329,563017030140600349),(1330,7969952819276588228756),(1332,117108257235078),(1335,136901614051380),(1336,136901613223960),(1340,463926291318824992),(1342,69823350833184),(1344,2048733841840902485388977934409753),(1346,292763115857379348),(1347,2089338270595290063989420543066116),(1349,30226466255621554296102916),(1351,572010484829143110),(1353,55531042119757),(1354,563003284902903825),(1355,4612140932571314167849),(1356,454892702644117542),(1358,436884902009708561),(1360,16712114228),(1361,35738154770449),(1364,869299193499615293),(1367,47830903496712),(1368,436896997510029337),(1372,69827377856604),(1376,414377898519330836),(1381,328801260268757017),(1383,4095636594410358423596),(1385,125357748035653),(1386,68727664648261),(1387,454899300049461268),(1392,68725651431484),(1396,382835108740366361),(1397,3726656680789190877209),(1398,563003284903239712),(1401,436900846605959197),(1402,328785314732777492),(1404,391853301903335431),(1405,38387896237737305700835372),(1408,328785314934104086),(1410,3726571094801937383449),(1412,563000534983155732),(1418,69825498677277),(1419,8449599695888791928980),(1420,123709488275616),(1423,140204712845525),(1428,9002984003701568995476),(1429,562985690770677785),(1431,8302021239699487768724),(1434,972894630654926900),(1435,495452589698629654),(1440,69823350931488),(1446,1121520016703365172),(1447,59927746158624),(1448,35738289020960),(1452,69826370846779),(1453,97926681115942210632744964),(1455,2039880),(1456,38387490413869084560539692),(1457,463922444504735782),(1458,562979092895604761),(1459,9335065929974206242976),(1460,121504558489629),(1461,2555858459952540790044295180787730),(1463,1148541614534811808),(1467,391835709717291015),(1469,463922444504735766),(1470,572025877857533981),(1471,1139548161054703677),(1472,125905154768936),(1473,139105000005820),(1474,69827377684542),(1475,463918595878494230),(1476,7969952822025031721012),(1479,9335065929974206136480),(1484,35738087759892),(1489,56631627399206),(1490,463926292795432998),(1491,69827377684545),(1494,1139534415213011092),(1499,69827377872958),(1500,138548934615101),(1504,29140346839060),(1507,572013783363952665),(1508,69826371051545),(1511,69823350874141),(1512,572024229395554336),(1517,222657480679500),(1519,17046183999),(1523,66498890031595289398247476),(1524,9408708773486836031641),(1525,8449622214436684669076),(1527,4501505510174121058354),(1530,436895897662758937),(1536,31131979875570177766735876),(1539,9335083946566503374873),(1541,869298094524833937),(1544,106113676836880),(1546,572010485097168925),(1548,85770430324789),(1553,46731391868947),(1555,69827377872919),(1558,37479061866046405432672284),(1560,25389360799403214108672004),(1562,69825297129531),(1564,9408708775685859410080),(1567,314466089639638480371205775385),(1568,69825498578969),(1569,3726625152843020312601),(1570,8523595835),(1571,1787975784061992985),(1573,69825498677273),(1574,139653010940109),(1575,56631425687559),(1577,4624934147632914851794180778467380),(1579,69827377766462),(1580,68725651234869),(1582,69827176046639),(1584,869299194304897169),(1586,114361021358189),(1589,9408852908468940243148),(1591,12953460752),(1592,3542180230654153293840),(1597,2361444477154332344336),(1598,1842040971433844782),(1599,3320778767723590647824),(1600,2576106208443833637324310746021892),(1602,981902929958609095),(1605,25390246441303524251942918),(1609,68726255427661),(1610,68725651284027),(1611,218254736023556),(1612,382828510462550021),(1613,59380540940324),(1614,7674714813513627435144),(1615,8523395679932775022742),(1622,59380540940356),(1624,1013432526336352460),(1627,68723839295520),(1629,328785314934104084),(1631,572025876515348512),(1632,563017579560869933),(1634,2028478672056640181063602672287760),(1638,56631627014151),(1640,314465183056012789434441646124),(1642,563005484866117705),(1644,238706724847099912),(1645,999917878961684551),(1647,604183655912936430039030988932),(1648,8412688192242478899252),(1649,139103590383803),(1650,119989097514885949906165778),(1655,74357129233564152391467154),(1657,55615199843205515028537396),(1662,563017027993190445),(1664,69827377741871),(1667,140204712829133),(1668,572025877320769606),(1672,8322211925),(1674,563005485335814217),(1677,53331616145440),(1681,563003285574426689),(1685,563017030878896181),(1687,136903627317300),(1690,9408852906269715611783),(1694,1013430876934217873),(1700,31133566489239492302807065),(1705,65288783381669163299807284),(1711,1013427027637182621),(1712,1013430326977044532),(1713,7969822190145161560199),(1714,69823350775825),(1717,53332153073729),(1718,9076770979996407218326),(1729,572025878931587117),(1730,572025878663061551),(1731,237711691510045668923557617689),(1733,138552692973661),(1734,563003285842878496),(1735,1135023664799686749),(1736,51682885550105),(1740,139654889046108),(1742,69825498677313),(1743,563003285104205849),(1744,238708374383042582),(1745,436900846203641888),(1747,8302025742199402209332),(1750,572025878663045185),(1751,123315045737117300424278060),(1753,8302034753247350358097),(1754,9003024536647970824339),(1755,140202833731774),(1756,14905541235787048927310),(1757,1139540462862344349),(1758,15053007084392475664460),(1759,14363033721),(1763,563017030140936269),(1764,9335065929974743187604),(1765,76473782561666368001384636),(1767,9076770979996205965462),(1771,37936372719621),(1777,40133852315665),(1783,995364245313331229),(1785,1139528917520195737),(1787,14363033724),(1790,8302034753247350628505),(1792,69823350931481),(1793,68725987008541),(1800,8301994212603360124980),(1804,8302007725051845279901),(1810,1139536614906896436),(1812,1117019166727536681),(1816,7969952819276588228761),(1823,68010047175511386971357332),(1824,314474553005990655443782287404),(1826,14631403599),(1832,65289853135170858488602665),(1833,37782510923160765480796201),(1838,963810456794112025),(1839,65289853135170858824146985),(1840,10847149439983603220486),(1842,702630267856863297),(1843,648558480663453716),(1844,572025878662783005),(1845,563017029805056045),(1847,53332622778385),(1849,9408852906269581377696),(1850,69824827367446),(1851,463918596079820822),(1852,121504558719036),(1853,17531121683041232512786438),(1854,68723839320093),(1856,69824827367449),(1861,9335065929424986906676),(1862,12028209428465325760518),(1863,117108525670452),(1868,9408961008054606422200),(1869,65289927187891973176582196),(1870,572025879535558743),(1873,572025877454987272),(1877,328791911802544145),(1880,2576106207235092483328596299292701),(1883,1646632),(1888,1013431976445812881),(1889,139101979811997),(1891,15101280465),(1896,463893304023654407),(1899,454914145738465353),(1902,463918595274121235),(1904,38386900045993434027507756),(1905,495452590436966473),(1906,495452590638293065),(1909,139103322218702),(1918,563017029335531597),(1923,123709689569425),(1925,53332622811168),(1930,1144037465621504206),(1939,247606143699950350403966746630),(1949,454892702778335252),(1953,67103352950413652806238343),(1956,572004986935435337),(1958,47833118089236),(1968,69824827506713),(1982,391853304118059033),(1983,8302034749398522790045),(1986,55531914371117),(1988,31131795439656287464644612),(1997,328789163828871193),(2000,69827377856572),(2005,495452590168531017),(2007,463922444504735795),(2010,454896551270432809),(2014,68723436593188),(2015,572024229798355023),(2017,572025876515299353),(2018,572013783632502857),(2022,454917444138770437),(2027,360328106927792153),(2032,1819524072808636460),(2039,67627347927078),(2044,240187571441019951737509085201),(2049,69825297096763),(2072,12839492374438441771036),(2074,68725584339004),(2078,563017030409134125),(2090,1783494178157273166),(2094,88255274414892394825711620),(2095,1876040),(2096,819272),(2105,217707664891948),(2107,1646692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2756144 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1acc5c3804704dd 0xd3c395872d1dc6 0x2fa023c46304a2 0x1aca05fc0250032) (w 0xee43958ee304de 0x124c00f8351069e 0x29c231800100de 0xee415d816e80df)) (q (w 0x1bc03280470197 0x6423180a705d2 0x2f1c05f80251dba 0x139c0968b6a808f) (w 0x2e1c59b87290a76 0x19676e846316f6 0x5740a687cd0c85 0x2f1c023811b00ca))) (q (q (w 0x174012801908c6 0x2f047cd404780b6 0x78c801405d8482 0x32ec57a806f985a) (w 0x17423388b502f2 0x32ec103807901fa 0xd343958c4e817f 0x120402a40cd916a)) (q (w 0x21647cd85791bae 0xe9452281b918f6 0x1740668cbb1d56 0x1a3c259807902f2) (w 0x93465d806f1596 0x5e402e80fd019a 0x248a02ac0bf00f2 0x1f3c5ad85112062)))) (q (q (q (w 0x21e444485791bae 0x11bc207882910b2 0x1540c6892f1732 0x2fc3478acb0966) (w 0x33420f824d1976 0x1e40bc805d01fa 0x94090807902e6 0x2a202ac04700b6)) (q (w 0x17603c80fd1492 0x1cba037cc0101cd 0x1ab435587af0a26 0x1c4198313051e) (w 0xcd408f84670f9a 0x42c07e806f0eee 0x15e205fc0790236 0x216c3e488390626))) (q (q (w 0x400c7da8b5b10a2 0xcd405f868f0cc6 0x47c02e821f00de 0x1e407e810b0236) (w 0x2d642898bee80bb 0x119c00383f7188a 0x1542003c777066a 0x12cc0ac8c450bfe)) (q (w 0x2a4003868f1596 0x42c08d811f02f6 0x2da003c07901fa 0x1e4600882d160a) (w 0x1be085811b023e 0x191c34785d11595 0x81462280bf0c7e 0x3f4037805d000e))))) (q (q (q (q (w 0x79c52b400780f2 0x2d6c35687b10f5e 0x17fc1a5885b0e4e 0x3b441468c9b0566) (w 0x1c12085631f36 0x1e03c811b023e 0x3e6a02ec39f1c01 0x17403782410612)) (q (w 0x1e03c80fd000e 0x25d405c81d50301 0x47c01289390052 0x2744c5806700bb) (w 0x2e4014890712ea 0x45c08f84871272 0xa3a033c025000e 0x1e40378c010606))) (q (q (w 0x1302037c10b0236 0x46c033806f073e 0x174051834a80cf 0x158c7cd83090566) (w 0x15400380670482 0x11c03c805b090e 0x24dc7bf8004800f 0xc740528cd903f6)) (q (w 0x18c4253814118e2 0x140400c80791f8a 0x6fc25985650c4e 0x94231868f0b8a) (w 0x140ad8064800b 0x1602d8047000e 0x30541aa8da310cd 0x1446d40078d52)))) (q (q (q (w 0x1e10d8006800b 0x11e3b78ee10375 0x334450e8661197d 0x1563b78fbf0bbe) (w 0x21202dc6830495 0x219c02a8fe1037a 0x3f144e583f302ea 0x64231831b1a12)) (q (w 0x51a02ac3af004a 0x2dec5c38ae100f6 0x176012801908c6 0xd34032c1471f5d) (w 0x9400c84631612 0x3c9c03284a080cf 0x9400c84630036 0x1be02e806701d6))) (q (q (w 0x141c2f681b30921 0x1dbc0678a8e80f7 0x5d40db8084813b 0x9400c831b1f8a) (w 0x2c5446a4085875e 0x21c62c40a38bb6 0x13840b8857a810f 0x3a7404389e5159e)) (q (w 0x9400c8d850c62 0x3614043882c814b 0x2872043c0250032 0x331402b807701fa) (w 0x3ef430440579a12 0x219c0438057048e 0x647e2831b1a12 0x36f202bc463004a)))))) (q (q (q (q (q (w 0x642128293145a 0x20bc42d8463004a 0x141c2f683ce810f 0x9b45b140a9810e) (w 0x17b42f881470036 0x640538c591f7a 0x331205bc463004a 0x16c1bb809d00ee)) (q (w 0x3f1418d8d0900ae 0x15e23180250032 0x23d451c82310e19 0x24d44a1893b1272) (w 0xcd41d2834c80b7 0x2e601d817c80ef 0x5da05fc1171b42 0x7c26f40b98172))) (q (q (w 0x2fc56086711246 0x8541b885eb17ea 0x15c4296401f823e 0x3360028934817f) (w 0x332015c02b12b1 0x34f2066c93f0d82 0x25ac463859513fa 0x81c4d140cf91f6)) (q (w 0x82c20680ce81cb 0x1f1407240cf87ea 0x3adc49a40e79356 0x31ea07ec00501d3) (w 0x1fb479d82fb066a 0xb3c64585091f0a 0x3b4428c8c9b0976 0x24f41238a4f0d06)))) (q (q (q (w 0x3f42a689350d92 0x1140908005019a 0xac012410b804a 0x10fc19a82fe8057) (w 0x293c79d889506a2 0x47c00f9077048e 0x3f4085802b126e 0x942968005019a)) (q (w 0x942b8812105a6 0xae2968024803f 0xaa085c003013d 0x26b449a401f803e) (w 0x10ac0118ae88057 0x3d42264023823e 0x205c3e488590902 0x8e08f80231022))) (q (q (w 0x47c024845f1745 0x2a2c4dc86b4821f 0x156c2f285f516c2 0x1ac207ac0f51246) (w 0x1f5c394882d0df2 0x110c14280f50192 0x77c6d0817d0172 0x24dc0fe811f00ee)) (q (w 0x9407481a10056 0x3e245438a988173 0x13c79d851902c2 0x2e412386831f9a) (w 0x24dc08f81df00ee 0x9407481a10056 0x9ac1fc869a809f 0xcd408040778df2))))) (q (q (q (q (w 0x41841238f3b06a2 0xac49b811f009e 0x9407480770342 0x940d085710242) (w 0x1a418880fa8057 0x1bdc236404f82fa 0x13a034c04b1cc2 0x2e644128833040e)) (q (w 0x313c4ff86b2809f 0x1cac19b87d70092 0x1f4c408804f0b96 0x3ea027cb99105a) (w 0x1a2027c04f1782 0x209440e882d10c6 0x1de027802a80d3 0x2e64ae854f1305))) (q (q (w 0x27f45d68c0712d9 0x2f3c03b81070172 0xf45d140778056 0x1a4666804902f2) (w 0xac2b88b9915ae 0x1c3c34b403d8d06 0x11bc1a488590b7e 0xf408d8e010d06)) (q (w 0x33400f802b00ee 0xbec07d403d800a 0x1a656b80688093 0x26ac0278683021e) (w 0x12401e811f009f 0x1400f802b0ae2 0x2e64034403d819a 0x3a340e140698d06)))) (q (q (q (w 0x299440e885f0a86 0x1a408387cd1b92 0x3c01b838d12f2 0x23f42d089f7032e) (w 0x25dc4ad8bcf12d2 0xac740802b004a 0x13a034c02b0092 0x1a400c811f0092)) (q (w 0x7c0158025007a 0x8a01ec005019a 0x5dc0be80150076 0xc40674015823e) (w 0x8e015893b126a 0xac011811f01cd 0x1261be895a8047 0xac0118e811271))) (q (q (w 0x14066801f007a 0x262c01889748047 0x26d201ec02912ce 0x260429486771a0e) (w 0x124022890d0b42 0x9401e810b12ee 0x22ac81886fe807b 0x20bc02584811112)) (q (w 0x11040878a79105a 0x81c00a8a850d06 0xf408f8b99031a 0x165469e40158056) (w 0x259c4c5861711a6 0xc04f8907043a 0x153408f818d002a 0x7c0158023007a))))))) (q (q (q (q (q (q (w 0x5601280cd000a 0x1be41358fef0f5d 0x5600a8942803f 0x2212011c00312e9) (w 0x26f4009402b8bda 0xf66608e6a8027 0x12656a86d91959 0x24e4025c031126d)) (q (w 0x1f5c23582be809f 0x20bc41684e11156 0x1de6af88f480d3 0x1ad204fc88b009d) (w 0x1a8420884e10dee 0x1b044a880b5050a 0x32c0b9806d00c6 0x3862031c11f014e))) (q (q (w 0x18c47a88470462 0x13c08f85950a52 0x3f47e1809f1272 0x18e0028935002a) (w 0x18e463f80730205 0x137462585ed0bbe 0x3f4002893b1882 0x4a2031c01500c6)) (q (w 0x2174034406d875e 0x14f41fb83f91b22 0x2e143228013137a 0x543b7815b1ec2) (w 0x624009c06301fa 0x230c52a88f680c7 0x2d940ad871500ee 0x8c2d082471cbe)))) (q (q (q (w 0x2332034c0250032 0x1c54364890114aa 0x64011815b0d1a 0xe2034c069004a) (w 0x1de0618a97097e 0x4c03180691269 0x4e002801501fa 0xe2034c3af00ed)) (q (w 0xe61238a970faa 0x5400280f71275 0x1646d80630026 0x4e118870d1c31) (w 0x24ca00ac2371631 0x1242031c9430c06 0x1f203bc4e109ba 0x96a03ec00513da))) (q (q (w 0x3e40cc409f846e 0x57a053c005032a 0xb4c09040b989d2 0xd2c00d834c8187) (w 0x327a00dc00502da 0x412064c5930a82 0x8a403e40cb8452 0x2d6c06b812a80fb)) (q (w 0x607580010076 0x1bc00d80650079 0x17403d80670002 0x6002816d08c6) (w 0x1a0200dc8311265 0x8ac30884330d0a 0xee00285a513c2 0x103483983ed0171))))) (q (q (q (q (w 0xb9401d88f50df6 0x92c7728ba51a2a 0x36ca01dc4630d06 0x10cc2278491136a) (w 0x16944f0822b0c22 0xbac2fc8086807b 0x80465b82db15c2 0xebc314840d0ba6)) (q (w 0x24f401e88f500bb 0xec2318005128a 0x5fc00d893b126a 0x3adc012852d1266) (w 0xe2c70188f48037 0x176c6fe403b800a 0x2dec5c3862715c2 0x53c053886f02a6))) (q (q (w 0xec49d82370b4a 0xd6c49f8945126a 0x6c4f68025008a 0xee012852d000a) (w 0x27c01ece031275 0x32c002894511ea 0x6c4f6803b012e 0x24e4012852d000a)) (q (w 0x1b6c7e28a1c8037 0x30d449a80010636 0x24cc1d7817f1a56 0x18c45318d851b8e) (w 0x600d876f0a9a 0x3e8402a8085169d 0x5fc49983af126a 0x1144a1801b0002)))) (q (q (q (w 0x3f1441e4001804a 0x1bdc6848269103a 0x24fc49a827d08c6 0x17ba01dc35b0c62) (w 0x8dc2d280a702a6 0x6c01d817f1276 0x250c002800113da 0x24e475b8025008a)) (q (w 0x20ba000c0251b7e 0x2d042a8812719fa 0x267c1d7876f07ea 0x34ac4e584bf07ea) (w 0x5fc3b783f3075e 0x9402c80008037 0xbc49d403b9266 0x2f3c47a86170456))) (q (q (w 0x14000893b0b32 0x484499803b1286 0xbe0008571004a 0x484017801b1265) (w 0x6e01280010ae2 0xbe000807d0009 0x15043aa82a300d5 0x80c31c8af3126e)) (q (w 0x167404b802f11ea 0x2514002801b13da 0xee01280010052 0x29a406088770ad1) (w 0x150427c87551be6 0x27b401d804d0b26 0xa44a280050036 0x23d201dc0250002)))))) (q (q (q (q (q (w 0x6c2ce802f1cd2 0x40148945000a 0x15601d8943004a 0xbc06080b311e9) (w 0x154026859309f2 0x6c4f6803b1286 0x40148945000a 0x296c053403b804a)) (q (w 0x8dc4f684f909ea 0xec49d85990036 0x24da026c0050002 0x1dbc47a804d0a3a) (w 0x24ec2cc8063005e 0x6c20389450076 0x940008029000a 0x15c40d581208003))) (q (q (w 0x18ea00dc93b004a 0x1f1445a80010606 0x3594377402f8002 0x940008769000a) (w 0x358c0b2800f0242 0x43b48281032a 0x6bc2cc80250ae2 0xee002801b0456)) (q (w 0x19242578b8f1285 0x1da414081990fb6 0x59c05e822b0b32 0xdc036802f073a) (w 0x9400087c5001e 0x41c002812f0272 0x15c4090801b0076 0xa44a28c19004a)))) (q (q (q (w 0x22d200dc933004a 0x267c07183eb1552 0x1c6c78a8dbb1286 0x116c24f82710e3e) (w 0x8a42ec8107027a 0x22401b80090036 0x59c2c18627189a 0x4002859d08ee)) (q (w 0xbe36480250052 0x2ca42198a4f1279 0xee002859d0002 0x1fd436b8b7f1285) (w 0x23d41238c9b1cd2 0xec0838001127a 0xdc49d8d6d0e62 0x400f86c91042))) (q (q (w 0x11dc0b385830c4e 0x363a01bc0050b3a 0x1c6c32c866d0fd6 0x127c13881fb0a02) (w 0xdc22d8151070a 0x24ec00d801f005e 0x224004800d0002 0x59c2c18c4d0c4e)) (q (w 0xa4002859d08ee 0x15c409086c9004a 0x2972006c93f004a 0x14546e7849f0122) (w 0x2ca4518873108e6 0x16742a08a690042 0x32142984021800a 0xa4430583e300be))))) (q (q (q (q (w 0x250c43f8ec31b76 0x6c010893703b6 0x452480050b3a 0x29a459440218dae) (w 0x196c4a189370eaa 0x12ec01088f51cd2 0x293c64d801f0866 0x1b2449e8639048e)) (q (w 0x48400080050b3a 0x3449f80250ae2 0x23d2006c6c11276 0x8dc04d8a0d1bde) (w 0x1dbc002801b001a 0x1400686031286 0x942b881210036 0x15a408381de801b))) (q (q (w 0x23d458a85db0bc2 0x142a08df30eaa 0x9401489450002 0x340c180248043) (w 0xbc2c98020805f 0x23431c8a49003e 0x1403189431276 0x2514000801b080e)) (q (w 0x3449a80250052 0x10946cc401f927e 0x101c1bb81911c82 0x2d452487890036) (w 0x371c737827d127e 0x7c3b780010c72 0x24d40128029128a 0xb47144021801a)))) (q (q (q (w 0x8402f819314ba 0x39a447a8229027a 0x3400d8769000a 0x40148945003e) (w 0x5449d4021804a 0x5600d80050042 0x222c49d809b11e9 0x6c0028937005e)) (q (w 0x842c980148043 0x64a00ac005003e 0x1d9c6e780c90b66 0x164c2a0847f14d2) (w 0x29a45b48568803f 0x37cc3aa847f11ea 0x24ec01785930a82 0x101c00280631286))) (q (q (w 0xa44a280150036 0xe746304037804a 0x2974016893d1ca2 0xfac4608c11003e) (w 0x18e4737859311ea 0x19740178e6918ae 0x54000801b000a 0x24d40128029128a)) (q (w 0x82006c037001a 0x6c11b80371632 0x36006893b000a 0x418200ac0250a5a) (w 0x24e42a6800100d2 0x541d78e53001a 0x6e000800d1272 0xcdc21e84a50ae5)))))))) (q (q (q (q (q (q (q (w 0x3ed445383510e5a 0x4002816d048e 0x6e00d8932803f 0x174010c6bb127d) (w 0x23d449e800d1272 0x24f4830875901a6 0x24ec2d289331cbe 0x1da400282810036)) (q (w 0x6e00a80250002 0x352016cb6f0da5 0x2740ab8e6b0bbe 0x1dbc0008057014a) (w 0x834287402f9b0a 0x249c17b887909ba 0xcac7de8791105a 0x280412380390226))) (q (q (w 0x18c46e3802f20c2 0x1449d8d850362 0x3449c854d0002 0xbe00a876f0f56) (w 0x1bf442e872d1e91 0x15c03888a51052 0x267c1fb827d1a02 0x21bc72840378002)) (q (w 0xdc49a90611abe 0xbc2d2842f0c4e 0x543c48001000a 0xbe00689390036) (w 0x2dc396885d0151 0x97c4cd8b6305ca 0x54000816d1f56 0x24fc830893b1272)))) (q (q (q (w 0x24f4364800d0d76 0x24ec49c8633000a 0x2ac64e4037801a 0x230463780951872) (w 0x199c3358501041a 0x21bc3c882290c66 0x280401c832b073a 0x1e242a68001126a)) (q (w 0x251449c801b002a 0x34002893b005e 0x2ac06e4039806e 0xe742168c39022a) (w 0x23d400f813d17d2 0xbc4a289390a9a 0x23041198c6f0072 0x3ef40c8805f000a))) (q (q (w 0x6c2038037048e 0xf400a8001001a 0x24e400a86331cde 0x601c800d1276) (w 0x411b85a50059 0x6c002802f128a 0x6012800d1b7e 0x167728fc516c1)) (q (w 0x305400383b11d61 0x4184338850701a2 0x176c6f988f50436 0x250c51489f309ae) (w 0x1e01489450002 0x1c4ab8b1511ed 0x37cc013868b0686 0xa44a18a290bb6))))) (q (q (q (q (w 0x250c745893b0002 0x469740078002 0x1c00ac941001b 0x16ac1a040078a5a) (w 0x1d6c4a0801b8002 0x1e00380010d92 0x285a00fc1ab1275 0x23743f382950146)) (q (w 0x401488ef05a6 0x2392012c0071286 0x250c003802501e6 0x1e9c3568286800f) (w 0x40d783e11862 0x23dc1ac8c80804b 0x2c5c2198acb004a 0x176c08380eb02b2))) (q (q (w 0x18e46258cbb1602 0x42a6875b0412 0x9635d86e112a2 0x1c1c390851b1181) (w 0x2bc38b825d055a 0x1e9439c873f13e6 0x1f9c6718b831432 0x43708541106a)) (q (w 0xb41698024805b 0x250c82f8343000e 0x24ea003c029128a 0x14b44a1800701e6) (w 0x2592003c6c71282 0xd9c27840259562 0x27bc507402d8002 0x5f40a981070b06)))) (q (q (q (w 0xbe2c680750422 0x305455c80430b8d 0x1dbc5e885f11b3e 0x17ec56a82dc806f) (w 0x12dc56a8fd68073 0x1dbc55c80430142 0x276c5dc8e788077 0x1e2446d81f30242)) (q (w 0xb4c49d403d8002 0x10e00081f30242 0x10c2c688bf0079 0x449c8541000e) (w 0x13610780f08087 0x41841a181f31276 0x15600080070d16 0x5242318277127d))) (q (q (w 0xc6402f89a90926 0x1cec21981430326 0x19e202bc0010e8a 0x26ec31380b11e0e) (w 0xf7402b81530aee 0x369c5f387490a66 0x27843088db508a6 0x2fac257875b0456)) (q (w 0x46b085a50286 0x118c343893e80af 0x10cc4a2876d0926 0xcfc59a89cb0f2e) (w 0x2f9c00785db0a8a 0x1c02f80830116 0x4944a240598002 0x54c10b88c11cea)))))) (q (q (q (q (q (w 0x230411a80590326 0x15c47a8bb9042e 0x7cc0a180550b4a 0x1e2434588db20c2) (w 0x40218343000e 0x4747880e8087 0x24ec01681aa80ab 0xb600081211702)) (q (w 0xb447a8215006d 0x10c003868b0242 0x63c49a402d9276 0x10c01680378d92) (w 0x1ab4565402d9276 0x309c01f8287003a 0xea00ecb011976 0x1e475180bb0c56))) (q (q (w 0x746dc403f8002 0x1dbc57688670c72 0xfc2ef80791d46 0x1a2c09086c9126a) (w 0x19947eb401d800e 0x176c58b8433003a 0x48449c868b007e 0x3a3c3648935000e)) (q (w 0x10c49d802d0002 0x23d42f8803e803b 0x4843648935003a 0x24ec02180070d16) (w 0x10c49d8037005a 0x3e842fc8424803b 0xc241818cbf1396 0x1e2459582131772)))) (q (q (q (w 0x2cbc04c402d91ea 0x23040838153005e 0x7ec11c8af502f6 0x1a2c01689331632) (w 0x22fc47a8121000e 0x13c49a80791272 0x7402180010a9a 0xe401d402d8686)) (q (w 0x24d2017c76f00f2 0xba01bc0551efa 0x1d6c34580351102 0x6bc003865d0a9a) (w 0x15449a86111d1e 0x118c47540078002 0x24fc4df873d0e86 0x1c4a286bb06ca))) (q (q (w 0x15c401b89330462 0x402a89351d1e 0xb40218343003a 0x23d403f905e800f) (w 0xb40218343000e 0x3d3465b8e7a800f 0x2502016c303003b 0x2b463e4007800e)) (q (w 0x17b42ef802b0746 0xae31c8d9d1682 0x1a017c4630f51 0x184413240078d8e) (w 0x21a47f040358002 0x219c2538c7d082a 0x3efc6c68aed0df2 0xde3b782211d3a))))) (q (q (q (q (w 0x250201cc0c31281 0x40f9403f8006 0x36fa01cc0390087 0x250401c8571000e) (w 0x1b2409189348073 0xe60038039126e 0x1563c984bd0f2d 0x3a01cc6c70071)) (q (w 0x4ec1138d631aa6 0x41b140578002 0x17600087fc80b3 0x2a8202fc0011d1d) (w 0x43ab40638002 0x19e000875c80cb 0x1f9a034c0010eb5 0x41f0406b8002))) (q (q (w 0x1be0008a1280db 0x2e22038c00114e1 0x4164407b8002 0x1fe0008c5280fb) (w 0x5a041c00119c1 0x451340178002 0x21e0008e24810b 0x33ca044c0011d35)) (q (w 0x414a408b8002 0x246000905c811b 0x22fa04ac00103c9 0x45a640978002) (w 0x26e000824e8133 0x288a04ec0010175 0x41ea409f8002 0x28e0008e108143)))) (q (q (q (w 0x3582052c0011d15 0x414b40a78002 0x2ae000836c8153 0x4ea056c00114dd) (w 0x40a140af8002 0x2d600083d28163 0xad205bc0010cd1 0x401340b98002)) (q (w 0x2ee0008a32804f 0x42060c00106cd 0x409840118002 0x32600082c08187) (w 0x922065c0011501 0x41a040cd8002 0x35600084c4819f 0x12b206bc001027d))) (q (q (w 0x428f40dd8002 0x39e000836081c7 0x182075c00108d1 0x419440618002) (w 0x3ce000814481e3 0x2a2000c0010359 0x40d40da40a98ebe 0x3d66d78c7d1f42)) (q (w 0x2edc1d183b3030d 0x372a06cc0d9133e 0x19243d984af0eda 0x1a677580690c4e) (w 0x3e64a18bb916f9 0x10407785390021 0x3d42f98efd15aa 0x2edc4cf8cfd0dee))))))) (q (q (q (q (q (q (w 0x250c1f98bdf0ede 0x1eac34581af010e 0x1c49b86c9126a 0x3b02008c0391276) (w 0xe7411a87ad00d2 0x80410584151182 0x24ec46d859907ea 0x4447a83430072)) (q (w 0x24dc00888f501f2 0x24d2008c021000e 0x1b2447a877b04a6 0x24ec0038937010e) (w 0x392020c16d0072 0xfd41038cfd196e 0x17cc01d40698ede 0x1a44a1403b8946))) (q (q (w 0x24dc00883430082 0x1b243b54011800e 0x1c49b8943010e 0xe449d804302da) (w 0x1f6413680908073 0x178c02a40419032 0x10202ac89f094e 0x5cc010811d021a)) (q (w 0x1e4751803b00aa 0xe43b786c9126a 0x24dc00880430686 0x2502008c68b000e) (w 0x446df80218d8e 0xc0104011800e 0xe0038011128a 0x16a003c02312e1)))) (q (q (q (w 0x121c0d7823116ce 0x2d62008c93b1286 0x2d44072402187ee 0xe661a802387ea) (w 0xa0c432846d1745 0xc8c34c8c430fb2 0x1bf421f8a930d06 0x18fc452886b0042)) (q (w 0x308c62380230c8e 0x860688c9901f6 0x372011c4070085 0x21201dc06b139e) (w 0xfac2ed87b30eda 0x250c31c803b1896 0x230201dc01f0046 0x315c1f581f11cde))) (q (q (w 0x18e405a8eb7126a 0x2ca020c0c111ea 0x8c01d8041042a 0x10a01dc93b003e) (w 0xec00f8407002e 0x24da00fc93b0006 0x2fc4a0403b9b5a 0x3fa02ac01f0083)) (q (w 0x3f84720800510f2 0xfbc37b8d831b8e 0x18c4341899f04fa 0xc49e80058ede) (w 0x1a6001893c80b7 0x154499805b02fd 0x250a02dc081003e 0x36a042c01f0b86))))) (q (q (q (q (w 0x1de441440878442 0x21c1108c3f0742 0x21416989488123 0x2bea042c01f1a22) (w 0x40f452c8e311c8a 0x24f446d8a01000a 0x19c2a6876f0c62 0x2ce001848700be)) (q (w 0x371c6c2885303d5 0x24d2068c6310ede 0x40f40238e650166 0x102c49e8fa1000a) (w 0x267c61a8dc701a2 0x1dbc00f86311b0a 0x21402d89330006 0x141f3809c800b))) (q (q (w 0x16042801f0c62 0x25c2023c267003d 0x1446c80471b5a 0x1600f8571010a) (w 0x237a023c07d04c1 0x6a03ec0630036 0x1436788db00c6 0x33947f080908037)) (q (w 0x2be408480870676 0x234110893511ea 0x7c00d86cf004a 0x6e499800500b6) (w 0x2302012c6cf0009 0x399449a80570c0e 0x236c00185ab0106 0x7c318802500e2)))) (q (q (q (w 0xaa012c01b000a 0x299452c84af09ae 0x884732893f00be 0x18c35f85a70c62) (w 0xdc49f402b803e 0x7c012802b126a 0x6c00286bf00b6 0x15c46fb40059266)) (q (w 0x24cc00f80050076 0x6e2968940800b 0x8c3b7863103d9 0x9600f800500aa) (w 0x8c35f802f127d 0x7c002802516be 0x47464b40059276 0x24e405288da803f))) (q (q (w 0x163401e40239286 0x24e404b89390a82 0x74a011c0050046 0x2bc11580df0002) (w 0x2ec30b806d0172 0x2f400740018b32 0x184c06b80c3095e 0x16640d480bb00ca)) (q (w 0x960d4879c801f 0x400780c711e9 0x92000c8db000a 0x23041ce82350c26) (w 0xfd41058201082a 0x144ef88f50b32 0x250c49c800111b6 0x3d0c044808e8003)))))) (q (q (q (q (q (w 0x2ec057822b01c6 0x267c31388f50b32 0x400283f51cfa 0x3640248a1c801f) (w 0x267c62e84e70c7e 0x32fc1fa8a7d176e 0x96034876f207a 0x3e011800f1b7d)) (q (w 0xb5c23c82790e39 0x1b6409a8a1d127e 0x181455c8c95095e 0x9ec7a186790bb6) (w 0x18fc46080af0a5e 0x23d437a862709ce 0x39f45db899f0fba 0x1dbc81e83f50416))) (q (q (w 0x4002859900d2 0x236c0118dbf001e 0x3e0578e3e8003 0x449c801511b5) (w 0x15040418cee8003 0x402140158006 0x8e02580048003 0x8610380210071)) (q (w 0x24fa011c0231d6e 0x32436b835b0d3a 0x2b4c49a80cb11ea 0xe744a18169126e) (w 0xc03480051c02 0x8e03480010046 0x250c0b48021126d 0x40028e01073a)))) (q (q (q (w 0x92010c02300d2 0x860108001040e 0x24cc4a1806b02d1 0x15aa011c005126e) (w 0x39c1ad80090e7a 0x54c0b9810719be 0x8e44608de300ea 0x19c2a0858d1632)) (q (w 0xc06080050ede 0x260118933126e 0x10cc3398cdb1595 0x41c0a98b290ad2) (w 0x2c640fd8cbb02f6 0x1e403385410b1a 0x13c49a8009126e 0x260108001000a))) (q (q (w 0x1dec0fd82391ccd 0x250c03282c70142 0x24d449980c102da 0x179463840239d6e) (w 0x28e2012c11915d6 0x1ac3bd8613108e 0x19742ca89430022 0x24499800502da)) (q (w 0x19f2008c0010042 0x8c430b84ab1962 0x23d4035861300ca 0x140454980251286) (w 0x10e403c8c4309b2 0x8c4998011126a 0x1a401080050cba 0x26a008c0010012))))) (q (q (q (q (w 0x8e06284710d06 0x361a010c0211265 0x9666a8c4300ee 0x1d46f1801f02e5) (w 0x204c43a80230a22 0x22c03b9055107a 0x3adc49a843919aa 0x324c002865d0182)) (q (w 0x8403480010022 0x1654009401f8012 0x31bc6328c268027 0x17dc08c863d1572) (w 0x14294801311ea 0x24d421c80248027 0x324c010801f0026 0x1432e80090022))) (q (q (w 0x649c80690002 0x42b88ba70a59 0x311404940098086 0x360c00086451102) (w 0x1dbc34180490636 0x138a008c00100d2 0x2f246c88c451a02 0x360a009c0010c8a)) (q (w 0x447b080130e52 0x2008c0690002 0xb2c1304013817e 0x19c0eb80f301d6) (w 0x2200fc00300be 0x264a080130022 0x184403f8749003d 0xc11880b51abe)))) (q (q (q (w 0xc02380588023 0x7e04080088027 0x22010ce771269 0x33c46d40238d9e) (w 0x2403185a30046 0x3c47a4025800a 0x39dc76b81530bee 0x24dc49f80710b5e)) (q (w 0x24d446b894311b6 0x1a400280250046 0x2435f80010ae2 0x1e40768aae8047) (w 0x14004800116be 0x39da002c023003e 0x2d7c49b893f137e 0x42b88023000a))) (q (q (w 0x265a000c0090d7e 0x160008939163e 0x250c02080010242 0x1c68881208013) (w 0x173a00fc0010012 0x3543dd84af012a 0x19407880610f1e 0x1a9c34484070eca)) (q (w 0x7c0008003132e 0x250c00480070a4a 0x409040098002 0x762011c941003f) (w 0x41078d1b06f2 0x24ec75b89351a2a 0x19c004868301a6 0x1a40118019000e))))))))) (q (q (q (q (q (q (w 0x9600088db0176 0x345440e8bdb04d1 0x14c412882d08c6 0x29e420d8cb7126a) (w 0x23d45dc82011d6e 0x243c48683004a 0x31aa012c02300d2 0x24d42d08a0914b2)) (q (w 0x17c4a2806705d2 0xfec49d80010c22 0xc8c029801c8057 0x2ee41098b2b0f32) (w 0x1c012802b11ea 0x243c486830032 0x2504000802300d2 0x7600089448013))) (q (q (w 0x26040800902fd 0x10c03482e9127d 0x24014893906b6 0x3a44a18001003a) (w 0x740148939008a 0x264a08001000e 0x74004854d007d 0xa400240098102)) (q (w 0x1b3c03e40058ae2 0x8c002801a8047 0x2562002c943003a 0x8e00080070d9e) (w 0x2a546b583791ff1 0x2454e83a30446 0x4090822310a6 0x3c2c63f40258012)))) (q (q (q (w 0x83c3198d6b06f2 0x38c425784d7004a 0x1bc02888f514b2 0x48446d89351402) (w 0x19c49d89410086 0x160008023000a 0x16c436780cd11bd 0x1600e80050ed2)) (q (w 0x126c39082f109fd 0x26dc4e1807b0de6 0x9c0928db70e06 0x28c25786510a52) (w 0x22640018009014e 0x19744f389350162 0x4a002c01d000a 0xd40cb83690e92))) (q (q (w 0x16840338d5f00be 0x1446d40138012 0x3dc00d40058046 0x2401480170ed2) (w 0x24ec00e80050006 0x2400180168037 0x24d400d81108047 0x23d40168b2a8037)) (q (w 0x1145bb894310a6 0x4c12d81fb009e 0x250400486cf02da 0x6c00e80050d9e) (w 0x230411c89328027 0x7ec4df817b00e6 0x4c004803104b6 0x24d400d801d000a))))) (q (q (q (q (w 0x1344a14005926e 0x2449d801f008a 0x16ac0664013800a 0x7400988db1282) (w 0x1e455780168027 0x24ec0048003000a 0x10c009816d033e 0x24ec0c780228027)) (q (w 0x4e49b80050026 0xcc00580b71c51 0x52c2578b290662 0x34d43068601013e) (w 0x25f42a089dd01c2 0x24033801f1272 0x2a4470400b8006 0x2302003c001000e))) (q (q (w 0x39cc1158bb91546 0x29c2d281251d8e 0x2c46d8009008a 0x2a44a0400b890e) (w 0x74003800b11b6 0x1e0218013000a 0x2e00480291cb9 0x163432787650029)) (q (w 0x5409b8940802b 0x1e40b684870016 0x1c00289370012 0x23d2005c013003a) (w 0x1e449980110916 0x121c00a89390012 0x1400e893702da 0x1600580070026)))) (q (q (q (w 0x6409040078a9a 0x44cb80050002 0x3442005c007007e 0x24ea008c0051a46) (w 0x15c400688db002e 0x3600580030012 0x23d4117820b1181 0x1c449a8079117a)) (q (w 0x1c241f584cf1d32 0x193c35f80630d9e 0x3400480050b2e 0x36499800b003a) (w 0x3449d80111271 0x3449c40119266 0x17dc00789068027 0x24d473b8ed702a6))) (q (q (w 0x149405485af015a 0x4008800b001a 0x1b3c0054001800a 0x3400088da801b) (w 0x1a2007c01300d2 0x24009800f1a92 0x3400082b9000a 0x34010801300d2)) (q (w 0x1afc49f80050026 0x10c20380018016 0x2c02e8000801b 0x24ec569878a801f) (w 0x121c05a8c0b1182 0xc0048005001e 0x2bac47a40118002 0x4449d893d1b16)))))) (q (q (w 0x45af801d05aa 0x1c002800d001e 0x2a001c00b0006 0xe00180010132) (w 0x7405581fb0265 0xc0068b5f00f2 0x4800b0002 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h44 h58 h59 h64 h91 h116 h120 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2756144 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3420,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u15 Z780 15),(R (R Z1600 u79 79) u91 91),Z2356⟩,⟨⟨Z165,Z3742,Z165,Z165⟩,Z989,(R Z1812 u97 97),(R Z2487 u128 128)⟩,⟨⟨(R u65 Z443 65),Z3953,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1182,Z2011,(R u120 Z2837 120)⟩,⟨⟨Z597,Z4132,Z597,Z597⟩,(R u21 Z1449 21),Z2217,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3505,(R Z61 u130 130),(R Z61 u130 130)⟩,Z796,Z1635,Z2377⟩,⟨⟨(R Z270 u5 5),Z3818,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1046 21),(R u37 Z1873 37),(R u116 Z2583 116)⟩,⟨⟨Z476,Z4038,Z476,Z476⟩,(R u120 Z1221 120),Z2050,(R (R u120 Z2909 120) u128 128)⟩,⟨(R u15 Z622 15),Z1503,Z2260,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3598,(R u1 Z99 1),(R u1 Z99 1)⟩,Z894,Z1732,Z2399⟩,⟨⟨Z345,(R (R Z3902 u27 27) u91 91),Z345,Z345⟩,(R u85 Z1103 85),(R u37 Z1914 37),(R u120 (R u116 Z2679 116) 120)⟩,⟨⟨Z500,(R (R Z4062 u27 27) u91 91),Z500,Z500⟩,Z1288,(R u121 Z2093 121),(R u121 Z2940 121)⟩,⟨(R Z695 u142 142),Z1524,(R u37 Z2285 37),(R Z3260 u128 128)⟩⟩,⟨⟨⟨Z147,Z3645,Z147,Z147⟩,(R Z932 u81 81),Z1771,Z2439⟩,⟨⟨Z402,Z3929,Z402,Z402⟩,(R u21 Z1140 21),(R u37 Z1969 37),(R u120 Z2790 120)⟩,⟨⟨(R u15 Z530 15),Z4107,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1337,Z2156,(R u121 Z3028 121)⟩,⟨(R u15 Z730 15),Z1545,Z2333,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3447,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u15 Z784 15),Z1608,Z2362⟩,⟨⟨Z176,Z3747,Z176,Z176⟩,Z1001,Z1819,(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨Z460,Z4017,Z460,Z460⟩,Z1193,Z2026,Z2849⟩,⟨⟨Z603,Z4139,Z603,Z603⟩,(R u21 Z1458 21),Z2221,Z3158⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3521,(R u65 Z65 65),(R u65 Z65 65)⟩,Z815,(R Z1654 u128 128),Z2383⟩,⟨⟨Z286,Z3824,Z286,Z286⟩,(R u85 Z1062 85),(R u101 Z1889 101),Z2606⟩,⟨⟨Z480,Z4042,Z480,Z480⟩,Z1225,(R u120 Z2054 120),(R u57 Z2926 57)⟩,⟨(R (R Z665 u69 69) u79 79),Z1510,Z2264,(R Z3210 u128 128)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3604,(R u1 Z103 1),(R u1 Z103 1)⟩,Z899,Z1749,Z2409⟩,⟨⟨Z359,Z3908,Z359,Z359⟩,(R u85 Z1107 85),(R u101 Z1936 101),(R u120 (R u116 Z2685 116) 120)⟩,⟨⟨Z504,Z4068,Z504,Z504⟩,Z1305,(R u121 Z2106 121),(R u121 Z2944 121)⟩,⟨Z709,Z1530,(R u37 Z2296 37),Z3317⟩⟩,⟨⟨⟨Z152,Z3663,Z152,Z152⟩,Z942,Z1782,(R (R Z2457 u44 44) u176 176)⟩,⟨⟨Z406,Z3933,Z406,Z406⟩,(R u21 Z1145 21),(R u37 Z1974 37),(R u120 Z2794 120)⟩,⟨⟨(R (R Z559 u79 79) u91 91),Z4114,(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,Z1431,Z2166,Z3052⟩,⟨(R u15 Z735 15),Z1550,Z2341,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3488,(R u1 Z37 1),(R u1 Z37 1)⟩,Z788,(R (R Z1627 u28 28) u160 160),Z2368⟩,⟨⟨Z182,Z3769,Z182,Z182⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2551⟩,⟨⟨Z466,Z4023,Z466,Z466⟩,(R Z1205 u56 56),(R Z2035 u56 56),(R Z2858 u117 117)⟩,⟨⟨Z612,Z4147,Z612,Z612⟩,(R Z1470 u157 157),Z2252,Z3178⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3545,(R u65 Z70 65),(R u65 Z70 65)⟩,Z819,(R Z1658 u128 128),Z2388⟩,⟨⟨(R Z296 u69 69),Z3868,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1077 21),Z1905,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z488,Z4049,Z488,Z488⟩,Z1229,Z2059,(R u121 Z2930 121)⟩,⟨Z677,Z1514,Z2269,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z906 u17 17),Z1756,Z2416⟩,⟨⟨Z373,Z3916,Z373,Z373⟩,(R u85 Z1111 85),(R u101 Z1940 101),(R u120 (R u116 Z2691 116) 120)⟩,⟨⟨Z510,Z4072,Z510,Z510⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2124,(R u121 Z2976 121)⟩,⟨Z719,Z1537,(R u101 Z2311 101),Z3322⟩⟩,⟨⟨⟨Z157,Z3670,Z157,Z157⟩,(R (R Z962 u17 17) u27 27),(R Z1791 u33 33),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u1 Z415 1),Z3943,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1158 85),(R u101 Z1987 101),Z2798⟩,⟨⟨Z567,Z4121,Z567,Z567⟩,Z1436,Z2170,(R u57 Z3111 57)⟩,⟨(R (R u15 Z745 15) u143 143),(R u15 Z1561 15),Z2345,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3496,(R u1 Z42 1),(R u1 Z42 1)⟩,Z792,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2372⟩,⟨⟨Z189,Z3811,Z189,Z189⟩,(R u116 Z1034 116),Z1846,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z472,Z4032,Z472,Z472⟩,Z1216,Z2046,(R u120 (R u116 Z2892 116) 120)⟩,⟨⟨Z616,Z4167,Z616,Z616⟩,(R u85 Z1493 85),Z2256,(R (R Z3183 u58 58) u190 190)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3551,(R u1 Z89 1),(R u1 Z89 1)⟩,Z823,Z1726,(R u15 Z2392 15)⟩,⟨⟨(R u15 Z309 15),Z3895,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u21 Z1082 21),(R u37 Z1910 37),Z2646⟩,⟨⟨Z496,(R (R Z4055 u27 27) u91 91),Z496,Z496⟩,(R u57 Z1254 57),(R u57 Z2074 57),(R u121 Z2935 121)⟩,⟨Z687,Z1518,Z2276,Z3251⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3639,(R u65 Z129 65),(R u65 Z129 65)⟩,Z924,(R Z1762 u97 97),(R Z2432 u79 79)⟩,⟨⟨(R Z378 u136 136),Z3923,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u21 Z1130 21),(R u37 Z1959 37),Z2770⟩,⟨⟨(R u15 Z517 15),Z4103,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1331,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2980 121)⟩,⟨(R u15 Z725 15),Z1541,Z2325,Z3327⟩⟩,⟨⟨⟨Z161,Z3694,Z161,Z161⟩,(R (R Z983 u81 81) u91 91),Z1808,Z2483⟩,⟨⟨(R u65 Z434 65),Z3949,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1169 85),(R u101 Z1997 101),Z2824⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z4125,(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,(R Z1441 u91 91),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3124 57)⟩,⟨(R (R u15 Z749 15) u143 143),(R u15 Z1573 15),Z2349,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3425,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u15 Z781 15),(R (R Z1602 u79 79) u91 91),Z2358⟩,⟨⟨Z172,Z3743,Z172,Z172⟩,Z990,(R Z1814 u97 97),(R u57 Z2490 57)⟩,⟨⟨(R u65 Z447 65),Z3954,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1187,Z2016,(R u120 Z2840 120)⟩,⟨⟨Z598,Z4133,Z598,Z598⟩,(R u21 Z1452 21),Z2218,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3506,(R u65 Z62 65),(R u65 Z62 65)⟩,Z797,Z1638,Z2379⟩,⟨⟨(R Z272 u5 5),Z3820,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1050 21),(R u37 Z1875 37),Z2586⟩,⟨⟨Z477,Z4039,Z477,Z477⟩,Z1222,(R u120 Z2051 120),(R u57 Z2923 57)⟩,⟨(R Z643 u5 5),Z1504,Z2261,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3599,(R u1 Z100 1),(R u1 Z100 1)⟩,Z896,(R Z1734 u33 33),(R u15 Z2400 15)⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z3903,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u85 Z1104 85),(R u101 Z1932 101),(R u120 (R u116 Z2680 116) 120)⟩,⟨⟨Z501,(R (R Z4063 u27 27) u91 91),Z501,Z501⟩,Z1293,(R u121 Z2096 121),(R u121 Z2941 121)⟩,⟨Z698,Z1525,(R u37 Z2287 37),(R Z3261 u128 128)⟩⟩,⟨⟨⟨Z149,Z3649,Z149,Z149⟩,(R Z933 u81 81),Z1773,Z2444⟩,⟨⟨Z403,Z3930,Z403,Z403⟩,(R u21 Z1141 21),(R u37 Z1970 37),(R u120 Z2791 120)⟩,⟨⟨(R Z536 u27 27),Z4111,(R Z536 u27 27),(R Z536 u27 27)⟩,Z1338,Z2161,(R u121 Z3036 121)⟩,⟨(R u15 Z731 15),Z1546,Z2335,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3449,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u15 Z785 15),Z1609,Z2365⟩,⟨⟨Z178,Z3749,Z178,Z178⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),Z1822,Z2541⟩,⟨⟨Z462,(R (R Z4018 u27 27) u91 91),Z462,Z462⟩,Z1194,Z2029,Z2850⟩,⟨⟨Z604,Z4140,Z604,Z604⟩,(R u21 Z1462 21),Z2222,Z3166⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3522,(R u65 Z67 65),(R u65 Z67 65)⟩,Z816,(R Z1655 u128 128),Z2385⟩,⟨⟨Z287,Z3825,Z287,Z287⟩,(R u85 Z1066 85),(R u101 Z1891 101),Z2610⟩,⟨⟨Z481,Z4043,Z481,Z481⟩,(R u120 Z1226 120),Z2055,(R u57 Z2927 57)⟩,⟨(R (R Z668 u69 69) u79 79),Z1511,Z2265,Z3211⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3609,(R u1 Z104 1),(R u1 Z104 1)⟩,Z901,Z1752,Z2411⟩,⟨⟨Z363,Z3909,Z363,Z363⟩,(R u85 Z1108 85),(R u101 Z1937 101),(R u120 (R u116 Z2686 116) 120)⟩,⟨⟨Z505,Z4069,Z505,Z505⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2109 121),(R u121 Z2945 121)⟩,⟨Z711,Z1532,(R Z2299 u173 173),Z3318⟩⟩,⟨⟨⟨Z153,Z3665,Z153,Z153⟩,Z943,Z1785,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u1 Z408 1),Z3937,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1154 u151 151),(R Z1983 u167 167),(R u120 Z2795 120)⟩,⟨⟨(R (R Z564 u79 79) u91 91),Z4115,(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,Z1432,Z2167,(R Z3101 u128 128)⟩,⟨(R u15 Z736 15),Z1553,Z2342,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3491,(R u1 Z38 1),(R u1 Z38 1)⟩,Z789,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2369⟩,⟨⟨Z184,Z3773,Z184,Z184⟩,Z1027,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2560⟩,⟨⟨Z469,Z4024,Z469,Z469⟩,(R Z1206 u56 56),Z2042,(R u120 (R u116 Z2886 116) 120)⟩,⟨⟨Z613,Z4152,Z613,Z613⟩,(R u85 Z1475 85),Z2253,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3546,(R u65 Z71 65),(R u65 Z71 65)⟩,Z820,Z1712,(R u15 Z2389 15)⟩,⟨⟨(R Z297 u69 69),Z3870,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1078 21),(R u37 Z1906 37),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z489,(R (R Z4050 u27 27) u91 91),Z489,Z489⟩,Z1235,Z2064,(R u121 Z2931 121)⟩,⟨Z678,Z1515,Z2270,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3633,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z908 u17 17),Z1758,Z2420⟩,⟨⟨(R Z375 u136 136),Z3917,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u85 Z1112 85),(R u101 Z1941 101),(R u120 (R u116 Z2692 116) 120)⟩,⟨⟨Z512,Z4076,Z512,Z512⟩,Z1315,Z2126,(R u121 Z2977 121)⟩,⟨Z720,Z1538,(R u101 Z2313 101),Z3323⟩⟩,⟨⟨⟨Z158,Z3689,Z158,Z158⟩,Z968,Z1796,Z2465⟩,⟨⟨(R u1 Z420 1),Z3944,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1159 85),(R u101 Z1988 101),(R Z2804 u117 117)⟩,⟨⟨Z576,Z4122,Z576,Z576⟩,Z1437,Z2188,(R u57 Z3112 57)⟩,⟨(R (R u15 Z746 15) u143 143),Z1562,Z2346,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3498,(R u1 Z43 1),(R u1 Z43 1)⟩,Z793,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2373⟩,⟨⟨Z190,Z3813,Z190,Z190⟩,(R u116 Z1035 116),(R u116 Z1847 116),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z473,Z4033,Z473,Z473⟩,(R u120 Z1217 120),(R u120 Z2047 120),(R u120 (R u116 Z2897 116) 120)⟩,⟨Z617,Z1496,Z2257,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3553,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z824 u79 79),Z1727,Z2394⟩,⟨⟨(R u15 Z317 15),Z3896,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u21 Z1083 21),(R u37 Z1911 37),(R u120 (R u116 Z2674 116) 120)⟩,⟨⟨Z497,(R (R Z4056 u27 27) u91 91),Z497,Z497⟩,(R (R Z1256 u17 17) u27 27),(R u57 Z2076 57),(R u121 Z2937 121)⟩,⟨Z689,Z1519,(R u37 Z2278 37),Z3257⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,(R u65 Z130 65),(R u65 Z130 65)⟩,Z926,(R Z1763 u97 97),(R Z2434 u79 79)⟩,⟨⟨(R Z379 u136 136),(R (R Z3924 u27 27) u91 91),(R Z379 u136 136),(R Z379 u136 136)⟩,(R u21 Z1131 21),(R u37 Z1960 37),Z2771⟩,⟨⟨(R u15 Z519 15),Z4104,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1332,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2981 121)⟩,⟨(R u15 Z727 15),Z1542,Z2329,Z3328⟩⟩,⟨⟨⟨Z162,Z3696,Z162,Z162⟩,(R (R Z984 u81 81) u91 91),Z1809,(R Z2484 u128 128)⟩,⟨⟨(R u65 Z437 65),Z3950,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1170 85),(R u101 Z1998 101),(R (R Z2827 u53 53) u56 56)⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z4126,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,(R Z1442 u91 91),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3129 u53 53)⟩,⟨Z777,(R Z1575 u27 27),Z2351,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3445,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u15 Z782 15),(R (R Z1605 u79 79) u91 91),Z2359⟩,⟨⟨Z173,Z3745,Z173,Z173⟩,Z992,(R Z1815 u97 97),(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨Z455,Z3959,Z455,Z455⟩,Z1188,Z2020,(R u120 Z2841 120)⟩,⟨⟨Z601,Z4134,Z601,Z601⟩,(R u21 Z1455 21),Z2219,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3517,(R u65 Z63 65),(R u65 Z63 65)⟩,Z803,Z1646,Z2380⟩,⟨⟨Z284,Z3821,Z284,Z284⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1879 37),Z2592⟩,⟨⟨Z478,Z4040,Z478,Z478⟩,(R u120 Z1223 120),Z2052,(R u57 Z2924 57)⟩,⟨Z651,Z1506,Z2262,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3601,(R u1 Z101 1),(R u1 Z101 1)⟩,Z897,(R Z1735 u33 33),(R u15 Z2401 15)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3906,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1105 85),(R u101 Z1933 101),(R u116 Z2683 116)⟩,⟨⟨Z502,(R (R Z4064 u27 27) u91 91),Z502,Z502⟩,Z1294,(R u121 Z2100 121),(R u121 Z2942 121)⟩,⟨Z700,Z1527,(R u37 Z2290 37),(R Z3262 u128 128)⟩⟩,⟨⟨⟨Z150,Z3651,Z150,Z150⟩,(R Z934 u81 81),Z1774,Z2450⟩,⟨⟨Z404,Z3931,Z404,Z404⟩,(R u21 Z1142 21),(R u37 Z1971 37),(R u120 Z2792 120)⟩,⟨⟨Z542,Z4112,Z542,Z542⟩,Z1339,Z2164,(R u121 Z3037 121)⟩,⟨(R u15 Z733 15),Z1547,Z2336,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3471,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u15 Z786 15),Z1614,Z2366⟩,⟨⟨Z180,Z3756,Z180,Z180⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),Z1825,Z2547⟩,⟨⟨Z463,Z4019,Z463,Z463⟩,Z1196,(R Z2032 u56 56),Z2851⟩,⟨⟨Z609,Z4141,Z609,Z609⟩,(R u21 Z1464 21),Z2250,Z3167⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3524,(R u65 Z68 65),(R u65 Z68 65)⟩,Z817,(R Z1656 u128 128),(R u15 Z2386 15)⟩,⟨⟨Z288,Z3854,Z288,Z288⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1895 101),Z2613⟩,⟨⟨Z484,Z4047,Z484,Z484⟩,(R u120 Z1227 120),(R u120 Z2056 120),(R u57 Z2928 57)⟩,⟨(R (R Z670 u69 69) u79 79),Z1512,Z2267,Z3231⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3610,(R u65 Z115 65),(R u65 Z115 65)⟩,Z903,Z1753,Z2413⟩,⟨⟨Z369,Z3910,Z369,Z369⟩,(R u85 Z1109 85),(R u101 Z1938 101),(R u116 Z2689 116)⟩,⟨⟨Z506,Z4070,Z506,Z506⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2117,(R u121 Z2973 121)⟩,⟨Z713,Z1533,(R u101 Z2304 101),Z3319⟩⟩,⟨⟨⟨Z155,Z3666,Z155,Z155⟩,Z946,(R Z1787 u33 33),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u1 Z411 1),Z3938,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1156 85),(R u101 Z1985 101),Z2796⟩,⟨⟨Z565,Z4116,Z565,Z565⟩,Z1433,Z2168,Z3105⟩,⟨(R u15 Z741 15),(R u15 Z1556 15),Z2343,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3493,(R u1 Z39 1),(R u1 Z39 1)⟩,Z790,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2370⟩,⟨⟨Z185,Z3774,Z185,Z185⟩,(R u116 Z1030 116),(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z470,Z4025,Z470,Z470⟩,Z1213,(R u120 Z2043 120),(R u120 Z2888 120)⟩,⟨⟨Z614,Z4153,Z614,Z614⟩,(R u85 Z1481 85),Z2254,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z87,Z3547,Z87,Z87⟩,Z821,Z1723,Z2390⟩,⟨⟨(R Z298 u69 69),Z3871,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1080 21),(R u37 Z1907 37),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z492,(R (R Z4053 u27 27) u91 91),Z492,Z492⟩,(R u57 Z1242 57),(R u57 Z2067 57),(R u121 Z2933 121)⟩,⟨Z683,Z1516,Z2274,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,(R u65 Z127 65),(R u65 Z127 65)⟩,Z920,(R Z1760 u97 97),Z2425⟩,⟨⟨(R Z376 u136 136),Z3918,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1128,Z1957,(R u116 Z2697 116)⟩,⟨⟨(R u15 Z513 15),Z4077,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1317,Z2135,(R u121 Z2978 121)⟩,⟨Z722,Z1539,(R u101 Z2316 101),Z3324⟩⟩,⟨⟨⟨Z159,Z3690,Z159,Z159⟩,Z969,Z1799,Z2468⟩,⟨⟨(R u1 Z421 1),(R (R Z3945 u27 27) u91 91),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 Z1166 85),(R u101 Z1995 101),Z2806⟩,⟨⟨(R (R Z586 u28 28) u140 140),Z4123,(R (R Z586 u28 28) u140 140),(R (R Z586 u28 28) u140 140)⟩,Z1438,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨(R (R u15 Z747 15) u143 143),(R u15 Z1563 15),Z2347,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3500,(R u1 Z44 1),(R u1 Z44 1)⟩,Z794,Z1633,Z2374⟩,⟨⟨Z191,Z3816,Z191,Z191⟩,Z1036,(R u116 Z1861 116),(R u116 Z2579 116)⟩,⟨⟨Z474,(R (R Z4034 u27 27) u91 91),Z474,Z474⟩,(R u120 Z1218 120),Z2048,(R u120 (R u116 Z2898 116) 120)⟩,⟨(R u15 Z619 15),Z1500,Z2258,Z3204⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3557,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z825 u79 79),Z1728,(R u15 Z2395 15)⟩,⟨⟨(R Z323 u5 5),Z3900,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1085 21),(R u37 Z1912 37),(R u116 Z2677 116)⟩,⟨⟨Z498,(R (R Z4057 u27 27) u91 91),Z498,Z498⟩,(R u121 Z1268 121),(R u57 Z2080 57),(R u121 Z2938 121)⟩,⟨Z690,Z1520,(R u37 Z2281 37),(R Z3258 u128 128)⟩⟩,⟨⟨⟨Z139,Z3642,Z139,Z139⟩,Z927,Z1765,Z2435⟩,⟨⟨Z400,Z3925,Z400,Z400⟩,(R u21 Z1132 21),(R u37 Z1961 37),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z521,Z4105,Z521,Z521⟩,Z1335,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2982 121)⟩,⟨(R u15 Z728 15),Z1543,Z2330,Z3351⟩⟩,⟨⟨⟨Z163,Z3697,Z163,Z163⟩,(R (R Z986 u81 81) u91 91),Z1810,(R Z2485 u128 128)⟩,⟨⟨(R u65 Z440 65),Z3951,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1171 85),(R u101 Z1999 101),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z4130,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,(R Z1444 u91 91),Z2214,(R u121 Z3132 121)⟩,⟨(R u15 Z778 15),Z1583,Z2353,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3446,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u15 Z783 15),Z1606,Z2361⟩,⟨⟨Z175,Z3746,Z175,Z175⟩,Z995,Z1818,(R u121 Z2516 121)⟩,⟨⟨Z459,Z3960,Z459,Z459⟩,Z1190,Z2022,(R u120 Z2842 120)⟩,⟨⟨Z602,Z4138,Z602,Z602⟩,(R u21 Z1456 21),Z2220,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3519,(R u65 Z64 65),(R u65 Z64 65)⟩,Z814,Z1653,Z2382⟩,⟨⟨Z285,Z3823,Z285,Z285⟩,(R u85 Z1060 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2594⟩,⟨⟨Z479,Z4041,Z479,Z479⟩,(R u120 Z1224 120),(R u120 Z2053 120),(R u57 Z2925 57)⟩,⟨Z654,Z1507,Z2263,Z3209⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3602,(R u1 Z102 1),(R u1 Z102 1)⟩,Z898,(R Z1737 u33 33),(R u15 Z2402 15)⟩,⟨⟨Z353,Z3907,Z353,Z353⟩,(R u85 Z1106 85),(R u101 Z1934 101),(R u120 (R u116 Z2684 116) 120)⟩,⟨⟨Z503,Z4067,Z503,Z503⟩,Z1296,(R u121 Z2102 121),(R u121 Z2943 121)⟩,⟨Z702,Z1529,(R u37 Z2291 37),Z3263⟩⟩,⟨⟨⟨Z151,Z3661,Z151,Z151⟩,Z936,Z1775,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z405,Z3932,Z405,Z405⟩,(R u21 Z1144 21),(R u37 Z1972 37),(R u120 Z2793 120)⟩,⟨⟨Z547,Z4113,Z547,Z547⟩,Z1340,Z2165,(R u121 Z3039 121)⟩,⟨(R u15 Z734 15),Z1548,Z2340,Z3375⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3475,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u15 Z787 15),Z1620,Z2367⟩,⟨⟨Z181,Z3765,Z181,Z181⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),Z1831,Z2548⟩,⟨⟨Z465,Z4022,Z465,Z465⟩,Z1199,(R Z2034 u56 56),Z2852⟩,⟨⟨Z610,Z4146,Z610,Z610⟩,(R u21 Z1467 21),Z2251,Z3168⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3525,(R u65 Z69 65),(R u65 Z69 65)⟩,Z818,(R Z1657 u128 128),Z2387⟩,⟨⟨Z293,Z3866,Z293,Z293⟩,Z1076,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z486,Z4048,Z486,Z486⟩,(R u120 Z1228 120),(R u120 Z2057 120),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z671,Z1513,Z2268,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3613,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z904 u17 17),Z1755,Z2414⟩,⟨⟨Z370,Z3911,Z370,Z370⟩,(R u85 Z1110 85),(R u101 Z1939 101),(R u120 (R u116 Z2690 116) 120)⟩,⟨⟨Z507,Z4071,Z507,Z507⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2122,(R u121 Z2975 121)⟩,⟨Z714,Z1536,(R u101 Z2310 101),Z3321⟩⟩,⟨⟨⟨Z156,Z3668,Z156,Z156⟩,(R (R Z957 u17 17) u27 27),(R Z1788 u33 33),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u1 Z414 1),Z3939,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1157 85),(R u101 Z1986 101),Z2797⟩,⟨⟨Z566,Z4117,Z566,Z566⟩,Z1434,Z2169,(R u57 Z3106 57)⟩,⟨(R u15 Z743 15),Z1557,Z2344,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3495,(R u1 Z40 1),(R u1 Z40 1)⟩,Z791,(R (R Z1630 u64 64) u160 160),Z2371⟩,⟨⟨Z187,Z3810,Z187,Z187⟩,(R u116 Z1031 116),(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z471,Z4026,Z471,Z471⟩,(R u120 Z1215 120),(R u120 Z2045 120),(R u120 Z2889 120)⟩,⟨⟨Z615,Z4166,Z615,Z615⟩,(R u85 Z1487 85),Z2255,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z88,Z3548,Z88,Z88⟩,Z822,Z1724,(R u15 Z2391 15)⟩,⟨⟨(R u15 Z308 15),Z3872,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u21 Z1081 21),(R u37 Z1908 37),(R u116 Z2626 116)⟩,⟨⟨Z495,(R (R Z4054 u27 27) u91 91),Z495,Z495⟩,(R u57 Z1245 57),(R u57 Z2070 57),(R u121 Z2934 121)⟩,⟨Z684,Z1517,Z2275,(R (R Z3237 u59 59) u191 191)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3637,(R u65 Z128 65),(R u65 Z128 65)⟩,Z923,(R Z1761 u97 97),(R Z2430 u79 79)⟩,⟨⟨(R Z377 u136 136),Z3922,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1129,Z1958,Z2753⟩,⟨⟨Z516,Z4078,Z516,Z516⟩,Z1326,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2979 121)⟩,⟨Z723,Z1540,(R u101 Z2317 101),Z3325⟩⟩,⟨⟨⟨Z160,Z3691,Z160,Z160⟩,Z981,Z1800,(R Z2482 u128 128)⟩,⟨⟨(R Z429 u137 137),Z3946,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u85 Z1168 85),(R u101 Z1996 101),Z2823⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z4124,(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,Z1439,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3118 57)⟩,⟨(R (R u15 Z748 15) u143 143),(R u15 Z1569 15),Z2348,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3501,(R u1 Z45 1),(R u1 Z45 1)⟩,Z795,Z1634,Z2375⟩,⟨⟨Z261,Z3817,Z261,Z261⟩,(R u21 Z1044 21),Z1866,(R u116 Z2580 116)⟩,⟨⟨Z475,Z4035,Z475,Z475⟩,Z1219,(R u120 Z2049 120),(R u120 (R u116 Z2904 116) 120)⟩,⟨(R u15 Z621 15),Z1501,Z2259,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3560,(R u1 Z92 1),(R u1 Z92 1)⟩,Z883,Z1729,(R u15 Z2398 15)⟩,⟨⟨Z333,Z3901,Z333,Z333⟩,(R Z1102 u150 150),(R u37 Z1913 37),(R u120 (R u116 Z2678 116) 120)⟩,⟨⟨Z499,(R (R Z4058 u27 27) u91 91),Z499,Z499⟩,(R u121 Z1271 121),(R Z2086 u33 33),(R u121 Z2939 121)⟩,⟨(R Z692 u142 142),Z1521,(R u37 Z2284 37),(R Z3259 u128 128)⟩⟩,⟨⟨⟨Z141,Z3644,Z141,Z141⟩,(R Z930 u81 81),Z1770,Z2437⟩,⟨⟨Z401,Z3928,Z401,Z401⟩,(R u21 Z1133 21),(R u37 Z1962 37),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨(R u15 Z525 15),Z4106,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1336,Z2154,(R u121 Z3026 121)⟩,⟨(R u15 Z729 15),Z1544,Z2332,Z3352⟩⟩,⟨⟨⟨Z164,Z3703,Z164,Z164⟩,(R (R Z988 u81 81) u91 91),Z1811,(R Z2486 u128 128)⟩,⟨⟨(R u65 Z441 65),Z3952,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1180,Z2009,(R (R Z2830 u53 53) u56 56)⟩,⟨⟨Z592,Z4131,Z592,Z592⟩,(R Z1445 u91 91),Z2215,(R u121 Z3137 121)⟩,⟨(R u15 Z779 15),Z1588,Z2354,Z3418⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
